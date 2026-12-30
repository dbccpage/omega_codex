import Gln.AlgebraicGeometry.Flattening.Saturation

open scoped TensorProduct
open MvPolynomial

universe u

namespace FlatteningTheory

variable {n r : ℕ} {A O : Type u} [CommRing A] [CommRing O]

lemma mem_baseChange_iff_mem_span (φ : A →+* O) (L : Sub n r A) (v : Fr n r O) :
    v ∈ bc φ L ↔ v ∈ Submodule.span O (fmap φ '' L) := by
  refine ⟨fun h => ?_, fun h => Submodule.span_subset_span O _ _ h⟩
  have hX : ∀ i : Fin n, ∀ x ∈ Submodule.span O (fmap φ '' (L : Set (Fr n r A))),
      (X i : MvPolynomial (Fin n) O) • x ∈ Submodule.span O (fmap φ '' L) := by
    intro i x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      exact Submodule.subset_span ⟨_, L.smul_mem (X i) hw, by rw [fmap_smul, map_X]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
  have hp : ∀ p : MvPolynomial (Fin n) O,
      ∀ x ∈ Submodule.span O (fmap φ '' (L : Set (Fr n r A))),
      p • x ∈ Submodule.span O (fmap φ '' L) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => intro x hx; rw [C_smul]; exact Submodule.smul_mem _ _ hx
    | add p q hp hq => intro x hx; rw [add_smul]; exact add_mem (hp x hx) (hq x hx)
    | mul_X p i hp => intro x hx; rw [mul_smul]; exact hp _ (hX i x hx)
  induction h using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => simp
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul p x _ hx => exact hp p x hx

variable (n r A O) [Algebra A O]

noncomputable def fmapL : Fr n r A →ₗ[A] Fr n r O :=
  (mapAlgHom (σ := Fin n) (Algebra.ofId A O)).toLinearMap.compLeft (Fin r)

lemma fmapL_apply (w : Fr n r A) : fmapL n r A O w = fmap (algebraMap A O) w := rfl

lemma isBaseChange_fmapL : IsBaseChange O (fmapL n r A O) :=
  IsBaseChange.finitePow _ (IsBaseChange.of_equiv
    (algebraTensorAlgEquiv A O).toLinearEquiv fun x => by simp)

lemma isBaseChange_quot {M N M' N' : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M']
    [AddCommGroup N'] [Module A M] [Module A N] [Module O N] [IsScalarTower A O N] [Module A M']
    [Module A N'] [Module O N'] [IsScalarTower A O N'] (h : M →ₗ[A] N) (hh : IsBaseChange O h)
    (g : M →ₗ[A] M') (g' : N →ₗ[O] N') (hg : Function.Surjective g) (hg' : Function.Surjective g')
    (hk : ∀ v, g' v = 0 ↔ v ∈ Submodule.span O (h '' {w | g w = 0})) :
    ∃ q : M' →ₗ[A] N', IsBaseChange O q ∧ ∀ w, q (g w) = g' (h w) := by
  let L := LinearMap.ker g
  let q0 := L.liftQ (g'.restrictScalars A ∘ₗ h) fun w hw =>
    (hk _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)
  let q : M' →ₗ[A] N' := q0 ∘ₗ (g.quotKerEquivOfSurjective hg).symm.toLinearMap
  have hq : ∀ w, q (g w) = g' (h w) := fun w => by
    have : (g.quotKerEquivOfSurjective hg).symm (g w) = Submodule.Quotient.mk w :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    exact congrArg q0 this
  refine ⟨q, ?_, hq⟩
  have hb := TensorProduct.isBaseChange A L O
  refine IsBaseChange.of_right_exact O _ h q (f := L.subtype) (g := g)
    (f' := hb.lift (h ∘ₗ L.subtype)) (g' := g') (hb.lift_comp _).symm
    (LinearMap.ext hq) hb hh (LinearMap.exact_subtype_ker_map g) hg (fun v => ?_) hg'
  refine (hk v).trans ⟨fun hv => ?_, ?_⟩
  · refine (Submodule.span_le (p := LinearMap.range (hb.lift (h ∘ₗ L.subtype)))).2 ?_ hv
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, hb.lift_eq _ ⟨w, hw⟩⟩
  · rintro ⟨x, rfl⟩
    induction x using hb.inductionOn with
    | tmul w => rw [hb.lift_eq]; exact Submodule.subset_span ⟨w, w.2, rfl⟩
    | smul c x hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem rowBC : RowBC.{u} := by
  intro n r A O _ _ _ L
  have e : ⇑(fmapL n r A O) = fmap (algebraMap A O) := funext (fmapL_apply n r A O)
  have h1 : {w | L.mkQ.restrictScalars A w = 0} = (L : Set (Fr n r A)) := by
    ext w; simp
  obtain ⟨q, hq, hq'⟩ := isBaseChange_quot A O (fmapL n r A O) (isBaseChange_fmapL n r A O)
    (L.mkQ.restrictScalars A) ((bc (algebraMap A O) L).mkQ.restrictScalars O)
    (by simpa using Submodule.mkQ_surjective L) (by simpa using Submodule.mkQ_surjective _)
    (fun v => by rw [h1, e, ← mem_baseChange_iff_mem_span]; simp)
  refine ⟨q, hq, fun w => ?_⟩
  simpa [e] using hq' w

end FlatteningTheory
