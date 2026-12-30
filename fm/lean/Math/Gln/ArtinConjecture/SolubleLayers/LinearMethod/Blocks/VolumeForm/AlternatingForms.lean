import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
open Filter Topology Function
noncomputable section
namespace ArtinSoluble.L.Blk.BlockVolumeForm
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]
open scoped TensorProduct Matrix

section
variable {R S M N ι κ : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Fintype ι]

theorem alt_ext {g : κ → M} (h : Submodule.span R (Set.range g) = ⊤) {v w : M [⋀^ι]→ₗ[R] N} (e : ∀ x : ι → κ, v (g ∘ x) = w (g ∘ x)) : v = w :=
  AlternatingMap.compLinearMap_injective (Finsupp.linearCombination R g) (LinearMap.range_eq_top.1 ((Finsupp.range_linearCombination R).trans h))
    (Finsupp.basisSingleOne.ext_alternating fun x _ => by simpa [comp_def] using e x)

theorem alt_span {g : κ → M} (h : Submodule.span R (Set.range g) = ⊤) (v : M [⋀^ι]→ₗ[R] N) :
    Submodule.span R (Set.range v) = .span R (Set.range fun x : ι → κ => v (g ∘ x)) :=
  le_antisymm (Submodule.span_le.2 (Set.forall_mem_range.2 fun x => (Submodule.Quotient.mk_eq_zero _).1
    (congrArg (· x) (alt_ext h (v := (Submodule.span R (Set.range fun x : ι → κ => v (g ∘ x))).mkQ.compAlternatingMap v) (w := 0) fun x =>
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨x, rfl⟩))))) (Submodule.span_mono (Set.range_comp_subset_range _ v))

theorem alt_sum [DecidableEq ι] (v : M [⋀^ι]→ₗ[R] R) {g : R} {x s : ι → M} {A : ι → ι → R} (h : ∀ i, g • x i = ∑ j, A i j • s j) :
    g ^ Fintype.card ι * v x = v s * (Matrix.of A).det := by
  change _ = v s * Matrix.detRowAlternating A
  simpa [Fintype.linearCombination_apply, ← h, v.map_smul_univ, Pi.basisFun_det_apply, Pi.single_apply] using
    congrArg (· A) ((v.compLinearMap (Fintype.linearCombination R s)).eq_smul_basis_det (Pi.basisFun R ι))

theorem cancel {g : κ → R} (h : Ideal.span (Set.range g) = ⊤) {a b : R} (e : ∀ i, g i * a = g i * b) : a = b := by
  simpa using LinearMap.congr_fun (LinearMap.ext_on_range (f := .mulRight R a) (g := .mulRight R b) h e) 1

theorem span_pow {g : κ → R} (h : Ideal.span (Set.range g) = ⊤) (n : ℕ) : Ideal.span (Set.range (g · ^ n)) = ⊤ := by
  simpa only [← Set.range_comp, comp_def] using Ideal.span_pow_eq_top _ h n

def altPull [Algebra R S] {P : Type} [AddCommGroup P] [Module S P] (f : M →ₛₗ[algebraMap R S] P) (w : P [⋀^ι]→ₗ[S] S) : M [⋀^ι]→ₗ[R] S where
  toFun x := w (f ∘ x)
  map_update_add' _ _ _ _ := by simp [comp_update]
  map_update_smul' _ _ _ _ := by simp [comp_update, Algebra.smul_def]
  map_eq_zero_of_eq' _ _ _ e := w.map_eq_zero_of_eq _ (congrArg f e)

variable (S) in
theorem alt_baseChange [Algebra R S] (v : M [⋀^ι]→ₗ[R] R) :
    ∃ w : (S ⊗[R] M) [⋀^ι]→ₗ[S] S, ∀ x : ι → M, w (fun i => 1 ⊗ₜ x i) = algebraMap R S (v x) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let j := (ExteriorAlgebra.ι R (M := M)).baseChange S
  have anti x y : j x * j y + j y * j x = 0 := by
    induction x with
    | zero => simp
    | add a b h k => rw [map_add, add_mul, mul_add, add_add_add_comm, h, k, add_zero]
    | tmul a x => induction y with
      | zero => simp
      | add a b h k => rw [map_add, add_mul, mul_add, add_add_add_comm, h, k, add_zero]
      | tmul b y => simp [j, mul_comm b, ← TensorProduct.tmul_add]
  let φ := ExteriorAlgebra.lift S ⟨j, fun x => by
    induction x with
    | zero => simp
    | tmul a x => simp [j]
    | add a b h k => simpa [add_mul, mul_add, h, k] using anti b a⟩
  have key n (x : Fin n → M) : φ (ExteriorAlgebra.ιMulti S n fun i => 1 ⊗ₜ x i) = 1 ⊗ₜ ExteriorAlgebra.ιMulti R n x := by
    induction n with
    | zero => simp; rfl
    | succ n ih => simp only [ExteriorAlgebra.ιMulti_succ_apply, map_mul, Matrix.vecTail, comp_def, ih]; simp [φ, j]
  exact ⟨(((Algebra.linearMap R S ∘ₗ ExteriorAlgebra.liftAlternating (Pi.single n (v.domDomCongr e))).liftBaseChange S ∘ₗ
    φ.toLinearMap).compAlternatingMap (ExteriorAlgebra.ιMulti S n)).domDomCongr e.symm, fun x => by simp [comp_def, key]⟩

theorem exists_minors {b c : ℕ} {d : Matrix (Fin c) (Fin b) R} {e : Matrix (Fin c) (Fin c) R} (ee : e * e = e) (ed : e * d = d) :
    ∃ (N : ℕ) (g : Fin N → R) (X : Fin N → Matrix (Fin b) (Fin c) R), (∀ i, d * X i = g i • e) ∧
      ∀ (S : Type) [CommRing S] (f : R →+* S) (Y : Matrix (Fin b) (Fin c) S), d.map f * Y = e.map f → Ideal.span (Set.range (f ∘ g)) = ⊤ := by
  obtain ⟨N, ⟨s⟩⟩ := Finite.exists_equiv_fin (Fin c → Fin b ⊕ Fin c)
  let D := Matrix.fromCols d (1 - e)
  let P := Matrix.fromCols (1 : Matrix (Fin b) (Fin b) R) (0 : Matrix (Fin b) (Fin c) R)
  refine ⟨N, fun i => (D.submatrix id (s.symm i)).det, fun i => P.submatrix id (s.symm i) * (D.submatrix id (s.symm i)).adjugate,
    fun i => ?_, fun S _ f Y h => (Ideal.eq_top_iff_one _).2 ?_⟩
  · have : d * P.submatrix id (s.symm i) = e * D.submatrix id (s.symm i) :=
      congrArg (Matrix.submatrix · id (s.symm i)) (show d * P = e * D by simp [P, D, mul_sub, ee, ed])
    rw [← Matrix.mul_assoc, this, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have sp : Submodule.span S (Set.range (D.map f).col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    exact Matrix.mulVec_surjective_iff_exists_right_inverse.2 ⟨Matrix.fromRows Y 1, by
      simp [D, Matrix.fromCols_map, Matrix.fromCols_mul_fromRows, h, Matrix.map_sub]⟩
  refine Ideal.span_mono ?_ ((alt_span sp Matrix.detRowAlternating).le (Submodule.subset_span ⟨(1 : Matrix _ _ S), Matrix.det_one⟩))
  rintro _ ⟨x, rfl⟩
  exact ⟨s x, by simp only [comp, s.symm_apply_apply]; rw [f.map_det, ← Matrix.det_transpose]; rfl⟩
end

abbrev Fam.Form (A : Fam K) : Type := H A.δ [⋀^Emb p K]→ₗ[A.R] A.R

namespace Hom
variable {A B C : Fam K} (k : Hom A B) (l : Hom B C)

theorem spec : Spec k.f A.δ B.δ := ⟨k.lin.isHom k.cont, k.eq⟩
abbrev map : H A.δ →ₛₗ[k.f] H B.δ := k.spec.map
def refl (A : Fam K) : Hom A A := ⟨.id _, continuous_id, fun _ => rfl, fun _ => rfl⟩
def trans : Hom A C := ⟨l.f.comp k.f, l.cont.comp k.cont, fun a => (congrArg l.f (k.lin a)).trans (l.lin a), (l.spec.comp k.spec).eq⟩

theorem ext {k k' : Hom A B} (h : ∀ x, k.f x = k'.f x) : k = k' := by cases k; cases k'; congr; exact RingHom.ext h
theorem trans_f (x) : l.f (k.f x) = (k.trans l).f x := rfl
theorem map_map (x : Emb p K → H A.δ) : l.map ∘ k.map ∘ x = (k.trans l).map ∘ x := funext fun _ => Spec.map_map _ _ _ (fun _ => rfl) _
theorem map_refl (x : Emb p K → H A.δ) : (refl A).map ∘ x = x := funext fun _ => Spec.map_id _ _

include k in
theorem near {c} (h : Near c A.δ) : Near c B.δ := h.map k.cont fun u _ => k.eq u

theorem map_det {F : Frame K} (D : Bd₀ F) (h : Near D.c A.δ) (x) : D.det B.δ (k.map ∘ x) = k.f (D.det A.δ x) := D.map_det h k.spec (k.near h) x

variable [HasQuad K] (hp : p ≠ 2)
include hp

theorem span (o : AvoidsH2Collisions B.δ) : Submodule.span B.R (Set.range k.map) = ⊤ := k.spec.span_eq_top hp k.lin o

theorem exists_form (o : AvoidsH2Collisions B.δ) (v : A.Form) : ∃ w : B.Form, ∀ x, w (k.map ∘ x) = k.f (v x) := by
  let _ := k.f.toAlgebra
  obtain ⟨e, he⟩ := Spec.exists_baseChange hp k.spec k.lin o
  obtain ⟨w, hw⟩ := alt_baseChange B.R v
  exact ⟨w.compLinearMap e.symm.toLinearMap, fun x =>
    (congrArg w (funext fun i => e.symm_apply_eq.2 ((he _ _).trans (one_smul _ _)).symm)).trans (hw x)⟩

theorem exists_mero (v : A.Form) : ∃ (N : ℕ) (g : Fin N → B.R) (u : Fin N → B.Form), ∀ (C : Fam K) (l : Hom B C) (w : C.Form), AvoidsH2Collisions C.δ →
    (∀ x, w (l.map ∘ k.map ∘ x) = l.f (k.f (v x))) →
    Ideal.span (Set.range (l.f ∘ g)) = ⊤ ∧ ∀ i x, l.f (g i) * w (l.map ∘ x) = l.f (u i x) := by
  obtain ⟨M, -, hM⟩ := exists_model hp A.δ
  obtain ⟨N, g, X, hX, hg⟩ := exists_minors M.e_e M.e_d
  have (i : Fin N) : ∃ u : B.Form, ∀ (C : Fam K) (l : Hom B C) (w : C.Form), (∀ x, w (l.map ∘ k.map ∘ x) = l.f (k.f (v x))) →
      ∀ x, l.f (k.f (g i) ^ Fintype.card (Emb p K)) * w (l.map ∘ x) = l.f (u x) := by
    let P := g i • 1 - X i * M.d₁
    have dP : M.d₁ * P = 0 := by simp [P, Matrix.mul_sub, ← Matrix.mul_assoc, hX, M.e_d]
    let π {B : Fam K} (k : Hom A B) := M.κ k.spec.over ∘ₗ (P.map k.f).mulVecLin.codRestrict _ fun x => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, dP]; simp
    have πκ {B : Fam K} (k : Hom A B) x : π k (Subtype.val x) = k.f (g i) • M.κ k.spec.over x := by
      refine (congrArg (M.κ _) (Subtype.ext (?_ : P.map k.f *ᵥ x.1 = _))).trans (map_smul _ _ _)
      have : M.d₁.map k.f *ᵥ x.1 = 0 := x.2
      simp only [P]
      rw [Matrix.map_sub _ (map_sub _), Matrix.sub_mulVec, Matrix.map_mul, ← Matrix.mulVec_mulVec, this]
      simp [Matrix.map_smul', Matrix.smul_mulVec]
    have nat x : k.map (π (refl A) x) = π k (k.f ∘ x) := M.map_κ (refl A).spec.over k.spec.over k.spec.over rfl _ _ (k.f.map_mulVec P x)
    clear_value π
    let _ := k.f.toAlgebra
    let _ := Module.compHom (H B.δ) k.f
    have : IsScalarTower A.R B.R (H B.δ) := .of_algebraMap_smul fun _ _ => rfl
    obtain ⟨can, hc⟩ : ∃ c : B.R ⊗[A.R] H A.δ →ₗ[B.R] H B.δ, ∀ x, c (1 ⊗ₜ x) = k.map x :=
      ⟨LinearMap.liftBaseChange B.R ⟨k.map.toAddHom, k.map.map_smulₛₗ⟩, fun _ => one_smul B.R _⟩
    have bc n := (IsBaseChange.linearMap A.R B.R).finitePow (Fin n)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin M.b → B.R) →ₗ[B.R] B.R ⊗[A.R] H A.δ, ∀ x, ψ (k.f ∘ x) = 1 ⊗ₜ π (refl A) x :=
      ⟨_, (bc _).lift_eq (TensorProduct.mk A.R B.R _ 1 ∘ₗ π (refl A))⟩
    have e1 : can ∘ₗ ψ = π k := (bc _).algHom_ext _ _ fun x => show can (ψ (k.f ∘ x)) = π k (k.f ∘ x) by rw [hψ, hc, nat]
    have e2 : ψ ∘ₗ (M.d₀.map k.f).mulVecLin = 0 := (bc _).algHom_ext _ _ fun x => by
      have := πκ (refl A) ⟨M.d₀ *ᵥ x, show M.d₁ *ᵥ _ = 0 by simp [M.d_d]⟩
      rw [(M.κ_eq_zero _ _).2 ⟨x, rfl⟩, smul_zero] at this
      change ψ (_ *ᵥ k.f ∘ x) = 0
      rw [← show k.f ∘ (M.d₀ *ᵥ x) = _ from funext (k.f.map_mulVec _ x), hψ, this, TensorProduct.tmul_zero]
    obtain ⟨s, hs⟩ : ∃ s : H B.δ →ₗ[B.R] B.R ⊗[A.R] H A.δ, ∀ x, can (s x) = k.f (g i) • x := by
      refine ⟨Submodule.liftQ _ (ψ ∘ₗ Submodule.subtype _) (fun x hx => ?_) ∘ₗ
        ((M.κ k.spec.over).quotKerEquivOfSurjective (M.surj _)).symm.toLinearMap, (M.surj k.spec.over).forall.2 fun x => ?_⟩
      · obtain ⟨y, e⟩ := (M.κ_eq_zero _ _).1 hx
        exact (congrArg ψ e.symm).trans (LinearMap.congr_fun e2 y)
      · rw [← πκ, ← e1]; simp
    obtain ⟨u, hu⟩ := alt_baseChange B.R v
    refine ⟨u.compLinearMap s, fun C l w hw x => ?_⟩
    let _ := l.f.toAlgebra
    have := congrArg (· (s ∘ x)) (alt_ext (g := TensorProduct.mk A.R B.R (H A.δ) 1)
      (by rw [← Set.image_univ, ← Submodule.baseChange_span, Submodule.span_univ, Submodule.baseChange_top])
      (v := (altPull l.map w).compLinearMap can) (w := (Algebra.linearMap B.R C.R).compAlternatingMap u) fun x =>
        show w (fun i => l.map (can (1 ⊗ₜ x i))) = l.f (u fun i => 1 ⊗ₜ x i) by simp only [hc, hu]; exact hw x)
    refine Eq.trans (show _ = w fun i => l.map (can (s (x i))) by simp [hs, w.map_smul_univ, comp_def]) this
  choose u hu using this
  refine ⟨N, fun i => k.f (g i) ^ Fintype.card (Emb p K), u, fun C l w o hw => ⟨?_, fun i => hu i C l w hw⟩⟩
  obtain ⟨Y, hY⟩ := (hM _ _ _ (k.trans l).spec (k.trans l).lin).2 o
  simpa [← Set.range_comp, comp_def, trans] using Ideal.span_pow_eq_top _ (hg _ _ Y hY) (Fintype.card (Emb p K))

end Hom
end ArtinSoluble.L.Blk.BlockVolumeForm
