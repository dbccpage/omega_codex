import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLiftMain
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamTraceSection
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamEnds.SectionCycles
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S}

namespace Edge
variable {E L P Q ι : Type} {B : ι → Type} [AddCommGroup E] [Module R E] [DifferentialGrading E] [AddCommGroup L] [Module R L] [DifferentialGrading L] [AddCommGroup P] [Module R P] [DifferentialGrading P]
  [AddCommGroup Q] [Module R Q] [DifferentialGrading Q] [∀ a, AddCommGroup (B a)] [∀ a, Module R (B a)] [∀ a, DifferentialGrading (B a)] {g : ℤ} {t : E →ₗ[R] L}

theorem isHom_of_surj {f : P →ₗ[R] E} (hP : IsDifferentialGraded R P) (hE : IsDifferentialGraded R E) (hf : IsHom 0 f) (su : Function.Surjective f) (h : IsHom g (t ∘ₗ f)) : IsHom g t := by
  refine ⟨fun n => su.forall.2 fun x m => ?_, su.forall.2 fun x => by rw [hf.comm]; exact h.comm x⟩
  simpa [hf.deg.map_part hP hE, hE.part_self m] using h.deg (hP.part_mem n x)

theorem cancel {A : L →ₗ[R] P} {θ : E →ₗ[R] Q} (Z : L →ₗ[R] Q) (c : Rˣ) {T : Finset ι} {r : ∀ a, L →ₗ[R] B a} {j : ∀ a, B a →ₗ[R] L} (hQ : IsDifferentialGraded R Q)
    (ht : IsHom (-g) t) (hA : IsHom 0 A) (eq : Ch.IsEquiv R (-g) (A ∘ₗ t)) (hθ : IsHom (-g) θ) (hr : ∀ a, IsHom 0 (r a)) (su : ∀ x, ∑ a ∈ T, j a (r a x) = x)
    (h : ∀ a, ∃ s : B a →ₗ[R] E, IsHom g s ∧ Htpy R 0 (t ∘ s) (fun x => c.val • j a x) ∧ Htpy R 0 (θ ∘ s) (Z ∘ j a)) :
    Htpy R (-g) θ fun x => c⁻¹.val • Z (t x) := by
  obtain ⟨G, hG, inv, -⟩ := eq.inv
  have k : IsHom 0 (θ ∘ₗ G ∘ₗ A) := (hθ.comp (hG.comp hA)).cast (by omega)
  have i := (inv.left hθ).cast (zero_add _)
  have (a : ι) : Htpy R 0 (fun x => θ (G (A (c.val • j a x)))) (Z ∘ j a) := by
    obtain ⟨s, hs, h₁, h₂⟩ := h a
    exact (h₁.left k).symm.trans (.trans ((i.right hs).cast (by omega)) h₂)
  refine i.symm.trans (((((Htpy.sum (s := T) fun a _ => (this a).right (hr a)).right ht).smul hQ c⁻¹.val).cast (by omega)).congr fun x => ?_)
  simp only [Function.comp_apply, ← map_sum, ← Finset.smul_sum, su]
  simp [smul_smul]

theorem isClassFn_end (h : H.Ok 1) (b : Bool) : IsClassFn S fun x => if b then 1 else (eps p .univ R x⁻¹ : R) := by
  have := X.totallyComplex
  have e (u : Kˣ) : eps p .univ R (princ u) = 1 := by
    simpa [show eps p ∅ R (princ u) = 1 by simp [eps, Lc.part_empty]] using eps_princ (p := p) (R := R) .univ u
  exact ⟨((eps_smooth .univ h.nil).comp_continuous continuous_inv).comp fun u : Rˣ => if b then 1 else u.val, by simp [e],
    fun x u k => by simp [eps_unit (R := R) .univ S h.lev.wild k]⟩

end Edge

theorem theta_edge (κ : X.KroneckerData R) (h : H.Ok 1) (b : Bool) : ∃ c : Rˣ, Htpy R (-(deg K * n : ℕ)) (H.theta (kernel κ _ _) ∘ X.endIn S b H.π 1 H.𝓘 _)
    (⇑(c.val • X.zeta S (kernel κ n n) (fun x => if b then 1 else (eps p .univ R x⁻¹ : R)) H.low) ∘ H.aug b) := by
  obtain ⟨u, hu⟩ := theta_sweep κ h
  obtain ⟨c, hc⟩ := toLevi_mirrorChainMap h κ b
  obtain ⟨T, r, hr, su⟩ := Hyp.shapiro_levi h
  obtain ⟨v, m, bi⟩ := h.shapiro b
  have ht : IsHom (-(deg K * n : ℕ)) (X.toLevi S b H.π 1 H.𝓘 {b}) := Edge.isHom_of_surj v.isDifferentialGraded₂ X.valid_rel.isDifferentialGraded₂ (m.isHom v X.valid_rel) bi.2 <| by
    rw [h.toLevi_comp b]
    exact (h.isCocycle (Side.isCellTrace h.lev).cocycle).isHom v h.kunneth.1
  have hθ : IsHom (-(deg K * n : ℕ)) (H.theta (kernel κ _ _) ∘ₗ X.endIn S b H.π 1 H.𝓘 _) :=
    ((isHom_theta h (isKernel κ _ _)).2.comp (h.exact_end b).1).cast (zero_add _)
  have := Edge.cancel (((u : ℤ) • X.zeta S (kernel κ n n) (fun x => if b then 1 else (eps p .univ R x⁻¹ : R)) H.low) ∘ₗ
    (TensorProduct.rid R _).toLinearMap ∘ₗ (mass R X S).lTensor _ ∘ₗ X.leviAlexanderWhitney₂ S H.π 1 H.𝓘) c X.valid_sys.isDifferentialGraded₂ ht h.kunneth.2.2.1 (h.isEquiv b) hθ hr su fun a => ?_
  · refine ⟨c⁻¹ * u.map (Int.castRingHom R), this.trans (.of_eq fun x => ?_)⟩
    simp only [Hyp.aug, Side.endMap, LinearMap.comp_apply, Function.comp_apply, LinearMap.smul_apply, Units.val_mul, mul_smul]
    exact congrArg _ (Int.cast_smul_eq_zsmul R _ _).symm
  obtain ⟨e, he⟩ := AmalgamFibre.exists_sec h.lev h.nil h.pos 1 a κ b
  obtain ⟨hm, em, -⟩ := mirrorChainMap_end h a b
  have hs := Edge.isHom_sweep (H := H) h.lev he
  refine ⟨H.mirrorChainMap 1 a _ (H.edge 1 b) ∘ₗ H.sweep 1 a _ _ fun s => e (Edge.bare s), hm.comp hs,
    (((hc a).right hs).cast (add_neg_cancel _)).trans ((Edge.cap_sweep h.lev he h).smul h.kunneth.1.isDifferentialGraded₂ c.val),
    (hu a _ _ (Edge.isCycles h.lev he) _ (Edge.isClassFn_end h b) fun j a₁ le => Edge.val_sec h.lev he h.pos le _).congr fun x => ?_⟩
  rw [Edge.inc_sweep h.lev he, ← Hyp.mass_toProd a _ h]
  simp only [Function.comp_apply, LinearMap.comp_apply, em]

end ArtinAllFields.Zeta
