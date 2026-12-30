import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.DivisorPoint
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
section U5Uk
variable {K L N : Type} [Field K] [Field L] [Field N]

theorem legendrePointMap_comp (φ1 : K →+* L) (φ2 : L →+* N) {a : K} {a1 : L} {a2 : N} (h1 : φ1 a = a1) (h2 : φ2 a1 = a2)
    (P : Pt a) : LegendrePointMap φ2 h2 (LegendrePointMap φ1 h1 P) = LegendrePointMap (φ2.comp φ1) (by rw [RingHom.comp_apply, h1, h2]) P := by
  cases P <;> rfl

theorem legendrePointMap_congr {φ φ' : K →+* L} (e : φ = φ') {a : K} {a' : L} (h : φ a = a') (h' : φ' a = a') (P : Pt a) :
    LegendrePointMap φ h P = LegendrePointMap φ' h' P := by
  subst e; rfl

theorem legendrePointMap_add_ct {κ : Type} [Field κ] [Algebra κ K] [Algebra κ L] (Φ : K →+* L) (ψ : κ →+* κ) {a : κ}
    (hΦψ : ∀ c, Φ (algebraMap κ K c) = algebraMap κ L (ψ c)) (hψ : ψ a = a)
    (hΦa : Φ (algebraMap κ K a) = algebraMap κ L a) (u : PtL a K) (c : Pt a) :
    LegendrePointMap Φ hΦa (u + ct a c) = LegendrePointMap Φ hΦa u + ct a (LegendrePointMap ψ hψ c) := by
  rw [legendrePointMap_add₂]
  congr 1
  unfold ct
  rw [im_eq_legendrePointMap (algebraMap κ K) rfl, im_eq_legendrePointMap (algebraMap κ L) rfl, legendrePointMap_comp, legendrePointMap_comp]
  exact legendrePointMap_congr (RingHom.ext hΦψ) _ _ c

end U5Uk
section U5Uk2

theorem frobeniusTwist_fs {ι X A : Type} [AddCommGroup A] (F : Finset ι) (cq : ι → ℤ) (key : ι → X) (G : X → A) :
    (∑ q ∈ F, cq q • Finsupp.single (key q) (1 : ℤ)).sum (fun x m => m • G x) = ∑ q ∈ F, cq q • G (key q) := by
  have e : ∀ s : X →₀ ℤ, s.sum (fun x m => m • G x) = Finsupp.liftAddHom (fun x => zmultiplesHom A (G x)) s := by
    intro s; rw [Finsupp.liftAddHom_apply]; rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_zsmul, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]

theorem U5Uk_fsupp {ι X : Type} (F : Finset ι) (cq : ι → ℤ) (key : ι → X) (P : X → Prop)
    (h : ∀ q ∈ F, P (key q)) : ∀ x ∈ (∑ q ∈ F, cq q • Finsupp.single (key q) (1 : ℤ)).support, P x := by
  intro x hx
  obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hx)
  have h1 := Finsupp.support_smul hxq
  rw [Finset.mem_of_subset Finsupp.support_single_subset h1 |> Finset.mem_singleton.1]
  exact h q hq

theorem norm_sub_frobeniusTwistMap_symm_lt_one {l : ℕ} [Fact l.Prime] (σ : Au l) (hσ : Iso σ) {k : FinitePadicSubfield l} {m : ℕ} (hW : IsInverseFrobeniusPowerLift k σ m) {la : ℂ_[l]}
    (hl : ‖la‖ ≤ 1) (h2 : la ^ l ^ 2 = la) :
    ‖la - RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m la‖ < 1 := by
  set d := σ.symm la with hd
  have hdn : ‖d‖ ≤ 1 := by rw [hd, ← hσ (σ.symm la), RingEquiv.apply_symm_apply]; exact hl
  have h1 := hW.2.2 d hdn
  rw [hd, RingEquiv.apply_symm_apply] at h1
  have hlm : ‖la ^ l ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hl
  have h3 := lipschitz_norm_pow_sub_pow_le_norm_sub₆ hlm hdn (l ^ m)
  rw [← pow_mul, ← pow_add, show m + m = 2 * m by ring, pow_pow_two_mul_eq_self₂ la l m h2] at h3
  simp only [RingHomPrimePowerMap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  exact lt_of_le_of_lt h3 h1

end U5Uk2
end PadicSections.G.LocalCurveModels
