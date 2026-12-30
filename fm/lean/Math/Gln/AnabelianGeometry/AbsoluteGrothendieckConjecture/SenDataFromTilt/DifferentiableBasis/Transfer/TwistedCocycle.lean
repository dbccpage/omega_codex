import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.GramDeterminant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.BoundedMatrices.Descent

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section M

variable {I : Type} [Nonempty I]

def entrywiseGaloisRingHom (σ : baseGaloisGroup p) : nullColMatrix ℂ_[p] I →+* nullColMatrix ℂ_[p] I :=
  nullColMatrixMap (MulSemiringAction.toRingHom (baseGaloisGroup p) ℂ_[p] σ) (fun x => norm_baseGaloisGroup_smul p σ x)

theorem entrywiseGaloisRingHom_val (σ : baseGaloisGroup p) (a : nullColMatrix ℂ_[p] I) :
    (entrywiseGaloisRingHom σ a).1 = fun i j => σ • a.1 i j := rfl

theorem entrywiseGaloisRingHom_mul (σ τ : baseGaloisGroup p) (a : nullColMatrix ℂ_[p] I) :
    entrywiseGaloisRingHom (σ * τ) a = entrywiseGaloisRingHom σ (entrywiseGaloisRingHom τ a) :=
  Subtype.ext (funext fun i => funext fun j => baseGaloisGroup_mul_smul p σ τ _)

theorem entrywiseGaloisRingHom_norm (σ : baseGaloisGroup p) (a : nullColMatrix ℂ_[p] I) : ‖entrywiseGaloisRingHom σ a‖ = ‖a‖ :=
  nullColMatrixMap_norm _ _ a

open Classical in
def cocycleRingElem (H : Subgroup (baseGaloisGroup p)) (Un : baseGaloisGroup p → I → I → ℂ_[p]) (hU : isIntegralContinuousCocycle p H Un)
    (σ : baseGaloisGroup p) : nullColMatrix ℂ_[p] I :=
  if h : σ ∈ H then ⟨Un σ, (hU.1 σ h).1⟩ else 1

theorem cocycleRingElem_val {H : Subgroup (baseGaloisGroup p)} {Un : baseGaloisGroup p → I → I → ℂ_[p]}
    (hU : isIntegralContinuousCocycle p H Un) {σ : baseGaloisGroup p} (hσ : σ ∈ H) : (cocycleRingElem H Un hU σ).1 = Un σ := by
  simp [cocycleRingElem, hσ]

theorem cocycleRingElem_mul {H : Subgroup (baseGaloisGroup p)} {Un : baseGaloisGroup p → I → I → ℂ_[p]}
    (hU : isIntegralContinuousCocycle p H Un) {σ τ : baseGaloisGroup p} (hσ : σ ∈ H) (hτ : τ ∈ H) :
    cocycleRingElem H Un hU (σ * τ) = cocycleRingElem H Un hU σ * entrywiseGaloisRingHom σ (cocycleRingElem H Un hU τ) := by
  apply Subtype.ext
  rw [cocycleRingElem_val hU (mul_mem hσ hτ), nullColMatrix_val_mul, entrywiseGaloisRingHom_val, cocycleRingElem_val hU hσ,
    cocycleRingElem_val hU hτ]
  exact hU.2.1 σ hσ τ hτ

theorem cocycleRingElem_norm_le {H : Subgroup (baseGaloisGroup p)} {Un : baseGaloisGroup p → I → I → ℂ_[p]}
    (hU : isIntegralContinuousCocycle p H Un) (σ : baseGaloisGroup p) : ‖cocycleRingElem H Un hU σ‖ ≤ 1 := by
  by_cases hσ : σ ∈ H
  · rw [nullColMatrix_norm_eq, cocycleRingElem_val hU hσ]
    exact matrixSupNorm_le_of_forall_le zero_le_one (fun i j => (hU.1 σ hσ).2 i j)
  · simp [cocycleRingElem, hσ]

def twistedCocycleElem (H : Subgroup (baseGaloisGroup p)) (Un : baseGaloisGroup p → I → I → ℂ_[p]) (hU : isIntegralContinuousCocycle p H Un)
    (bt bpp : nullColMatrix ℂ_[p] I) (σ : baseGaloisGroup p) : nullColMatrix ℂ_[p] I :=
  bpp * (cocycleRingElem H Un hU σ * entrywiseGaloisRingHom σ bt)

theorem twistedCocycleElem_mul {H : Subgroup (baseGaloisGroup p)} {Un : baseGaloisGroup p → I → I → ℂ_[p]}
    (hU : isIntegralContinuousCocycle p H Un) {bt bpp : nullColMatrix ℂ_[p] I} (hb : bt * bpp = 1)
    {σ τ : baseGaloisGroup p} (hσ : σ ∈ H) (hτ : τ ∈ H) :
    twistedCocycleElem H Un hU bt bpp (σ * τ) =
      twistedCocycleElem H Un hU bt bpp σ * entrywiseGaloisRingHom σ (twistedCocycleElem H Un hU bt bpp τ) := by
  unfold twistedCocycleElem
  rw [cocycleRingElem_mul hU hσ hτ, entrywiseGaloisRingHom_mul]
  simp only [map_mul]
  have e : entrywiseGaloisRingHom σ bt * (entrywiseGaloisRingHom σ bpp *
      (entrywiseGaloisRingHom σ (cocycleRingElem H Un hU τ) * entrywiseGaloisRingHom σ (entrywiseGaloisRingHom τ bt))) =
      entrywiseGaloisRingHom σ (cocycleRingElem H Un hU τ) * entrywiseGaloisRingHom σ (entrywiseGaloisRingHom τ bt) := by
    rw [← mul_assoc, ← map_mul, hb, map_one, one_mul]
  calc bpp * (cocycleRingElem H Un hU σ * entrywiseGaloisRingHom σ (cocycleRingElem H Un hU τ) * entrywiseGaloisRingHom σ (entrywiseGaloisRingHom τ bt))
      = bpp * (cocycleRingElem H Un hU σ * (entrywiseGaloisRingHom σ bt * (entrywiseGaloisRingHom σ bpp *
          (entrywiseGaloisRingHom σ (cocycleRingElem H Un hU τ) * entrywiseGaloisRingHom σ (entrywiseGaloisRingHom τ bt))))) := by
        rw [e, mul_assoc]
    _ = bpp * (cocycleRingElem H Un hU σ * entrywiseGaloisRingHom σ bt) * (entrywiseGaloisRingHom σ bpp *
          (entrywiseGaloisRingHom σ (cocycleRingElem H Un hU τ) * entrywiseGaloisRingHom σ (entrywiseGaloisRingHom τ bt))) := by
        simp only [mul_assoc]

theorem twistedCocycleElem_mul_le {H : Subgroup (baseGaloisGroup p)} {Un : baseGaloisGroup p → I → I → ℂ_[p]}
    (hU : isIntegralContinuousCocycle p H Un) {bt bpp : nullColMatrix ℂ_[p] I} (hb : bt * bpp = 1) {c : ℝ} (hc : c ≤ 1)
    {σ τ : baseGaloisGroup p} (hσ : σ ∈ H) (hτ : τ ∈ H)
    (h1 : ‖twistedCocycleElem H Un hU bt bpp σ - 1‖ ≤ c) (h2 : ‖twistedCocycleElem H Un hU bt bpp τ - 1‖ ≤ c) :
    ‖twistedCocycleElem H Un hU bt bpp (σ * τ) - 1‖ ≤ c := by
  rw [twistedCocycleElem_mul hU hb hσ hτ]
  set A := twistedCocycleElem H Un hU bt bpp σ
  set B := entrywiseGaloisRingHom σ (twistedCocycleElem H Un hU bt bpp τ) with hB
  have hB1 : ‖B - 1‖ ≤ c := by
    rw [hB, ← map_one (entrywiseGaloisRingHom σ), ← map_sub, entrywiseGaloisRingHom_norm]; exact h2
  have hBn : ‖B‖ ≤ 1 := by
    have e : B = (B - 1) + 1 := by abel
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hB1.trans hc) (by simp))
  have e : A * B - 1 = (A - 1) * B + (B - 1) := by noncomm_ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hB1)
  have hc0 : 0 ≤ c := (norm_nonneg _).trans h1
  calc ‖(A - 1) * B‖ ≤ ‖A - 1‖ * ‖B‖ := norm_mul_le _ _
    _ ≤ c * 1 := mul_le_mul h1 hBn (norm_nonneg _) hc0
    _ = c := mul_one c

end M

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
