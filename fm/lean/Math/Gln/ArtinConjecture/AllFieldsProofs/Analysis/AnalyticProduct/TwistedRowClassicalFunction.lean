import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TwistedRowDefs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.ReferenceFunctionTranslate
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
open _root_.ArtinAllFields _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool)

theorem isCc_Psi {n : ℕ} [NeZero n] (V : Fin n → ℤ) (x : Vec.Pt K) (alg : IsAlg x.χ) : IsCc (Psi V x) := by
  unfold Psi
  exact isCc_ind alg _ _

theorem dominated_twisted_referenceValue (F : Model 𝔈 K) {n : ℕ} [NeZero n] {V : Fin n → ℤ} (anti : StrictAnti V) {χ : Kˣ →ₜ* ℂ_[p]ˣ} (alg : IsAlg χ)
    (hk : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights χ σ + V i) :
    ∃ h c, Under (doms n K s h) c (fun g : GL (Fin n) K => (χ g.det : ℂ_[p])⁻¹ • rr V g) := under_rr' F s anti alg hk

theorem tn_rr_eq_TT_vec {n : ℕ} [NeZero n] {V : Fin n → ℤ} (anti : StrictAnti V) (x : Vec.Pt K) (alg : IsAlg x.χ)
    (hk : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights x.χ σ + V i) (hm : ∀ σ ∈ cmType K (!s), integerWeights x.χ σ + V 0 ≤ 0) :
    tn F s (rr V) x = (TT F s V x).vec s := by
  classical
  obtain ⟨h, c, hf⟩ := under_rr' F s anti alg hk
  have hc := isCc_Psi V x alg
  funext β
  have hT := tt_translate F hf (pc n (x.n / 2)) 1 β
  obtain ⟨α0, hα0⟩ : ∃ α0, α0 = scalePole (-(2 * ((x.n / 2 : ℕ) : ℤ))) β := ⟨_, rfl⟩
  have hcoef : ∀ α, (F.pull (pc n (x.n / 2)) 1 (C.Rec.M.single α)) β = if α = α0 then 1 else 0 := by
    intro α
    have hm : ((pc n (x.n / 2) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (p : K) ^ ((x.n / 2 : ℕ) : ℤ) • 1 := by
      rw [val_primePowScalar, zpow_natCast]
    simp only [Model.pull]
    rw [hm, Units.val_one, Model.mulMat_zpow, LocalModelAction.pull_zpow, C.Rec.M.single_apply]
    by_cases hα : α = α0
    · rw [if_pos hα, if_pos]
      rw [hα, hα0, scalePole_scalePole]
      simp [scalePole_zero]
    · rw [if_neg hα, if_neg]
      intro e
      apply hα
      rw [hα0, e, scalePole_scalePole]
      simp [scalePole_zero]
  have hsum : HasSum (fun α => (F.pull (pc n (x.n / 2)) 1 (C.Rec.M.single α)) β •
      tt F s (fun g : GL (Fin n) K => (x.χ g.det : ℂ_[p])⁻¹ • rr V g) α)
      (tt F s (fun g : GL (Fin n) K => (x.χ g.det : ℂ_[p])⁻¹ • rr V g) α0) := by
    convert hasSum_single (f := fun α => (F.pull (pc n (x.n / 2)) 1 (C.Rec.M.single α)) β •
      tt F s (fun g : GL (Fin n) K => (x.χ g.det : ℂ_[p])⁻¹ • rr V g) α) α0
      (fun α hα => by simp only [hcoef, if_neg hα, zero_smul]) using 1
    simp [hcoef]
  have e1 := hT.unique hsum
  have e2 : tn F s (rr V) x β = tt F s (fun g : GL (Fin n) K => (x.χ g.det : ℂ_[p])⁻¹ • rr V g) α0 := by rw [hα0]; rfl
  have e3 : (fun g : GL (Fin n) K => (x.χ (pc n (x.n / 2) * g * 1).det : ℂ_[p])⁻¹ • rr V (pc n (x.n / 2) * g * 1)) =
      cfn F s (ext0 (Psi V x)) (RR F s V x.χ) (PP F s V x.χ) := funext (twistedReference_translate_eq_classical F s anti x hk hm)
  have e4 : TT F s V x = ⟨Psi V x, hc, PP F s V x.χ, RR F s V x.χ⟩ := by unfold TT; rw [dif_pos hc]
  rw [e2, ← e1, e3, distribution_classicalFunction F s (LocalModelProperties.isCc_extendByZeroFromUnits hc), e4]
  unfold EF.Op.DominantFunction.vec polynomialClassVector EF.Op.evalAt
  rfl

end ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
