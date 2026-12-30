import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.EllipticParameterShape
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.EllipticLocal
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW

def Bound : Prop := ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.IrreducibleTensorLFactor → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.FamCount → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.DeligneLocalConstants.Loc → WeilDeligneDictionary.Conductors → MemShape → FamilyFunctionalEquation₃ → UniformEpsilonGammaBound → Tree → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → SatakeBoundAndDual → TensorConductorInequality → CondDeep → ArtinGalois.EllipticPrimeRank.E1 → EllipticParameterPrimeRank → AsaiContinuation → L1D →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ κ > (0 : ℝ), ∀ (Tw : Tower2 k) n, Tw.N = 2 * n + 1 → R < Tw.N →
    ∃ K₁ : ℝ, ∀ i π (s : ℂ), (base T).rank π ≤ R → 0 ≤ s.re → s.re ≤ th R / 10 → ‖ArtinGalois.AsaiFamilyMasses.eps Tw i π s * ArtinGalois.AsaiFamilyMasses.gam Tw π s‖ ≤
      K₁ * max (Tw.T i.1 ^ (base T).rank π) (((base T).cond π * (1 + ‖s‖)) ^ κ) ^ (-(Tw.N * s.re))

def EpsilonGammaConjSymmetry : Prop := ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.IrreducibleTensorLFactor → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.FamCount → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.DeligneLocalConstants.Loc → WeilDeligneDictionary.Conductors → MemShape → FamilyFunctionalEquation₃ → UniformEpsilonGammaBound → Tree → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → SatakeBoundAndDual → TensorConductorInequality → CondDeep → ArtinGalois.EllipticPrimeRank.E1 → EllipticParameterPrimeRank → AsaiContinuation → L1D →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∀ (Tw : Tower2 k) n, Tw.N = 2 * n + 1 → R < Tw.N →
    ∀ i (π : Form k) (s : ℂ), (base T).rank π ≤ R → 0 < s.re → s.re ≤ th R / 10 →
      ArtinGalois.AsaiFamilyMasses.eps Tw i (conjugateDualForm π) (star s) * ArtinGalois.AsaiFamilyMasses.gam Tw (conjugateDualForm π) (star s) = star (ArtinGalois.AsaiFamilyMasses.eps Tw i π s * ArtinGalois.AsaiFamilyMasses.gam Tw π s)

def AsSym : Prop := Tree → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → SatakeBoundAndDual → TensorConductorInequality → CondDeep → ArtinGalois.EllipticPrimeRank.E1 → EllipticParameterPrimeRank → AsaiContinuation → L1D →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 k) n (c : ℤˣ) (π : Form k) (u : ℂ),
    -1 / (((base T).rank π : ℝ) ^ 2 + 1) < u.re →
      AsC (W0 T Tw n gc) c (conjugateDualForm π) (star u) = star (AsC (W0 T Tw n gc) c π u)

def ResSym : Prop := Tree → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → SatakeBoundAndDual → TensorConductorInequality → CondDeep → ArtinGalois.EllipticPrimeRank.E1 → EllipticParameterPrimeRank → AsaiContinuation → L1D →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 k) n (π : Form k),
    (W0 T Tw n gc).Res (conjugateDualForm π) = (W0 T Tw n gc).Res π

def BdFin : Prop := ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.IrreducibleTensorLFactor → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.FamCount → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.DeligneLocalConstants.Loc → WeilDeligneDictionary.Conductors → MemShape → FamilyFunctionalEquation₃ → UniformEpsilonGammaBound → Tree → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → SatakeBoundAndDual → TensorConductorInequality → CondDeep → ArtinGalois.EllipticPrimeRank.E1 → EllipticParameterPrimeRank → AsaiContinuation → L1D →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∀ (Tw : Tower2 k) n, Tw.N = 2 * n + 1 → R < Tw.N →
    ∃ K₁ : ℝ, ∀ i (π : Form k) (s : ℂ), (base T).rank π ≤ R → 0 ≤ s.re → s.re ≤ th R / 10 →
      ‖ArtinGalois.AsaiFamilyMasses.eps Tw i π s‖ ≤
        K₁ * max (Tw.T i.1 ^ (base T).rank π) (∏ᶠ v, RamanujanSelberg.q v ^ aExp π.out.1 v : ℝ) ^ (-(Tw.N * s.re))

def BdInf : Prop := ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.IrreducibleTensorLFactor → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.FamCount → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.DeligneLocalConstants.Loc → WeilDeligneDictionary.Conductors → MemShape → FamilyFunctionalEquation₃ → UniformEpsilonGammaBound → Tree → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → SatakeBoundAndDual → TensorConductorInequality → CondDeep → ArtinGalois.EllipticPrimeRank.E1 → EllipticParameterPrimeRank → AsaiContinuation → L1D →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ κ > (0 : ℝ), κ ≤ 1 ∧ ∀ (Tw : Tower2 k) n, Tw.N = 2 * n + 1 → R < Tw.N →
    ∃ K₁ : ℝ, ∀ (π : Form k) (s : ℂ), (base T).rank π ≤ R → 0 ≤ s.re → s.re ≤ th R / 10 →
      ‖ArtinGalois.AsaiFamilyMasses.gam Tw π s‖ ≤
        K₁ * ((∏ τ, ((formInfinitesimalCharacter π.out.1 τ).map fun z => 1 + ‖z‖).prod) * (1 + ‖s‖)) ^ (-(κ * (Tw.N * s.re)))

def CondLow : Prop := ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.IrreducibleTensorLFactor → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.FamCount → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.DeligneLocalConstants.Loc → WeilDeligneDictionary.Conductors → MemShape → FamilyFunctionalEquation₃ → UniformEpsilonGammaBound → Tree → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → SatakeBoundAndDual → TensorConductorInequality → CondDeep → ArtinGalois.EllipticPrimeRank.E1 → EllipticParameterPrimeRank → AsaiContinuation → L1D →
  ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (Tw : Tower2 k) (R : ℕ), R < Tw.N →
    ∃ E : ℕ, ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
      ∀ (e : ℕ) (t : Tw.Dat) (f g : RamanujanSelberg.Form k) (φ ψ η : ArtinGalois.Par.Fam k), Tw.Member e t f → ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm g →
        g.n ≤ R → ArtinGalois.Par.OfForm r f φ → ArtinGalois.Par.OfForm r g ψ → ArtinGalois.Par.IsTensorFamily₃ φ ψ η →
        (∀ v ∈ Tw.Sd, Tw.N * g.n * e ≤ weilDeligneArtinConductor ε (η.fin v)) ∧
        (∀ v ∉ Tw.Sf, Tw.N * aExp g v ≤ weilDeligneArtinConductor ε (η.fin v)) ∧ ∀ v, Tw.N * aExp g v ≤ weilDeligneArtinConductor ε (η.fin v) + E

def FixBd : Prop := ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.IrreducibleTensorLFactor → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.FamCount → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.DeligneLocalConstants.Loc → WeilDeligneDictionary.Conductors → MemShape → FamilyFunctionalEquation₃ → UniformEpsilonGammaBound → Tree → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → SatakeBoundAndDual → TensorConductorInequality → CondDeep → ArtinGalois.EllipticPrimeRank.E1 → EllipticParameterPrimeRank → AsaiContinuation → L1D →
  ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ Tw : Tower2 k, ∃ B : ℕ,
    ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k) (φ : ArtinGalois.Par.Fam k),
      Tw.Member e t f → ArtinGalois.Par.OfForm r f φ → ∀ v ∈ Tw.Sf, weilDeligneArtinConductor ε (φ.fin v) ≤ B

end ArtinGaloisProofs.a12_wt

namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW

theorem assemble (h1 : ArtinGaloisProofs.a12_wt.Bound) (h2 : ArtinGaloisProofs.a12_wt.EpsilonGammaConjSymmetry) (h3 : ArtinGaloisProofs.a12_wt.AsSym) (h4 : ArtinGaloisProofs.a12_wt.ResSym) :
    ArtinGalois.BaseChangeLemmaOfInputs.MWt := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.MWt ArtinGalois.BaseChangeLemmaOfInputs.JWt ArtinGalois.BaseChangeLemmaOfInputs.IWt ArtinGalois.BaseChangeLemmaOfInputs.GWt ArtinGalois.BaseChangeLemmaOfInputs.FWt ArtinGalois.BaseChangeLemmaOfInputs.NWt
  intro hep hit hsp haw hsl hfc hnp hlo hco hms htf heg ht hc hb hct hcd he1 he2 has hl1
  intro k _ _ k' L K _ _ hS T gc hk R
  obtain ⟨κ, hκ, hK⟩ := h1 hep hit hsp haw hsl hfc hnp hlo hco hms htf heg ht hc hb hct hcd he1 he2 has hl1 k k' L K hS T gc hk R
  refine ⟨κ, hκ, fun Tw n hN hR => ⟨hK Tw n hN hR, ?_⟩⟩
  intro i π s hr hs0 hs1
  have hss := (hb k k' L K hS T gc hk).2 π
  have hth : 0 < th R := by unfold th; positivity
  have hdom : -1 / (((base T).rank π : ℝ) ^ 2 + 1) < -s.re := by
    have h5 : th R ≤ 1 / (((base T).rank π : ℝ) ^ 2 + 1) := by
      unfold th
      apply one_div_le_one_div_of_le (by positivity)
      have : ((base T).rank π : ℝ) ≤ R := by exact_mod_cast hr
      nlinarith [show (0:ℝ) ≤ ((base T).rank π : ℝ) from Nat.cast_nonneg _]
    rw [neg_div]; linarith
  have e1 := h2 hep hit hsp haw hsl hfc hnp hlo hco hms htf heg ht hc hb hct hcd he1 he2 has hl1 k k' L K hS T gc hk R Tw n hN hR i π s hr hs0 hs1
  have e2 := h3 ht hc hb hct hcd he1 he2 has hl1 k k' L K hS T gc hk Tw n 1 (conjugateDualForm π) (-s)
    (by rw [hss.2.1]; simpa using hdom)
  rw [star_neg] at e2
  have e3 := h3 ht hc hb hct hcd he1 he2 has hl1 k k' L K hS T gc hk Tw n (-1) π s
    (by linarith)
  have e4 := h4 ht hc hb hct hcd he1 he2 has hl1 k k' L K hS T gc hk Tw n π
  simp only [om]
  rw [e1, e3, e4, e2]
  simp only [Complex.star_def, map_mul, map_div₀, map_neg, Complex.conj_ofReal]

theorem q_one_le {F : Type} [Field F] [NumberField F] (w : RamanujanSelberg.Pl F) : (1 : ℝ) ≤ RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  have : Ideal.absNorm w.asIdeal ≠ 0 := by rw [_root_.Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

theorem bound_of (h1 : ArtinGaloisProofs.a12_wt.BdFin) (h2 : ArtinGaloisProofs.a12_wt.BdInf) : ArtinGaloisProofs.a12_wt.Bound := by
  intro hep hit hsp haw hsl hfc hnp hlo hco hms htf heg ht hc hb hct hcd he1 he2 has hl1 k _ _ k' L K _ _ hS T gc hk R
  obtain ⟨κ, hκ, hκ1, H2⟩ := h2 hep hit hsp haw hsl hfc hnp hlo hco hms htf heg ht hc hb hct hcd he1 he2 has hl1 k k' L K hS T gc hk R
  refine ⟨κ, hκ, fun Tw n hN hR => ?_⟩
  obtain ⟨K₁, hK₁⟩ := h1 hep hit hsp haw hsl hfc hnp hlo hco hms htf heg ht hc hb hct hcd he1 he2 has hl1 k k' L K hS T gc hk R Tw n hN hR
  obtain ⟨K₂, hK₂⟩ := H2 Tw n hN hR
  refine ⟨K₁ * K₂, fun i π s hr hs0 hs1 => ?_⟩
  have e1 := hK₁ i π s hr hs0 hs1
  have e2 := hK₂ π s hr hs0 hs1
  set a : ℝ := Tw.T i.1 ^ (base T).rank π with ha_def
  set b : ℝ := (∏ᶠ v, RamanujanSelberg.q v ^ aExp π.out.1 v : ℝ) with hb_def
  set c : ℝ := (∏ τ, ((formInfinitesimalCharacter π.out.1 τ).map fun z => 1 + ‖z‖).prod) * (1 + ‖s‖) with hc_def
  set x : ℝ := (Tw.N : ℝ) * s.re with hx_def
  have ha : 0 < a := by
    apply pow_pos
    show 0 < ∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ i.1
    exact Finset.prod_pos fun w _ => pow_pos (lt_of_lt_of_le one_pos (q_one_le w)) _
  have hb1 : 1 ≤ b := finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl (fun y z hy hz => one_le_mul_of_one_le_of_one_le hy hz)
    (fun v => one_le_pow₀ (q_one_le v))
  have hci : (1 : ℝ) ≤ ∏ τ, ((formInfinitesimalCharacter π.out.1 τ).map fun z => 1 + ‖z‖).prod :=
    Finset.prod_induction _ (fun y : ℝ => 1 ≤ y) (fun y z hy hz => one_le_mul_of_one_le_of_one_le hy hz) le_rfl
      (fun τ _ => Multiset.prod_induction (fun y : ℝ => 1 ≤ y) _ (fun y z hy hz => one_le_mul_of_one_le_of_one_le hy hz)
        le_rfl (fun y hy => by
          obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hy
          linarith [norm_nonneg z]))
  have hc1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le hci (by linarith [norm_nonneg s])
  have hx : 0 ≤ x := by positivity
  have hcond : (base T).cond π * (1 + ‖s‖) = b * c := by
    show ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 * (1 + ‖s‖) = b * c
    unfold ArtinGalois.AutomorphicAnalyticInputs.cond; rw [hb_def, hc_def]; ring
  have hmx : 0 < max a b := lt_of_lt_of_le ha (le_max_left _ _)
  have hcκ : 1 ≤ c ^ κ := Real.one_le_rpow hc1 hκ.le
  have hP1 : 0 < max a b ^ (-x) := Real.rpow_pos_of_pos hmx _
  have hP2 : 0 < c ^ (-(κ * x)) := Real.rpow_pos_of_pos (by linarith) _
  have hK1 : 0 ≤ K₁ := by
    by_contra hneg; replace hneg := lt_of_not_ge hneg
    have : K₁ * max a b ^ (-x) < 0 := mul_neg_of_neg_of_pos hneg hP1
    linarith [norm_nonneg (ArtinGalois.AsaiFamilyMasses.eps Tw i π s)]
  have hK2 : 0 ≤ K₂ := by
    by_contra hneg; replace hneg := lt_of_not_ge hneg
    have : K₂ * c ^ (-(κ * x)) < 0 := mul_neg_of_neg_of_pos hneg hP2
    linarith [norm_nonneg (ArtinGalois.AsaiFamilyMasses.gam Tw π s)]
  have key : max a b ^ (-x) * c ^ (-(κ * x)) ≤ max a ((b * c) ^ κ) ^ (-x) := by
    have hle : max a ((b * c) ^ κ) ≤ max a b * c ^ κ := by
      apply max_le
      · calc a = a * 1 := (mul_one a).symm
          _ ≤ max a b * c ^ κ := mul_le_mul (le_max_left _ _) hcκ zero_le_one hmx.le
      · rw [Real.mul_rpow (by linarith) (by linarith)]
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        calc b ^ κ ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 hκ1
          _ = b := Real.rpow_one b
          _ ≤ max a b := le_max_right _ _
    have hpos : 0 < max a ((b * c) ^ κ) := lt_of_lt_of_le ha (le_max_left _ _)
    calc max a b ^ (-x) * c ^ (-(κ * x)) = (max a b * c ^ κ) ^ (-x) := by
          rw [show -(κ * x) = κ * (-x) by ring, Real.rpow_mul (by linarith),
            Real.mul_rpow hmx.le (by linarith)]
      _ ≤ max a ((b * c) ^ κ) ^ (-x) := Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
  rw [hcond, norm_mul]
  calc ‖ArtinGalois.AsaiFamilyMasses.eps Tw i π s‖ * ‖ArtinGalois.AsaiFamilyMasses.gam Tw π s‖ ≤ (K₁ * max a b ^ (-x)) * (K₂ * c ^ (-(κ * x))) :=
        mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
    _ = K₁ * K₂ * (max a b ^ (-x) * c ^ (-(κ * x))) := by ring
    _ ≤ K₁ * K₂ * max a ((b * c) ^ κ) ^ (-x) := mul_le_mul_of_nonneg_left key (mul_nonneg hK1 hK2)
end ArtinGaloisProofs.a12_wt
