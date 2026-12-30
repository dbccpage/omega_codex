import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.RationalitySigma
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.RationalityConjugation
set_option autoImplicit false

noncomputable section
open ArtinSoluble ArtinSoluble.Z Pointwise ArtinAllFieldsLemmas.KatzRationalityApproximation

theorem ArtinAllFieldsProofs.C.KatzMeasureRankOne.rational_holds : ArtinAllFieldsProofs.C.KatzMeasureRankOne.Rational := by
  unfold ArtinAllFieldsProofs.C.KatzMeasureRankOne.Rational
  intro p _ B hs hz hL hTr hAv hDv hCj hCFT star π S hN le m F hF hW hv f hf hfW
  cases star with
  | false =>
    obtain ⟨k, h⟩ := rational_false hz hL hTr hAv hDv hN le m hF hW hv hf hfW
    exact h _ k
  | true =>
    have ha : Qb.conj ∉ B.E := B.imaginary
    generalize Qb.conj = a at ha
    obtain ⟨π', c⟩ := ArtinSoluble.X.D10.FactorInvariance.exists_conj π a
    obtain ⟨-, -, n, loc⟩ := ArtinSoluble.X.D10.FactorInvariance.conj c
    have le' := le_E B c.field le
    have hv' : ∀ v ∉ a • S, π'.Unr v ∧ ∀ i, (π'.H B.ι v).coeff i ∈ F := fun v hv' => by
      obtain ⟨u, h⟩ := hv (a⁻¹ • v) fun h => hv' ⟨_, h, smul_inv_smul a v⟩
      obtain ⟨e, -, -, r⟩ := loc (a⁻¹ • v)
      rw [smul_inv_smul] at e r
      refine ⟨r.2 u, fun i => ?_⟩
      rw [Form.H, e]
      exact h i
    have hf' : IsFn π'.G (a • S) fun g => f (a⁻¹ * g * a⁻¹⁻¹) :=
      IsFn.conj (a := a⁻¹) (by rwa [inv_smul_smul]) fun g hg => (field_inv c.field g).2 hg
    obtain ⟨k₀, h⟩ := rational_false hz hL hTr hAv hDv (n.trans hN) le' (isModulus_smul B ha c.field m) hF hW hv' hf'
      fun g hg => hfW _ ((field_inv c.field g).2 hg)
    have k : B.IsKatz true π S (B.P true) (B.katz true π S) :=
      Classical.epsilon_spec (p := B.IsKatz true π S (B.P true)) ⟨_, isKatz_back (star := true) ha c le k₀⟩
    have k' := isKatz_back (star := false) (a := a⁻¹) (S := a • S) (π := π') (π' := π)
      (fun h' => ha (by simpa using inv_mem h')) (conj_symm c) le' (θ := B.katz true π S)
      (by rwa [inv_smul_smul])
    have := h _ k'
    simpa [LinearMap.funLeft_apply, mul_assoc, LinearMap.funLeft, Function.comp_def] using this
