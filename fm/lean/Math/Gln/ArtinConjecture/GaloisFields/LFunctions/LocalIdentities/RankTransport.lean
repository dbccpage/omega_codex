import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.CyclicBaseChange
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.UnramifiedAdditiveCharacter
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankTransport
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

theorem q_le_zpow (q : ℕ) {m : ℤ} (hm : 1 ≤ m) : (q : ℝ) ≤ (q : ℝ) ^ m := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h; simp [zero_zpow _ (by omega : m ≠ 0)]
  · have h1 : (1 : ℝ) ≤ q := by exact_mod_cast h
    calc (q : ℝ) = (q : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
      _ ≤ (q : ℝ) ^ m := zpow_le_zpow_right₀ h1 hm

theorem zpow_le_one' (q : ℕ) {m : ℤ} (hm : m ≤ 0) : (q : ℝ) ^ m ≤ 1 := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    rcases eq_or_lt_of_le hm with h0 | h0
    · subst h0; simp
    · simp [zero_zpow _ (ne_of_lt h0)]
  · have h1 : (1 : ℝ) ≤ q := by exact_mod_cast h
    exact zpow_le_one_of_nonpos₀ h1 hm

theorem psi_cond {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (h : ArtinGalois.EllipticWhittakerLocal.PsiUnr D.ψ) :
    ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0 := by
  intro m
  constructor
  · intro hy
    by_contra hm
    replace hm := lt_of_not_ge hm
    obtain ⟨b, hb, hne⟩ := h.2
    exact hne (hy b (le_trans hb (q_le_zpow x.q (by omega))))
  · intro hm y hy
    exact h.1 y (le_trans hy (zpow_le_one' x.q hm))

theorem twBy_one (a : LocalCorrespondence.ArtinMapFamily) {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) : TwBy a V 1 V :=
  ⟨rfl, fun w => by simp⟩

theorem transport {x : LocalCorrespondence.LF} (ε : LocalCorrespondence.EpsilonFactorFunction) (D : LocalCorrespondence.Ms x) (Φ₀ : x.W) {n m : ℕ} (h : n = m) (U : WD x n)
    (V : WD x m) (H : ∀ (U' : WD x n) (V' : WD x m), U.IsDual U' → V.IsDual V' → ∀ s,
      U.eps ε Φ₀ D.ψ s * U.WeilDeligneLFactorInv Φ₀ s * V'.WeilDeligneLFactorInv Φ₀ (1 - s) = V.eps ε Φ₀ D.ψ s * V.WeilDeligneLFactorInv Φ₀ s * U'.WeilDeligneLFactorInv Φ₀ (1 - s)) :
    ∃ (Θ' Ψ' : WD x m), (h ▸ U : WD x m).IsDual Θ' ∧ V.IsDual Ψ' ∧ ∀ s,
      (h ▸ U : WD x m).eps ε Φ₀ D.ψ s * (h ▸ U : WD x m).WeilDeligneLFactorInv Φ₀ s * Ψ'.WeilDeligneLFactorInv Φ₀ (1 - s) =
        V.eps ε Φ₀ D.ψ s * V.WeilDeligneLFactorInv Φ₀ s * Θ'.WeilDeligneLFactorInv Φ₀ (1 - s) := by
  subst h
  obtain ⟨U', hU'⟩ := ArtinGaloisProofs.LocalParameterResInd.dual_ex U
  obtain ⟨V', hV'⟩ := ArtinGaloisProofs.LocalParameterResInd.dual_ex V
  exact ⟨U', V', hU', hV', H U' V' hU' hV'⟩

theorem main (O : Ops) (FG : FunGam) (FS : ArtinGalois.BaseChangeIntermediate.FunSum) (h22 : ParameterEqOfGammaFactorEq) : ArtinGalois.StepConductorPieces.InductionSumFamilyLocalMatch := by
  unfold ArtinGalois.StepConductorPieces.InductionSumFamilyLocalMatch
  intro hM a ε r hL F K _ _ _ _ _ A' X θ B Φ hA' hX hInd hB hΦ hN v
  have KK := O.2.1 a ε r hL F K
  have KF := O.2.1 a ε r hL F F
  have KKK := O.2.1 a ε r hL K K
  have EF := O.1 a ε r hL F F
  have fΦ : Functional ε r Φ := (FS a ε r hL F F B B Φ Φ Φ hB hB hΦ hΦ).1
  have fθ : Functional ε r θ := (FS a ε r hL F K A' A' X X X hA' hA' hX hX).2.2 θ hInd
  have sX : Small X := hM.small a ε r hL K A' X hA' hX
  have pX : Poly X := (KKK.2.2.2.2.1 X X).2.2 sX
  have pθ : Poly θ := (KK.1 X θ hInd).2.2.1 pX
  have dX : HasAutomorphicDeterminant r X := ((hM.comp a ε r hL K A' hA'.2).2 X hX).2.2.1
  have dθ : HasAutomorphicDeterminant r θ := (KK.1 X θ hInd).2.1 dX
  have dΦ : HasAutomorphicDeterminant r Φ := ((hM.comp a ε r hL F B hB.2).2 Φ hΦ).2.2.1
  have gam : GamEq ε r θ Φ := FG a ε r hL F θ Φ hN fθ fΦ pθ
  have E := ((h22 a ε r hL F θ Φ hN dθ dΦ gam).1 v).2.2
  obtain ⟨aθ, haθ⟩ := (EF.1 θ θ).2.2.2.1
  obtain ⟨aΦ, haΦ⟩ := (EF.1 Φ Φ).2.2.2.1
  have hn : θ.n = Φ.n := ((KF.2.2.2.2.2 θ Φ aθ aΦ haθ haΦ).1 hN).1
  obtain ⟨D, hD⟩ := ArtinGaloisProofs.UnramifiedAdditiveCharacter₂.exists_unr hM.llc.2.1 (lf v)
  obtain ⟨Φ₀, hΦ₀⟩ := (hM.llc.2.1.1 (lf v)).2.2
  have hc : Continuous (1 : (lf v).Kˣ →* ℂˣ) := 
    continuous_const.congr fun y => (MonoidHom.one_apply y).symm
  obtain ⟨Θ', Ψ', h1, h2, h3⟩ := transport ε D Φ₀ hn (θ.fin v) (Φ.fin v) (fun U' V' hU' hV' =>
    E D Φ₀ 1 (θ.fin v) U' (Φ.fin v) V' hc hΦ₀ (twBy_one a _) hU' (twBy_one a _) hV')
  exact ⟨hn, Θ', Ψ', D, Φ₀, h1, h2, hΦ₀, psi_cond D hD, h3⟩

end ArtinGaloisProofs.RankTransport

theorem ArtinGalois.InductionSumLocalMatch.inductionSumLocalMatchOfInputs_holds : ArtinGalois.InductionSumLocalMatch.InductionSumLocalMatchOfInputs := by
  unfold ArtinGalois.InductionSumLocalMatch.InductionSumLocalMatchOfInputs
  exact fun O FG FS h22 => ArtinGaloisProofs.RankTransport.main O FG FS h22
