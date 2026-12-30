import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldCharacters.ValueAtFrobenius
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldCharacters.GeometricSumPower
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.DifferenceOnCosets
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldCharacters.FrobeniusPowers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.PowerResidueValue
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldCharacters.VirtualCharacterMultiplicative

noncomputable section

namespace PadicSections
namespace G
namespace CharacterMultiplicative

open HE Polynomial

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K} {m b i : ℕ} {be : D.Om}
  {N : Subgroup (GK K)} {Th : GK K → ℂ} {om : (rootsField D.Om l b)ˣ →* ℂˣ}

def SecondRootConditionForLinearPoly (p l : ℕ) (D : Datum K) (m b i : ℕ) (be : D.Om) (Th : GK K → ℂ)
    (om : (rootsField D.Om l b)ˣ →* ℂˣ) (u : ValuationSubring (Cl K)) : Prop :=
  ∀ g ∈ GLa l D m b, ∀ n, Fr p g u n →
      ∀ e, IsFactorialSplittingExponent p (X - C be : Polynomial D.Om).natDegree (Qb l D b) e →
      ∀ z : Cl K → (rootsField D.Om l b)ˣ,
        (∀ x ∈ EvaluatedRootsInFiniteField p D i u (X - C be) (n * e), D.ev i u ((z x : rootsField D.Om l b) : D.Om) =
          ((evPoly D i u X).eval x) ^ ((p ^ (n * e) - 1) / (Qb l D b - 1))) →
        Th g = ∑ᶠ x ∈ EvaluatedRootsInFiniteField p D i u (X - C be) (n * e), ((om (z x) : ℂˣ) : ℂ)

def CharacterEvaluationClause (p l : ℕ) (D : Datum K) (m b i : ℕ) (be : D.Om) (u : ValuationSubring (Cl K)) : Prop :=
  EvaluationClauseAt p D i u ∧ ∀ ph ∈ GLa l D m b, ∀ n, Fr p ph u n →
      (Qb l D b - 1) ∣ (p ^ n - 1) ∧ ∃! z, z ∈ rootsField D.Om l b ∧
        D.ev i u z = D.ev i u be ^ ((p ^ n - 1) / (Qb l D b - 1))

theorem frobVal (hp : p.Prime) [CharP (Cl K) p] (hO : OmAx l D) (hbe : be ∈ LevelCompositumField l D m b)
    (h0 : be ≠ 0) (hbi : be ∈ D.R i) (hbi' : be⁻¹ ∈ D.R i)
    (hFb : ∀ z ∈ rootsField D.Om l b, z ∈ D.R i) {u : ValuationSubring (Cl K)}
    (hRF : SecondRootConditionForLinearPoly p l D m b i be Th om u) (hZ : CharacterEvaluationClause p l D m b i be u) {ph : GK K}
    (hph : ph ∈ GLa l D m b) {n : ℕ} (hF : Fr p ph u n) :
    ∃ zu : (rootsField D.Om l b)ˣ, Th ph = ((om zu : ℂˣ) : ℂ) := by
  obtain ⟨-, z, ⟨hzF, hz⟩, -⟩ := hZ.2 ph hph n hF
  have hne : D.ev i u be ≠ 0 := evaluationClauseAt_ev_ne_zero hZ.1 hbi hbi' h0
  have hz0 : (⟨z, hzF⟩ : rootsField D.Om l b) ≠ 0 := by
    intro h
    have : z = 0 := congrArg Subtype.val h
    rw [this, evaluationClauseAt_ev_zero hZ.1] at hz
    exact pow_ne_zero _ hne hz.symm
  exact ⟨Units.mk0 _ hz0, ValueAtFrobenius.value_at_frobenius_X_sub_C hp hO hbe hbi hFb hZ.1 hRF hph hF _ hz⟩

theorem dens (hp : p.Prime) [CharP (Cl K) p] (hR : DensityEvaluationRootConditions p l D) (hbe : be ∈ LevelCompositumField l D m b)
    (h0 : be ≠ 0) (hbi : be ∈ D.R i) (hbi' : be⁻¹ ∈ D.R i)
    (hFb : ∀ z ∈ rootsField D.Om l b, z ∈ D.R i) (hN : OpenNormalIn (GLa l D m b) N)
    (hD : DiffChar (GLa l D m b) N Th)
    (hAA : AA D fun u => SecondRootConditionForLinearPoly p l D m b i be Th om u ∧ CharacterEvaluationClause p l D m b i be u) {g : GK K}
    (hg : g ∈ GLa l D m b) : ∃ zu : (rootsField D.Om l b)ˣ, Th g = ((om zu : ℂˣ) : ℂ) := by
  obtain ⟨N', hN'N, hopen, hnorm, -⟩ := open_contains_fixing_finite_normal K (GLa l D m b) N hN.2.1 hN.1
  obtain ⟨S, hS, hP⟩ := hAA
  obtain ⟨u, hu, hbu, ph, n, -, hF, hgph⟩ := hR.1.2.2 N' hopen hnorm g S hS
  have hn : g⁻¹ * ph ∈ N := hN'N hgph
  have hph : ph ∈ GLa l D m b := by
    have := (GLa l D m b).mul_mem hg (hN.1 hn)
    rwa [mul_inv_cancel_left] at this
  obtain ⟨zu, hzu⟩ := frobVal hp hR.2.1 hbe h0 hbi hbi' hFb (hP u hu hbu).1 (hP u hu hbu).2 hph hF
  refine ⟨zu, ?_⟩
  rw [← hzu, ← DifferenceCharacterOnCosets.diff_coset hN.1 hD hg hn, mul_inv_cancel_left]

theorem one (hp : p.Prime) [CharP (Cl K) p] (hR : DensityEvaluationRootConditions p l D) (hbe : be ∈ LevelCompositumField l D m b)
    (h0 : be ≠ 0) (hbi : be ∈ D.R i) (hbi' : be⁻¹ ∈ D.R i)
    (hFb : ∀ z ∈ rootsField D.Om l b, z ∈ D.R i) (hN : OpenNormalIn (GLa l D m b) N)
    (hD : DiffChar (GLa l D m b) N Th)
    (hAA : AA D fun u => SecondRootConditionForLinearPoly p l D m b i be Th om u ∧ CharacterEvaluationClause p l D m b i be u)
    [Finite (rootsField D.Om l b)] : Th 1 = 1 := by
  obtain ⟨N', hN'N, hopen, hnorm, -⟩ := open_contains_fixing_finite_normal K (GLa l D m b) N hN.2.1 hN.1
  obtain ⟨S, hS, hP⟩ := hAA
  obtain ⟨u, hu, hbu, ph, n, -, hF, h1ph⟩ := hR.1.2.2 N' hopen hnorm 1 S hS
  obtain ⟨hRF, hZ⟩ := hP u hu hbu
  have hphN' : ph ∈ N' := by simpa using h1ph
  have hph : ph ∈ GLa l D m b := hN.1 (hN'N hphN')
  have hQ : 2 ≤ Qb l D b := Finite.one_lt_card
  have hjN : ph ^ (Qb l D b - 1) ∈ N := hN'N (N'.pow_mem hphN' _)
  have hFj : Fr p (ph ^ (Qb l D b - 1)) u (n * (Qb l D b - 1)) :=
    FrobeniusElementPowers₂.s1 K p hp inferInstance ph u n _ (by omega) hF
  have hfix := frobenius_fixes_compositum hR.2.1 hZ.1 hFb hph hF be hbe
  have hc : D.ev i u be ∈ kSet (K := K) p := hZ.1.2.2.1 be hbi
  have hy : (D.ev i u be) ^ (p ^ n) = D.ev i u be := by
    rw [← FrobeniusOnRoots.fr_const hp hF hc]
    exact frobenius_fixes_ev_of_smul_eq hZ.1 hF hbi hfix
  have hne : D.ev i u be ≠ 0 := evaluationClauseAt_ev_ne_zero hZ.1 hbi hbi' h0
  have hd := (hZ.2 ph hph n hF).1
  have hpow := GeometricSumPowers.pow_one_of (FrobeniusOnRoots.two_le hp hF.1) hQ hy hne hd
  rw [← pow_mul] at hpow
  have hv := ValueAtFrobenius.value_at_frobenius_X_sub_C hp hR.2.1 hbe hbi hFb hZ.1 hRF (hN.1 hjN) hFj 1 (by
    rw [hpow]
    simpa using hZ.1.1)
  have hc1 := DifferenceCharacterOnCosets.diff_coset hN.1 hD (GLa l D m b).one_mem hjN
  rw [one_mul] at hc1
  rw [← hc1, hv]
  simp

theorem mult (hp : p.Prime) [CharP (Cl K) p] (hR : DensityEvaluationRootConditions p l D) (hbe : be ∈ LevelCompositumField l D m b)
    (h0 : be ≠ 0) (hbi : be ∈ D.R i) (hbi' : be⁻¹ ∈ D.R i)
    (hFb : ∀ z ∈ rootsField D.Om l b, z ∈ D.R i) (hN : OpenNormalIn (GLa l D m b) N)
    (hD : DiffChar (GLa l D m b) N Th)
    (hAA : AA D fun u => SecondRootConditionForLinearPoly p l D m b i be Th om u ∧ CharacterEvaluationClause p l D m b i be u)
    [Finite (rootsField D.Om l b)] :
    ∀ g ∈ GLa l D m b, ∀ h ∈ GLa l D m b, Th (g * h) = Th g * Th h :=
  virtual_character_modulus_one_multiplicative K _ N Th hN hD (fun g hg => by
      obtain ⟨zu, hzu⟩ := dens hp hR hbe h0 hbi hbi' hFb hN hD hAA hg
      rw [hzu]; exact DifferenceCharacterOnCosets.norm_character_apply_eq_one om zu)
    (one hp hR hbe h0 hbi hbi' hFb hN hD hAA)

end CharacterMultiplicative
end G
end PadicSections
