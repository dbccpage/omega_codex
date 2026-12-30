import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CongruenceLevelIndex
open NumberField

theorem congruenceSubgroup_antitone₄ {E : Type} [Field E] [NumberField E] (w : AdelicSymplecticBasics.Pl E) (N : ℕ) {a b : ℕ} (h : a ≤ b) :
    UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N b ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N a := by
  refine Subgroup.closure_mono ?_
  rintro g ⟨h1, h2⟩
  refine ⟨h1, fun i j => (h2 i j).trans ?_⟩
  have hq : (1 : ℝ) ≤ SymplecticTransfer.qv w := by
    have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h0 => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h0)
    simp only [SymplecticTransfer.qv]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  exact pow_le_pow_of_le_one (inv_nonneg.mpr (by positivity)) (inv_le_one_of_one_le₀ hq) h

theorem congruenceSubgroup_relIndex_eq_prime_pow {E : Type} [Field E] [NumberField E] {w : AdelicSymplecticBasics.Pl E} {N p : ℕ} [Fact p.Prime]
    (hp : (p : 𝓞 E) ∈ w.asIdeal) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∃ c : ℕ, (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N b).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N a) = p ^ c := by
  obtain ⟨e, he⟩ := ArtinGaloisProofs.UnitaryCountDimensionReduction.congruenceSubgroup_relIndex_eq_prime_pow₂ (N := N) hp b (ha.trans hab)
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ (congruenceSubgroup_antitone₄ w N hab) (congruenceSubgroup_antitone₄ w N ha)] at he
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (Dvd.intro _ he)
  exact ⟨c, hc⟩

end ArtinAllFieldsProofs.CongruenceLevelIndex
