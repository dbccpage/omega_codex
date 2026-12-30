import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentationsGL (Hecke)

def Gd (K : Fld) [NumberField K] (W : WeierstrassCurve Qb) (l : ℕ) (A : Isob K) : Prop :=
  AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = 2 ∧ (∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) ∧
    ∀ P hP a, GoodAt K W P a → (l : Zb) ∉ P → AutomorphicTensorProduct.SphI A (PolarisedDeformation.pt K P hP).v ∧
      ∃ α β : ℂ, AutomorphicTensorProduct.satI A (PolarisedDeformation.pt K P hP).v = {α, β} ∧ α * β = 1 ∧ (√(normOfPlaceUnder K P) : ℝ) * (α + β) = a

theorem pair_unique {α β α' β' c d : ℂ} (hc : c ≠ 0) (h : α * β = 1) (h' : α' * β' = 1)
    (e : c * (α + β) = d) (e' : c * (α' + β') = d) : ({α, β} : Multiset ℂ) = {α', β'} := by
  have s : α + β = α' + β' := mul_left_cancel₀ hc (e.trans e'.symm)
  have z : (α - α') * (α - β') = 0 := by
    linear_combination α * s - h + h'
  rcases mul_eq_zero.1 z with z | z
  · have a1 : α = α' := sub_eq_zero.1 z
    have a2 : β = β' := by rw [a1] at s; exact add_left_cancel s
    rw [a1, a2]
  · have a1 : α = β' := sub_eq_zero.1 z
    have a2 : β = α' := by rw [a1, add_comm α' β'] at s; exact add_left_cancel s
    rw [a1, a2]; exact Multiset.pair_comm _ _

theorem q_pos (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) : 0 < normOfPlaceUnder K P := by
  have hne : P.under (𝓞 K) ≠ ⊥ := by
    exact fun h => (PolarisedDeformation.pt K P hP).v.ne_bot ((PolarisedDeformation.pt K P hP).ov.symm.trans h)
  have h := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hne)
  rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h

theorem not_both {l₁ l₂ : ℕ} (h₁ : l₁.Prime) (h₂ : l₂.Prime) (n : l₁ ≠ l₂) (P : Ideal Zb) (hP : P.IsMaximal) :
    (l₁ : Zb) ∉ P ∨ (l₂ : Zb) ∉ P := by
  by_contra! c
  obtain ⟨u, v, e⟩ : IsCoprime (l₁ : ℤ) l₂ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes h₁ h₂).2 n)
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one]
  have e' : (1 : Zb) = (u : Zb) * l₁ + (v : Zb) * l₂ := by exact_mod_cast (congrArg (Int.cast : ℤ → Zb) e).symm
  rw [e']
  exact P.add_mem (P.mul_mem_left _ c.1) (P.mul_mem_left _ c.2)

theorem red (hB : EllipticTateModule.T.GoodReductionBasics) (hS : EllipticTateModule.T.SplitPrimesBoundedPPart) {K : Fld} [NumberField K] {W : WeierstrassCurve Qb} (hO : IsEllipticCurveOver K W)
    (C : ℕ) (N : Fld) (fN : FiniteDimensional ℚ N)
    (H : ∀ (l : ℕ) [Fact l.Prime], C < l → SplC l N → ∃ A, Gd K W l A) :
    ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = 2 ∧ (∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) ∧
    ∀ P hP a, GoodAt K W P a → AutomorphicTensorProduct.SphI A (PolarisedDeformation.pt K P hP).v ∧
      ∃ α β : ℂ, AutomorphicTensorProduct.satI A (PolarisedDeformation.pt K P hP).v = {α, β} ∧ α * β = 1 ∧ (√(normOfPlaceUnder K P) : ℝ) * (α + β) = a := by
  obtain ⟨c, hc⟩ := hS.1 N ∅ fN
  obtain ⟨l₁, p₁, b₁, s₁, -⟩ := hc C
  obtain ⟨l₂, p₂, b₂, s₂, -⟩ := hc (max C l₁)
  have : Fact l₁.Prime := ⟨p₁⟩
  have : Fact l₂.Prime := ⟨p₂⟩
  have n : l₁ ≠ l₂ := by have := le_max_right C l₁; omega
  obtain ⟨A₁, u₁, r₁, i₁, g₁⟩ := H l₁ b₁ s₁
  obtain ⟨A₂, u₂, r₂, i₂, g₂⟩ := H l₂ (lt_of_le_of_lt (le_max_left C l₁) b₂) s₂
  obtain ⟨⟨B, hB₀⟩, -⟩ := hB K W hO
  have e : A₁ = A₂ := BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ K A₁ A₂ u₁ u₂ (LocalLanglandsCorrespondence.pg.ev_of_off (B := B ∪ {l₁, l₂}) fun P hP o => by
    obtain ⟨a, ha⟩ := hB₀ P hP fun p m => o p (Finset.mem_union_left _ m)
    have o₁ := o l₁ (by simp) p₁
    have o₂ := o l₂ (by simp) p₂
    obtain ⟨-, α, β, e₁, m₁, t₁⟩ := (g₁ P hP a ha o₁)
    obtain ⟨-, α', β', e₂, m₂, t₂⟩ := (g₂ P hP a ha o₂)
    rw [e₁, e₂]
    refine pair_unique ?_ m₁ m₂ t₁ t₂
    have := q_pos K P hP
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast this)).ne')
  subst e
  refine ⟨A₁, u₁, r₁, i₁, fun P hP a ha => ?_⟩
  rcases not_both p₁ p₂ n P hP with h | h
  · exact g₁ P hP a ha h
  · exact g₂ P hP a ha h

end EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius
