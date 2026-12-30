import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.SelfDualLattice
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart

namespace ConjugateThetaModels

open Five ThetaAlgebraization AnalyticThetaSeries.K Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : Fld} [NumberField M]
  {E : ℚ → Qb} {θ : RationalVectorPair n → Qb} {Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ ThetaAlgebraization.IntegralVectors₂ n)} {θ' : RationalVectorPair n' → Qb}
  {Φ' : Gal M →* AddMonoid.End (RationalVectorPair n' ⧸ ThetaAlgebraization.IntegralVectors₂ n')} {e : Qb →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem sy_antisymm₂ (a b : RationalVectorPair n) : sy a b = -sy b a := by simp [sy, dotProduct_comm]

theorem mem_of_sy_integral_on_dual {l : ℕ} (l0 : l ≠ 0) {Q : AddSubgroup (RationalVectorPair n)} (h : ThetaAlgebraization.IntegralVectors₂ n ≤ Q) {x : RationalVectorPair n}
    (hx : l • x ∈ ThetaAlgebraization.IntegralVectors₂ n) (k : ∀ b ∈ ThetaAlgebraization.IntegralVectors₂ n, (∀ y ∈ Q, l • y ∈ ThetaAlgebraization.IntegralVectors₂ n → ∃ z : ℤ, sy b y = z) →
      ∃ z : ℤ, sy x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : RationalVectorPair n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 l0
  have key : ∀ y : RationalVectorPair n, l • y ∈ ThetaAlgebraization.IntegralVectors₂ n → (f y = 0 ↔ ∃ z : ℤ, sy y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := CharacterLemmas.mem.1 hy
    choose u hu using h1
    choose v hv using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace hv : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (hv i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : RationalVectorPair n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : RationalVectorPair n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← hv] <;>
        field_simp
    have e' : sy y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [sy, dotProduct, ← hu, ← hv, mul_assoc, mul_left_comm]
    have : f y = (sy y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ ThetaAlgebraization.IntegralVectors₂ n → ∃ z : ℤ, sy (-(l • t), l • s) y = z := fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [sy_antisymm₂, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (mem_lattice_of_sy_integral fun y a => q y (h a) (nsmul_mem a l)) q))

end ConjugateThetaModels
