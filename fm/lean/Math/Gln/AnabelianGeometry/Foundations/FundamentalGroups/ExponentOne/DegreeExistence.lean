import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.RamifiedCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.FrobeniusDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.DegreeUniqueness

noncomputable section

namespace PadicSections
namespace G

theorem eq_of_frobenius_pow_eq_on_roots (p : ℕ) [Fact p.Prime] (Y : Type) [Field Y] [IsAlgClosed Y] [CharP Y p]
    (m a b : ℕ) (ha : a < m) (hb : b < m)
    (h : ∀ c : Y, c ^ (p ^ m) = c → c ^ (p ^ a) = c ^ (p ^ b)) : a = b := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases h1 : m = 1
  · omega
  have hm2 : 2 ≤ m := by omega
  have := neZero_natCast_pow_sub_one p Y m (by omega)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Y (p ^ m - 1)
  have hq : ζ ^ (p ^ m) = ζ := by
    have h1' : 1 ≤ p ^ m := Nat.one_le_pow _ _ (by omega)
    have : p ^ m = (p ^ m - 1) + 1 := by omega
    rw [this, pow_succ, hζ.pow_eq_one, one_mul]
  have := hζ.pow_inj (pow_lt_pow_sub_one p m a hp2 hm2 ha) (pow_lt_pow_sub_one p m b hp2 hm2 hb)
    (h ζ hq)
  exact Nat.pow_right_injective hp2 this

theorem exists_apply_eq_frobenius_pow_on_roots (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p] (g : HE.GK E)
    (n : ℕ) (hn : 1 ≤ n) : ∃ j : ℕ, ∀ c : HE.Cl E, c ^ (p ^ n) = c → g c = c ^ (p ^ j) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : CharP (HE.Cl E) p := charP_of_injective_algebraMap (algebraMap E (HE.Cl E)).injective p
  letI alg : Algebra (ZMod p) (HE.Cl E) := ZMod.algebra (HE.Cl E) p
  have hcomm : ∀ x : ZMod p, g (algebraMap (ZMod p) (HE.Cl E) x) = algebraMap (ZMod p) (HE.Cl E) x :=
    fun x => congrFun (congrArg DFunLike.coe
      (RingHom.ext_zmod ((g.toRingEquiv : HE.Cl E →+* HE.Cl E).comp (algebraMap (ZMod p) (HE.Cl E)))
        (algebraMap (ZMod p) (HE.Cl E)))) x
  let gZ : HE.Cl E ≃ₐ[ZMod p] HE.Cl E := AlgEquiv.ofRingEquiv (f := g.toRingEquiv) hcomm
  have := neZero_natCast_pow_sub_one p (HE.Cl E) n (by omega)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl E) (p ^ n - 1)
  let L := IntermediateField.adjoin (ZMod p) ({ζ} : Set (HE.Cl E))
  have hint : IsIntegral (ZMod p) ζ :=
    ⟨Polynomial.X ^ (p ^ n - 1) - 1, Polynomial.monic_X_pow_sub_C 1 (by
      have : 2 ≤ p ^ n := le_trans hp2 (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn)
      omega), by simp [hζ.pow_eq_one]⟩
  have hfd : FiniteDimensional (ZMod p) L := IntermediateField.adjoin.finiteDimensional hint
  have hfin : Finite L := Module.finite_of_finite (ZMod p)
  let σ := gZ.restrictNormal L
  obtain ⟨⟨j, hj⟩, hσ⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) L).2 σ
  have hζL : ζ ∈ L := IntermediateField.mem_adjoin_simple_self _ ζ
  have hgζ : g ζ = ζ ^ (p ^ j) := by
    have e1 : g ζ = ((σ ⟨ζ, hζL⟩ : L) : HE.Cl E) := (AlgEquiv.restrictNormal_apply L gZ ⟨ζ, hζL⟩).symm
    rw [e1, ← hσ]
    show (((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L ^ j) ⟨ζ, hζL⟩ : L) : HE.Cl E) = _
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
    rfl
  refine ⟨j, fun c hc => ?_⟩
  by_cases hc0 : c = 0
  · rw [hc0, map_zero, zero_pow (pow_ne_zero _ (by omega))]
  have hq2 : 2 ≤ p ^ n := le_trans hp2 (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn)
  have : NeZero (p ^ n - 1) := ⟨by omega⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (pow_pow_sub_one_eq_one p n hp2 hn c hc0 hc)
  rw [← hi, map_pow, hgζ, ← pow_mul, ← pow_mul, mul_comm]

theorem automorphismDegreeExists_holds : AutomorphismDegreeExists := by
  intro p _ E _ _ g
  have : CharP (HE.Cl E) p := charP_of_injective_algebraMap (algebraMap E (HE.Cl E)).injective p
  have hP : ∀ n : ℕ+, ∃ k : ZMod n, ∀ c : HE.Cl E, c ^ (p ^ (n : ℕ)) = c → g c = c ^ (p ^ k.val) := by
    intro n
    obtain ⟨j, hj⟩ := exists_apply_eq_frobenius_pow_on_roots p E g n n.pos
    refine ⟨(j : ZMod n), fun c hc => ?_⟩
    rw [hj c hc, ZMod.val_natCast]
    exact pow_pow_eq_pow_pow_mod₆ p n j c hc
  choose k hk using hP
  refine ⟨⟨k, ?_⟩, ?_⟩
  · intro m n hmn
    apply ZMod.val_injective
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    apply eq_of_frobenius_pow_eq_on_roots p (HE.Cl E) m _ _ (Nat.mod_lt _ m.pos) (ZMod.val_lt _)
    intro c hc
    obtain ⟨t, ht⟩ := hmn
    have hcn : c ^ (p ^ (n : ℕ)) = c := by rw [ht]; exact pow_pow_mul_eq_self₅ p m c hc t
    rw [← pow_pow_eq_pow_pow_mod₆ p m _ c hc, ← hk n c hcn, hk m c hc]
  · intro n c _ hc
    exact hk n c hc

end G
end PadicSections
