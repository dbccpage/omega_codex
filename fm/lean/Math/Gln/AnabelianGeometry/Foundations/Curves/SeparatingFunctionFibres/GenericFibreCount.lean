import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunctionFibres.ValuationLemmas
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.Generation

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem mem_place_of_isAlgebraic₂ (V : HPlace k L) {x : L} (hx : IsAlgebraic k x) : x ∈ V.1 := by
  have hI : Valuation.Integers V.1.valuation V.1 :=
    ⟨Subtype.val_injective, fun r => (V.1.valuation_le_one_iff _).2 r.2,
      fun x h => ⟨⟨x, (V.1.valuation_le_one_iff _).1 h⟩, rfl⟩⟩
  obtain ⟨P, hPm, hPe⟩ := hx.isIntegral
  let φ : k →+* V.1 := (algebraMap k L).codRestrict V.1 (fun x => V.2.1 x)
  have hc : (algebraMap V.1 L).comp φ = algebraMap k L := RingHom.ext fun _ => rfl
  have hint : IsIntegral V.1 x := ⟨P.map φ, hPm.map φ, by rw [Polynomial.eval₂_map, hc]; exact hPe⟩
  have := hI.mem_of_integral hint
  exact (V.1.valuation_le_one_iff _).1 this

theorem pole_only [IsAlgClosed k] (hL : IsFunField k L) {c : HPlace k L} {y : L}
    (hy : y ∈ regularOffPlace c) {M : ℕ} (hM : 1 ≤ M) (hpo : HasPoleOrderAt c y M) : HasPoleOnlyAt c y M := by
  obtain ⟨-, hu, hdiv, -⟩ := PadicSections.V.CBaseT_base k L hL
  obtain ⟨u, huc⟩ := hu c
  have hnot : y ∉ c.1 := by
    intro h
    have h1 := (c.1.valuation_le_one_iff _).2 h
    have h2 := one_lt_valuation_of_hasPoleOrderAt hpo hM huc
    exact absurd (lt_of_lt_of_le h2 h1) (lt_irrefl _)
  have htr : Transcendental k y := fun h => hnot (mem_place_of_isAlgebraic₂ c h)
  refine ⟨htr, hy, hnot, ?_⟩
  have hy0 : y ≠ 0 := fun h => hnot (h ▸ c.1.zero_mem)
  obtain ⟨D, hD⟩ := hdiv y hy0
  have h1 := degreeEqPoleDivisorDegree_holds k L hL y D htr hD
  have hnn : ∀ V, V ≠ c → 0 ≤ D V := fun V hV =>
    let ⟨_, hu'⟩ := hu V; isDivOf_apply_nonneg_of_mem hu' hD (hy V hV)
  have hc : D c = -(M : ℤ) := divisor_apply_eq_neg_of_hasPoleOrderAt huc hD hpo
  have h2 : D.support.sum (fun V => max (-(D V)) 0) = max (-(D c)) 0 := by
    rw [Finset.sum_eq_single c]
    · intro V _ hV; exact max_eq_right (by linarith [hnn V hV])
    · intro hc'
      simp only [Finsupp.mem_support_iff, not_not] at hc'
      simp [hc']
  rw [h2, hc, neg_neg, max_eq_left (by positivity)] at h1
  exact_mod_cast h1


theorem exists_hasPoleOnlyAt_coprime [IsAlgClosed k] (hL : IsFunField k L) {c : HPlace k L} {f : L} {d : ℕ}
    (hd1 : 1 ≤ d) (hf : HasPoleOnlyAt c f d) :
    ∃ (f' : L) (M : ℕ), 1 ≤ M ∧ Nat.Coprime d M ∧ HasPoleOnlyAt c f' M := by
  obtain ⟨g, hg⟩ := (PadicSections.V.CBaseT_base k L hL).1
  have hpo : HasPoleOrderAt c f d := hasPoleOrderAt_of_hasPoleOnlyAt degreeEqPoleDivisorDegree_holds hL hd1 hf
  obtain ⟨⟨y, n, hy⟩, -⟩ := leastPoleElementsGenerate_holds k L hL c f d g hg hd1 hf.2.1 hpo
  let i : Fin d := ⟨1 % d, Nat.mod_lt _ hd1⟩
  obtain ⟨hyA, hy0, hyp, hyc, -⟩ := hy i
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 1 - n i ≤ j := ⟨(1 - n i).toNat, Int.self_le_toNat _⟩
  have hN : 1 ≤ n i + (j : ℤ) * d := by
    have : (j : ℤ) ≤ (j : ℤ) * d := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd1)
    omega
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = n i + j * d := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hpoM : HasPoleOrderAt c (y i * f ^ j) M := by
    rw [hM]; exact hasPoleOrderAt_mul hyp (hasPoleOrderAt_pow hpo j)
  refine ⟨y i * f ^ j, M, by omega, ?_,
    pole_only hL (mul_mem_regularOffPlace hyA (pow_mem_regularOffPlace hf.2.1 j)) (by omega) hpoM⟩
  have hz : ((M : ℤ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
    rw [hM]; push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero, hyc]
    show ((1 % d : ℕ) : ZMod d) = 1
    rw [ZMod.natCast_mod, Nat.cast_one]
  have hmod : M ≡ 1 [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by exact_mod_cast hz)
  have := hmod.gcd_eq
  rw [Nat.gcd_one_left] at this
  exact Nat.Coprime.symm this

theorem finite_setOf_card_fibre_ne (hZ3 : MonicEquationDiscriminant) [IsAlgClosed k] (hL : IsFunField k L) {c : HPlace k L}
    {f : L} {d : ℕ} (hd1 : 1 ≤ d) (hf : HasPoleOnlyAt c f d)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k {f}) L) :
    {w : k | Nat.card {P : HPlace k L // FunctionHasValueAtPlace P f w} ≠ d}.Finite := by
  classical
  obtain ⟨f', M, hM1, hcop, hf'⟩ := exists_hasPoleOnlyAt_coprime hL hd1 hf
  obtain ⟨-, ⟨Ph, hmon, hdeg, hev⟩, hall⟩ := hZ3 k L hL c f f' d M hd1 hM1 hcop hf hf'
  obtain ⟨h1, h2⟩ := hall Ph hmon hdeg hev
  obtain ⟨De, a, b, hDe0, hDe⟩ := h2 hsep
  have hcard := (h1 De a b hDe).1
  apply (De.roots.toFinset.finite_toSet).subset
  intro w hw
  simp only [Set.mem_setOf_eq] at hw
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hDe0, Polynomial.IsRoot.def]
  by_contra h; exact hw (hcard w h)

end

end G
end PadicSections
