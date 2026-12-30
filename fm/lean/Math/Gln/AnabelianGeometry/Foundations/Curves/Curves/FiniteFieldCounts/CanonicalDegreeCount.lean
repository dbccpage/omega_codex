import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FiniteFieldCounts.CanonicalClass
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FiniteFieldCounts.LargeDegreeCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.ZetaFunction.CanonicalDegreeDivisors

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B

private theorem eq_of_intCast_pow_eq {N a b : ℕ} (hN : 2 ≤ N) (h : (N : ℤ) ^ a = (N : ℤ) ^ b) : a = b := by
  have h' : N ^ a = N ^ b := by exact_mod_cast h
  exact Nat.pow_right_injective hN h'

private theorem two_le_prime_pow {p : ℕ} (hp : p.Prime) {s : ℕ} (hs : 0 < s) : 2 ≤ p ^ s :=
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ s := Nat.pow_le_pow_right hp.pos hs

theorem finrank_LSp_of_deg_zero (hL : InvariantEffectiveDivisorsAsLines) {p : ℕ} {k F : Type} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hp : p.Prime) [CharP k p] (hbar : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F)
    (hfin : ∀ D : HDiv k F, FiniteDimensional k (LSp D)) (m : PadicSections.O.FrobeniusModel p k F) {r : ℕ}
    (hr : 1 ≤ r) (D : HDiv k F) (hD : Inv (PlacePermOfAut m.pi ^ r) D) (hd : HDiv.deg D = 0) :
    (-D ∈ Prin k F → Module.finrank k (LSp D) = 1) ∧
      (-D ∉ Prin k F → Module.finrank k (LSp D) = 0) := by
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hdp := PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  have h := hL p k F hp inferInstance hbar hF m r hr D hD (hfin D)
  have hS : ∀ E : HDiv k F, 0 ≤ E → E - D ∈ Prin k F → E = 0 := by
    intro E h0 hP
    have h1 := hdp k F hF _ hP
    have e : HDiv.deg (E - D) = HDiv.deg E - HDiv.deg D := (degHom k F).map_sub E D
    exact PadicSections.O.divisor_eq_zero_of_nonneg_of_deg_eq_zero₇ hdeg h0 (by rw [e, hd] at h1; linarith)
  have hN2 := two_le_prime_pow hp m.s_pos
  constructor
  · intro hP
    have hS1 : {E : HDiv k F | 0 ≤ E ∧ Inv (PlacePermOfAut m.pi ^ r) E ∧ E - D ∈ Prin k F} = {0} := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h0, -, hP'⟩
        exact hS E h0 hP'
      · rintro rfl
        exact ⟨le_rfl, fun _ => rfl, by rw [zero_sub]; exact hP⟩
    rw [hS1, Set.ncard_singleton, Nat.cast_one, one_mul] at h
    have h2 := eq_of_intCast_pow_eq hN2 (show ((p ^ m.s : ℕ) : ℤ) ^ (r * Module.finrank k (LSp D)) =
      ((p ^ m.s : ℕ) : ℤ) ^ r by linarith)
    exact Nat.eq_of_mul_eq_mul_left hr (h2.trans (mul_one r).symm)
  · intro hP
    have hS0 : {E : HDiv k F | 0 ≤ E ∧ Inv (PlacePermOfAut m.pi ^ r) E ∧ E - D ∈ Prin k F} = ∅ := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h0, -, hP'⟩
      have := hS E h0 hP'
      subst this
      rw [zero_sub] at hP'
      exact hP hP'
    rw [hS0, Set.ncard_empty, Nat.cast_zero, zero_mul] at h
    have h2 := eq_of_intCast_pow_eq hN2 (show ((p ^ m.s : ℕ) : ℤ) ^ (r * Module.finrank k (LSp D)) =
      ((p ^ m.s : ℕ) : ℤ) ^ 0 by rw [pow_zero]; linarith)
    rcases Nat.mul_eq_zero.1 h2 with h3 | h3
    · omega
    · exact h3

theorem invariantEffectiveCountCanonical_of_lines (hL : InvariantEffectiveDivisorsAsLines) : PadicSections.K.InvariantEffectiveCountCanonical := by
  intro p k F _ _ _ _ hp hc hbar hF g hg hg1 m r hr
  have := hc
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hdp := PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  have hfin : ∀ D : HDiv k F, FiniteDimensional k (LSp D) := fun D => (hg.1 D).1
  obtain ⟨hPr, -, hfix, -⟩ := modelPlacePermProperties_holds p k F hp hc hbar hF m
  obtain ⟨K, hK⟩ := PadicSections.K.riemannRoch_algClosed k F hF g hg
  obtain ⟨hdK, -⟩ := canonical_deg_and_finrank_LSp hF g K hK
  obtain ⟨K0, hK0, hK0K⟩ := exists_invariant_canonical_divisor p hp hbar hF g hg hg1 K hK m r hr
  have hN2 := two_le_prime_pow hp m.s_pos
  have hQ2 : 2 ≤ (p ^ m.s) ^ r := le_trans hN2 (Nat.le_self_pow (by omega) _)
  have hP0 : (PlacePermOfAut m.pi ^ r) m.P0 = m.P0 := by
    rw [placePermOfAut_pow_apply₂]
    exact PadicSections.O.ConstantPreservingAutPowers.push_pow_fix m.pi m.P0 m.P0_rat r
  have hfr : ∀ n : ℕ, 1 ≤ n → {x : HPlace k F | ((PlacePermOfAut m.pi ^ r) ^ n) x = x}.Finite := by
    intro n hn
    rw [← pow_mul]
    exact hfix (r * n) (Nat.mul_pos hr hn)
  have hEff : ∀ n : ℕ, (Eff (PlacePermOfAut m.pi ^ r) n).Finite := fun n =>
    (AbsoluteGrothendieck.ClassGroupPTorsion.newton_eulerProductLogDeriv_holds _ (PlacePermOfAut m.pi ^ r) ℚ (fun _ => 1) hfr
      (fun _ _ _ _ => (mul_one 1).symm) n).1
  have hCnt := invariantEffectiveCountLargeDegree_of_lines hL p k F hp hc hbar hF g hg m r hr
  have hCls := AbsoluteGrothendieck.ClassGroupPTorsion.classesOnLine_holds₂ _ (PlacePermOfAut m.pi ^ r) m.P0 (Prin k F) _ g hQ2 hP0 hPr hEff hCnt
  have := hCls.1
  have eK := (degHom k F).map_sub K0 K
  have hK00 := hdp k F hF _ hK0K
  change HDiv.deg (K0 - K) = HDiv.deg K0 - HDiv.deg K at eK
  have hdK0 : dg K0 = ((2 * g - 2 : ℕ) : ℤ) := by
    rw [dg_eq_deg_of_deg_one hdeg]
    omega
  have key := AbsoluteGrothendieck.PicTorsionPairing.ncard_effective_mul_eq_card_classes_mul_add (P0 := m.P0) hP0 hPr (2 * g - 2) (hEff _) K0 hK0 hdK0
    (((p ^ m.s : ℕ) : ℤ) ^ r - 1) (((p ^ m.s : ℕ) : ℤ) ^ (r * g) - 1)
    (((p ^ m.s : ℕ) : ℤ) ^ (r * (g - 1)) - 1) ?_
  · rw [key]
    ring
  intro E hE hdE
  have hcnt := hL p k F hp hc hbar hF m r hr E hE (hfin E)
  have hdE' : HDiv.deg E = 2 * (g : ℤ) - 2 := by
    rw [← dg_eq_deg_of_deg_one hdeg]
    omega
  have hRR := hK E
  have htr : Module.finrank k (LSp (K - E)) = Module.finrank k (LSp (K0 - E)) := by
    refine finrank_LSp_eq_of_sub_mem_prin hfin ?_
    rw [sub_sub_sub_cancel_right, ← neg_sub]
    exact (Prin k F).neg_mem hK0K
  have hinv : Inv (PlacePermOfAut m.pi ^ r) (K0 - E) := fun x => by
    simp only [Finsupp.sub_apply, hK0 x, hE x]
  have eE := (degHom k F).map_sub K0 E
  change HDiv.deg (K0 - E) = HDiv.deg K0 - HDiv.deg E at eE
  have hd0 : HDiv.deg (K0 - E) = 0 := by omega
  obtain ⟨h1, h2⟩ := finrank_LSp_of_deg_zero hL hp hbar hF hfin m hr (K0 - E) hinv hd0
  rw [htr] at hRR
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · have hl : Module.finrank k (LSp (K0 - E)) = 1 := h1 (by rw [neg_sub]; exact hP)
    have hlE : Module.finrank k (LSp E) = g := by omega
    rw [hcnt, hlE]
  · have hl : Module.finrank k (LSp (K0 - E)) = 0 := h2 (by rw [neg_sub]; exact hP)
    have hlE : Module.finrank k (LSp E) = g - 1 := by omega
    rw [hcnt, hlE]

end K
end PadicSections
