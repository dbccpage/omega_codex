import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ZetaFunction.FixedPlaces
import Gln.AnabelianGeometry.Foundations.Curves.ZetaFunction.EffectiveDivisorCount

noncomputable section
namespace PadicSections
namespace G

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B PadicSections.O WeilBoundSetting

private theorem eq_of_natCast_pow_eq_pow {N a b : ℕ} (hN : 2 ≤ N) (h : (N : ℤ) ^ a = (N : ℤ) ^ b) : a = b := by
  have h' : N ^ a = N ^ b := by exact_mod_cast h
  exact Nat.pow_right_injective hN h'

theorem finrank_riemannRochSpace_of_deg_zero {p : ℕ} {k L : Type} [Field k] [Field L] [Algebra k L] {g d : ℕ}
    {s : ConstantPreservingAut₃ k L} (hs : Frob p k L g d s) {r : ℕ} (hr : 1 ≤ r) (D : HDiv k L)
    (hD : Inv (K.PlacePermOfAut s ^ r) D) (hd : HDiv.deg D = 0) :
    (-D ∈ Prin k L → Module.finrank k (LSp D) = 1) ∧
      (-D ∉ Prin k L → Module.finrank k (LSp D) = 0) := by
  have := hs.closed
  have : CharP k p := hs.char
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k L hs.fun_field
  have hdp := PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  have h := count_invariant_class_riemannRoch_lines hs.fun_field p hs.prime s d hs.d_pos hs.const r hr D hD
    ((hs.genus.1 D).1)
  have hS : ∀ E : HDiv k L, 0 ≤ E → E - D ∈ Prin k L → E = 0 := by
    intro E h0 hP
    have h1 := hdp k L hs.fun_field _ hP
    have e : HDiv.deg (E - D) = HDiv.deg E - HDiv.deg D := (degHom k L).map_sub E D
    exact PadicSections.O.divisor_eq_zero_of_nonneg_of_deg_eq_zero₇ hdeg h0 (by rw [e, hd] at h1; linarith)
  have hN2 : 2 ≤ p ^ d := le_trans hs.prime.two_le (Nat.le_self_pow (by have := hs.d_pos; omega) p)
  constructor
  · intro hP
    have hS1 : {E : HDiv k L | 0 ≤ E ∧ Inv (K.PlacePermOfAut s ^ r) E ∧ E - D ∈ Prin k L} = {0} := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h0, -, hP'⟩
        exact hS E h0 hP'
      · rintro rfl
        exact ⟨le_rfl, fun _ => rfl, by rw [zero_sub]; exact hP⟩
    rw [hS1, Set.ncard_singleton, Nat.cast_one, one_mul] at h
    have h2 := eq_of_natCast_pow_eq_pow hN2 (show ((p ^ d : ℕ) : ℤ) ^ (r * Module.finrank k (LSp D)) =
      ((p ^ d : ℕ) : ℤ) ^ r by linarith)
    exact Nat.eq_of_mul_eq_mul_left hr (h2.trans (mul_one r).symm)
  · intro hP
    have hS0 : {E : HDiv k L | 0 ≤ E ∧ Inv (K.PlacePermOfAut s ^ r) E ∧ E - D ∈ Prin k L} = ∅ := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h0, -, hP'⟩
      have := hS E h0 hP'
      subst this
      rw [zero_sub] at hP'
      exact hP hP'
    rw [hS0, Set.ncard_empty, Nat.cast_zero, zero_mul] at h
    have h2 := eq_of_natCast_pow_eq_pow hN2 (show ((p ^ d : ℕ) : ℤ) ^ (r * Module.finrank k (LSp D)) =
      ((p ^ d : ℕ) : ℤ) ^ 0 by rw [pow_zero]; linarith)
    rcases Nat.mul_eq_zero.1 h2 with h3 | h3
    · omega
    · exact h3

theorem zetaClassCounts_holds : W1ClsLeaf := by
  intro p k L _ _ _ g d s hs
  have := hs.closed
  have : CharP k p := hs.char
  have hFL := hs.fun_field
  have hp := hs.prime
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k L hFL
  have hdp := PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed k L hFL
  have hff := FrobeniusFixedPlacesFinite₂.finite_fixed_places hs
  obtain ⟨hw, hPcf⟩ := FrobeniusFixedPlacesFinite₂.class_setting_and_finite_fixed_classes hs
  have hQ2 : 2 ≤ p ^ d := le_trans hp.two_le (Nat.le_self_pow (by have := hs.d_pos; omega) p)
  obtain ⟨D1, hD1, hd1⟩ := FunctionFieldChebotarev.degreeOneDivisorOfCounts_holds _ _ _ g _ hQ2 hff (FrobeniusFixedPlacesFinite₂.per_place hs) hw
  have hcf := fun r hr => FrobeniusFixedPlacesFinite₂.classes_eq_coe_addSubgroup_of_deg_one hs r hr D1 hD1 hd1
  have hnc : ∀ r, 1 ≤ r → (FixedDegreeZeroClasses s r).ncard = Nat.card (InvariantDegreeZeroClasses (K.PlacePermOfAut s ^ r) (Prin k L)) := by
    intro r hr; rw [hcf r hr, ← Nat.card_coe_set_eq]; rfl
  have hH := FunctionFieldChebotarev.hCls_of_invariant_degree_one_divisor hw hD1 hd1
  refine ⟨fun j hj => ⟨?_, ?_⟩, fun r hr => ?_, fun hg1 r hr => ?_⟩
  · rw [← W1_tau_pow]; exact hff j hj
  · rw [hcf j hj]; have := hPcf j hj; exact Set.finite_coe_iff.mp this
  · obtain ⟨h1, h2⟩ := hH r hr
    have e := hnc r hr
    simp only [e]
    exact ⟨h1, h2⟩
  · rw [hnc r hr]
    have hfr : ∀ n : ℕ, 1 ≤ n → {x : HPlace k L | ((K.PlacePermOfAut s ^ r) ^ n) x = x}.Finite := by
      intro n hn
      rw [← pow_mul]
      exact hff (r * n) (Nat.mul_pos hr hn)
    have hEff : (Eff (K.PlacePermOfAut s ^ r) (2 * g - 2)).Finite :=
      (AbsoluteGrothendieck.ClassGroupPTorsion.newton_eulerProductLogDeriv_holds _ (K.PlacePermOfAut s ^ r) ℚ (fun _ => 1) hfr
        (fun _ _ _ _ => (mul_one 1).symm) _).1
    have hfin : ∀ D : HDiv k L, FiniteDimensional k (LSp D) := fun D => (hs.genus.1 D).1
    obtain ⟨Kc, hK⟩ := PadicSections.K.riemannRoch_algClosed k L hFL g hs.genus
    obtain ⟨hdK, hlK⟩ := K.canonical_deg_and_finrank_LSp hFL g Kc hK
    have hfx := K.push_canonical_sub_mem_prin hFL g Kc hK (ConstantPreservingAutPowers.pow s r)
    have hne : LSp Kc ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hlK
      push_cast at hlK
      omega
    obtain ⟨K0, hK0, -, hK0K⟩ := FrobeniusFixedPlacesFinite₂.inv_mem hs r hr Kc hfx hne
    have : Finite (InvariantDegreeZeroClasses (K.PlacePermOfAut s ^ r) (Prin k L)) := hPcf r hr
    have hpr : ∀ E ∈ Prin k L, dg E = 0 := fun E hE => by
      rw [dg_eq_deg_of_places_deg_one hdeg]; exact hdp E hE
    have hD1r : Inv (K.PlacePermOfAut s ^ r) D1 := invariant_perm_pow hD1 r
    have eK := (degHom k L).map_sub K0 Kc
    have hK00 := hdp _ hK0K
    change HDiv.deg (K0 - Kc) = HDiv.deg K0 - HDiv.deg Kc at eK
    have hdK0 : dg K0 = ((2 * g - 2 : ℕ) : ℤ) := by
      rw [dg_eq_deg_of_places_deg_one hdeg]
      omega
    have key := InvariantEffectiveDivisorCount.zt (K.PlacePermOfAut s ^ r) (Prin k L) hpr D1 hD1r hd1 (2 * g - 2) hEff K0 hK0
      hdK0 (((p ^ d : ℕ) : ℤ) ^ r - 1) (((p ^ d : ℕ) : ℤ) ^ (r * g) - 1)
      (((p ^ d : ℕ) : ℤ) ^ (r * (g - 1)) - 1) ?_
    · rw [key]
      ring
    intro E hE hdE
    have hcnt := count_invariant_class_riemannRoch_lines hFL p hp s d hs.d_pos hs.const r hr E hE (hfin E)
    have hdE' : HDiv.deg E = 2 * (g : ℤ) - 2 := by
      rw [← dg_eq_deg_of_places_deg_one hdeg]
      omega
    have hRR := hK E
    have htr : Module.finrank k (LSp (Kc - E)) = Module.finrank k (LSp (K0 - E)) := by
      refine K.finrank_LSp_eq_of_sub_mem_prin hfin ?_
      rw [sub_sub_sub_cancel_right, ← neg_sub]
      exact (Prin k L).neg_mem hK0K
    have hinv : Inv (K.PlacePermOfAut s ^ r) (K0 - E) := fun x => by
      simp only [Finsupp.sub_apply, hK0 x, hE x]
    have eE := (degHom k L).map_sub K0 E
    change HDiv.deg (K0 - E) = HDiv.deg K0 - HDiv.deg E at eE
    have hd0 : HDiv.deg (K0 - E) = 0 := by omega
    obtain ⟨h1, h2⟩ := finrank_riemannRochSpace_of_deg_zero hs hr (K0 - E) hinv hd0
    rw [htr] at hRR
    refine ⟨fun hP => ?_, fun hP => ?_⟩
    · have hl : Module.finrank k (LSp (K0 - E)) = 1 := h1 (by rw [neg_sub]; exact hP)
      have hlE : Module.finrank k (LSp E) = g := by omega
      rw [hcnt, hlE]
    · have hl : Module.finrank k (LSp (K0 - E)) = 0 := h2 (by rw [neg_sub]; exact hP)
      have hlE : Module.finrank k (LSp E) = g - 1 := by omega
      rw [hcnt, hlE]

end G
end PadicSections
