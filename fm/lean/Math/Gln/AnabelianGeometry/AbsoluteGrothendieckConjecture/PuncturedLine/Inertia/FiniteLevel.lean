import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.InertiaKummerStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Places

namespace AbsoluteGrothendieck.PuncturedLineInertia.In
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_place_comap_eq_and_isUnif {O : ValuationSubring (RatFuncAlgClosure p)} {d : Option (Qb p)} (hO : IsPlaceOverPoint₃ p O d) :
    ∃ V : Place (Qb p) (RatFunc (Qb p)), O.comap (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p)) = V.1 ∧
      IsUnif V (kvU p d) := by
  have hu0 : kvU p d ≠ 0 := by simpa using localCoordinate_sub_C_ne_zero p d 0
  have hlt : (O.comap (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p))).valuation (kvU p d) < 1 := by
    rw [comap_valuation_lt_one_iff₆, ← un_eq_algebraMap_ratFunc]; exact hO.2
  refine ⟨⟨O.comap (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p)), fun c => hO.1 c, fun h => ?_⟩, rfl, hu0, hlt,
    fun a ha => ?_⟩
  · rcases (valuation_lt_one_iff_eq_zero_or_inv_not_mem₂ _).1 hlt with h1 | h1
    · exact hu0 h1
    · exact h1 (by rw [h]; exact ValuationSubring.mem_top _)
  · by_cases ha0 : a = 0
    · simp [ha0]
    change (O.comap (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p))).valuation a < 1 at ha
    change (O.comap (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p))).valuation a ≤
      (O.comap (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p))).valuation (kvU p d)
    rw [ValuationSubring.valuation_le_iff]
    refine ⟨⟨a / kvU p d, ?_⟩, div_mul_cancel₀ _ hu0⟩
    have h0 : 0 < O.valuation (un p d) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (un_ne_zero₂ p d))
    rw [comap_valuation_lt_one_iff₆, valuation_algebraMap_eq_uniformizer_pow p hO ha0, zpow_lt_one_iff_right_of_lt_one₀ h0 hO.2] at ha
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff, map_div₀, map_div₀, ← un_eq_algebraMap_ratFunc, valuation_algebraMap_eq_uniformizer_pow p hO ha0,
      div_eq_mul_inv, ← zpow_sub_one₀ h0.ne', zpow_le_one_iff_right_of_lt_one₀ h0 hO.2]
    omega

theorem algebraMap_const_mem_of_over {O : ValuationSubring (RatFuncAlgClosure p)} {d : Option (Qb p)} (hO : IsPlaceOverPoint₃ p O d) (c : Qb p) :
    algebraMap (Qb p) (RatFuncAlgClosure p) c ∈ O := algebraMap_eq_const p c ▸ hO.1 c

theorem in_res {O : ValuationSubring (RatFuncAlgClosure p)} {d : Option (Qb p)} (hO : IsPlaceOverPoint₃ p O d) {z : RatFuncAlgClosure p} (hz : z ∈ O) :
    ∃ c : Qb p, congruentToConstant O z c := by
  obtain ⟨V, h1, h2⟩ := exists_place_comap_eq_and_isUnif p hO
  obtain ⟨s, e, -, -, -, -, -, -, hres, -⟩ := stabiliser_action_finite_level (k := Qb p) h1 h2
    (FiniteGaloisIntermediateField.adjoin (RatFunc (Qb p)) {z}).toIntermediateField
  rcases ((O.valuation_le_one_iff z).2 hz).lt_or_eq with h | h
  · exact ⟨0, by unfold congruentToConstant; rwa [map_zero, sub_zero]⟩
  · obtain ⟨c, -, hc⟩ := hres z (FiniteGaloisIntermediateField.subset_adjoin _ {z} rfl) h
    exact ⟨c, hc⟩

theorem in_ne {d : Option (Qb p)} {r : RatFuncAlgClosure p} {n : ℕ} (hn : 0 < n) (hr : r ^ n = un p d) : r ≠ 0 := by
  rintro rfl
  rw [zero_pow hn.ne'] at hr
  exact un_ne_zero₂ p d hr.symm

theorem in_root {d : Option (Qb p)} {r s : RatFuncAlgClosure p} {n : ℕ} (hn : 0 < n) (hr : r ^ n = un p d)
    (hs : s ^ n = un p d) : ∃ ζ : Qb p, ζ ^ n = 1 ∧ s = cst p ζ * r := by
  obtain ⟨ζ, h1, h2⟩ := exists_root_of_unity_eq_algebraMap p (z := s / r) hn (by rw [div_pow, hr, hs, div_self (un_ne_zero₂ p d)])
  rw [div_eq_iff (in_ne p hn hr), algebraMap_eq_const] at h2
  exact ⟨ζ, h1, h2⟩

theorem in_cst_pow (c : Qb p) (n : ℕ) : cst p (c ^ n) = cst p c ^ n := by rw [← algebraMap_eq_const, ← algebraMap_eq_const, map_pow]

theorem in_act_pow {γ : RatFuncAbsGaloisGroup p} {r : RatFuncAlgClosure p} {c : Qb p} (h : γ r = cst p c * r) (n : ℕ) :
    (γ ^ n) r = cst p (c ^ n) * r := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← algebraMap_eq_const, map_one, one_mul]; rfl
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, galois_fixes_const₂, h, in_cst_pow, in_cst_pow, pow_succ, mul_assoc]

theorem in_cst_inj {a b : Qb p} {r : RatFuncAlgClosure p} (hr : r ≠ 0) (h : cst p a * r = cst p b * r) : a = b := by
  have h1 := mul_right_cancel₀ hr h
  rw [← algebraMap_eq_const, ← algebraMap_eq_const] at h1
  exact (algebraMap (Qb p) (RatFuncAlgClosure p)).injective h1

theorem in_cyc {O : ValuationSubring (RatFuncAlgClosure p)} {d : Option (Qb p)} (hO : IsPlaceOverPoint₃ p O d) (N : Subgroup (RatFuncAbsGaloisGroup p))
    (hN : IsOpen (N : Set (RatFuncAbsGaloisGroup p))) {r : RatFuncAlgClosure p} {n : ℕ} (hn : 0 < n) (hr : r ^ n = un p d) :
    ∃ (ν : RatFuncAbsGaloisGroup p) (ζ : Qb p), Ine p O ν ∧ IsPrimitiveRoot ζ n ∧ ν r = cst p ζ * r ∧
      ∀ δ : RatFuncAbsGaloisGroup p, Ine p O δ → ∃ i : ℕ, δ⁻¹ * ν ^ i ∈ N ∧ δ r = cst p (ζ ^ i) * r := by
  obtain ⟨V, h1, h2⟩ := exists_place_comap_eq_and_isUnif p hO
  have hk := algebraMap_const_mem_of_over p hO
  have hr0 := in_ne p hn hr
  have hU : (N : Set (RatFuncAbsGaloisGroup p)) ∩ {σ : RatFuncAbsGaloisGroup p | σ r = r} ∈ nhds (1 : RatFuncAbsGaloisGroup p) :=
    (hN.inter (open_eval (F := RatFunc (Qb p)) r fun w => w = r)).mem_nhds ⟨N.one_mem, rfl⟩
  rw [InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois] at hU
  obtain ⟨L, hL⟩ := hU
  have hrL : r ∈ L.toIntermediateField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L.toIntermediateField, IntermediateField.mem_fixedField_iff]
    exact fun σ hσ => (hL hσ).2
  obtain ⟨s, e, hs1, hs2, he1, -, hv, hj, hres, hP2, hP3, hP4⟩ := stabiliser_action_finite_level (k := Qb p) h1 h2 L.toIntermediateField
  rw [← un_eq_algebraMap_ratFunc] at hv
  haveI : NeZero e := ⟨he1.ne'⟩
  obtain ⟨c, hc⟩ : ∃ c : Qb p, IsPrimitiveRoot c e := by
    haveI : NeZero (e : Qb p) := ⟨Nat.cast_ne_zero.2 he1.ne'⟩
    obtain ⟨ζ, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic e (Qb p))
      (Polynomial.degree_cyclotomic_pos e _ he1).ne'
    exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.1 hz⟩
  obtain ⟨ν, hν1, hν2⟩ := hP4 c hc.pow_eq_one
  obtain ⟨j, hjx⟩ := hj r hrL hr0
  have hu0 : O.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs2
  have hu1 : O.valuation s < 1 := by
    by_contra h
    have h' := one_le_pow₀ (n := e) (not_lt.1 h)
    rw [← hv] at h'
    exact absurd hO.2 (not_lt.2 h')
  have hje : j * n = e := by
    apply zpow_right_injective₀ (lt_of_le_of_ne zero_le (Ne.symm hu0)) (ne_of_lt hu1)
    simp only
    rw [zpow_mul, ← hjx, zpow_natCast, ← map_pow, hr, zpow_natCast]
    exact hv
  have hepos : (0 : ℤ) < e := by exact_mod_cast he1
  have hnpos : (0 : ℤ) < n := by exact_mod_cast hn
  have hj0 : 0 < j := by nlinarith
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj0.le
  have hej : e = j * n := by exact_mod_cast hje.symm
  have hsj : s ^ j ≠ 0 := pow_ne_zero _ hs2
  have hv1 : O.valuation (r / s ^ j) = 1 := by
    rw [map_div₀, map_pow, hjx, zpow_natCast, div_self (pow_ne_zero _ hu0)]
  obtain ⟨a, ha0, ha⟩ := hres _ (div_mem hrL (pow_mem hs1 j)) hv1
  have h3 := actsByConstant_mul hk (acts_unit hk hν1 ha0 ha) (actsByConstant_pow hk hν2 j)
  rw [one_mul, div_mul_cancel₀ _ hsj] at h3
  obtain ⟨ζ, -, hζ⟩ := in_root p (s := ν r) hn hr (by rw [← map_pow, hr, galois_apply_un])
  have h4 : ζ = c ^ j := by
    unfold actsByConstant at h3
    rw [hζ, mul_div_cancel_right₀ _ hr0, ← algebraMap_eq_const] at h3
    exact eq_of_congruentToConstant_algebraMap hk h3
  refine ⟨ν, ζ, hν1, h4 ▸ hc.pow he1 hej, hζ, fun δ hδ => ?_⟩
  have hσ : stabilisesValuationRing O δ := hδ
  obtain ⟨b, hb1, hb2⟩ := hP2 δ hσ
  obtain ⟨i, -, hi⟩ := hc.eq_pow_of_pow_eq_one hb1
  have hb0 : b ≠ 0 := by rw [← hi]; exact pow_ne_zero _ (hc.ne_zero he1.ne')
  have hA := acts_npow hk hν1 hs2 hν2 i
  rw [hi] at hA
  have hC := acts_comp hk (stabilisesValuationRing_inv hσ) hs2 (actsByConstant_inv hk hσ hs2 hb0 hb2) hA
  rw [inv_mul_cancel₀ hb0] at hC
  have hνi : stabilisesValuationRing O (ν ^ i) := (valuationRingStabiliser O).pow_mem hν1 i
  have h5 := hL ((IntermediateField.mem_fixingSubgroup_iff _ _).2
    (hP3 _ (stabilisesValuationRing_mul (stabilisesValuationRing_inv hσ) hνi) hC))
  refine ⟨i, h5.1, ?_⟩
  have h6 : δ.symm ((ν ^ i) r) = r := h5.2
  rw [AlgEquiv.symm_apply_eq] at h6
  rw [← h6, in_act_pow p hζ]

end
end AbsoluteGrothendieck.PuncturedLineInertia.In
