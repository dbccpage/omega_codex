import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part47
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part14

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.CurveTowers.W.X Module
open ProPGrothendieck.CurveTowers.A.H (PlacesInDistinctOrbits PlaceCondition l3_ev)
open scoped Pointwise
section
variable {p : ℕ} {X : S.CharPTower p} (p1 : P1) (p2 : P2) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) (V : OpenSubgroup X.F) (hh : constantOfAtMostTwoPoles X V.toSubgroup)
include p1 p2 hp ok hh
theorem exists_place_eq_smul_of_ev_proportional {W W' s s' c} (ps : X.IsParameterAtPlace W s) (ps' : X.IsParameterAtPlace W' s') (H : ∀ m ∈ X.M V, ∀ a, X.HasValueAtPlace₈ W (m / X.d s) a → X.HasValueAtPlace₈ W' (m / X.d s') (c * a)) : ∃ γ ∈ V, W' = γ • W := by
  obtain ⟨μ, mu, du⟩ := (p2 p X V hp ok).1
  by_contra no
  replace no : ∀ γ ∈ V, W' ≠ γ • W := fun γ m e => no ⟨γ, m, e⟩
  obtain ⟨φ, e, po⟩ := exists_pole_cocycle_of_fixed W p1 hp ok (x3_fs V (0 + 1) ps)
  obtain ⟨φ', e', po'⟩ := exists_pole_cocycle_of_fixed W' p1 hp ok (x3_fs V (0 + 1) ps')
  have ds : PlacesInDistinctOrbits X V ![W, W'] := distinct_orbits_vecCons (x3_d1 V ps'.1) (off_orbits_vecCons_iff.2 ⟨fun γ m e => no γ⁻¹ (inv_mem m) (by rw [← e, inv_smul_smul]), ps.1, fun i => i.elim0⟩)
  have A : φ - s⁻¹ ^ (0 + 1) ∈ W := (po.1 W ps.1).1 ⟨1, one_mem _, (one_smul _ _).symm⟩
  have B : φ' ∈ W := (po'.1 W ps.1).2 fun γ m e => no γ⁻¹ (inv_mem m) (by rw [e, inv_smul_smul])
  have A' : φ' - s'⁻¹ ^ (0 + 1) ∈ W' := (po'.1 W' ps'.1).1 ⟨1, one_mem _, (one_smul _ _).symm⟩
  have B' : φ ∈ W' := (po.1 W' ps'.1).2 no
  have i : s⁻¹ * s = 1 := inv_mul_cancel₀ (p5_s0 ps)
  have i' : s'⁻¹ * s' = 1 := inv_mul_cancel₀ (p5_s0 ps')
  have sW : s ∈ W := (W.valuation_le_one_iff _).1 ps.2.2.1.le
  have sW' : s' ∈ W' := (W'.valuation_le_one_iff _).1 ps'.2.2.1.le
  refine (hh.1 W W' s s' (algebraMap X.k X.E (-c) * φ + algebraMap X.k X.E 1 * φ') ps ps' ds (fun γ g => by
      obtain ⟨f1, a1, b1⟩ := du _ _ ps γ g
      obtain ⟨f2, a2, b2⟩ := du _ _ ps' γ g
      have : -c * e γ + 1 * e' γ = 0 := by
        rw [b1 _ _ _ po, b2 _ _ _ po']
        linear_combination -value_at_place_unique ps'.1 (H _ (mu.le ⟨γ, g, rfl⟩) _ (p5_e1 ps (a1 1))) (p5_e1 ps' (a2 1))
      rw [smul_add, smul_mul', smul_mul', smul_algebraMap, smul_algebraMap, po.2 γ g, po'.2 γ g]
      linear_combination (exp := 1) ((map_add _ _ _).trans (congrArg₂ _ (map_mul _ _ _) (map_mul _ _ _))).symm.trans ((congrArg (algebraMap X.k X.E) this).trans (map_zero _)))
    (fun U q => add_mem (mul_mem (place_algebraMap_mem q.1 _) ((po.1 _ q.1).2 fun γ m e => q.2 0 γ m e.symm)) (mul_mem (place_algebraMap_mem q.1 _) ((po'.1 _ q.1).2 fun γ m e => q.2 1 γ m e.symm))) ?_ ?_).elim fun v0 key => ?_
  rotate_right
  · have t := sub_mem (sub_mem (place_algebraMap_mem ps'.1 v0) (mul_mem (place_algebraMap_mem ps'.1 (-c)) B')) A'
    rw [show algebraMap X.k X.E v0 - algebraMap X.k X.E (-c) * φ - (φ' - s'⁻¹ ^ (0 + 1)) = s'⁻¹ by rw [← key, map_one]; ring] at t
    exact inv_notMem_of_valuation_lt_one ps'.2.2.1 (p5_s0 ps') t
  · rw [show (algebraMap X.k X.E (-c) * φ + algebraMap X.k X.E 1 * φ') * s = (algebraMap X.k X.E (-c) * (φ - s⁻¹ ^ (0 + 1)) + algebraMap X.k X.E 1 * φ') * s + algebraMap X.k X.E (-c) by
      linear_combination algebraMap X.k X.E (-c) * i]
    exact add_mem (mul_mem (add_mem (mul_mem (place_algebraMap_mem ps.1 _) A) (mul_mem (place_algebraMap_mem ps.1 _) B)) sW) (place_algebraMap_mem ps.1 _)
  · rw [show (algebraMap X.k X.E (-c) * φ + algebraMap X.k X.E 1 * φ') * s' = (algebraMap X.k X.E (-c) * φ + algebraMap X.k X.E 1 * (φ' - s'⁻¹ ^ (0 + 1))) * s' + algebraMap X.k X.E 1 by
      linear_combination algebraMap X.k X.E 1 * i']
    exact add_mem (mul_mem (add_mem (mul_mem (place_algebraMap_mem ps'.1 _) B') (mul_mem (place_algebraMap_mem ps'.1 _) A')) sW') (place_algebraMap_mem ps'.1 _)
theorem exists_forms_valuation_wronskian_div_pow_four_eq_one {W : ValuationSubring X.E} {s : X.E} (ps : X.IsParameterAtPlace W s) : ∃ m ∈ X.M V, ∃ m' ∈ X.M V, W.valuation (m * wr X m m' / X.d s ^ 4) = 1 := by
  have := Fact.mk hp
  obtain ⟨P, -, -⟩ := p1 p X V hp ok
  obtain ⟨ρ, hL⟩ := p2_loc ps (P W ps.1).2.1
  obtain ⟨K, hK, _, td⟩ := p2_K X V ok
  have sK : s ∈ K := (hK s).2 fun γ _ => ps.2.1 γ trivial
  obtain ⟨m0, m0M, u0⟩ := (p2 p X V hp ok).2.2 W s ps
  have d0 : X.d s ≠ 0 := fun e => by simp [e] at u0
  have hD : ∀ a ∈ K, a ∈ W → X.d a / X.d s ∈ W := fun a aK aW => hL.reg X.d aW ((exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) K td).2 W ⟨s, sK⟩ ρ hL ⟨a, aK⟩).2
  have dK : ∀ a ∈ K, X.d a ∈ K := fun a o => (hK _).2 fun γ u => by rw [← ok.2.2.2.2.2.1, (hK _).1 o γ u]
  have gK : ∀ m ∈ X.M V, m / X.d s ∈ K := fun m ⟨⟨f, ff, e⟩, _⟩ => e ▸ div_mem (div_mem (dK _ ((hK _).2 ff)) ((hK _).2 ff)) (dK _ sK)
  have gW : ∀ m ∈ X.M V, m / X.d s ∈ W := fun m mL => mL.2 W s ps
  have fin : ∀ m ∈ X.M V, ∀ m' ∈ X.M V, ρ (s⁻¹ ^ (0 + 1) * (m / X.d s)) ≠ 0 →
      ρ (s⁻¹ ^ (0 + 1) * (m / X.d s)) * ρ (s⁻¹ ^ (1 + 1) * (m' / X.d s)) - ρ (s⁻¹ ^ (0 + 1) * (m' / X.d s)) * ρ (s⁻¹ ^ (1 + 1) * (m / X.d s)) ≠ 0 → W.valuation (m * wr X m m' / X.d s ^ 4) = 1 := fun m mL m' mL' c0 dt => by
    obtain ⟨a0, a1⟩ := valuation_sub_residue_and_deriv_sub_residue_lt_one hL sK d0 hD (gK m mL) (gW m mL)
    obtain ⟨b0, b1⟩ := valuation_sub_residue_and_deriv_sub_residue_lt_one hL sK d0 hD (gK m' mL') (gW m' mL')
    have w := ps.1
    have := wronskian_mul_div_pow_four X.d (m / X.d s) (m' / X.d s) (X.d s) d0
    rw [div_mul_cancel₀ _ d0, div_mul_cancel₀ _ d0] at this
    rw [wr, this]
    refine x3_u1 w (l3_ev w a0 (l3_ev w (l3_ev w a0 b1).2.1 (l3_ev w (l3_ev w b0 a1).2.1 a0).2.2.1).1).2.1 (mul_ne_zero c0 ?_)
    rwa [← sub_eq_add_neg]
  obtain ⟨m, mL, m', mL', dt⟩ : ∃ m ∈ X.M V, ∃ m' ∈ X.M V,
      ρ (s⁻¹ ^ (0 + 1) * (m / X.d s)) * ρ (s⁻¹ ^ (1 + 1) * (m' / X.d s)) - ρ (s⁻¹ ^ (0 + 1) * (m' / X.d s)) * ρ (s⁻¹ ^ (1 + 1) * (m / X.d s)) ≠ 0 := by
    by_contra no
    replace no : ∀ m ∈ X.M V, ∀ m' ∈ X.M V,
      ρ (s⁻¹ ^ (0 + 1) * (m / X.d s)) * ρ (s⁻¹ ^ (1 + 1) * (m' / X.d s)) - ρ (s⁻¹ ^ (0 + 1) * (m' / X.d s)) * ρ (s⁻¹ ^ (1 + 1) * (m / X.d s)) = 0 := fun m mL m' mL' => by_contra fun c => no ⟨m, mL, m', mL', c⟩
    have m0L : m0 ∈ X.M V := m0M
    obtain ⟨μ, mu, du⟩ := (p2 p X V hp ok).1
    have β0 : ρ (s⁻¹ ^ (0 + 1) * (m0 / X.d s)) ≠ 0 := fun e => by
      have := (valuation_sub_residue_and_deriv_sub_residue_lt_one hL sK d0 hD (gK m0 m0L) (gW m0 m0L)).1
      rw [e, map_zero, sub_zero, u0] at this
      exact lt_irrefl _ this
    replace no := no m0 m0L
    generalize ρ (s⁻¹ ^ (0 + 1) * (m0 / X.d s)) = β at no β0
    generalize ρ (s⁻¹ ^ (1 + 1) * (m0 / X.d s)) = α at no
    obtain ⟨φ, e, po⟩ := exists_pole_cocycle_of_fixed W p1 hp ok (x3_fs V (0 + 1) ps)
    obtain ⟨φ', e', po'⟩ := exists_pole_cocycle_of_fixed W p1 hp ok (x3_fs V (1 + 1) ps)
    have A : φ - s⁻¹ ^ (0 + 1) ∈ W := (po.1 W ps.1).1 ⟨1, one_mem _, (one_smul _ _).symm⟩
    have A' : φ' - s⁻¹ ^ (1 + 1) ∈ W := (po'.1 W ps.1).1 ⟨1, one_mem _, (one_smul _ _).symm⟩
    have i : s⁻¹ * s = 1 := inv_mul_cancel₀ hL.ne
    refine (hh.2 W s (algebraMap X.k X.E (-α) * φ + algebraMap X.k X.E β * φ') ps (fun γ g => by
      obtain ⟨f1, a1, b1⟩ := du _ _ ps γ g
      obtain ⟨f2, a2, b2⟩ := du _ _ ps γ g
      have : -α * e γ + β * e' γ = 0 := by
        rw [b1 _ _ _ po, b2 _ _ _ po']
        rw [← (residue_mul_inv_pow_eq_coeff_zero_and_one hL (a1 2)).1, ← (residue_mul_inv_pow_eq_coeff_zero_and_one hL (a2 2)).2]
        linear_combination no _ (mu.le ⟨γ, g, rfl⟩)
      rw [smul_add, smul_mul', smul_mul', smul_algebraMap, smul_algebraMap, po.2 γ g, po'.2 γ g]
      linear_combination (exp := 1) ((map_add _ _ _).trans (congrArg₂ _ (map_mul _ _ _) (map_mul _ _ _))).symm.trans ((congrArg (algebraMap X.k X.E) this).trans (map_zero _)))
      (fun U q => add_mem (mul_mem (place_algebraMap_mem q.1 _) ((po.1 _ q.1).2 fun γ m e => q.2 0 γ m e.symm)) (mul_mem (place_algebraMap_mem q.1 _) ((po'.1 _ q.1).2 fun γ m e => q.2 0 γ m e.symm))) ?_).elim fun v0 key => ?_
    swap
    · have t := mul_mem (sub_mem (mul_mem (sub_mem (sub_mem (place_algebraMap_mem ps.1 v0) (mul_mem (place_algebraMap_mem ps.1 (-α)) A)) (mul_mem (place_algebraMap_mem ps.1 β) A')) hL.s1) (place_algebraMap_mem ps.1 (-α))) (place_algebraMap_mem ps.1 β⁻¹)
      rw [← key, show ((algebraMap X.k X.E (-α) * φ + algebraMap X.k X.E β * φ' - algebraMap X.k X.E (-α) * (φ - s⁻¹ ^ (0 + 1)) - algebraMap X.k X.E β * (φ' - s⁻¹ ^ (1 + 1))) * s - algebraMap X.k X.E (-α)) * algebraMap X.k X.E β⁻¹
        = s⁻¹ by
          have j : algebraMap X.k X.E β * algebraMap X.k X.E β⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ β0, map_one]
          linear_combination (algebraMap X.k X.E (-α) * algebraMap X.k X.E β⁻¹ + algebraMap X.k X.E β * algebraMap X.k X.E β⁻¹ * s⁻¹) * i + s⁻¹ * j] at t
      exact hL.s0 t
    · change (algebraMap X.k X.E (-α) * φ + algebraMap X.k X.E β * φ') * s ^ 2 ∈ W
      rw [show (algebraMap X.k X.E (-α) * φ + algebraMap X.k X.E β * φ') * s ^ 2 = (algebraMap X.k X.E (-α) * (φ - s⁻¹ ^ (0 + 1)) + algebraMap X.k X.E β * (φ' - s⁻¹ ^ (1 + 1))) * s ^ 2 + algebraMap X.k X.E (-α) * s + algebraMap X.k X.E β by
        linear_combination (algebraMap X.k X.E (-α) * s + algebraMap X.k X.E β * (s⁻¹ * s + 1)) * i]
      exact add_mem (add_mem (mul_mem (add_mem (mul_mem (place_algebraMap_mem ps.1 _) A) (mul_mem (place_algebraMap_mem ps.1 _) A')) (pow_mem hL.s1 2)) (mul_mem (place_algebraMap_mem ps.1 _) hL.s1)) (place_algebraMap_mem ps.1 _)
  by_cases c0 : ρ (s⁻¹ ^ (0 + 1) * (m / X.d s)) = 0
  · refine ⟨m', mL', m, mL, fin m' mL' m mL (fun e => dt (by rw [c0, e]; ring)) fun e => dt (by linear_combination -e)⟩
  · exact ⟨m, mL, m', mL', fin m mL m' mL' c0 dt⟩
theorem exists_place_eq_smul_of_mem_iff_on_form_ratios (R : IntermediateField X.k X.E) (hR : ∀ m ∈ X.M V, ∀ m' ∈ X.M V, m / m' ∈ R) {W W' : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W) (w' : IsPlaceTrivialOnConstants X.k W') (e : ∀ u ∈ R, u ∈ W' ↔ u ∈ W) : ∃ γ ∈ V, W' = γ • W := by
  obtain ⟨P, -, -⟩ := p1 p X V hp ok
  obtain ⟨-, -, un⟩ := p2 p X V hp ok
  obtain ⟨s, ps⟩ := (P W w).1
  obtain ⟨m0, m0M, u0⟩ := un W s ps
  have m00 : m0 ≠ 0 := fun e => by simp [e] at u0
  have d0 : X.d s ≠ 0 := fun e => by simp [e] at u0
  have inW : ∀ m ∈ X.M V, m / m0 ∈ W := fun m mL => by
    rw [← div_div_div_cancel_right₀ d0, ← W.valuation_le_one_iff, map_div₀, u0, div_one]
    exact (W.valuation_le_one_iff _).2 (mL.2 W s ps)
  have lt' : ∀ u ∈ R, W'.valuation u < 1 ↔ W.valuation u < 1 := fun u h => by rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₉, valuation_lt_one_iff_eq_zero_or_inv_notMem₉, e _ (inv_mem h)]
  · obtain ⟨s', ps'⟩ := (P W' w').1
    obtain ⟨m1, m1M, u1⟩ := un W' s' ps'
    have d0' : X.d s' ≠ 0 := fun e => by simp [e] at u1
    have v0 : W'.valuation (m0 / X.d s') = 1 := by
      refine ((W'.valuation_le_one_iff _).2 (m0M.2 W' s' ps')).eq_of_not_lt fun l => ?_
      have := (e _ (hR m1 m1M m0 m0M)).2 (inW m1 m1M)
      rw [← div_div_div_cancel_right₀ d0', ← W'.valuation_le_one_iff, map_div₀, u1, one_div, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (div_ne_zero m00 d0')))] at this
      exact absurd l (not_lt.2 this)
    obtain ⟨a0, h0⟩ := (P W w).2.1 _ (m0M.2 W s ps)
    obtain ⟨a0', h0'⟩ := (P W' w').2.1 _ (m0M.2 W' s' ps')
    have a00 : a0 ≠ 0 := fun z => by
      have := (l3_ev w h0 h0).2.2.2.2.2 z
      rw [u0] at this
      exact lt_irrefl _ this
    refine exists_place_eq_smul_of_ev_proportional p1 p2 hp ok V hh ps ps' (c := a0' / a0) fun m mL a ha => ?_
    obtain ⟨b, hb⟩ := (P W w).2.1 _ (inW m mL)
    have zR := hR m mL m0 m0M
    have e1 : b * a0 = a := value_at_place_unique w (by
      have := (l3_ev w hb h0).2.1
      rwa [div_mul_div_cancel₀ m00] at this) ha
    have hb' : X.HasValueAtPlace₈ W' (m / m0) b := (lt' _ (sub_mem zR (R.algebraMap_mem b))).2 hb
    have := (l3_ev w' hb' h0').2.1
    rw [div_mul_div_cancel₀ m00] at this
    change X.HasValueAtPlace₈ W' (m / X.d s') (a0' / a0 * a)
    rwa [show a0' / a0 * a = b * a0' by rw [← e1]; field_simp]
end
theorem wronskian_unit_and_fixed_mem_adjoin_form_ratios (p1 : S.P1) (p2 : S.P2) (_ : X.X1) : S.ForAllCurvesWithLayer fun _ X V => constantOfAtMostTwoPoles X V.toSubgroup → (∀ W s, X.IsParameterAtPlace W s → ∃ m ∈ X.M V, ∃ m' ∈ X.M V, W.valuation (m * wr X m m' / X.d s ^ 4) = 1) ∧
    ∀ a, X.IsFixedBySubgroup₆ V a → a ∈ IntermediateField.adjoin X.k {z | ∃ m ∈ X.M V, ∃ m' ∈ X.M V, z = m / m'} := by
  refine fun p X V hp ok hh => ⟨fun _ _ => exists_forms_valuation_wronskian_div_pow_four_eq_one p1 p2 hp ok V hh, fun a fa => ?_⟩
  have := Fact.mk hp
  obtain ⟨W, w, -⟩ := exists_place_off_finite_orbits ok (I := Empty) Empty.elim (·.elim)
  obtain ⟨⟨s, ps⟩, ev, -⟩ := (p1 p X V hp ok).1 W w
  obtain ⟨ρ, hL⟩ := p2_loc ps ev
  obtain ⟨K, hK, _, td⟩ := p2_K X V ok
  have sK : s ∈ K := (hK s).2 fun γ _ => ps.2.1 γ trivial
  have mK : ∀ m ∈ X.M V, m ∈ K := fun m ⟨⟨f, ff, e⟩, _⟩ => e ▸ div_mem ((hK _).2 fun γ u => by rw [← ok.2.2.2.2.2.1, ff γ u]) ((hK _).2 ff)
  have hD : ∀ a ∈ K, a ∈ W → X.d a / X.d s ∈ W := fun a aK aW => hL.reg X.d aW ((exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) K td).2 W ⟨s, sK⟩ ρ hL ⟨a, aK⟩).2
  have fi := (p2 p X V hp ok).2.1
  have fg := IntermediateField.fg_adjoin_of_finite (F := X.k) (t := {z | ∃ m ∈ X.M V, ∃ m' ∈ X.M V, z = m / m'}) ((fi.image2 (· / ·) fi).subset fun _ ⟨m, a, m', b, c⟩ => ⟨m, a, m', b, c.symm⟩)
  have le := (IntermediateField.adjoin_le_iff (S := {z | ∃ m ∈ X.M V, ∃ m' ∈ X.M V, z = m / m'}) (T := K)).2 fun _ ⟨m, a, m', b, c⟩ => c ▸ div_mem (mK m a) (mK m' b)
  have hR := fun m a m' b => IntermediateField.subset_adjoin X.k {z | ∃ m ∈ X.M V, ∃ m' ∈ X.M V, z = m / m'} ⟨m, a, m', b, rfl⟩
  generalize IntermediateField.adjoin X.k (_ : Set X.E) = R at *
  obtain ⟨m, b, m', c, u⟩ := exists_forms_valuation_wronskian_div_pow_four_eq_one p1 p2 hp ok V hh ps
  have d0 : X.d s ≠ 0 := fun e => by simp [e] at u
  have m0 : m ≠ 0 := fun e => by simp [e] at u
  have dK : X.d s ∈ K := (hK _).2 fun γ _ => by rw [← ok.2.2.2.2.2.1, ps.2.1 γ trivial]
  have v : W.valuation (m / X.d s) = 1 := ((W.valuation_le_one_iff _).2 (b.2 W s ps)).eq_of_not_lt fun l => by
    have := wronskian_mul_div_pow_four X.d (m / X.d s) (m' / X.d s) (X.d s) d0
    rw [div_mul_cancel₀ _ d0, div_mul_cancel₀ _ d0] at this
    rw [wr, this, mul_comm] at u
    exact (valuation_mul_lt_one_of_mem₈ l (add_mem (mul_mem (b.2 W s ps) (hD _ (div_mem (mK _ c) dK) (c.2 W s ps))) (neg_mem (mul_mem (c.2 W s ps) (hD _ (div_mem (mK _ b) dK) (b.2 W s ps)))))).ne u
  obtain ⟨A, t1⟩ := exists_valuation_sub_const_eq_of_unit_derivative hL sK d0 hD (le (hR m' c m b)) (by rw [← div_div_div_cancel_right₀ d0, ← W.valuation_le_one_iff, map_div₀, v, div_one, W.valuation_le_one_iff]; exact c.2 W s ps) (by
    rw [show X.d (m' / m) / X.d s = m * wr X m m' / X.d s ^ 4 / (m / X.d s) ^ 3 by rw [wr, X.d.leibniz_div]; simp only [smul_eq_mul]; field_simp, map_div₀, u, map_pow, v, one_pow, div_one])
  have tR := sub_mem (hR m' c m b) (R.algebraMap_mem A)
  generalize m' / m - _ = t at t1 tR
  have t0 : t ≠ 0 := fun z => hL.ne (by simpa [z] using t1.symm)
  have : Algebra.Transcendental X.k R := ⟨⟨t, tR⟩, fun z => inv_notMem_of_valuation_lt_one (t1.trans_lt ps.2.2.1) t0 (w.2 _ (z.algHom R.val).inv)⟩
  obtain ⟨g, rm⟩ := exists_submodule_subfield_sub_le_finrank R fg (((trdeg_le_of_injective _ (IntermediateField.inclusion_injective le)).trans_eq td).antisymm (Cardinal.one_le_iff_pos.2 (trdeg_pos _ _))) (place_algebraMap_mem w) tR t0 (t1.trans_lt ps.2.2.1) (boundedPoleOrderFunctions V w s)
    fun n y i j l => ⟨(hK y).1 (le i), by rwa [← W.valuation_le_one_iff, map_mul, map_pow, t1, ← map_pow, ← map_mul, W.valuation_le_one_iff] at j, fun W' w' o => l W' (place_algebraMap_mem w') fun z =>
      (exists_place_eq_smul_of_mem_iff_on_form_ratios p1 p2 hp ok V hh R hR w w' fun y i => SetLike.ext_iff.1 z ⟨y, i⟩).elim fun γ q => o γ q.1 q.2⟩
  obtain ⟨M, i, j, l⟩ := rm (2 + g.toNat)
  obtain ⟨y, o, z⟩ := SetLike.not_le_iff_exists.1 fun o : M ≤ X.k ∙ 1 => by have := (Submodule.finrank_mono o).trans_eq (finrank_span_singleton one_ne_zero); omega
  obtain ⟨q, q1, q0, n, q2⟩ := x3_cl w hL hK td sK R (j y o) (le (j y o)) (i o).2.2 (fun c e => z (Submodule.mem_span_singleton.2 ⟨c, (e.trans (Algebra.algebraMap_eq_smul_one c)).symm⟩)) ((hK a).2 fa)
  exact inv_mul_cancel_left₀ q0 a ▸ mul_mem (inv_mem q1) (x3_fn R _ (x3_T1 w hL) (x3_T2 w) (x3_T3 w hL.s1) rm q2)
end ProPGrothendieck.CurveTowers.W
