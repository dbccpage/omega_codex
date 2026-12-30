import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part19

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Polynomial IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F]

theorem exists_uniform_radii_of_finite_values {u : F} (S : Finset (AbsoluteValue F ℝ)) (hS : ∀ w ∈ S, DiscValueCondition p w u) : ∃ R0 ρ : ℝ, 0 < R0 ∧ R0 < 1 ∧ 0 < ρ ∧
    ρ ≤ 1 ∧ ∀ w ∈ S, NormalizedValueCondition p w ∧ w u ≤ R0 ∧ ∀ c : Qb p, ρ ≤ w (u - algebraMap _ F c) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num, le_rfl, by simp⟩
  | insert a s _ ih =>
    obtain ⟨R0, ρ, h1, h2, h3, h4, h5⟩ := ih fun w hw => hS w (Finset.mem_insert_of_mem hw)
    obtain ⟨ha, r, hn, _, hr, hrc⟩ := hS a (Finset.mem_insert_self a s)
    refine ⟨max R0 (a u), min ρ r, lt_max_of_lt_left h1, max_lt h2 ha, lt_min h3 hr, (min_le_left _ _).trans h4,
      fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨hn, le_max_right _ _, fun c => (min_le_right _ _).trans (hrc c)⟩
    · exact ⟨(h5 w hw).1, (h5 w hw).2.1.trans (le_max_left _ _), fun c => (min_le_left _ _).trans ((h5 w hw).2.2 c)⟩

theorem exists_le_norm_lt_one₂ {R0 : ℝ} (h0 : 0 < R0) (h1 : R0 < 1) : ∃ β : Qb p, R0 ≤ ‖β‖ ∧ ‖β‖ < 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp0 h1
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) (Nat.pos_of_ne_zero hn0)
  have hnorm : ‖β‖ ^ n = (p : ℝ)⁻¹ := by
    rw [← norm_pow, hβ, ← map_natCast (algebraMap ℚ_[p] (Qb p)) p, norm_algebraMap', Padic.norm_p]
  refine ⟨β, ?_, ?_⟩
  · by_contra hc
    have := pow_lt_pow_left₀ (not_le.1 hc) (norm_nonneg _) hn0
    linarith
  · by_contra hc
    have := one_le_pow₀ (not_lt.1 hc) (n := n)
    linarith

theorem aeval_mem_intermediateField₃ {K : IntermediateField (Qb p) F} {x : F} (hx : x ∈ K) (f : (Qb p)[X]) : aeval x f ∈ K :=
  aeval_induction_on_roots f (· ∈ K) (fun _ _ => K.mul_mem) K.algebraMap_mem (fun z _ => K.sub_mem hx (K.algebraMap_mem z))

theorem g6_of (h1 : H1) (h2 : H2) (h3 : H3) : G6 := by
  intro p _ F _ _ u L tu al uL fg S N oz hS
  classical
  obtain ⟨w3, hw3, hU⟩ := h3 p F u L tu al uL fg oz
  obtain ⟨R0, ρ, hR0, hR1, hρ, hρ1, hc⟩ := exists_uniform_radii_of_finite_values (insert w3 S) (fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hw3
    · exact hS w hw)
  obtain ⟨β, hβR, hβ1⟩ := exists_le_norm_lt_one₂ (p := p) hR0 hR1
  have hβp : 0 < ‖β‖ := lt_of_lt_of_le hR0 hβR
  have hβ0 : β ≠ 0 := norm_pos_iff.1 hβp
  have hβF : algebraMap (Qb p) F β ≠ 0 := by simpa using hβ0
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (pow_pos hρ N) hβ1
  have hsm : ‖β‖ ^ (m + 1) < ρ ^ N := lt_of_le_of_lt (pow_le_pow_of_le_one hβp.le hβ1.le (Nat.le_succ m)) hm
  have hR : 0 < ‖β‖⁻¹ := inv_pos.2 hβp
  have hr0 : 0 < ‖β‖ * (‖β‖ ^ (m + 1) / ((‖β‖⁻¹) ^ (N + (m + 1)) * (‖β‖⁻¹) ^ N)) :=
    mul_pos hβp (div_pos (pow_pos hβp _) (mul_pos (pow_pos hR _) (pow_pos hR _)))
  refine ⟨min ρ (‖β‖ * (‖β‖ ^ (m + 1) / ((‖β‖⁻¹) ^ (N + (m + 1)) * (‖β‖⁻¹) ^ N))), fun c => ?_⟩
  obtain ⟨l, hlen, hmem⟩ : ∃ l : List (Qb p), l.length = N ∧ ∀ j, c j / β ∈ l :=
    ⟨List.ofFn (fun j => c j / β), by simp, fun j => (List.mem_ofFn' _ _).2 ⟨j, rfl⟩⟩
  subst hlen
  obtain ⟨α, hα, hfree⟩ := exists_norm_le_one_forall_one_le_norm_sub l
  obtain ⟨x, hxd⟩ : ∃ x : F, x = algebraMap _ F β⁻¹ * u := ⟨_, rfl⟩
  have hux : u = algebraMap _ F β * x := by
    rw [hxd, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hβ0, map_one, one_mul]
  have tx : Transcendental (Qb p) x := fun hx => tu (hux ▸ (isAlgebraic_algebraMap β).mul hx)
  have hxu : x ∈ (Qb p)⟮u⟯ := hxd ▸ mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ u)
  have hsub : ∀ c' : Qb p, u - algebraMap _ F c' = algebraMap _ F β * (x - algebraMap _ F (c' / β)) := fun c' => by
    rw [hux, map_div₀]; field_simp
  have hsub' : ∀ c' : Qb p, x - algebraMap _ F c' = algebraMap _ F β⁻¹ * (u - algebraMap _ F (β * c')) := fun c' => by
    rw [hxd, map_mul, map_inv₀]; field_simp
  have hin : ∀ w ∈ insert w3 S, NormalizedValueCondition p w ∧ w x ≤ 1 ∧ ∀ c' : Qb p, ρ ≤ w (x - algebraMap _ F c') := fun w hw => by
    obtain ⟨hn, hwu, hwr⟩ := hc w hw
    have hi1 : 1 ≤ ‖β‖⁻¹ := ((one_lt_inv₀ hβp).2 hβ1).le
    refine ⟨hn, ?_, fun c' => ?_⟩
    · rw [hxd, map_mul, hn.2, norm_inv, inv_mul_le_iff₀ hβp, mul_one]
      exact hwu.trans hβR
    · rw [hsub', map_mul, hn.2, norm_inv]
      exact (hwr _).trans (le_mul_of_one_le_left (w.nonneg _) hi1)
  have hG0 : normalizedFactorProd x l ≠ 0 := by
    obtain ⟨hn, hwx, hwr⟩ := hin w3 (Finset.mem_insert_self _ _)
    have : ρ ^ l.length ≤ w3 (normalizedFactorProd x l) := pow_le_val_normalizedFactorProd hρ.le l fun z _ => by
      have := div_le_val_normalizedFactor hn hρ hρ1 le_rfl hwx hwr z
      rwa [div_one] at this
    intro h0
    rw [h0, map_zero] at this
    exact absurd this (not_le.2 (pow_pos hρ _))
  obtain ⟨y, hyd⟩ : ∃ y : F, y = algebraMap _ F (β ^ (m + 1)) * (x - algebraMap _ F α) ^ (l.length + (m + 1)) / normalizedFactorProd x l :=
    ⟨_, rfl⟩
  have hy : y * normalizedFactorProd x l = algebraMap _ F (β ^ (m + 1)) * (x - algebraMap _ F α) ^ (l.length + (m + 1)) := by
    rw [hyd, div_mul_cancel₀ _ hG0]
  have hM : 1 ≤ m + 1 := by omega
  have hyu : y ∈ (Qb p)⟮u⟯ := by
    rw [hyd, ← aeval_listPolynomial]
    exact div_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (sub_mem hxu (IntermediateField.algebraMap_mem _ _)) _)) (aeval_mem_intermediateField₃ hxu _)
  have hIw : ∀ w ∈ insert w3 S, DiscValueCondition p w y := fun w hw => by
    obtain ⟨hn, hwx, hwr⟩ := hin w hw
    exact discValueCondition_of_mul_normalizedFactorProd_eq hn hβ0 hα hM hρ hρ1 hwx hwr hsm hy
  have ty : Transcendental (Qb p) y := by
    intro hal
    obtain ⟨c0, hc0⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) y
      (IsAlgClosed.degree_eq_one_of_irreducible (Qb p) (minpoly.irreducible hal.isIntegral))
    obtain ⟨_, r, _, _, hr, hrc⟩ := hIw w3 (Finset.mem_insert_self _ _)
    have := hrc c0
    rw [hc0, sub_self, map_zero] at this
    linarith
  have aly := isAlgebraic_adjoin_of_transcendental₄ tu al ty
  have hOz : HasSingleZeroOn y (Qb p)⟮u⟯ := fun V V' hV hV' hv hv' a ha =>
    mem_iff_mem_on_adjoin_of_same_point tx hV hV' (valuation_sub_lt_one_of_mul_normalizedFactorProd_eq hV hβ0 hM hy hv) (valuation_sub_lt_one_of_mul_normalizedFactorProd_eq hV' hβ0 hM hy hv') a
      ((adjoin_simple_le_iff.2 (hux ▸ mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ x))) ha)
  have hTl : DiscFieldCondition y (Qb p)⟮u⟯ := discFieldCondition_of_hasSingleZeroOn₂ h1 h2 h3 ty aly hyu ⟨{u}, by simp⟩ hOz
  have huL : (Qb p)⟮u⟯ ≤ L := adjoin_simple_le_iff.2 uL
  have hTc : DiscFieldCondition y L := by
    refine h2 p F y L ty aly (huL hyu) fg (Qb p)⟮u⟯ huL w3 {w3} hyu (hIw w3 (Finset.mem_insert_self _ _)) hU ?_ hTl
    intro w' hw'
    rw [Finset.mem_singleton] at hw'
    subst hw'
    refine ⟨(hin w' (Finset.mem_insert_self _ _)).1, fun w'' hw'' => ?_⟩
    rw [Finset.mem_singleton] at hw''
    subst hw''
    exact fun ε hε => ⟨ε, hε, fun a _ h => h⟩
  refine ⟨y, hyu, ty, fun w hw => hIw w (Finset.mem_insert_of_mem hw), hTc, fun w hw => ?_, fun V a hV ha hv => ?_⟩
  · rcases hw with hw | hw
    · obtain ⟨hn, hwu, hwr⟩ := hc w (Finset.mem_insert_of_mem hw)
      exact ⟨hn, hwu.trans hR1.le, lt_min hρ hr0, fun c' => (min_le_left _ _).trans (hwr c')⟩
    · obtain ⟨hwx, hwr⟩ := abs_le_and_le_abs_sub_of_gs hβ0 hβ1 hM hα hfree hy hw
      refine ⟨hw.1, ?_, lt_min hρ hr0, fun c' => (min_le_right _ _).trans ?_⟩
      · rw [hux, map_mul, hw.1.2]
        calc ‖β‖ * w x ≤ ‖β‖ * ‖β‖⁻¹ := mul_le_mul_of_nonneg_left hwx hβp.le
          _ = 1 := mul_inv_cancel₀ hβp.ne'
      · rw [hsub, map_mul, hw.1.2]
        exact mul_le_mul_of_nonneg_left (hwr _) hβp.le
  · obtain ⟨z, hz, hzV, hzl⟩ := exists_point_notMem_of_mul_normalizedFactorProd_eq hV tx hβ0 hβ1 hM hα hfree hy ha hv
    refine ⟨β * z, ?_, ?_, fun j hj => hzl ?_⟩
    · rw [norm_mul]
      calc ‖β‖ * ‖z‖ ≤ ‖β‖ * ‖β‖⁻¹ := mul_le_mul_of_nonneg_left hz hβp.le
        _ = 1 := mul_inv_cancel₀ hβp.ne'
    · rw [hsub, mul_div_cancel_left₀ _ hβ0, map_mul, place_valuation_algebraMap_eq_one₄ hV hβ0, one_mul]
      exact hzV
    · have : z = c j / β := by rw [← hj, mul_div_cancel_left₀ _ hβ0]
      rw [this]
      exact hmem j

theorem t1h_g6 (h1 : H1) (h2 : H2) (h3 : H3) : G6 := g6_of h1 h2 h3

end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
