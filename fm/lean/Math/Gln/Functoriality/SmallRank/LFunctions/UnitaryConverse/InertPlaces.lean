import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Hypotheses
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperedForms.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.KernelNonvanishing
section
open NumberField IsDedekindDomain Filter
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace UnitaryConverseTheorem.UnitaryConverseAssembly
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E]
abbrev placeResidueChar₂ (w : Pl E) : ℕ := ringChar (𝓞 E ⧸ w.asIdeal)
instance mx (w : Pl E) : w.asIdeal.IsMaximal := w.isMaximal
theorem fin_res (w : Pl E) : Finite (𝓞 E ⧸ w.asIdeal) := by
  refine Nat.finite_of_card_ne_zero fun h => ?_
  have := SymplecticTransfer.two_le_residueCard₃ w
  rw [SymplecticTransfer.residueCard_eq_card_quotient₂, h] at this
  norm_num at this
theorem residueChar_prime₂ (w : Pl E) : (placeResidueChar₂ w).Prime := by
  have := fin_res w
  exact CharP.char_is_prime (𝓞 E ⧸ w.asIdeal) (ringChar _)
theorem card_eq (w : Pl E) : ∃ f : ℕ, 0 < f ∧ Nat.card (𝓞 E ⧸ w.asIdeal) = placeResidueChar₂ w ^ f := by
  have := fin_res w
  letI := Ideal.Quotient.field w.asIdeal
  let _ := Fintype.ofFinite (𝓞 E ⧸ w.asIdeal)
  obtain ⟨f, -, h⟩ := FiniteField.card (𝓞 E ⧸ w.asIdeal) (placeResidueChar₂ w)
  exact ⟨f, f.pos, by rw [Nat.card_eq_fintype_card, h]⟩
theorem residueChar_le_qv (w : Pl E) : (placeResidueChar₂ w : ℝ) ≤ SymplecticTransfer.qv w := by
  obtain ⟨f, hf, e⟩ := card_eq w
  rw [SymplecticTransfer.residueCard_eq_card_quotient₂, e, Nat.cast_pow]
  exact le_self_pow₀ (by exact_mod_cast (residueChar_prime₂ w).one_lt.le) hf.ne'
theorem residueChar_mem_asIdeal (w : Pl E) : ((placeResidueChar₂ w : ℕ) : 𝓞 E) ∈ w.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.Nat.cast_ringChar
theorem card_fib (p : ℕ) (F : Finset (Pl E)) : (F.filter fun w => placeResidueChar₂ w = p).card ≤ Module.finrank ℚ E := by
  by_cases hp : p.Prime
  · haveI : Fact p.Prime := ⟨hp⟩
    have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [hp.ne_zero]
    haveI hM : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    refine le_trans ?_ (Ideal.card_primesOverFinset_le_finrank (𝓞 E) ℚ E hne)
    refine Finset.card_le_card_of_injOn (fun w => w.asIdeal) (fun w hw => ?_)
      (fun a _ b _ h => HeightOneSpectrum.ext h)
    have hw' := (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
    rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hne]
    refine ⟨w.isPrime, ⟨hM.eq_of_le (Ideal.comap_ne_top _ w.isPrime.ne_top) ?_⟩⟩
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast, ← hw']
    exact residueChar_mem_asIdeal w
  · refine le_of_eq_of_le (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun w _ h => hp ?_)) (Nat.zero_le _)
    rw [← h]; exact residueChar_prime₂ w
theorem summable_residueChar_rpow_neg {s : ℝ} (hs : 1 < s) : Summable fun w : Pl E => (placeResidueChar₂ w : ℝ) ^ (-s) := by
  have hN : Summable fun n : ℕ => (n : ℝ) ^ (-s) := Real.summable_nat_rpow.2 (by linarith)
  refine summable_of_sum_le (c := Module.finrank ℚ E * ∑' n : ℕ, (n : ℝ) ^ (-s)) (fun w => by positivity)
    fun F => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := placeResidueChar₂) (t := F.image placeResidueChar₂) (fun w hw => Finset.mem_image_of_mem _ hw)]
  calc ∑ n ∈ F.image placeResidueChar₂, ∑ w ∈ F with placeResidueChar₂ w = n, (placeResidueChar₂ w : ℝ) ^ (-s)
        = ∑ n ∈ F.image placeResidueChar₂, ((F.filter fun w => placeResidueChar₂ w = n).card : ℝ) * (n : ℝ) ^ (-s) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2], Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ F.image placeResidueChar₂, (Module.finrank ℚ E : ℝ) * (n : ℝ) ^ (-s) :=
        Finset.sum_le_sum fun n _ => by
          have : (0 : ℝ) ≤ (n : ℝ) ^ (-s) := by positivity
          gcongr; exact_mod_cast card_fib n F
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        gcongr
        exact hN.sum_le_tsum _ fun _ _ => by positivity
variable [IsCMField E]
theorem sq_residueChar_le_residueCard_of_conj_fixed (hU : UnitaryLift.Unr E) (w : Pl E) (hw : UnitaryLift.cP w = w) : (placeResidueChar₂ w : ℝ) ^ 2 ≤ SymplecticTransfer.qv w := by
  obtain ⟨f, hf, e⟩ := card_eq w
  have p1 := (residueChar_prime₂ w).one_lt
  rcases Nat.lt_or_ge f 2 with h | h
  · exfalso
    obtain rfl : f = 1 := by omega
    rw [pow_one] at e
    haveI : Fact (placeResidueChar₂ w).Prime := ⟨residueChar_prime₂ w⟩
    letI := Ideal.Quotient.field w.asIdeal
    have := fin_res w
    obtain ⟨b, hb⟩ := hU w hw
    have inj : Function.Injective (ZMod.castHom (dvd_refl (placeResidueChar₂ w)) (𝓞 E ⧸ w.asIdeal)) :=
      (ZMod.castHom _ _).injective
    have bij := inj.bijective_of_nat_card_le (by rw [e, Nat.card_zmod])
    obtain ⟨m, hm⟩ := bij.2 (Ideal.Quotient.mk w.asIdeal b)
    have hi : b - (m.val : 𝓞 E) ∈ w.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hm, map_natCast, ZMod.castHom_apply, ZMod.natCast_val, sub_self]
    set i := b - (m.val : 𝓞 E)
    have h1 : w.valuation E (algebraMap (𝓞 E) E i) < 1 := (HeightOneSpectrum.valuation_lt_one_iff_mem w i).2 hi
    have h2 : w.valuation E (star (algebraMap (𝓞 E) E i)) < 1 := by
      have := AutomorphyLiftingStatement.val_cPl w (algebraMap (𝓞 E) E i)
      rw [show AutomorphyLiftingStatement.conjPlace E w = w from hw] at this
      exact (this.trans_lt h1 : _)
    have eb : star (b : E) - (b : E) = star (algebraMap (𝓞 E) E i) - algebraMap (𝓞 E) E i := by
      simp only [i, map_sub, map_natCast, star_sub, star_natCast, RingOfIntegers.coe_eq_algebraMap]
      ring
    rw [eb] at hb
    exact absurd hb (ne_of_lt ((Valuation.map_sub _ _ _).trans_lt (max_lt h2 h1)))
  · rw [SymplecticTransfer.residueCard_eq_card_quotient₂, e, Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast p1.le) h
end UnitaryConverseTheorem.UnitaryConverseAssembly
end
end
section
open NumberField IsDedekindDomain Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.UnitaryConverseAssembly
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne yV zc Datum RealSubfieldPlacesOutside ZZ)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open Classical in
theorem mem_orb {v : V E} (w : Ov v) : v.1 = {w.1, cP w.1} := by
  obtain ⟨u, hu⟩ := v.2
  obtain ⟨x, hx⟩ := w
  simp only
  rw [hu] at hx ⊢
  rcases Finset.mem_insert.1 hx with h | h
  · rw [h]
  · rw [Finset.mem_singleton.1 h]
    simp only [UnitaryLift.cP, AutomorphyLiftingStatement.cPl_cPl]
    exact Finset.pair_comm _ _
open Classical in
theorem qv_eq_qE_of_over {v : V E} (w : Ov v) : SymplecticTransfer.qv w.1 = residueCardAbove v := by
  have h0 : (chosenPlaceAbove₂ v).1 ∈ ({w.1, cP w.1} : Finset _) := mem_orb w ▸ (chosenPlaceAbove₂ v).2
  unfold residueCardAbove
  rcases Finset.mem_insert.1 h0 with h | h
  · rw [h]
  · rw [Finset.mem_singleton.1 h, UnitaryConverseTheorem.qv_conjPlace₂]
open Classical in
theorem conj_chosenPlaceAbove_of_not_split {v : V E} (hv : ¬ Split v) : cP (chosenPlaceAbove₂ v).1 = (chosenPlaceAbove₂ v).1 := by
  simp only [Split, not_forall, not_not] at hv
  obtain ⟨w, hw⟩ := hv
  have h0 : (chosenPlaceAbove₂ v).1 ∈ ({w.1, cP w.1} : Finset _) := mem_orb w ▸ (chosenPlaceAbove₂ v).2
  rcases Finset.mem_insert.1 h0 with h | h
  · rw [h, hw]
  · rw [Finset.mem_singleton.1 h, hw, hw]
theorem chosenPlaceAbove_injective {S : Finset (Pl E)} : Function.Injective fun v : RealSubfieldPlacesOutside S => (chosenPlaceAbove₂ v.1).1 := fun v v' h => by
  refine Subtype.ext (Subtype.ext ?_)
  rw [mem_orb (chosenPlaceAbove₂ v.1), mem_orb (chosenPlaceAbove₂ v'.1)]
  simp only at h
  rw [h]
theorem one_le_residueCardAbove (v : V E) : 1 ≤ residueCardAbove v := (SymplecticTransfer.one_lt_residueCard₇ _).le
theorem fac_near {x : ℂ} {ε : ℝ} (hx : ‖x‖ ≤ ε) (hε : ε ≤ 1 / 2) : 1 - x ≠ 0 ∧ ‖(1 - x)⁻¹ - 1‖ ≤ 2 * ε := by
  have l : 1 / 2 ≤ ‖1 - x‖ := by
    have := norm_sub_norm_le 1 x
    rw [norm_one] at this
    linarith
  have ne : 1 - x ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨ne, ?_⟩
  have : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp; ring
  rw [this, norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg x]
theorem prod_near {ι : Type} (s : Finset ι) (x : ι → ℂ) {ε : ℝ} (hx : ∀ i ∈ s, ‖x i‖ ≤ ε) (h0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 2) : ∏ i ∈ s, (1 - x i) ≠ 0 ∧ ‖(∏ i ∈ s, (1 - x i))⁻¹ - 1‖ ≤ ((1 + 2) ^ s.card - 1) * ε := by
  refine ⟨Finset.prod_ne_zero_iff.2 fun i hi => (fac_near (hx i hi) hε).1, ?_⟩
  rw [← Finset.prod_inv_distrib]
  exact SymplecticTransfer.LF.near_prod s _ zero_le_two h0 (by linarith) fun i hi => (fac_near (hx i hi) hε).2
theorem norm_mul_sub_one_le_of_norm_sub_one_le {a b : ℂ} {C ε : ℝ} (hC : 0 ≤ C) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (ha : ‖a - 1‖ ≤ C * ε)
    (hb : ‖b - 1‖ ≤ C * ε) : ‖a * b - 1‖ ≤ ((1 + C) ^ 2 - 1) * ε := by
  have := SymplecticTransfer.LF.near_prod Finset.univ ![a, b] hC h0 h1 (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.prod_univ_two] using this
theorem norm_inv_prod_prod_one_sub_sub_one_le (t : Fin n → Finset (Fin n)) (x : Fin n → Fin n → ℂ) {ε : ℝ} (hx : ∀ i j, ‖x i j‖ ≤ ε)
    (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) : ∏ i, ∏ j ∈ t i, (1 - x i j) ≠ 0 ∧
      ‖(∏ i, ∏ j ∈ t i, (1 - x i j))⁻¹ - 1‖ ≤ ((1 + 3 ^ n) ^ n - 1) * ε := by
  refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => (prod_near _ _ (fun j _ => hx i j) h0 hε).1, ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine (SymplecticTransfer.LF.near_prod (C := 3 ^ n) _ _ (by positivity) h0 (by linarith) fun i _ => ?_).trans (le_of_eq (by rw [Finset.card_univ, Fintype.card_fin]))
  refine (prod_near _ _ (fun j _ => hx i j) h0 hε).2.trans ?_
  have : (3 : ℝ) ^ (t i).card ≤ 3 ^ n :=
    pow_le_pow_right₀ (by norm_num) ((Finset.card_le_univ _).trans (by simp))
  refine mul_le_mul_of_nonneg_right ?_ h0
  norm_num
  linarith
def RankBoundConstant (n : ℕ) : ℝ := (1 + ((1 + 3 ^ n) ^ n + 3 ^ n)) ^ 2
theorem Kc_nonneg₂ (n : ℕ) : 0 ≤ RankBoundConstant n := by unfold RankBoundConstant; positivity
theorem iAs_near (hU : UnitaryLift.Unr E) {v : V E} {y : Ov v → Fin n → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hy : ∀ w i, ‖y w i‖ ≤ residueCardAbove v ^ (-a)) :
    invAsaiLValueAtOne y ≠ 0 ∧ ‖(invAsaiLValueAtOne y)⁻¹ - 1‖ ≤ RankBoundConstant n * (placeResidueChar₂ (chosenPlaceAbove₂ v).1 : ℝ) ^ (-(1 + 2 * a)) := by
  have p2 : (2 : ℝ) ≤ ((placeResidueChar₂ (chosenPlaceAbove₂ v).1 : ℕ) : ℝ) := by exact_mod_cast (residueChar_prime₂ (chosenPlaceAbove₂ v).1).two_le
  have pq : ((placeResidueChar₂ (chosenPlaceAbove₂ v).1 : ℕ) : ℝ) ≤ residueCardAbove v := residueChar_le_qv (chosenPlaceAbove₂ v).1
  have pp' : ∀ _ : ¬ Split v, ((placeResidueChar₂ (chosenPlaceAbove₂ v).1 : ℕ) : ℝ) ^ 2 ≤ residueCardAbove v := fun hv => sq_residueChar_le_residueCard_of_conj_fixed hU (chosenPlaceAbove₂ v).1 (conj_chosenPlaceAbove_of_not_split hv)
  set p : ℝ := ((placeResidueChar₂ (chosenPlaceAbove₂ v).1 : ℕ) : ℝ)
  set q := residueCardAbove v
  have q1 : 1 ≤ q := one_le_residueCardAbove v
  have q0 : 0 < q := by linarith
  set ε := p ^ (-(1 + 2 * a))
  have e0 : 0 ≤ ε := by positivity
  have eε : ε = (p ^ (1 + 2 * a))⁻¹ := Real.rpow_neg (by linarith) _
  have e1 : ε ≤ 1 / 2 := by
    calc ε ≤ p ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = p⁻¹ := Real.rpow_neg_one p
      _ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos p2
  have b1 : q ^ (-(1 + 2 * a)) ≤ ε := by
    rw [Real.rpow_neg q0.le, eε]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by linarith) pq (by linarith))
  have yy : ∀ w w' i j, ‖y w i * y w' j / (q : ℂ)‖ ≤ q ^ (-(1 + 2 * a)) := fun w w' i j => by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg q0.le, div_le_iff₀ q0]
    calc ‖y w i‖ * ‖y w' j‖ ≤ q ^ (-a) * q ^ (-a) :=
          mul_le_mul (hy w i) (hy w' j) (norm_nonneg _) (by positivity)
      _ = q ^ (-(1 + 2 * a)) * q := by
        rw [← Real.rpow_add q0, ← Real.rpow_add_one q0.ne']; congr 1; ring
  have C0 : (0 : ℝ) ≤ (1 + 3 ^ n) ^ n := by positivity
  have C1 : (0 : ℝ) ≤ 3 ^ n := by positivity
  by_cases hv : Split v
  · simp only [invAsaiLValueAtOne, if_pos hv]
    obtain ⟨h1, h2⟩ := norm_inv_prod_prod_one_sub_sub_one_le (fun _ => Finset.univ) (fun i j => y (chosenPlaceAbove₂ v) i * y (cO (chosenPlaceAbove₂ v)) j / q)
      (fun i j => (yy _ _ i j).trans b1) e0 e1
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ?_ e0)⟩
    unfold RankBoundConstant
    nlinarith
  · simp only [invAsaiLValueAtOne, if_neg hv]
    have pp : p ^ 2 ≤ q := pp' hv
    have b2 : q ^ (-(1 / 2 + a)) ≤ ε := by
      rw [Real.rpow_neg q0.le, eε]
      refine inv_anti₀ (by positivity) ?_
      calc p ^ (1 + 2 * a) = (p ^ 2) ^ (1 / 2 + a) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
        _ ≤ q ^ (1 / 2 + a) := Real.rpow_le_rpow (by positivity) pp (by linarith)
    have b3 : q ^ (-(1 + 2 * a)) ≤ q ^ (-(1 / 2 + a)) := Real.rpow_le_rpow_of_exponent_le q1 (by linarith)
    have y1 : ∀ i, ‖y (chosenPlaceAbove₂ v) i * (q : ℂ) ^ (-1 / 2 : ℂ)‖ ≤ ε := fun i => by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0]
      refine le_trans ?_ b2
      calc _ ≤ q ^ (-a) * q ^ ((-1 / 2 : ℂ).re) := mul_le_mul_of_nonneg_right (hy _ i) (by positivity)
        _ = _ := by
          rw [← Real.rpow_add q0]; congr 1; norm_num; try ring
    obtain ⟨a1, a2⟩ := prod_near Finset.univ (fun i => y (chosenPlaceAbove₂ v) i * (q : ℂ) ^ (-1 / 2 : ℂ))
      (fun i _ => y1 i) e0 e1
    obtain ⟨c1, c2⟩ := norm_inv_prod_prod_one_sub_sub_one_le (fun i => Finset.Ioi i) (fun i j => y (chosenPlaceAbove₂ v) i * y (chosenPlaceAbove₂ v) j / q)
      (fun i j => ((yy _ _ i j).trans b3).trans b2) e0 e1
    refine ⟨mul_ne_zero a1 c1, ?_⟩
    rw [mul_inv]
    refine (norm_mul_sub_one_le_of_norm_sub_one_le (C := (1 + 3 ^ n) ^ n + 3 ^ n) (by positivity) e0 (by linarith)
      (a2.trans (mul_le_mul_of_nonneg_right ?_ e0)) (c2.trans (mul_le_mul_of_nonneg_right ?_ e0))).trans
      (mul_le_mul_of_nonneg_right ?_ e0)
    · rw [Finset.card_univ, Fintype.card_fin]; norm_num; linarith
    · linarith
    · unfold RankBoundConstant; linarith
end UnitaryConverseTheorem.UnitaryConverseAssembly
end
end
section
open NumberField IsDedekindDomain Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.UnitaryConverseAssembly
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne yV zc Datum RealSubfieldPlacesOutside ZZ)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {S : Finset (Pl E)}
theorem iAs_diff {v : V E} {y : ℂ → Ov v → Fin n → ℂ} (h : ∀ w i, Differentiable ℂ fun s => y s w i) :
    Differentiable ℂ fun s => invAsaiLValueAtOne (y s) := by
  by_cases hv : Split v
  · simp only [invAsaiLValueAtOne, if_pos hv]
    exact Differentiable.fun_finsetProd fun i _ => Differentiable.fun_finsetProd fun j _ =>
      (((h _ i).mul (h _ j)).div_const _).const_sub 1
  · simp only [invAsaiLValueAtOne, if_neg hv]
    exact (Differentiable.fun_finsetProd fun i _ => ((h _ i).mul_const _).const_sub 1).mul
      (Differentiable.fun_finsetProd fun i _ => Differentiable.fun_finsetProd fun j _ =>
        (((h _ i).mul (h _ j)).div_const _).const_sub 1)
theorem norm_twistedParameter_eq_rpow_neg_re {φ : Datum S n 0} {v : RealSubfieldPlacesOutside S} {χ : ZZ (φ.F v)} (hχ : ∀ j, ‖χ j‖ = 1) (s : ℂ) (w : Ov v.1)
    (i : Fin n) : ‖yV (φ.F v) χ (fun j => φ.Z v j + s) w i‖ = residueCardAbove v.1 ^ (-s.re) := by
  have h := SymplecticTransfer.LF.norm_y (𝔣 := φ.F v w) (χ := zc χ w) (fun k => hχ ⟨w, k⟩) (zc (fun j => φ.Z v j + s) w) i
  unfold yV
  rw [h, qv_eq_qE_of_over]
  have := φ.bd (v.pf w) ((φ.F v w).β.blk i)
  have e : (φ.z (v.pf w) ((φ.F v w).β.blk i)).re = 0 := abs_nonpos_iff.1 this
  simp only [zc, UnitaryLift.Datum.Z, Complex.add_re, e, zero_add]
theorem asL (hU : UnitaryLift.Unr E) (φ : Datum S n 0) {T : Finset (RealSubfieldPlacesOutside S)} {ℓ : RealSubfieldPlacesOutside S → ℂ → ℂ} (h1 : ∀ v ∈ T, ℓ v = 1)
    {χ : ∀ v : RealSubfieldPlacesOutside S, ZZ (φ.F v)}
    (h2 : ∀ v ∉ T, (∀ j, ‖χ v j‖ = 1) ∧ ℓ v = fun s => (invAsaiLValueAtOne (yV (φ.F v) (χ v) fun j => φ.Z v j + s))⁻¹) :
    DifferentiableOn ℂ (fun s => ∏' v, ℓ v s) {s | 0 < s.re} ∧ (∀ s : ℂ, 0 < s.re → ∏' v, ℓ v s ≠ 0) ∧
    (∀ a > 0, ∃ K : ℝ, ∀ s : ℂ, a ≤ s.re → ‖∏' v, ℓ v s‖ ≤ K) := by
  have nr : ∀ a : ℝ, 0 ≤ a → ∀ v ∉ T, ∀ s : ℂ, a ≤ s.re → _ := fun a ha v hv s hs =>
    iAs_near hU ha (y := yV (φ.F v) (χ v) fun j => φ.Z v j + s) fun w i => by
      rw [norm_twistedParameter_eq_rpow_neg_re (h2 v hv).1]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_residueCardAbove _) (by linarith)
  have bd : ∀ a : ℝ, 0 ≤ a → ∀ v (s : ℂ), a ≤ s.re → ℓ v s ≠ 0 ∧
      ‖ℓ v s - 1‖ ≤ RankBoundConstant n * ((placeResidueChar₂ (chosenPlaceAbove₂ v.1).1 : ℕ) : ℝ) ^ (-(1 + 2 * a)) := fun a ha v s hs => by
    by_cases hv : v ∈ T
    · rw [h1 v hv]
      exact ⟨one_ne_zero, by
        simp only [Pi.one_apply, sub_self, norm_zero]; exact mul_nonneg (Kc_nonneg₂ n) (by positivity)⟩
    · rw [(h2 v hv).2]; exact ⟨inv_ne_zero (nr a ha v hv s hs).1, (nr a ha v hv s hs).2⟩
  have df : ∀ v, DifferentiableOn ℂ (ℓ v) {s | 0 < s.re} := fun v => by
    by_cases hv : v ∈ T
    · rw [h1 v hv]; exact differentiableOn_const 1
    · rw [(h2 v hv).2]
      exact (iAs_diff fun w i => SymplecticTransfer.LF.y_diff (zc (χ v) w) (zc (φ.Z v) w) i).differentiableOn.inv
        fun s hs => (nr 0 le_rfl v hv s (le_of_lt hs)).1
  have sm : ∀ a : ℝ, 0 < a → Summable fun v : RealSubfieldPlacesOutside S =>
      RankBoundConstant n * ((placeResidueChar₂ (chosenPlaceAbove₂ v.1).1 : ℕ) : ℝ) ^ (-(1 + 2 * a)) := fun a ha =>
    ((summable_residueChar_rpow_neg (E := E) (s := 1 + 2 * a) (by linarith)).comp_injective chosenPlaceAbove_injective).mul_left _
  refine ⟨fun s hs => ?_, fun s hs => (SymplecticTransfer.AbstractUnfolding.hasProd_inv (sm _ hs) (fun v => (bd _ hs.le v s le_rfl).2)
    fun v => (bd _ hs.le v s le_rfl).1).2.1, fun a ha => ?_⟩
  · have hs : 0 < s.re := hs
    have o : IsOpen {t : ℂ | s.re / 2 < t.re} := isOpen_lt continuous_const Complex.continuous_re
    have d' : ∀ v, DifferentiableOn ℂ (ℓ v) {t : ℂ | s.re / 2 < t.re} := fun v =>
      (df v).mono fun t ht => (half_pos hs).trans ht
    have := Summable.hasProdLocallyUniformlyOn_one_add (f := fun v t => ℓ v t - 1) o (sm _ (half_pos hs))
      (.of_forall fun v t ht => (bd _ (half_pos hs).le v t ht.le).2)
      fun v => (d' v).continuousOn.sub continuousOn_const
    simp only [add_sub_cancel] at this
    exact ((TendstoLocallyUniformlyOn.differentiableOn this (.of_forall fun S =>
      DifferentiableOn.fun_finsetProd fun v _ => d' v) o).differentiableAt
      (o.mem_nhds (half_lt_self hs))).differentiableWithinAt
  · refine ⟨Real.exp (∑' v : RealSubfieldPlacesOutside S, RankBoundConstant n * ((placeResidueChar₂ (chosenPlaceAbove₂ v.1).1 : ℕ) : ℝ) ^ (-(1 + 2 * a))), fun s hs => ?_⟩
    have b := fun v => bd a ha.le v s hs
    refine le_of_tendsto' (Tendsto.norm (SymplecticTransfer.AbstractUnfolding.hasProd_inv (sm a ha) (fun v => (b v).2)
      fun v => (b v).1).1.hasProd) fun F => ?_
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun v => Real.exp (RankBoundConstant n * ((placeResidueChar₂ (chosenPlaceAbove₂ v.1).1 : ℕ) : ℝ) ^ (-(1 + 2 * a))))
      (fun _ _ => norm_nonneg _) fun v _ => ?_).trans ?_
    · have := norm_add_le (ℓ v s - 1) 1
      simp only [sub_add_cancel, norm_one] at this
      linarith [(b v).2, Real.add_one_le_exp (RankBoundConstant n * ((placeResidueChar₂ (chosenPlaceAbove₂ v.1).1 : ℕ) : ℝ) ^ (-(1 + 2 * a)))]
    · rw [← Real.exp_sum]
      exact Real.exp_le_exp.2 ((sm a ha).sum_le_tsum _ fun v _ => (norm_nonneg _).trans (b v).2)
end UnitaryConverseTheorem.UnitaryConverseAssembly
end
end
section
open NumberField IsDedekindDomain Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.UnitaryConverseAssembly
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne yV zc Datum RealSubfieldPlacesOutside ZZ)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ : ℝ} {ψ : UnitaryLift.UnramifiedTraceCharacter E} {m : UnitaryLift.BorelRadicalQuotientMeasure E n} {σ0 : UnitaryLift.Sigma0 ψ n κ}
theorem core (hU : UnitaryLift.Unr E) (φ : Datum σ0.S n 0) (pk : UnitaryLift.LocalPack m σ0 φ) {χ : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v)}
    (h2 : ∀ v ∉ pk.T, (∀ j, ‖χ v j‖ = 1) ∧
      pk.ℓA v = fun s => (invAsaiLValueAtOne (yV (φ.F v) (χ v) fun j => φ.Z v j + s))⁻¹)
    {s0 ς : ℝ} (hς : s0 < ς)
    (k : RealSubfieldPlacesOutside σ0.S → ℕ) (r : RealSubfieldPlacesOutside σ0.S → ℂ → ℂ) (dr : ∀ v, Differentiable ℂ (r v)) (r0 : ∀ v, r v s0 ≠ 0)
    (er : ∀ v s, pk.p v s = (s - s0) ^ k v * r v s)
    (hfreq : s0 = 0 → ∀ δ > (0 : ℝ), ∃ᶠ x : ℝ in 𝓝[>] 0, x ≤ δ * ‖(fun s => ∏' v, pk.ℓA v s) x‖)
    {P : LocalFunctionSpaces σ0.S n} {𝒢 : SemilocalUnitaryGroup σ0.S n} {b0 b1 κ' : ℝ}
    (hN : ∀ Q L : ℂ → ℂ, Differentiable ℂ Q → Q s0 ≠ 0 → CellEstimates.ExpPolynomialsAndLatticeHeights.Rapid Q 0 ς →
      DifferentiableOn ℂ L {s | 0 < s.re} → (∀ s : ℂ, 0 < s.re → L s ≠ 0) →
      (∀ a > 0, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → ‖L s‖ ≤ C) →
      (s0 = 0 → ∀ δ > (0 : ℝ), ∃ᶠ x : ℝ in 𝓝[>] 0, x ≤ δ * ‖L x‖) →
      IsEmpty (KernelIdentityFamily P 𝒢 b0 b1 ς κ' (CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s => (s - s0)⁻¹ * Q s * L s)))
    (hne : Nonempty (KernelIdentityFamily P 𝒢 b0 b1 ς κ' (CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s =>
      h0 s0 (∑ v ∈ pk.T, k v + 1) s * (∏ v ∈ pk.T, pk.p v s) * ∏' v, pk.ℓA v s))) : False := by
  obtain ⟨L1, L2, L3⟩ := asL hU φ pk.hA.1 h2
  have lp := fun v : RealSubfieldPlacesOutside σ0.S => LocalFactorsTheory.laurentEntire _ _ (SymplecticTransfer.one_lt_residueCard₇ _) (pk.hp v).1
  have ep : ∀ s, ∏ v ∈ pk.T, pk.p v s = (s - s0) ^ (∑ v ∈ pk.T, k v) * ∏ v ∈ pk.T, r v s := fun s => by
    simp only [er, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have dR : Differentiable ℂ fun s => ∏ v ∈ pk.T, r v s := Differentiable.fun_finsetProd fun v _ => dr v
  have bp : LocalFactorsTheory.BddStrips fun s => ∏ v ∈ pk.T, pk.p v s := fun x y => by
    choose B hB using fun v => (lp v).2.2 x y
    exact ⟨∏ v ∈ pk.T, B v, fun s h1 h2 => by
      rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hB v s h1 h2⟩
  have rQ : CellEstimates.ExpPolynomialsAndLatticeHeights.Rapid (fun s => Complex.exp (s ^ 2) * ∏ v ∈ pk.T, r v s) 0 ς := by
    have := TemperedForms.rapid_P bp dR.continuous ep one_pos ς
    simpa only [Complex.ofReal_one, Complex.one_cpow, mul_one] using this
  have hE := hN (fun s => Complex.exp (s ^ 2) * ∏ v ∈ pk.T, r v s) (fun s => ∏' v, pk.ℓA v s)
    ((by fun_prop : Differentiable ℂ fun s : ℂ => Complex.exp (s ^ 2)).mul dR)
    (mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.2 fun v _ => r0 v)) rQ L1 L2 L3 hfreq
  have e : (CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s => h0 s0 (∑ v ∈ pk.T, k v + 1) s * (∏ v ∈ pk.T, pk.p v s) * ∏' v, pk.ℓA v s) =
      CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s => (s - s0)⁻¹ * (Complex.exp (s ^ 2) * ∏ v ∈ pk.T, r v s) * ∏' v, pk.ℓA v s := by
    funext u
    unfold CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral
    congr 2
    funext y
    have ne : ((ς : ℂ) + y * Complex.I) - s0 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith
    congr 1
    generalize ((ς : ℂ) + y * Complex.I) = s at ne ⊢
    simp only [UnitaryConverseTheorem.h0, ep, pow_succ]
    field_simp
  rw [e] at hne
  exact hE.false hne.some
end UnitaryConverseTheorem.UnitaryConverseAssembly
end
end
section
open NumberField IsDedekindDomain Filter Topology MeasureTheory Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.UnitaryConverseAssembly
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne yV zc Datum RealSubfieldPlacesOutside ZZ)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ : ℝ} {ψ : UnitaryLift.UnramifiedTraceCharacter E} {m : UnitaryLift.BorelRadicalQuotientMeasure E n} {σ0 : UnitaryLift.Sigma0 ψ n κ}
open Classical in
theorem card_S (σ0 : UnitaryLift.Sigma0 ψ n κ) : σ0.S.card = 2 * σ0.S1.card := by
  unfold UnitaryLift.Sigma0.S
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective, two_mul]
  · intro a b h
    have := congrArg cP h
    simpa [AutomorphyLiftingStatement.cPl_cPl] using this
  · refine Finset.disjoint_left.2 fun a ha hb => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
    exact σ0.sp w hw ha
theorem summable_residueCardAbove_rpow_neg_three_halves {S : Finset (Pl E)} : Summable fun v : RealSubfieldPlacesOutside S => residueCardAbove v.1 ^ (-3 / 2 : ℝ) :=
  ((SymplecticTransfer.summable_residueCard_rpow_neg₂ (F := E) (σ := 3 / 2) (by norm_num)).comp_injective chosenPlaceAbove_injective).congr fun v => by
    simp only [Function.comp, UnitaryLift.residueCardAbove]; norm_num
theorem kne {b0 : ℝ} (φ : Datum σ0.S n b0) (pk : UnitaryLift.LocalPack m σ0 φ) {ς : ℝ} (hς : b0 + 1 < ς) :
    ∃ u, 0 < u ∧ CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς (fun s => h0 0 0 s * (∏ v ∈ pk.T, pk.p v s) * ∏' v, pk.ℓA v s) u ≠ 0 := by
  obtain ⟨-, h1, C, h2⟩ := pk.hA
  have hre : ∀ τ : ℝ, b0 + 1 < ((1 : ℤ) : ℝ) * (ς + τ * I : ℂ).re := fun τ => by simpa using hς
  obtain ⟨c1, c2, c3⟩ := SymplecticTransfer.HeightCountXiIntegral.tprod_continuous_ne_zero_norm_le (summable_residueCardAbove_rpow_neg_three_halves.mul_left C)
    (l := fun v (τ : ℝ) => pk.ℓA v (ς + τ * I))
    (fun v => (h1 v).continuousOn.comp_continuous (by fun_prop) hre)
    (fun v τ => (h2 v _ (hre τ)).2) fun v τ => (h2 v _ (hre τ)).1
  have hp := fun v : RealSubfieldPlacesOutside σ0.S => LocalFactorsTheory.laurentEntire _ _ (SymplecticTransfer.one_lt_residueCard₇ _) (pk.hp v).1
  choose B hB using fun v => (hp v).2.2 ς ς
  have cp : Continuous fun τ : ℝ => ∏ v ∈ pk.T, pk.p v (ς + τ * I) :=
    continuous_finsetProd _ fun v _ => (hp v).1.continuous.comp (by fun_prop)
  have cg : Continuous fun τ : ℝ => cexp ((ς + τ * I) ^ 2) * (∏ v ∈ pk.T, pk.p v (ς + τ * I)) *
      ∏' v, pk.ℓA v (ς + τ * I) := (Continuous.mul (by fun_prop) cp).mul c1
  have gi : Integrable fun τ : ℝ => cexp ((ς + τ * I) ^ 2) * (∏ v ∈ pk.T, pk.p v (ς + τ * I)) *
      ∏' v, pk.ℓA v (ς + τ * I) := by
    have i0 : Integrable fun τ : ℝ => cexp ((ς + τ * I) ^ 2) := by
      refine Integrable.mono' ((integrable_exp_neg_mul_sq one_pos).const_mul (Real.exp (ς ^ 2)))
        (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun τ => le_of_eq ?_)
      rw [norm_exp, ← Real.exp_add]; congr 1; simp [sq]; ring
    refine (i0.mul_bdd cp.aestronglyMeasurable (c := ∏ v ∈ pk.T, B v)
      (Eventually.of_forall fun τ => ?_)).mul_bdd c1.aestronglyMeasurable (Eventually.of_forall c3)
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hB v _ (by simp) (by simp)
  have gn : (fun τ : ℝ => cexp ((ς + τ * I) ^ 2) * (∏ v ∈ pk.T, pk.p v (ς + τ * I)) *
      ∏' v, pk.ℓA v (ς + τ * I)) ≠ 0 := by
    obtain ⟨τ, hτ⟩ := ((eventually_all_finset pk.T).2 fun v _ =>
      SymplecticTransfer.HeightCountXiIntegral.line_ne (hp v).1 (pk.hp v).2.1 ς).exists
    exact fun e => mul_ne_zero (mul_ne_zero (exp_ne_zero _) (Finset.prod_ne_zero_iff.2 hτ)) (c2 τ)
      (congrFun e τ)
  obtain ⟨u, hu, hne⟩ := SymplecticTransfer.HeightCountXiIntegral.mellin_ne cg gi gn ς
  · refine ⟨u, hu, ?_⟩
    unfold CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral
    refine mul_ne_zero (by simp [Real.pi_ne_zero]) ?_
    have e : (fun y : ℝ => (u : ℂ) ^ ((ς : ℂ) + y * I) * (h0 0 0 ((ς : ℂ) + y * I) *
        (∏ v ∈ pk.T, pk.p v ((ς : ℂ) + y * I)) * ∏' v, pk.ℓA v ((ς : ℂ) + y * I))) = fun τ : ℝ =>
        cexp ((ς + τ * I) ^ 2) * (∏ v ∈ pk.T, pk.p v (ς + τ * I)) * (∏' v, pk.ℓA v (ς + τ * I)) *
          (u : ℂ) ^ (ς + τ * I : ℂ) := by
      funext τ
      simp only [UnitaryConverseTheorem.h0, pow_zero, inv_one, mul_one]
      ring
    rw [e]
    exact hne
end UnitaryConverseTheorem.UnitaryConverseAssembly
end
end
