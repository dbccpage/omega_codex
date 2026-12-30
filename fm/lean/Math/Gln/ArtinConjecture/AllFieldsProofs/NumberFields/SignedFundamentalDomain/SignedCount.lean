import Gln.ArtinConjecture.AllFieldsProofs.NumberFields.SignedFundamentalDomain.LimitAtZero
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical Topology
open Matrix Filter MeasureTheory Finset
namespace ArtinAllFieldsLemmas.SignedFundamentalDomain

variable {n : ℕ}

theorem y0_coef {L : Fin n → Vx n} (hL : LinearIndependent ℝ L) (hL0 : ∀ i, ∑ j, L i j = 0) (z : Fin n → ℤ)
    (π : Equiv.Perm (Fin n)) :
    (∀ k, coef (y0 L) (RescaledVertexMatrix L 0 z π) k ≠ 0) ∧
      ((∀ k, 0 < coef (y0 L) (RescaledVertexMatrix L 0 z π) k) ↔ z = 0 ∧ π = 1) := by
  set t := coef (y0 L) (RescaledVertexMatrix L 0 z π)
  obtain ⟨h1, h2⟩ := bary hL hL0 z π t 1 (eta n) (fun j => by
    have := congrFun (sum_coef (x := y0 L) (det_rescaledVertexMatrix_zero_ne_zero hL hL0 z π)) j
    simpa [y0] using this)
  simp only [one_mul] at h2
  have d : (0 : ℝ) < n + 1 := by positivity
  have key : ∀ (a b : ℕ) (m : ℤ), a ≤ n → b ≤ n → a ≠ b → ((a : ℝ) - b) / (n + 1) ≠ m := by
    intro a b m ha hb hab h
    rw [div_eq_iff d.ne'] at h
    have h' : (a : ℤ) - b = m * ((n : ℤ) + 1) := by exact_mod_cast h
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · nlinarith
    · simp at h'; omega
    · nlinarith
  have eta0 : ∀ i, 0 < eta n i ∧ eta n i < 1 := fun i => by
    have : ((i : ℕ) : ℝ) + 1 < n + 1 := by simp
    simp only [eta]
    constructor
    · rw [sub_pos, div_lt_one d]; exact this
    · have : (0 : ℝ) < ((i : ℝ) + 1) / (n + 1) := by positivity
      linarith
  have hval : ∀ i, tail t i = eta n (π i) - z (π i) := fun i => by linarith [h2 i]
  constructor
  · intro k hk
    cases k using Fin.lastCases with
    | last =>
      by_cases hn : n = 0
      · subst hn; simp [show (Fin.last 0) = 0 from rfl] at h1 hk; linarith
      · have := tail_last t ⟨n - 1, by omega⟩ (by simp; omega)
        rw [hk, hval] at this
        refine key 0 ((π ⟨n - 1, by omega⟩).val + 1) (z (π ⟨n - 1, by omega⟩) - 1) (Nat.zero_le _) (π _).isLt
          (by omega) ?_
        simp only [eta] at this
        push_cast
        rw [zero_sub, neg_div]
        linarith
    | cast i =>
      have := tail_step t i
      rw [hk, zero_add] at this
      split_ifs at this
      · rw [h1, hval] at this
        refine key 0 ((π i).val + 1) (z (π i)) (Nat.zero_le _) (π i).isLt (by omega) ?_
        simp only [eta] at this
        push_cast
        rw [zero_sub, neg_div]
        linarith
      · rw [hval, hval] at this
        set i' : Fin n := ⟨i.val - 1, by omega⟩
        refine key (π i).val (π i').val (z (π i') - z (π i)) (π i).isLt.le (π i').isLt.le ?_ ?_
        · intro h; have := congrArg Fin.val (π.injective (Fin.ext h)); simp [i'] at this; omega
        · simp only [eta] at this
          push_cast
          field_simp at this ⊢
          linarith
  · constructor
    · intro hp
      have hlo : ∀ i, 0 < tail t i ∧ tail t i < 1 := fun i => by
        constructor
        · exact Finset.sum_pos' (fun k _ => by split_ifs <;> [exact (hp k).le; exact le_rfl])
            ⟨Fin.last n, mem_univ _, by simp [hp]⟩
        · rw [← h1]
          exact Finset.sum_lt_sum (fun k _ => by split_ifs <;> [exact le_rfl; exact (hp k).le])
            ⟨0, mem_univ _, by simp [hp]⟩
      have hz : z = 0 := funext fun i => by
        obtain ⟨i, rfl⟩ := π.surjective i
        have := hlo i; rw [hval] at this
        have a : (z (π i) : ℝ) < 1 := by linarith [eta0 (π i)]
        have b : (-1 : ℝ) < z (π i) := by linarith [eta0 (π i)]
        norm_cast at a b
        simp; omega
      refine ⟨hz, ?_⟩
      have hm : StrictMono π := by
        intro i j hij
        have hij' : i.val < j.val := hij
        have : tail t j < tail t i :=
          Finset.sum_lt_sum (fun k _ => by split_ifs <;> first | exact le_rfl | exact (hp k).le | (exfalso; omega))
            ⟨⟨i.val + 1, by omega⟩, mem_univ _, by
              rw [if_neg (by simp; omega), if_pos (by simp)]; exact hp _⟩
        rw [hval, hval, hz] at this
        simp only [eta, Pi.zero_apply, Int.cast_zero, sub_zero, sub_lt_sub_iff_left,
          div_lt_div_iff_of_pos_right d, add_lt_add_iff_right, Nat.cast_lt] at this
        exact this
      exact Equiv.ext fun i => congrFun (hm.range_inj strictMono_id |>.1 (by simp [π.surjective.range_eq])) i
    · rintro ⟨rfl, rfl⟩ k
      simp only [Pi.zero_apply, Int.cast_zero, sub_zero, Equiv.Perm.coe_one, id] at hval
      cases k using Fin.lastCases with
      | last =>
        by_cases hn : n = 0
        · subst hn; simp [show (Fin.last 0) = 0 from rfl] at h1 ⊢; linarith
        · rw [← tail_last t ⟨n - 1, by omega⟩ (by simp; omega), hval]; exact (eta0 _).1
      | cast i =>
        have := tail_step t i
        split_ifs at this with hi
        · rw [h1, hval] at this; linarith [eta0 i]
        · rw [hval, hval] at this
          have hlt : eta n i < eta n ⟨i.val - 1, by omega⟩ := by
            simp only [eta]
            rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right d, add_lt_add_iff_right, Nat.cast_lt]
            simp; omega
          linarith

theorem exp_neg_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  rw [Real.exp_neg]
  calc (Real.exp (2 * x))⁻¹ ≤ (2 * x + 1)⁻¹ := by
        gcongr
        exact Real.add_one_le_exp _
    _ ≤ 1 - x := by rw [inv_le_iff_one_le_mul₀' (by linarith)]; nlinarith

theorem N_near_zero {L : Fin n → Vx n} (hL : LinearIndependent ℝ L) (hL0 : ∀ i, ∑ j, L i j = 0) :
    ∃ s : ℝ, 0 < s ∧ ∃ (ε : ℤˣ) (U : Set (Vx n)), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, (∀ j, 0 < x j) ∧ N L s x = (ε : ℤ) := by
  set b := y0 L
  have hb : avg b = 1 := by
    simp only [b, y0, avg, Finset.sum_add_distrib, sum_realLatticePoint_eq_zero hL0]
    simp [div_self (by positivity : (n : ℝ) + 1 ≠ 0)]
  set M := (∑ j, |b j - 1|) + 1
  have hM : 0 < M := by positivity
  set Z := (fin_pt hL (2 * (2 * M + coordinateBound₂ L))).toFinset
  have ec : ∀ᶠ p : ℝ × Vx n in 𝓝 (0, b), ∀ z ∈ Z, ∀ π, cc p.2 (RescaledVertexMatrix L p.1 z π) = cc b (RescaledVertexMatrix L 0 z π) := by
    refine (Z.eventually_all).2 fun z _ => eventually_all.2 fun π => ?_
    have hW : ContinuousAt (fun s => RescaledVertexMatrix L s z π) 0 := by
      refine continuousAt_pi.2 fun k => continuousAt_pi.2 fun j => ?_
      simp only [RescaledVertexMatrix, Matrix.of_apply, avg]
      have := fun a => continuousAt_rescaledExponential_zero a
      fun_prop
    have hc : ContinuousAt (fun p : ℝ × Vx n => (p.2, RescaledVertexMatrix L p.1 z π)) (0, b) :=
      continuousAt_snd.prodMk (hW.comp_of_eq continuousAt_fst rfl)
    refine hc.eventually (cc_eventually (fun _ => (y0_coef hL hL0 z π).1)
      (fun h => absurd h (det_rescaledVertexMatrix_zero_ne_zero hL hL0 z π)) fun i => ?_)
    simp only [Ws_zero_apply hL0, pt, Finset.sum_add_distrib, sum_realLatticePoint_eq_zero hL0]
    simp
    positivity
  have ea : ∀ᶠ p : ℝ × Vx n in 𝓝 (0, b), 0 < avg p.2 :=
    ((by unfold avg; fun_prop : Continuous fun p : ℝ × Vx n => avg p.2)).continuousAt.eventually
      (eventually_gt_nhds (by simp [hb]))
  have eu : ∀ᶠ p : ℝ × Vx n in 𝓝 (0, b), ∀ j, |(p.2 j - avg p.2) / avg p.2| < M := by
    refine eventually_all.2 fun j => ?_
    have : ContinuousAt (fun p : ℝ × Vx n => |(p.2 j - avg p.2) / avg p.2|) (0, b) := by
      have : ContinuousAt (fun p : ℝ × Vx n => avg p.2) (0, b) :=
        (by unfold avg; fun_prop : Continuous fun p : ℝ × Vx n => avg p.2).continuousAt
      exact (((continuous_apply j).comp continuous_snd).continuousAt.sub this |>.div this (by simp [hb])).abs
    refine this.eventually (eventually_lt_nhds ?_)
    simp only [hb, div_one]
    exact lt_of_le_of_lt (Finset.single_le_sum (fun j _ => abs_nonneg (b j - 1)) (mem_univ j)) (lt_add_one _)
  have eall := (ec.and ea).and eu
  rw [nhds_prod_eq, eventually_prod_iff] at eall
  obtain ⟨S, hS, V, hV, hSV⟩ := eall
  obtain ⟨s, ⟨hsS, hsM⟩, hs⟩ : ∃ s, (S s ∧ s < 1 / (2 * M)) ∧ 0 < s :=
    (((hS.and (eventually_lt_nhds (by positivity))).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  obtain ⟨V', hV'V, hV'o, hbV'⟩ := eventually_nhds_iff.1 hV
  have hA : (RescalingMatrix n s).det ≠ 0 := det_rescalingMatrix_ne_zero hs.ne'
  have hz0 : (0 : Fin n → ℤ) ∈ Z := by
    simp only [Z, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    intro j
    have : 0 ≤ coordinateBound₂ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    simp [pt, ptR]
    positivity
  let sA : ℤ := SignType.sign (RescalingMatrix n s).det
  let s0 : ℤ := SignType.sign (RescaledVertexMatrix L 0 0 1).det
  have hu : IsUnit (sA * s0) := by
    have : ∀ r : ℝ, r ≠ 0 → IsUnit ((SignType.sign r : ℤ)) := fun r hr => by
      rcases lt_or_gt_of_ne hr with h | h
      · simp [sign_neg h]
      · simp [sign_pos h]
    exact (this _ hA).mul (this _ (det_rescaledVertexMatrix_zero_ne_zero hL hL0 0 1))
  refine ⟨s, hs, hu.unit, (fun y : Vx n => A s y) '' V', ?_, ⟨_, b, hbV', rfl⟩, ?_⟩
  · have hAinv : (fun y : Vx n => A s y) '' V' = (fun x => x ᵥ* (RescalingMatrix n s)⁻¹) ⁻¹' V' := by
      have hd := isUnit_iff_ne_zero.2 hA
      ext x
      simp only [A_eq, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hd, Matrix.vecMul_one]
      · exact fun h => ⟨_, h, by rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hd, Matrix.vecMul_one]⟩
    rw [hAinv]
    exact hV'o.preimage (continuous_id.matrix_vecMul continuous_const)
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨⟨hc, ha⟩, hu'⟩ := hSV hsS (hV'V y hy)
  simp only at hc ha hu'
  have hsm : s * M ≤ 1 / 2 := by
    have := hsM.le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set m := avg y
  have hbox : ∀ j, A s y j ∈ Set.Icc (Real.exp (Real.log m - 2 * (s * M))) (Real.exp (Real.log m + 2 * (s * M))) := by
    intro j
    have e : A s y j = m * (1 + s * ((y j - m) / m)) := by
      simp only [A]; field_simp; ring
    have hu := abs_lt.1 (hu' j)
    rw [Real.exp_sub, Real.exp_add, Real.exp_log ha, div_eq_mul_inv, ← Real.exp_neg, e]
    constructor
    · refine mul_le_mul_of_nonneg_left ((exp_neg_le (by positivity) hsm).trans ?_) ha.le
      nlinarith [hu.1]
    · refine mul_le_mul_of_nonneg_left (le_trans ?_ (Real.add_one_le_exp _)) ha.le
      nlinarith [hu.2]
  refine ⟨fun j => lt_of_lt_of_le (Real.exp_pos _) (hbox j).1, ?_⟩
  rw [N_eq_sum hL hL0 (B := 2 * M + coordinateBound₂ L) hs hbox (by field_simp; linarith), IsUnit.unit_spec]
  have hterm : ∀ z ∈ Z, ∀ π, cc (A s y) (ConeVertexMatrix L s z π) = if z = 0 ∧ π = 1 then sA * s0 else 0 := by
    intro z hz π
    rw [← Ws_mul_AM, A_eq, cc_mul hA, hc z hz π, cc_eq (det_rescaledVertexMatrix_zero_ne_zero hL hL0 z π)]
    simp only [b, (y0_coef hL hL0 z π).2]
    split_ifs with h
    · rw [h.1, h.2, mul_one]
    · simp
  rw [Finset.sum_eq_single (0 : Fin n → ℤ), Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [hterm 0 hz0 1]; simp
  · intro π _ hπ; rw [hterm 0 hz0 π]; simp [hπ]
  · simp
  · intro z hz hz'
    exact Finset.sum_eq_zero fun π _ => by rw [hterm z hz π]; simp [hz']
  · exact fun h => absurd hz0 h

theorem signed {L : Fin n → Vx n} (hL : LinearIndependent ℝ L) (hL0 : ∀ i, ∑ j, L i j = 0) :
    ∃ ε : ℤˣ, ∀ᵐ x : Vx n, (∀ j, 0 < x j) → N L 1 x = (ε : ℤ) := by
  choose! K hK using fun s : ℝ => @exists_const n L hL hL0 s
  have hcont : ContinuousOn K (Set.Ioi 0) := by
    intro s₀ (hs₀ : 0 < s₀)
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨x₀, hx₀, g, hN⟩ := exists_mem isOpen_pos pos_ne ((ae_gen L s₀).and (hK s₀ hs₀))
    have eall := N_eventually hL hL0 hs₀ hx₀ g
    rw [nhds_prod_eq, eventually_prod_iff] at eall
    obtain ⟨S, hS, V, hV, hSV⟩ := eall
    obtain ⟨V', hV'V, hV'o, hxV'⟩ := eventually_nhds_iff.1 hV
    refine (tendsto_const_nhds.congr' ?_)
    filter_upwards [hS, eventually_gt_nhds hs₀] with s hsS hs
    obtain ⟨x, ⟨hxV, hx⟩, hxN⟩ := exists_mem (hV'o.inter isOpen_pos) ⟨x₀, hxV', hx₀⟩ (hK s hs)
    rw [← hxN hx, hSV hsS (hV'V x hxV), hN hx₀]
  obtain ⟨s, hs, ε, U, hUo, hUne, hU⟩ := N_near_zero hL hL0
  refine ⟨ε, ?_⟩
  obtain ⟨x, hxU, hxN⟩ := exists_mem hUo hUne (hK s hs)
  have e : K 1 = (ε : ℤ) := by
    rw [isPreconnected_Ioi.constant hcont (Set.mem_Ioi.2 (one_pos : (0 : ℝ) < 1)) (Set.mem_Ioi.2 hs),
      ← hxN (hU x hxU).1, (hU x hxU).2]
  filter_upwards [hK 1 one_pos] with x hx h
  rw [hx h, e]

end ArtinAllFieldsLemmas.SignedFundamentalDomain
