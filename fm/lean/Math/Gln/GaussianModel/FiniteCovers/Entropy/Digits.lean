import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.LeadingDigits.Main

noncomputable section
namespace FiniteCoverTheory.Entropy
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Function

variable {L : Lin} [World L] {ℓ : ℕ}

structure Leads (R : Digits L ℓ) extends SlidingFunctions.Lead R where
  d2_le_mean {N x x'} : IsVariable N x → IsVariable N x' →
    d2 (flag N x) (flag N x') ≤ C * (ℓ ^ N * ∫ ω, dist (x ω) (x' ω) ∂unif) ^ (3⁻¹ : ℝ)
  d2_le_rare {N x x'} {ε : ℝ} : IsVariable N x → IsVariable N x' → unif.real {ω | ε / ℓ ^ N < dist (x ω) (x' ω)} ≤ ε →
    d2 (flag N x) (flag N x') ≤ C * ε ^ (3⁻¹ : ℝ)
  le_pair {α : Type} {k : _ → α} {N n x} : Reads k n → IsVariable N x → x.FactorsThrough k → √N / 2 ≤ pair (flag N x) (R.flag k)

section
open SlidingFunctions.Projection MeasureTheory
variable [Fact (1 < ℓ)] (R : Digits L ℓ) {α : Type} {k : State ℓ → α} {x x' : State ℓ → UnitAddCircle} {N n : ℕ} {S : Finset Digit} {K : Control ℓ Digit}

private theorem unif_ne_le (Q : ℕ) [NeZero Q] (s : DependsOn (fun ω => (x ω, x' ω)) S) (D : Disjoint S K.digits) :
    unif.real {ω | SlidingFunctions.lead Q (x ω + K.offset ω) ≠ SlidingFunctions.lead Q (x' ω + K.offset ω)} ≤
      4 * (∫ ω, min 1 (Q * dist (x ω) (x' ω)) ∂unif) + 2 * Q * K.U⁻¹ := by
  have F : Finitary fun ω => (x ω, x' ω) := ⟨S, s⟩
  obtain ⟨t, m⟩ : ∃ t : Finset _, ∀ ω, (x ω, x' ω) ∈ t := ⟨F.finite_range.toFinset, fun ω => (Set.Finite.mem_toFinset _).2 ⟨ω, rfl⟩⟩
  let E (a : UnitAddCircle × UnitAddCircle) (φ) := SlidingFunctions.lead Q (a.1 + φ) ≠ SlidingFunctions.lead Q (a.2 + φ)
  have b a : unif.real {ω | E a (K.offset ω)} ≤ 4 * min 1 (Q * dist a.1 a.2) + 2 * Q * K.U⁻¹ := by
    obtain e | e := min_choice 1 (Q * dist a.1 a.2) <;> rw [e]
    · grw [measureReal_le_one, ← (inv_pos.2 K.U_pos).le]; norm_num
    · linarith [unif_lead_ne K Q (z := (a.2 + K.offset ·)) (ε := dist a.1 a.2) (.const a.1) (fun _ _ _ => rfl) (by simp [dist_comm])]
  calc _ ≤ unif.real (⋃ a ∈ t, {ω | (x ω, x' ω) = a ∧ E a (K.offset ω)}) :=
      measureReal_mono (fun ω e => Set.mem_biUnion (m ω) ⟨rfl, e⟩) (measure_ne_top _ _)
    _ ≤ ∑ a ∈ t, unif.real {ω | (x ω, x' ω) = a} * (4 * min 1 (Q * dist a.1 a.2) + 2 * Q * K.U⁻¹) := by
      grw [measureReal_biUnion_finset_le]; gcongr with a
      grw [unif_and (dependsOn_map s (· = a)) (dependsOn_map K.dependsOn_offset (E a)) D, b]
    _ = _ := by
      rw [← F.integral_eq m, integral_add (F.map fun a => 4 * min 1 (Q * dist a.1 a.2)).integrable (integrable_const _), integral_const_mul]; simp

private theorem d2_le_min (h : SlidingFunctions.IsVariable N x) (h' : SlidingFunctions.IsVariable N x') {ε : ℝ} (e : ∫ ω, min 1 (ℓ ^ N * dist (x ω) (x' ω)) ∂unif ≤ ε) :
    d2 ((printed R).flag N x) ((printed R).flag N x') ≤ (printed R).C * ε ^ (3⁻¹ : ℝ) := by
  obtain ⟨S, s⟩ := h.2.pair h'.2
  have o : (1 : ℝ) ≤ N := mod_cast h.pos
  have q : (0 : ℝ) < ℓ ^ N := mod_cast NeZero.pos _
  have p : 0 ≤ ε := e.trans' (by positivity)
  have b (K : Control ℓ Digit) (D : Disjoint S K.digits) : d2 (cut R N K x) (cut R N K x') ≤ err N K (ε / ℓ ^ N) :=
    ((nearest ..).d2_le (nearest ..)).trans <| R.readings.d2_pair_le_of_rare (reads_seen h (dependsOn_map s Prod.fst) D)
      (reads_seen h' (dependsOn_map s Prod.snd) D) (by simp) (by grw [unif_ne_le _ s D, Nat.cast_pow, e]; apply le_of_eq; field_simp; ring)
  simp only [printed]
  grw [d2_smul _ _ (by positivity), le_of_tendsto_of_tendsto ((converges R h).d2 (converges R h')) (tendsto_err N tendsto_const_nhds) ((avoids S).mono b),
    div_mul_cancel₀ _ q.ne', show (N + 6 : ℝ) ≤ 7 * N by linarith, Real.mul_rpow (by simp) p, Real.sqrt_mul (by simp)]
  apply le_of_eq; field_simp

private theorem le_pair_cut (r : Reads k n) (h : SlidingFunctions.IsVariable N x) (f : x.FactorsThrough k) (s : DependsOn k S) (D : Disjoint S K.digits) :
    N / 2 ≤ pair (cut R N K x) (R.flag k) := by
  have d := Finset.disjoint_coe.2 D
  have p := r.pair (.digits K.digits) s ((dependsOn_digits _).mono d.subset_compl_left)
  have l : d2 (cut R N K x) (R.flag k) ≤ _ := (nearest ..).d2_le (.self (on_ones R _) fun u =>
    ⟨R.neutral_flag r u, On.compl (R.on_flag r s u) (R.disjoint_sites d.symm)⟩)
  replace l := pow_le_pow_left₀ (d2_nonneg ..) l 2
  rw [← R.flag_digits, ← (R.flag_indep r (.digits _) p).1, seen, R.d2_flag_of_factors (reads_seen h (fun _ _ e => f (s e)) D) p fun a b e => ?_,
    d2_sq, R.norm_flag r, Real.sq_sqrt n.cast_nonneg] at l
  · push_cast at l; linarith [sq_nonneg ‖cut R N K x‖]
  · rw [Prod.mk.injEq] at e; simp only [e.2, f e.1, K.dependsOn_offset (restrict_eq_iff_eqOn.1 e.2)]

instance nonempty_leads : Nonempty (Leads R) :=
  have p := (printed R).C_pos
  have l : (printed R).C ≤ (printed R).C * 2 ^ (3⁻¹ : ℝ) := le_mul_of_one_le_right p.le (Real.one_le_rpow one_le_two (by simp))
  .intro { printed R with
    C := (printed R).C * 2 ^ (3⁻¹ : ℝ)
    C_pos := p.trans_le l
    near h := ((printed R).near h).trans (by gcongr)
    d2_le {N x x' ε} h h' e := by
      have q : (0 : ℝ) < ℓ ^ N := mod_cast NeZero.pos _
      have : 0 ≤ ε := by simpa [le_div_iff₀ q] using dist_nonneg.trans (e 0)
      exact ((printed R).d2_le h h' e).trans (by gcongr)
    d2_le_mean {N x x'} h h' := by
      have i f := ((h.2.pair h'.2).map f).integrable
      grw [← l, ← integral_const_mul]
      exact d2_le_min R h h' (integral_mono (i fun a => min 1 (ℓ ^ N * dist a.1 a.2)) (i fun a => ℓ ^ N * dist a.1 a.2) fun _ => min_le_right ..)
    d2_le_rare {N x x' ε} h h' e := by
      have q : (0 : ℝ) < ℓ ^ N := mod_cast NeZero.pos _
      have n : 0 ≤ ε := measureReal_nonneg.trans e
      have F := (h.2.pair h'.2).map fun a => dist a.1 a.2
      have m := (F.map (ε / ℓ ^ N < ·)).measurableSet
      have i := (integrable_const (μ := unif) (1 : ℝ)).indicator m
      rw [mul_assoc, ← Real.mul_rpow zero_le_two n]
      refine d2_le_min R h h' ((integral_mono (F.map fun a => min 1 (ℓ ^ N * a)).integrable (i.add (integrable_const ε)) fun ω => ?_).trans ?_)
      · by_cases c : ε / ℓ ^ N < dist (x ω) (x' ω)
        · simp [c, n]
        · simp [c, (le_div_iff₀' q).1 (not_lt.1 c)]
      · rw [integral_add' i (integrable_const ε), integral_indicator_const _ m]; simpa [two_mul]
    le_pair {α k N n x} r h f := by
      obtain ⟨S, s⟩ := r.1
      simp only [printed]
      grw [pair_smul_left _ _ (by positivity), ← ge_of_tendsto ((converges R h).pair (.const _)) ((avoids S).mono fun _ => le_pair_cut R r h f s),
        ← mul_div_assoc, inv_mul_eq_div, Real.div_sqrt] }
end

end FiniteCoverTheory.Entropy
