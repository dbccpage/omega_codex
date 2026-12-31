import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.StableSubring

open Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.C
variable {q n g : ℕ} [Fact q.Prime] {κ : Type} {Y : Amb q n g κ}

theorem binom {R : Type} [CommRing R] (V : Subring R) {y : R} (hy : y ∈ V) (k : ℕ) : ∃ c ∈ V, (1 + y) ^ k = 1 + k * y + y ^ 2 * c := by
  induction k with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc, e⟩ := ih
    exact ⟨k + c * (1 + y), add_mem (natCast_mem _ _) (mul_mem hc (add_mem (one_mem _) hy)), by rw [pow_succ, e]; push_cast; ring⟩

def lg (x : Y.A) (m : ℕ) : Y.A := iq Y ^ m * (x ^ q ^ m - 1)
theorem prime_pow_mul_logApprox (x : Y.A) (m) : q ^ m * lg x m = x ^ q ^ m - 1 := by
  rw [lg, ← mul_assoc, ← mul_pow, mul_comm _ (iq Y), primeInv_mul_prime, one_pow, one_mul]
theorem prime_pow_mul_left_cancel₂ {m : ℕ} {x y : Y.A} (h : q ^ m * x = q ^ m * y) : x = y := by
  have := congrArg (iq Y ^ m * ·) h
  simpa only [← mul_assoc, ← mul_pow, primeInv_mul_prime, one_pow, one_mul] using this
theorem norm_logApprox_succ_sub_le (o : ‖(1 : Y.A)‖ = 1) (x : Y.A) (m) (h : ‖lg x m‖ ≤ (q : ℝ)⁻¹) : ‖lg x (m + 1) - lg x m‖ ≤ (q : ℝ)⁻¹ * (q : ℝ)⁻¹ ^ m := by
  obtain ⟨c, hc, e⟩ := binom (ub o) (y := q ^ m * lg x m) (mul_mem (pow_mem (natCast_mem _ _) _) (h.trans q1.le)) q
  have : lg x (m + 1) - lg x m = q ^ m * (c * ((iq Y * lg x m) * lg x m)) := by
    refine prime_pow_mul_left_cancel₂ (m := m + 1) ?_
    rw [mul_sub, prime_pow_mul_logApprox, pow_succ q, pow_mul, ← add_sub_cancel 1 (x ^ q ^ m), ← prime_pow_mul_logApprox, e]
    linear_combination (-(q ^ m * lg x m) ^ 2 * c) * primeInv_mul_prime (Y := Y)
  rw [this, nq, mul_comm]
  gcongr
  exact (nml hc).trans ((nml (niq h)).trans h)
theorem norm_logApprox_le (o : ‖(1 : Y.A)‖ = 1) {x : Y.A} (hx : ‖x - 1‖ ≤ (q : ℝ)⁻¹) (m) : ‖lg x m‖ ≤ (q : ℝ)⁻¹ := by
  induction m with
  | zero => simpa [lg] using hx
  | succ m ih =>
    rw [← sub_add_cancel (lg x (m + 1)) (lg x m)]
    exact ambient_norm_add_le_of_both_le ((norm_logApprox_succ_sub_le o x m ih).trans (mul_le_of_le_one_right q0.le (pow_le_one₀ q0.le q1.le))) ih
theorem exists_tendsto_logApprox (o : ‖(1 : Y.A)‖ = 1) {x : Y.A} (hx : ‖x - 1‖ ≤ (q : ℝ)⁻¹) : ∃ l, Tendsto (lg x) atTop (𝓝 l) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ q1 fun m => by
    rw [dist_comm, dist_eq_norm]; exact norm_logApprox_succ_sub_le o x m (norm_logApprox_le o hx m))
theorem tendsto_natCast_pow_zero (o : ‖(1 : Y.A)‖ = 1) : Tendsto (fun m : ℕ => (q : Y.A) ^ m) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa [o] using (nq 1 (1 : Y.A)).trans_lt (by simpa [o] using q1))
theorem tendsto_logApprox_mul (o : ‖(1 : Y.A)‖ = 1) {x y a b : Y.A} (hx : Tendsto (lg x) atTop (𝓝 a)) (hy : Tendsto (lg y) atTop (𝓝 b)) :
    Tendsto (lg (x * y)) atTop (𝓝 (a + b)) := by
  have := (hx.add hy).add (((tendsto_natCast_pow_zero o).mul hx).mul hy)
  simp only [zero_mul, add_zero] at this
  refine this.congr fun m => prime_pow_mul_left_cancel₂ (m := m) ?_
  rw [mul_add, mul_add, mul_left_comm, prime_pow_mul_logApprox, prime_pow_mul_logApprox, prime_pow_mul_logApprox, mul_pow]; ring
theorem mul_derivation_log_eq_derivation (o : ‖(1 : Y.A)‖ = 1) {x a : Y.A} (hx : Tendsto (lg x) atTop (𝓝 a)) (D : Derivation ℤ Y.A Y.A) (hD : Continuous D) : x * D a = D x := by
  have h1 := ((hD.tendsto a).comp hx).const_mul x
  have h2 := (((tendsto_natCast_pow_zero o).mul hx).add_const 1).mul_const (D x)
  simp only [zero_mul, zero_add, one_mul] at h2
  refine tendsto_nhds_unique h1 (h2.congr fun m => prime_pow_mul_left_cancel₂ (m := m) ?_)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero m (Fact.out : q.Prime).ne_zero)
  rw [mul_left_comm _ x, Function.comp, ← d_q, prime_pow_mul_logApprox, map_sub, D.leibniz_pow, ← Nat.cast_pow, hk]
  simp [pow_succ]; ring

variable [Fintype κ]
theorem log_P (h : Y.Ok) (w : κ → κ → Y.A) (hw : ∀ i j, w i j - 1 ∈ P Y {i, j} ∧ ‖w i j - 1‖ ≤ (q : ℝ)⁻¹) (c : ∀ i j k, w i j * w j k = w i k) :
    ∃ v : κ → Y.A, ∀ i j, v i - v j ∈ P Y {i, j} ∧ ∀ s, w i j * Y.X.d s (v i - v j) = Y.X.d s (w i j) := by
  have o := h.odd.2.1
  obtain ⟨z⟩ := h.rules.1.coc.1
  choose l hl using fun i j => exists_tendsto_logApprox o (hw i j).2
  refine ⟨fun i => l i z, fun i j => ?_⟩
  have e : l i z - l j z = l i j := sub_eq_iff_eq_add.2 (tendsto_nhds_unique (hl i z) (c i j z ▸ tendsto_logApprox_mul o (hl i j) (hl j z)))
  have wP : w i j ∈ P Y {i, j} := by simpa using add_mem (hw i j).1 (one_mem _)
  have n1 : ‖1 - w i j‖ < 1 := (norm_sub_rev _ _).trans_lt ((hw i j).2.trans_lt q1)
  obtain ⟨w', e'⟩ : ∃ w', w' * w i j = 1 := ⟨_, (Units.oneSub _ n1).inv_mul_of_eq (sub_sub_cancel _ _)⟩
  rw [e]
  refine ⟨P_of h ((G_cl h _).mem_of_tendsto (hl i j) (.of_forall fun m => ?_)) fun k => ?_, fun s => mul_derivation_log_eq_derivation o (hl i j) _ (cd h s)⟩
  · refine sat_pow (h.sat.2 _ ⟨i, .inl rfl⟩).2.1 m ((norm_logApprox_le o (hw i j).2 m).trans q1.le) ?_
    rw [prime_pow_mul_logApprox]
    exact stableSubring_le_extendedChartRing h _ (sub_mem (pow_mem wP _) (one_mem _))
  · rw [← one_mul (δ Y k _), ← e', mul_assoc, mul_derivation_log_eq_derivation o (hl i j) _ (cδ h k)]
    exact mul_mem (inv_mem (P_cl _) wP n1 e') (δP h wP k)

theorem sh_mem {n'} {Y' : Amb q n' g κ} (h : Y.Ok) {F F' : Amb.Hm Y Y'} {t} (s : Amb.Sh F F' t) (m : Amb.Mp F') {V : Subring Y'.A} (hV : Y'.Sat V)
    (ht : ∀ a, t a ∈ V) {i} (hF : ∀ x ∈ Y.X.G {i}, F x ∈ V) {x} (hx : x ∈ Y.X.G {i}) : F' x ∈ V := by
  refine sat_sum hV (s.2 x) (fun a => dp_rat ht a (hF _ ?_)) ((m.1 x).trans ((h.sat.2 {i} ⟨i, rfl⟩).2.1.2.1 x hx))
  unfold mon
  induction List.finRange (g + g) with
  | nil => exact hx
  | cons b l ih => exact Function.Iterate.rec (· ∈ Y.X.G {i}) ih (fun _ y => dG h y b) _

theorem glu_P (hE : ExpRow) (hA : AddRow) (h : Y.Ok) (F : κ → Amb.Hm Y Y) (T t) (hF : Amb.Fr F) (hN : Amb.Nor F T t) :
    ∃ E : Amb.Hm Y Y, Amb.Mp E ∧ Amb.Jac E T ∧ ∀ i, (∀ k, q * E (Y.X.ph i k) ∈ P Y {i}) ∧
      ∀ j, E (Y.X.u i j) * Y.X.u j i ^ q - 1 ∈ P Y {i, j} ∧ ‖E (Y.X.u i j) * Y.X.u j i ^ q - 1‖ ≤ (q : ℝ)⁻¹ := by
  obtain ⟨⟨hT, hW⟩, hz, hs⟩ := hN
  choose E mp cg sh using fun i => hE q n n g κ Y Y h h (F i) (hF.1 i).1 (-t i) ⟨by simpa using (hs i).1.1, by simpa using (hs i).1.2⟩
  obtain ⟨z⟩ := h.rules.1.coc.1
  have e : ∀ i, E z = E i := fun i => RingHom.ext fun x => by
    have := (hA q n n g κ Y Y h h _ _ _ (hF.1 z).1 ((hW z).2.2 i)).1 _ _ (sh i)
    rw [show t i - t z + -t i = -t z by abel] at this
    exact ((sh z).2 x).unique (this.2 x)
  have J : Amb.Jac (E z) T := by
    convert (hA q n n g κ Y Y h h _ _ _ (hF.1 z).1 (sh z)).2.2 _ (hW z).2.1 using 1
    ext a b; simp [Amb.dM]
  refine ⟨E z, mp z, J, fun i => ?_⟩
  rw [e i] at J ⊢
  have EG : ∀ x ∈ Y.X.G {i}, E i x ∈ Y.X.G {i} := fun x hx =>
    sh_mem h (sh i) (mp i) (h.sat.2 {i} ⟨i, rfl⟩).2.1 (fun a => neg_mem ((hW i).1 a)) (hF.1 i).2.1 hx
  have LP := (baseRing_le_chartRing₃ h {i}).trans (chartRing_le_stableSubring h {i})
  have EB : ∀ x ∈ Y.X.B {i}, E i x ∈ P Y {i} := fun x hx => by
    refine coind h (E i '' Y.X.B {i}) ?_ ⟨x, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨EG y (chartRing_le_extendedChartRing₂ h _ hy), fun V a b k => ?_⟩
    rw [δ_eq, J, Finset.mul_sum]
    refine neg_mem (sum_mem fun s _ => Fin.addCases (fun l => ?_) (fun l => ?_) s)
    · rw [mul_left_comm]
      refine mul_mem (a ⟨_, dB h hy _, rfl⟩) (b (LP (h.sat.1.2.2 _ (niq (h.odd.2.2 _ (hz l k))) ?_)))
      rw [← mul_assoc, mul_comm _ (iq Y), primeInv_mul_prime, one_mul]
      exact hT _ _
    · rw [dwB h hy, map_zero, zero_mul, mul_zero]; exact zero_mem _
  refine ⟨fun k => P_of h (mul_mem (natCast_mem _ _) (EG _ (pG h (Set.mem_singleton i) k))) fun l => ?_, fun j => ⟨?_, h.odd.2.2 _ ?_⟩⟩
  · have := d_q (δ Y l) 1 (E i (Y.X.ph i k))
    rw [pow_one] at this
    rw [this, ← neg_mem_iff, ← d_eq, J]
    exact sum_mem fun s _ => mul_mem (EB _ (derivation_primitive_mem_chartRing h i k s)) (LP (hT _ _))
  · exact sub_mem (mul_mem (PP h (by simp) (EB _ (uB h (Set.mem_singleton i) j))) (pow_mem (chartRing_le_stableSubring h _ (uB h (by simp) i)) _)) (one_mem _)
  · have u1 : (Y.X.u i j * Y.X.u j i) ^ q = 1 := by rw [h.rules.1.coc.2.2, h.rules.1.coc.2.1, one_pow]
    rw [← u1, mul_pow, ← sub_mul, mul_comm, ← sub_add_sub_cancel _ (F i (Y.X.u i j))]
    refine (nml ((h.sat.2 {j} ⟨j, rfl⟩).1.2.1 _ (pow_mem (uB h (Set.mem_singleton j) i) _))).trans_lt
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((norm_sub_rev _ _).trans_lt ((cg i).2 i j)) ((hF.2 i).2.2 _ (uB h (Set.mem_univ i) j))))

end MumfordTateTateForms.LG.LevelRing.C
