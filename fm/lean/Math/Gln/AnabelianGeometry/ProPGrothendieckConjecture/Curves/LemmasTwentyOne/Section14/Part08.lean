import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter Topology Finset Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] {v : AbsoluteValue Ω ℝ} (hv : IsNonarchimedean v) {F : Ultrafilter ℕ} {A : Subring (ℕ → Ω)}
  (mem : ∀ a, a ∈ A ↔ ∃ C, ∀ᶠ n in F, v (a n) ^ p ^ n ≤ C)
include hv

theorem abs_add_pow_le_max_pow (a b : Ω) (q : ℕ) : v (a + b) ^ q ≤ max (v a ^ q) (v b ^ q) :=
  le_max_iff.2 ((le_max_iff.1 (hv a b)).imp (fun h => pow_le_pow_left₀ (v.nonneg _) h q) fun h => pow_le_pow_left₀ (v.nonneg _) h q)

theorem abs_sum_pow_prime_pow_le {s : Finset ℕ} {f : ℕ → Ω} {n : ℕ} {C : ℝ} (c : 0 ≤ C) (h : ∀ i ∈ s, v (f i) ^ p ^ n ≤ C) : v (∑ i ∈ s, f i) ^ p ^ n ≤ C :=
  sum_induction f (fun a => v a ^ p ^ n ≤ C) (fun a b x y => (abs_add_pow_le_max_pow hv a b _).trans (max_le x y)) (by simpa [hp.out.ne_zero] using c) h

theorem exists_subring_eventually_bounded (F : Ultrafilter ℕ) : ∃ A : Subring (ℕ → Ω), ∀ a, a ∈ A ↔ ∃ C, ∀ᶠ n in F, v (a n) ^ p ^ n ≤ C :=
  ⟨{ carrier := {a | ∃ C, ∀ᶠ n in F, v (a n) ^ p ^ n ≤ C}
     mul_mem' := fun ⟨C, x⟩ ⟨D, y⟩ => ⟨C * D, (x.and y).mono fun n h => by
       rw [Pi.mul_apply, map_mul, mul_pow]; exact mul_le_mul h.1 h.2 (by positivity) (le_trans (by positivity) h.1)⟩
     one_mem' := ⟨1, by simp⟩
     add_mem' := fun ⟨C, x⟩ ⟨D, y⟩ => ⟨max C D, (x.and y).mono fun n h => (abs_add_pow_le_max_pow hv _ _ _).trans (max_le_max h.1 h.2)⟩
     zero_mem' := ⟨0, by simp [hp.out.ne_zero]⟩
     neg_mem' := by simp }, fun _ => Iff.rfl⟩

include mem
theorem exists_normedField_ultralimit : ∃ (K : Type) (_ : NormedField K) (r : A →+* K), (∀ a : A, Tendsto (fun n => v (a.1 n) ^ p ^ n) F (𝓝 ‖r a‖)) ∧ Function.Surjective r := by
  have ex : ∀ a : A, ∃ x, Tendsto (fun n => v (a.1 n) ^ p ^ n) F (𝓝 x) := fun a => by
    obtain ⟨C, h⟩ := (mem _).1 a.2
    obtain ⟨x, -, k⟩ := (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds' (F.map fun n => v (a.1 n) ^ p ^ n) (h.mono fun n h => ⟨by positivity, h⟩)
    exact ⟨x, k⟩
  choose ν h using ex
  have n0 : ∀ a, 0 ≤ ν a := fun a => ge_of_tendsto' (h a) fun n => by positivity
  have n1 : ∀ a b, ν (a * b) = ν a * ν b := fun a b => tendsto_nhds_unique (h _) (((h a).mul (h b)).congr fun n => by simp [mul_pow])
  have n2 : ∀ a b, ν (a + b) ≤ max (ν a) (ν b) := fun a b => le_of_tendsto_of_tendsto' (h _) ((h a).max (h b)) fun n => abs_add_pow_le_max_pow hv _ _ _
  have n3 : ∀ a : A, (∀ᶠ n in F, a.1 n = 0) → ν a = 0 := fun a k => tendsto_nhds_unique (h a) (tendsto_const_nhds.congr' (k.mono fun n k => by simp [k, hp.out.ne_zero]))
  let I : Ideal A := ⟨⟨⟨{a | ν a = 0}, fun {a b} (x : ν a = 0) (y : ν b = 0) => le_antisymm (by simpa [x, y] using n2 a b) (n0 _)⟩, n3 0 (by simp)⟩, fun a b (x : ν b = 0) => (n1 a b).trans (by rw [x, mul_zero])⟩
  have : I.IsMaximal := Ideal.isMaximal_iff.2 ⟨fun x : ν 1 = 0 => by simpa [x] using h 1, fun J a l (x : ν a ≠ 0) y => by
    have b : a.1⁻¹ ∈ A := (mem _).2 ⟨_, (((h a).inv₀ x).eventually_le_const (lt_add_one _)).mono fun n k => by simpa using k⟩
    simpa using J.add_mem (l (n3 (1 - ⟨_, b⟩ * a) (((h a).eventually_ne x).mono fun n k => by
      have : a.1 n ≠ 0 := fun e => k (by simp [e, hp.out.ne_zero])
      simp [this]))) (J.mul_mem_left ⟨_, b⟩ y)⟩
  have n4 : ∀ a b, Ideal.Quotient.mk I a = Ideal.Quotient.mk I b → ν a ≤ ν b := fun a b e => by
    simpa [show ν (a - b) = 0 from Ideal.Quotient.eq.1 e, n0] using n2 (a - b) b
  have sur := Ideal.Quotient.mk_surjective (I := I)
  have n5 : ∀ a, ν (Function.surjInv sur (Ideal.Quotient.mk I a)) = ν a := fun a => (n4 _ _ (Function.surjInv_eq sur _)).antisymm (n4 _ _ (Function.surjInv_eq sur _).symm)
  let w : AbsoluteValue (A ⧸ I) ℝ :=
    { toFun := fun k => ν (Function.surjInv sur k)
      map_mul' := sur.forall₂.2 fun a b => by simp only [← map_mul, n5, n1]
      nonneg' := fun _ => n0 _
      eq_zero' := sur.forall.2 fun a => by simp only [n5, Ideal.Quotient.eq_zero_iff_mem]; rfl
      add_le' := sur.forall₂.2 fun a b => by simp only [← map_add, n5]; exact (n2 a b).trans (max_le_add_of_nonneg (n0 a) (n0 b)) }
  let _ := Ideal.Quotient.field I
  exact ⟨A ⧸ I, w.toNormedField, Ideal.Quotient.mk I, fun a => (h a).trans (congrArg 𝓝 (n5 a)).ge, sur⟩

variable {K : Type} [NormedField K] {r : A →+* K} (h : ∀ a : A, Tendsto (fun n => v (a.1 n) ^ p ^ n) F (𝓝 ‖r a‖)) (sur : Function.Surjective r)
include sur

theorem isAlgClosed_ultralimit [IsAlgClosed Ω] : IsAlgClosed K := by
  refine .of_exists_root _ fun P m i => ?_
  obtain ⟨Q, rfl, d, q⟩ := lifts_and_natDegree_eq_and_monic ((mem_lifts _).2 (map_surjective r sur P)) m
  obtain ⟨e, d0⟩ := Nat.exists_eq_succ_of_ne_zero (d ▸ i.natDegree_pos.ne' : Q.natDegree ≠ 0)
  let f : ℕ → A →+* Ω := fun n => (Pi.evalRingHom _ n).comp A.subtype
  choose x hx using fun n => IsAlgClosed.exists_root (Q.map (f n)) (natDegree_pos_iff_degree_pos.1 (by rw [q.natDegree_map, d0]; omega)).ne'
  choose C hC using fun i => (mem _).1 (Q.coeff i).2
  obtain ⟨B, hB⟩ := ((range (e + 1)).image C).bddAbove
  have xA : x ∈ A := (mem _).2 ⟨max B 1, ((eventually_all_finset (range (e + 1))).2 fun i _ => hC i).mono fun n k => not_lt.1 fun l => by
    have l1 := (max_lt_iff.1 l).2
    have := hx n
    rw [IsRoot, eval_map, eval₂_eq_sum_range, sum_range_succ, q.coeff_natDegree, map_one, one_mul, d0, add_eq_zero_iff_eq_neg] at this
    have b := abs_sum_pow_prime_pow_le hv (s := range (e + 1)) (f := fun i => f n (Q.coeff i) * x n ^ i) (n := n) (C := max B 1 * (v (x n) ^ p ^ n) ^ e) (by positivity) fun i o => by
      rw [map_mul, mul_pow, map_pow, pow_right_comm (v (x n))]
      exact mul_le_mul (((k i o).trans (hB (by simpa using ⟨i, by simpa using o, rfl⟩))).trans (le_max_left _ _)) (pow_le_pow_right₀ l1.le (Nat.lt_succ_iff.1 (mem_range.1 o))) (by positivity) (by positivity)
    rw [this, v.map_neg, map_pow, pow_right_comm, pow_succ'] at b
    exact l.not_ge (le_of_mul_le_mul_right b (by positivity))⟩
  refine ⟨r ⟨x, xA⟩, ?_⟩
  rw [eval_map, eval₂_hom, show Q.eval ⟨x, xA⟩ = 0 from Subtype.ext (funext fun n => (eval₂_hom (f n) _).symm.trans ((eval_map _ _).symm.trans (hx n))), map_zero]

include h
theorem completeSpace_of_le_atTop (le : ↑F ≤ (atTop : Filter ℕ)) : CompleteSpace K := by
  classical
  have lf : ∀ (k : K) (C : ℝ), ‖k‖ < C → ∃ a : A, r a = k ∧ ∀ n, v (a.1 n) ^ p ^ n ≤ C := sur.forall.2 fun a C l => by
    have b : ∀ n, v (if v (a.1 n) ^ p ^ n ≤ C then a.1 n else 0) ^ p ^ n ≤ C := fun n => by
      split_ifs with c
      exacts [c, by simpa [hp.out.ne_zero] using (norm_nonneg _).trans l.le]
    refine ⟨⟨_, (mem _).2 ⟨C, .of_forall b⟩⟩, ?_, b⟩
    rw [← sub_eq_zero, ← map_sub, ← norm_le_zero_iff]
    exact le_of_tendsto (h _) (((h a).eventually_le_const l).mono fun n c => by simp [c, hp.out.ne_zero])
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n) (fun n => by positivity) fun u hu => ?_
  choose a a1 a2 using fun i => lf (u (i + 1) - u i) _ (dist_eq_norm (u (i + 1)) _ ▸ hu i _ _ i.le_succ le_rfl)
  have b : ∀ N n, v (∑ i ∈ Ico N n, (a i).1 n) ^ p ^ n ≤ (1 / 2) ^ N := fun N n => abs_sum_pow_prime_pow_le hv (by positivity) fun i o =>
    (a2 i n).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_Ico.1 o).1)
  refine ⟨r ⟨_, (mem _).2 ⟨_, .of_forall (b 0)⟩⟩ + u 0, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)))⟩
  rw [norm_sub_rev, ← sub_sub_eq_add_sub, ← sum_range_sub]
  simp only [← a1]
  rw [← map_sum, ← map_sub]
  refine le_of_tendsto (h _) (((eventually_ge_atTop N).filter_mono le).mono fun n l => (b N n).trans_eq' ?_)
  rw [sum_Ico_eq_sub _ l]
  simp

omit hp hv mem h sur
theorem formalLine_statement_holds : N.LimitFieldStatement := by
  intro p hp Ω _ _ _ v _ hv hc
  obtain ⟨A, mem⟩ := exists_subring_eventually_bounded (p := p) hv (hyperfilter ℕ)
  obtain ⟨K, _, r, h, sur⟩ := exists_normedField_ultralimit hv mem
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have vp : v p = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap (PadicAlgCl p) _), hc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
  choose a ha using fun n => IsAlgClosed.exists_pow_nat_eq (p : Ω)⁻¹ (pow_pos hp.out.pos n)
  have a1 : ∀ n, v (a n) ^ p ^ n = p := fun n => by rw [← map_pow, ha, map_inv₀, vp, inv_inv]
  let _ : NontriviallyNormedField K := ⟨r ⟨a, (mem _).2 ⟨_, .of_forall fun n => (a1 n).le⟩⟩, p1.trans_le (ge_of_tendsto' (h _) fun n => (a1 n).ge)⟩
  have := isAlgClosed_ultralimit hv mem sur
  have := completeSpace_of_le_atTop hv mem h sur Nat.hyperfilter_le_atTop
  have : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (sur.forall₂.2 fun a b => by
    rw [← map_add]; exact le_of_tendsto_of_tendsto' (h _) ((h a).max (h b)) fun n => abs_add_pow_le_max_pow hv _ _ _)
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast r, ← norm_eq_zero]
    exact tendsto_nhds_unique (h _) (((tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg p) (vp ▸ inv_lt_one_of_one_lt₀ p1)).comp
      (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)).mono_left Nat.hyperfilter_le_atTop))
  exact ⟨⟨K, _, A, r, Nat.hyperfilter_le_atTop, mem, h, sur⟩⟩
end ProPGrothendieck.CurveTowers.U
