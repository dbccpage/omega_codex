import Gln.GaussianModel.AllRanks.Growth.Pencil
import Gln.GaussianModel.AllRanks.AmbientModel.ResidueFields.Main

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset

variable {τ : Scale} {k L : Lin} [Tensor k] [World L] {W : AllFields τ L} {B Λ I J ι κ : Type} [Fintype I] [Fintype J] [Finite ι] [Finite κ] {ε ρ a A H θ : ℝ}
  {p : Nat.Primes}

section Stack

variable {K K' : Lin} [Ranked K] [Ranked K']

def stack (M : J → K.Sub Unit) : K.Sub (Option J) := directSumSub₂ (Option.elim · ⊤ M)

variable (K J) in
def diag : K.Sub (Option J) := (⊤ : K.Sub Unit).map (.pull fun _ => ())

theorem rk_stack (M : J → K.Sub Unit) : rk (stack M ⊓ diag J K) = rk (univ.inf M) := by
  rw [← rk_map_eq (X := univ.inf M) (f := .pull fun _ : Option J => ()) fun x _ h => funext fun _ => by simpa using congrFun h none]
  congr 1; ext x; simp [stack, diag, Option.forall]; aesop

theorem spec_stack (φ : Spec K K') (M : J → K.Sub Unit) : rk (φ (stack M) ⊓ φ (diag J K)) = rk (univ.inf fun b => φ (M b)) := by
  have one (K : Lin) [Ranked K] : rk (diag J K) = 1 := (rk_map_eq fun x _ h => funext fun _ => by simpa using congrFun h none).trans (by simp)
  rw [← rk_stack, stack, map_directSumSub, stack, eq_of_le_of_rk_le (show diag J K' ≤ φ (diag J K) by simpa [diag] using φ.map_le (X := (⊤ : K.Sub Unit)) (.pull fun _ : Option J => ())) (by simp [one])]
  congr! with (_ | _); simp

omit [Fintype J] in
theorem excess_inf_le_sum (Z : K.Sub Unit) (s : Finset J) (M : J → K.Sub Unit) : exc Z (s.inf M) ≤ ∑ b ∈ s, exc Z (M b) := by
  induction s using Finset.cons_induction with
  | empty => exact (excess_eq_zero₂.2 le_top).le
  | cons a s n h => rw [inf_cons, sum_cons]; grw [← h, ← excess_inf_inf, inf_idem]

theorem ulim_directSum {K : Lin} [Tensor K] (𝒰 : Ultrafilter ℕ) (M : ℕ → J → K.Sub Unit) : (ulim 𝒰 fun m => directSumSub₂ (M m)) = directSumSub₂ fun b => ulim 𝒰 (M · b) := by
  simp only [directSumSub₂, ultralimit_reindex, ultralimit_pi]

omit [Fintype J] in
theorem rk_inf_filter (s : Finset J) (M : J → K.Sub Unit) (P : J → Prop) [DecidablePred P] {f : J → ℝ} (z : ∀ b ∈ s, 0 ≤ f b)
    (h : ∀ b ∈ s, ¬P b → 1 - rk (M b) ≤ f b) : rk ((s.filter P).inf M) ≤ rk (s.inf M) + ∑ b ∈ s, f b := by
  suffices exc ((s.filter P).inf M) (s.inf M) ≤ ∑ b ∈ s, f b by rw [excess_of_ge₂ (inf_mono (filter_subset ..))] at this; linarith
  refine (excess_inf_le_sum ..).trans (sum_le_sum fun b m => ?_)
  by_cases p : P b
  · exact (excess_eq_zero₂.2 (Finset.inf_le (mem_filter.2 ⟨m, p⟩))).trans_le (z b m)
  · exact (excess_mono₃ le_top le_rfl).trans (by simpa [excess_of_ge₂ (le_top (a := M b))] using h b m p)

end Stack

variable {Y : Rule k B Λ Unit} {𝒞 : Counter Y ρ} {j : SitedFieldEmbedding k L}

section Limit

variable (𝕜 : Residue W p) {T : ℕ → B → Λ → L.Sub Unit}

def reduce (T : ℕ → B → Λ → L.Sub Unit) (b : B) (l : Λ) : 𝕜.k.Sub Unit := 𝕜.lim (T · b l)

theorem point_over (j : SitedFieldEmbedding k L) : 𝕜.point.Over ((udiag _ L).comp j) (𝕜.emb.comp j) := ⟨fun _ => 𝕜.point_udiag _⟩

theorem Counter.Low.ulim (h : ∀ m, 𝒞.Low j (T m)) : 𝒞.Low ((udiag (hyperfilter ℕ) L).comp j) fun b l => Maass.ulim _ (T · b l) := fun b =>
  ge_of_tendsto' (RankTest.tendsto_value _ (fun _ => j) T ⟨𝒞.approx.toLayout, 𝒞.approx.coeffs b⟩) (h · b)

theorem Counter.Low.reduce (h : ∀ m, 𝒞.Low j (T m)) : 𝒞.Low (𝕜.emb.comp j) (reduce 𝕜 T) := fun b =>
  (Low.ulim h b).trans (RankTest.value_le_point (point_over 𝕜 j) ⟨𝒞.approx.toLayout, 𝒞.approx.coeffs b⟩ fun b l => Maass.ulim _ (T · b l))

theorem Factors.dist_reduce (F : Factors I Y.sites) {T : I → ℕ → B → Λ → L.Sub Unit} (h : ∀ i m, 𝒞.Low j (T i m))
    (r : ∀ i, 𝒞.Regular (𝕜.emb.comp j) a (reduce 𝕜 (T i))) (l : a ≤ 𝒞.slack) :
    dist (F.kernel (𝕜.emb.comp j) fun i => reduce 𝕜 (T i)) (𝕜.lim fun m => F.kernel j (T · m)) ≤ (a + 4) * 𝒞.δ * unit I ρ := by
  have on (i) := on_ultralimit (𝒰 := hyperfilter ℕ) (.of_forall fun m => Y.on_val j (T i m))
  rw [Residue.lim, show (ulim (hyperfilter ℕ) fun m => F.kernel j (T · m)) = F.join fun i => ulim _ fun m => Y.val j (T i m) by
    simp only [kernel, join, ultralimit_finsetSup, ultralimit_perm], F.point_join _ on]
  refine F.dist_le (fun _ => Y.on_val ..) (fun i => 𝕜.point.on (on i)) (fun i => by linarith [(r i).corank l, 𝒞.δ_pos]) 𝒞.ρ_pos fun i => ?_
  rw [dist_comm, Y.ultralimit_val_eq_val_comp]
  refine (𝒞.approx.dist_point _ (point_over 𝕜 j) _).trans ?_
  have := (r i).le
  unfold reduce Residue.lim at this; linarith [(Counter.Low.ulim (h i)).le_test]

theorem Approx.exists_placement {w} (E : Approx Y ε w) (j : SitedFieldEmbedding k L) (T : ℕ → B → Λ → L.Sub Unit) {V} (v : PosDiv V) : ∃ g,
    (∀ m, ∑ b, rk (red V (E.input (T m) g) ⊓ red V (j (E.coeffs b))) = E.test j (T m) + E.loss j V (T m)) ∧ ∀ 𝕜 : Residue W p,
      ∑ b, rk (𝕜.lim (fun m => E.input (T m) g) ⊓ 𝕜.lim fun _ => j (E.coeffs b)) = E.test (𝕜.emb.comp j) (reduce 𝕜 T) := by
  obtain ⟨S, c, o, o'⟩ := Site.exists_large ((eventually_countable_forall.2 fun x : ℕ × _ => eventually_on (E.kernels (T x.1) x.2)).and
    (eventually_all.2 fun b => eventually_on (E.coeffs b)))
  obtain ⟨g, f, h⟩ := ((eventually_isFresh c).and (eventually_countable_forall.2 fun m => (E.eventually_test j (T m)).and (E.eventually_loss j v (T m)))).exists
  refine ⟨g, fun m => by simp [← (h m).1, ← (h m).2, Spec.loss], fun 𝕜 => sum_congr rfl fun b _ => ?_⟩
  have on (x) : On _ (perm (g (E.frame x)) (E.kernels (reduce 𝕜 T) x)) := On.image (𝕜.point.on (on_ultralimit (.of_forall fun m => o (m, x)))) _
  rw [← solCount_perm _ _ _ g, Placed.solCount_eq (S := S) ⟨fun x => On.compl (on x) (f.disjoint _), fun n => On.indep (on _) (on _) (f.pairwise n)⟩
    ((𝕜.emb.comp j).on (o' b))]
  congr 2
  · simp only [Residue.lim, spread, ulim_directSum, ultralimit_perm, map_directSumSub, 𝕜.point.map_perm]; rfl
  · exact 𝕜.point_udiag _

theorem exists_place [HasCopies L] {X Z : ℕ → L.Sub ι} {X' Z' : J → ℕ → L.Sub κ} {c b b' : ℝ} (z : 0 ≤ c) (pos : 0 < θ) (l : b < b') (h : letI V := θ • W.splitting.div p
    ∀ m, rk (red V (X m) ⊓ red V (Z m)) + c * ∑ a, rk (red V (X' a m) ⊓ red V (Z' a m)) ≤ b) :
    ∃ 𝕜 : Residue W p, rk (𝕜.lim X ⊓ 𝕜.lim Z) + c * ∑ a, rk (𝕜.lim (X' a) ⊓ 𝕜.lim (Z' a)) < b' := by
  have (o : Option J) : Finite (o.elim ι fun _ => κ) := by cases o <;> assumption
  simp only [mul_sum] at h ⊢
  refine (Residue.exists_rk_inf_lt (W := W) (p := p) (ι := fun o : Option J => o.elim ι fun _ => κ) (a := (·.elim 1 fun _ => c)) (X := Option.rec X X') (Y := Option.rec Z Z')
    (Option.rec zero_le_one fun _ => z) pos l (.of_forall fun m => ?_)).imp fun _ h => ?_
  · rw [Fintype.sum_option, Option.elim_none (1 : ℝ), one_mul]; exact h m
  · rwa [Fintype.sum_option, Option.elim_none (1 : ℝ), one_mul] at h

end Limit

namespace Factors

variable [Nonempty I] (F : Factors I Y.sites) (n : IsNeutral j)
include n

theorem exists_residue [HasCopies L] {T : J → I → ℕ → B → Λ → L.Sub Unit} (pos : 0 < θ) (reg : ∀ b i m, 𝒞.Regular j a (T b i m)) (la : a ≤ 𝒞.slack) (A0 : 0 < A) (lA : A ≤ 𝒞.slack)
    (lucas : ∀ b i m, ∀ x ∈ Y.labels, distAt (θ • W.splitting.div p) (T b i 0 x.1 x.2) (T b i m x.1 x.2) ≤ 𝒞.depth)
    (loss : ∀ b i, 𝒞.approx.loss j (θ • W.splitting.div p) (T b i 0) ≤ 𝒞.δ) (e : 0 < ε) :
    ∃ (𝕜 : Residue W p) (R : Finset J), (∀ b ∈ R, ∀ i, 𝒞.Regular (𝕜.emb.comp j) A (reduce 𝕜 (T b i))) ∧
      rk (R.inf fun b => F.kernel (𝕜.emb.comp j) fun i => reduce 𝕜 (T b i)) ≤ rk (univ.inf fun b => red (θ • W.splitting.div p) (F.kernel j (T b · 0))) + ε +
        Fintype.card J * (((a + A + 13) * 𝒞.δ + 2 * Fintype.card I * (a + 5) / A) * unit I ρ) := by
  classical
  have v := Reduction.posDiv_prime (primeDivisorsOfAllFields W) p pos
  set V := θ • W.splitting.div p
  have ⟨δ0, u0⟩ := And.intro 𝒞.δ_pos (unit_pos I 𝒞.ρ_pos)
  choose g before after using fun b i => 𝒞.approx.exists_placement (W := W) (p := p) j (T b i) v
  have test (b i m) : 𝒞.approx.test j (T b i m) + 𝒞.approx.loss j V (T b i m) ≤ 𝒞.least true + 𝒞.least false + (a + 3) * 𝒞.δ := by
    linarith [abs_le.1 (𝒞.approx.test_add_loss_le j v 𝒞.depth_pos.le (lucas b i m)), (reg b i 0).le, loss b i, 𝒞.mul_depth]
  have near (b m) : dist (red V (F.kernel j (T b · 0))) (red V (F.kernel j (T b · m))) ≤ (a + 9) * 𝒞.δ * unit I ρ :=
    F.distAt_le v (fun _ => Y.on_val ..) (fun _ => Y.on_val ..) (fun i => by linarith [(reg b i 0).corank la]) 𝒞.ρ_pos fun i => by
      linarith [𝒞.approx.distAt_le n v 𝒞.depth_pos.le (lucas b i m), test b i m, (reg b i m).low.le_test, loss b i, 𝒞.mul_depth]
  have move {K : Lin} [Ranked K] (s : Finset J) {M M' : J → K.Sub Unit} {d} (h : ∀ b ∈ s, dist (M b) (M' b) ≤ d) : |rk (s.inf M) - rk (s.inf M')| ≤ #s * d :=
    (abs_rk_sub_le ..).trans ((dist_finsetInf ..).trans (by simpa using sum_le_sum h))
  obtain ⟨𝕜, lt⟩ := exists_place (W := W) (p := p) (X := fun m => stack fun b => F.kernel j (T b · m)) (Z := fun _ => diag J L)
    (X' := fun (x : J × I × Bool) m => 𝒞.approx.input (T x.1 x.2.1 m) (g x.1 x.2.1)) (Z' := fun x _ => j (𝒞.approx.coeffs x.2.2))
    (c := 2 * unit I ρ / (A * 𝒞.δ)) (by positivity) pos (lt_add_of_pos_right _ e) fun m => by
      simp only [spec_stack, Fintype.sum_prod_type]
      exact add_le_add (sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (move univ fun b _ => near b m)).2)
        (mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => sum_le_sum fun i _ => (before b i m).trans_le (test b i m)) (by positivity))
  rw [show (𝕜.lim fun m => stack fun b => F.kernel j (T b · m)) = 𝕜.point (stack fun b => ulim _ fun m => F.kernel j (T b · m)) by
      simp only [Residue.lim, stack, ulim_directSum]; congr! with (_ | _); simp,
    show (𝕜.lim fun _ => diag J L) = 𝕜.point (diag J _) by simp [Residue.lim, diag, ultralimit_map₂], spec_stack] at lt
  simp only [Fintype.sum_prod_type, after, ← Residue.lim.eq_1] at lt
  refine ⟨𝕜, univ.filter fun b : J => ∀ i, 𝒞.Regular (𝕜.emb.comp j) A (reduce 𝕜 (T b i)), by simp, ?_⟩
  have low (b i) := Counter.Low.reduce 𝕜 fun m => (reg b i m).low
  have z (b i) := sub_nonneg.2 (low b i).le_test
  have drop := rk_inf_filter univ (fun b => 𝕜.lim fun m => F.kernel j (T b · m)) (fun b => ∀ i, 𝒞.Regular (𝕜.emb.comp j) A (reduce 𝕜 (T b i)))
    (fun b _ => mul_nonneg (a := 2 * unit I ρ / (A * 𝒞.δ)) (by positivity) (sum_nonneg fun i (_ : i ∈ univ) => z b i)) fun b _ no => by
      obtain ⟨i, no⟩ := not_forall.1 no
      rw [Residue.lim, Spec.rk_eq]
      refine (le_of_tendsto' ((tendsto_rk_ultralimit ..).const_sub 1) fun m => F.corank_kernel (reg b · m) la).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; gcongr
      linarith [not_le.1 fun h => no ⟨low b i, h⟩, single_le_sum (fun i _ => z b i) (mem_univ i)]
  have last := (abs_le.1 (move {b | ∀ i, 𝒞.Regular (𝕜.emb.comp j) A (reduce 𝕜 (T b i))} fun b m => F.dist_reduce 𝕜 (fun i m => (reg b i m).low) (mem_filter.1 m).2 lA)).2
  grw [card_le_univ] at last
  simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at lt drop
  linarith [show 2 * unit I ρ / (A * 𝒞.δ) * (Fintype.card J * Fintype.card I * (a + 5) * 𝒞.δ) = Fintype.card J * (2 * Fintype.card I * (a + 5) / A * unit I ρ) by field_simp]

theorem exists_prime {T : J → I → B → Λ → L.Sub Unit} {P : Finset Nat.Primes} {θ : Nat.Primes → ℝ} (pos : ∀ p, 0 < θ p) (reg : ∀ b i, 𝒞.Regular j a (T b i))
    (la : a ≤ 𝒞.slack) (H0 : 0 < H) (size : ∀ b i, ∀ x ∈ Y.labels, HasSize (T b i x.1 x.2) H 0) {bad : J → Nat.Primes → Prop} [∀ b, DecidablePred (bad b)]
    (rare : ∀ b, ∑ p ∈ P with bad b p, θ p ≤ H) (deep : H * (2 * 𝒞.width + 1 + 2 * Fintype.card I / 𝒞.depth) ≤ 𝒞.δ * ∑ p ∈ P, θ p) :
    ∃ p ∈ P, ∃ R : Finset J, (∀ b ∈ R, ¬bad b p ∧ ∀ i, 𝒞.approx.loss j (θ p • W.splitting.div p) (T b i) ≤ 𝒞.δ) ∧
      rk (R.inf fun b => red (θ p • W.splitting.div p) (F.kernel j (T b))) ≤ rk (univ.inf fun b => F.kernel j (T b)) + Fintype.card J * (4 * 𝒞.δ * unit I ρ) := by
  classical
  have ⟨δ0, u0, w0, h0⟩ := And.intro 𝒞.δ_pos (And.intro (unit_pos I 𝒞.ρ_pos) (And.intro 𝒞.width_pos 𝒞.depth_pos))
  let V p := θ p • W.splitting.div p
  have v (p) : PosDiv (V p) := Reduction.posDiv_prime (primeDivisorsOfAllFields W) p (pos p)
  have deg (p) : ddeg (V p) = θ p := by rw [map_smul, (primeDivisorsOfAllFields W).divisorDegree_div, smul_eq_mul, mul_one]
  obtain ⟨M, bdl, tall, d⟩ : HasSize (stack fun b => F.kernel j (T b)) (Fintype.card J * (2 * (𝒞.width * H) * unit I ρ)) (Fintype.card J * (2 * 𝒞.δ * unit I ρ)) :=
    ((HasSize.pi (s := fun o : Option J => o.elim 0 fun _ => _) (δ := fun o => o.elim 0 fun _ => _) (Option.rec (.of_neutral (Class.top _)) fun b =>
      F.hasSize (fun _ => Y.on_val ..) (fun i => by linarith [(reg b i).corank' la]) 𝒞.ρ_pos (mul_pos w0 H0)
        fun i => 𝒞.approx.hasSize n H0.le (size b i))).reindex _).mono (by simp) (by simp)
  let f b p := (if bad b p then 1 else 0) + ∑ i, 𝒞.approx.loss j (V p) (T b i) / 𝒞.δ
  have z (b p i) := div_nonneg (𝒞.approx.loss_nonneg j (v p) (T b i)) δ0.le
  have mean (b) : ∑ p ∈ P, θ p * f b p ≤ H + Fintype.card I * (2 * (𝒞.width * H) / 𝒞.δ) := by
    simp only [f, mul_add, sum_add_distrib, mul_boole, ← sum_filter, mul_sum]
    rw [sum_comm, ← card_univ, ← nsmul_eq_mul, ← sum_const]; gcongr with i; exacts [rare b, by
      simp only [← mul_div_assoc, ← sum_div]; gcongr
      simpa only [deg] using 𝒞.approx.sum_loss_le j (s := P) (fun p _ => v p) (fun _ _ _ _ => Reduction.prime_inf _ (pos _).le (pos _).le) H0.le (size b i) n]
  have nd : Neutral (diag J L) := Class.map _ (Class.top _)
  obtain ⟨p, m, le⟩ := exists_le_of_sum_le (s := P) (f := fun p => θ p * ((red (V p)).loss M (diag J L) + unit I ρ * ∑ b, f b p))
    (g := fun p => θ p * (Fintype.card J * unit I ρ * 𝒞.δ)) (nonempty_iff_ne_empty.2 fun e => deep.not_gt (by rw [e, sum_empty, mul_zero]; positivity)) <| by
      simp only [mul_add, sum_add_distrib, mul_left_comm (θ _) (unit I ρ), ← sum_mul]
      rw [← mul_sum]; simp only [mul_sum univ]
      grw [sum_comm, sum_le_sum fun b _ => mean b, sum_loss_primes_le (primeDivisorsOfAllFields W) (fun p _ => (pos p).le) bdl nd.1, nd.2, tall]
      rw [Counter.depth, div_div_eq_mul_div] at deep
      simp only [sum_const, card_univ, nsmul_eq_mul]
      linear_combination (Fintype.card J * unit I ρ) * deep
  replace le := le_of_mul_le_mul_left le (pos p)
  refine ⟨p, m, univ.filter fun b : J => ¬bad b p ∧ ∀ i, 𝒞.approx.loss j (V p) (T b i) ≤ 𝒞.δ, fun _ m => (mem_filter.1 m).2, (rk_inf_filter (f := fun b => 2 * unit I ρ * f b p) _ _ _
    (fun b _ => mul_nonneg (by positivity) (add_nonneg (by positivity) (sum_nonneg fun i _ => z b p i))) fun b _ no => ?_).trans ?_⟩
  · rw [Spec.rk_eq]
    refine (F.corank_kernel (reg b) la).trans (le_mul_of_one_le_right (by positivity) ?_)
    simp only [f]; split_ifs with h
    · simpa using sum_nonneg fun i _ => z b p i
    · obtain ⟨i, l⟩ := not_forall.1 (not_and.1 no h)
      simpa using ((one_le_div δ0).2 (not_le.1 l).le).trans (single_le_sum (fun i _ => z b p i) (mem_univ i))
  · have := (red (V p)).loss_le_add (stack fun b => F.kernel j (T b)) (diag J L) M (diag J L)
    rw [Spec.loss, spec_stack, rk_stack, dist_self, dist_comm] at this
    rw [← mul_sum]; linarith [(red (V p)).loss_nonneg M (diag J L)]

end Factors

end Grand.Growth
