import Gln.GaussianModel.AllRanks.Base.Layer
import Gln.GaussianModel.MaassForms.Descent.Counting.Monoid
import Gln.GaussianModel.MaassForms.Descent.Counting.LinearGrowth
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Places.Main

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass.Descent.Counting Filter Topology Finset Real
open Maass hiding Sys
open Maass.Descent (hull degree Steady)
open GaussianFoundations.Integers (constants)

variable {Ω Ω' : Lin} [World Ω] [World Ω'] {A B I : Ω.Sub Unit} {M N V : Sys Ω} {c s t u D ε : ℝ} {f : Ω.Sub Unit → ℝ} {α : Type*}

namespace Keeps
variable {σ : SitedFieldEmbedding Ω Ω'} (h : Keeps σ c)
include h

theorem hull_eq (p : 0 ≤ u) (A : Ω.Sub Unit) : hull (σ A) u = hull A u := by
  have m := isMinimiser (k := constants Ω) (Class.top _) p A
  rw [Base.hull_eq, Base.hull_eq, m.eq, ← σ.excess_hom_eq, ← σ.excess_hom_eq _ A, ← (h.minimiser m).eq]; simp

theorem entropy_eq (A : Ω.Sub Unit) : entropy (σ A) = entropy A := congrArg (· - 1) (area_congr fun u p => by simp [profile, h.hull_eq p])

theorem isBlock (b : IsBlock t D I) : IsBlock (c * t) (c * D) (σ I) := by
  obtain ⟨I', q, o, a, b⟩ := b
  have z := h.pos
  have k := h.bdl q.1
  refine ⟨σ I', ⟨k, h.bdl q.2, by simpa using q.3⟩, by simpa using o, ?_, ?_⟩
  · have := h.sub t q.1
    have e := h0_sub_h1 ⊥ (σ I') (c * t)
    rw [a.h0_eq (subbundle q.1) (by simp)] at this
    simp only [ht_bot, rk_bot, h.ht_eq q.1, Emb.rk_eq] at this e
    rw [slopesGe_iff (subbundle k), neg_neg]; linarith
  have emb := measurableEmbedding_mulLeft₀ z.ne'
  have e : slopes (σ I') ⊤ = (slopes I' ⊤).map (c * ·) := slopes_eq (quotient k) (emb.integrable_map_iff.2 ((integrable_slopes (quotient q.1)).const_mul c))
    fun w => by
      obtain ⟨w, rfl⟩ : ∃ x, c * x = w := ⟨_, mul_div_cancel₀ w z.ne'⟩
      rw [emb.integral_map, (h.quot w q.1).antisymm ((le_div_iff₀' z).1 (h0_le (quotient q.1) fun X x l _ => (le_div_iff₀' z).2 (by
        have := le_h0 (quotient k) (h.bdl x) (σ.mono l) le_top (c * w)
        simp only [h.ht_eq q.1, h.ht_eq x, Emb.rk_eq] at this; linarith))), h0_eq_integral (quotient q.1), ← MeasureTheory.integral_const_mul]
      simp [mul_max_of_nonneg _ _ z.le, mul_add]
  have cancel (x) : -(c * t)⁻¹ * (c * x) = -t⁻¹ * x := by field_simp
  simpa only [laplace, e, emb.integral_map, cancel, Emb.rk_eq] using b

end Keeps

variable (Ω) in
structure Frob where
  emb : ℝ → SitedFieldEmbedding Ω Ω
  one (A : Ω.Sub Unit) : emb 1 A = A
  mul {s t : ℝ} (A : Ω.Sub Unit) : 0 < s → 0 < t → emb (s * t) A = emb s (emb t A)
  keeps {t : ℝ} : 0 < t → Keeps (emb t) t
  steady {A : Ω.Sub Unit} {t : ℕ → ℝ} : Bdl A → (∀ n, 1 ≤ t n) → Steady fun n => emb (t n) A

noncomputable def sdeg (N : Sys Ω) : ℝ := degree N.kernel
noncomputable def systemProfile (N : Sys Ω) : ℝ → ℝ := profile N.kernel
noncomputable def sent (N : Sys Ω) : ℝ := entropy N.kernel
noncomputable def size (f : Ω.Sub Unit → ℝ) (N : Sys Ω) : ℝ := f N.kernel / (1 - rk N.kernel)

section
variable (a : N.Is A)
include a

theorem bounded_kernel_iff : Bdl N.kernel ↔ Bdl A := by obtain ⟨g, rfl⟩ := Sys.is_iff.1 a; simp
theorem systemDeg_eq (b : Bdl A) : sdeg N = degree A := by obtain ⟨g, rfl⟩ := Sys.is_iff.1 a; simp [sdeg, degree, ht_perm g ((subbundle_perm_iff g).1 b)]
theorem sysProfile_eq_profile : systemProfile N = profile A := by obtain ⟨g, rfl⟩ := Sys.is_iff.1 a; simp [systemProfile]
theorem sent_eq : sent N = entropy A := by obtain ⟨g, rfl⟩ := Sys.is_iff.1 a; simp [sent]
theorem size_eq (h : IsGauge (constants Ω) ⊤ f) : size f N = f A / (1 - rk A) := by obtain ⟨g, rfl⟩ := Sys.is_iff.1 a; simp [size, h.perm]

theorem of_is {P : Ω.Sub Unit → Prop} (b : N.Is B) (H : ∀ {A}, P A → ∀ g, P (perm g A)) (p : P A) : P B :=
  let ⟨g, e⟩ := a.exists_perm b; e ▸ H p g

end

variable (Ω) in
def finite : Submonoid (Sys Ω) where
  carrier := {N | Bdl N.kernel}
  one_mem' := (bounded_kernel_iff Sys.is_one).2 (Class.bot _)
  mul_mem' {M N} m n := let ⟨_, b, i⟩ := N.exists_indep M.kernel; (bounded_kernel_iff (M.is_kernel.mul b i)).2 (Bdl.sup m ((bounded_kernel_iff b).1 n))

theorem systemDeg_nonneg (n : N ∈ finite Ω) : 0 ≤ sdeg N := div_nonneg (ht_nonneg n) (sub_nonneg.2 (rk_le_one _))

theorem systemDeg_mul (m : M ∈ finite Ω) (n : N ∈ finite Ω) : sdeg (M * N) = sdeg M + sdeg N := by
  obtain ⟨B, b, i⟩ := N.exists_indep M.kernel
  replace n := (bounded_kernel_iff b).1 n
  have := target_pos.2 b.ne_top
  have := target_pos.2 M.is_kernel.ne_top
  rw [systemDeg_eq (M.is_kernel.mul b i) (Bdl.sup m n), systemDeg_eq b n, sdeg, degree, degree, degree, target_sup i, i.ht_sup m n]; field_simp

theorem systemDeg_prod (s : Finset α) {N : α → Sys Ω} (n : ∀ a, N a ∈ finite Ω) : sdeg (∏ a ∈ s, N a) = ∑ a ∈ s, sdeg (N a) := by
  induction s using Finset.cons_induction with
  | empty => simp [systemDeg_eq (Ω := Ω) Sys.is_one (Class.bot _), degree]
  | cons a s _ ih => rw [prod_cons, sum_cons, systemDeg_mul (n a) (prod_mem fun a _ => n a), ih]

theorem sysProfile_le_mul (r : (constants Ω).Rich) (p : 0 ≤ u) (M N : Sys Ω) : systemProfile M u ≤ systemProfile (M * N) u := by
  obtain ⟨B, b, i⟩ := N.exists_indep M.kernel
  have := target_pos.2 b.ne_top
  have := target_pos.2 M.is_kernel.ne_top
  have ⟨S, o, o'⟩ := i
  have h := le_unnormalisedHull_inf_sup r p (Class.top _) (Class.top _) (Class.top _) o (Class.top _) o'
  rw [excess_top_unit₂, top_inf_eq, ← hull_eq, ← hull_eq] at h
  rw [sysProfile_eq_profile (M.is_kernel.mul b i), systemProfile, profile, profile, target_sup i]
  field_simp; exact h

theorem sent_le_mul (r : (constants Ω).Rich) (M N : Sys Ω) : sent M ≤ sent (M * N) := by
  have := area_linear (profile_profile M.kernel) (profile_profile (M * N).kernel) (profile_profile M.kernel) 1 1 0 fun u p => by
    simpa [systemProfile] using sysProfile_le_mul r (zero_le_one.trans p) M N
  simpa [sent, entropy] using this

section
variable (h : IsGauge (constants Ω) ⊤ f)
include h

theorem size_mul (M N : Sys Ω) : size f (M * N) ≤ size f M + 2 * size f N := by
  obtain ⟨B, b, i⟩ := N.exists_indep M.kernel
  have := target_pos.2 b.ne_top
  have := target_pos.2 M.is_kernel.ne_top
  rw [size_eq (M.is_kernel.mul b i) h, size_eq b h, size, target_sup i]
  field_simp; linarith [h.mul trivial trivial i]

theorem size_prod (s : Finset α) (N : α → Sys Ω) : size f (∏ a ∈ s, N a) ≤ 2 * ∑ a ∈ s, size f (N a) := by
  induction s using Finset.cons_induction with
  | empty => simp [size_eq Sys.is_one h, h.bot]
  | cons a s _ ih => rw [prod_cons, sum_cons, mul_comm]; linarith [size_mul h (∏ a ∈ s, N a) (N a)]

end

theorem isBlock_pow (b : IsBlock t D N.kernel) (p : 0 < t) : ∀ n : ℕ, IsBlock t (n * D) (N ^ n).kernel
  | 0 => by simpa using of_is Sys.is_one (Sys.is_kernel _) IsBlock.perm (isBlock_neutral (Ω := Ω) (Class.bot _) p)
  | n + 1 => by
    obtain ⟨B, k, i⟩ := N.exists_indep (N ^ n).kernel
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact of_is ((Sys.is_kernel _).mul k i) (Sys.is_kernel _) IsBlock.perm
      ((isBlock_pow b p n).sup (of_is N.is_kernel k IsBlock.perm b) i (Sys.is_kernel _).ne_top k.ne_top)

theorem sysProfile_mul_le_add_of_near (a : V.Is A) (b : N.Is B) (d : 2 * dist B A ≤ ε * (1 - rk A)) (p : 0 ≤ u) (M : Sys Ω) : systemProfile (M * V) u ≤ systemProfile (M * N) u + ε * u := by
  obtain ⟨S, c, oA, oB⟩ := Maass.Sys.exists_sites A B
  obtain ⟨g, o⟩ := exists_on_compl c M.kernel
  have m := M.is_kernel.perm g
  generalize perm g M.kernel = K at o m
  have i := (On.indep_compl oA o).symm
  have j := (On.indep_compl oB o).symm
  have k := target_pos.2 m.ne_top
  have h := unnormalisedHull_le_add_kernel (k := constants Ω) p ⊤ (K ⊔ A) (K ⊔ B)
  have e := excess_sup_pow₂ j.symm i.symm
  have z := (profile_profile (K ⊔ B)).nonneg p
  simp only [show K.pow Unit = K by simp, sup_comm _ K] at e
  rw [← hull_eq, ← hull_eq, ← mul_profile _ p, ← mul_profile _ p, target_sup i, target_sup j, e] at h
  rw [sysProfile_eq_profile (m.mul a i), sysProfile_eq_profile (m.mul b j)]
  refine le_of_mul_le_mul_left ?_ (mul_pos k (target_pos.2 a.ne_top))
  linear_combination h + (1 - rk K) * (u * (d + excess_le_dist₂ B A) + dist B A * (profile_profile (K ⊔ B)).le_self p +
    profile (K ⊔ B) u * neg_le_of_abs_le (abs_rk_sub_le B A))

namespace Frob
variable (φ : Frob Ω)

noncomputable def flow (t : ℝ) : Sys Ω →* Sys Ω := Sys.map (φ.emb t)

theorem is_flow (t : ℝ) (a : N.Is A) : (φ.flow t N).Is (φ.emb t A) := a.map _
theorem flow_one (N : Sys Ω) : φ.flow 1 N = N := (φ.is_flow 1 N.is_kernel).eq (by rw [φ.one]; exact N.is_kernel)

theorem flow_flow (p : 0 < s) (q : 0 < t) (N : Sys Ω) : φ.flow s (φ.flow t N) = φ.flow (s * t) N :=
  (φ.is_flow s (φ.is_flow t N.is_kernel)).eq (φ.mul _ p q ▸ φ.is_flow _ N.is_kernel)

theorem flow_mem (p : 0 < t) (n : N ∈ finite Ω) : φ.flow t N ∈ finite Ω := (bounded_kernel_iff (φ.is_flow t N.is_kernel)).2 ((φ.keeps p).bdl n)
theorem sent_flow (p : 0 < t) (N : Sys Ω) : sent (φ.flow t N) = sent N := (sent_eq (φ.is_flow t N.is_kernel)).trans ((φ.keeps p).entropy_eq _)

theorem systemDeg_flow (p : 0 < t) (n : N ∈ finite Ω) : sdeg (φ.flow t N) = t * sdeg N := by
  rw [systemDeg_eq (φ.is_flow t N.is_kernel) ((φ.keeps p).bdl n), sdeg, degree, degree, (φ.keeps p).ht_eq n, Emb.rk_eq, mul_div_assoc]

noncomputable def block (N : Sys Ω) (D : ℝ) (n : ℕ) : Sys Ω := φ.flow (D / (n * sdeg N)) N ^ n

section
variable (m : N ∈ finite Ω) (d : 0 < sdeg N) (p : 0 < D) {n : ℕ}
include d p

theorem size_block (h : IsGauge (constants Ω) ⊤ f) (z : 0 < n) (le : ∀ t > 0, size f (φ.flow t N) ≤ t * s) (q : 0 < t) :
    size f (φ.flow t (φ.block N D n)) ≤ t * (2 * s / sdeg N * D) := by
  have := size_prod h (range n) fun _ => φ.flow (t * (D / (n * sdeg N))) N
  rw [prod_const, sum_const, card_range, nsmul_eq_mul] at this
  rw [block, map_pow, φ.flow_flow q (by positivity)]
  grw [this, le _ (by positivity)]
  exact le_of_eq (by field_simp)

include m

theorem eventually_block (q : 0 < t) (lt : c < D) :
    ∀ᶠ n in atTop, 0 < n ∧ φ.block N D n ∈ finite Ω ∧ sdeg (φ.block N D n) = D ∧ IsBlock t c (φ.block N D n).kernel := by
  have r := target_pos.2 N.is_kernel.ne_top
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < sdeg N * t / D by positivity)).eventually
    (eventually_isBlock (D := c / D * sdeg N) m ((lt_div_iff₀ r).1 (mul_lt_of_lt_one_left d ((div_lt_one p).2 lt))))] with n z b
  have θ : 0 < D / (n * sdeg N) := by positivity
  have k := φ.flow_mem θ m
  refine ⟨z, pow_mem k n, ?_, ?_⟩
  · rw [block, pow_eq_prod_const, systemDeg_prod _ fun _ => k, sum_const, card_range, nsmul_eq_mul, φ.systemDeg_flow θ m]; field_simp
  · have := isBlock_pow (of_is (φ.is_flow _ N.is_kernel) (Sys.is_kernel _) IsBlock.perm ((φ.keeps θ).isBlock b)) (by positivity) n
    rw [block]; convert this using 1 <;> field_simp

end

noncomputable def tower (N : Sys Ω) (θ : ℝ) (j : ℕ) : Sys Ω := ∏ i ∈ range j, φ.flow (θ ^ (i + 1)) N

section
variable {θ : ℝ} (p : 0 < θ) (lt : θ < 1)
include p lt

omit φ in
theorem sum_pow_le (j : ℕ) : ∑ i ∈ range j, θ ^ (i + 1) ≤ θ / (1 - θ) := by
  simpa [sum_Ico_eq_sum_range, add_comm 1] using geom_sum_Ico_le_of_lt_one (m := 1) (n := j + 1) p.le lt

theorem size_tower (h : IsGauge (constants Ω) ⊤ f) (z : 0 ≤ s) (le : ∀ t > 0, size f (φ.flow t N) ≤ t * s) (j) :
    size f (φ.tower N θ j) ≤ 2 * (θ / (1 - θ) * s) := by
  grw [tower, size_prod h, sum_le_sum fun i _ => le _ (pow_pos p (i + 1)), ← sum_mul, sum_pow_le p lt]

variable (m : N ∈ finite Ω)
include m

theorem systemDeg_tower (j) : φ.tower N θ j ∈ finite Ω ∧ sdeg (φ.tower N θ j) ≤ θ / (1 - θ) * sdeg N := by
  have k (i : ℕ) := φ.flow_mem (pow_pos p (i + 1)) m
  refine ⟨prod_mem fun i _ => k i, ?_⟩
  simp only [tower, systemDeg_prod _ k, φ.systemDeg_flow (pow_pos p _) m, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_pow_le p lt j) (systemDeg_nonneg m)

theorem exists_slow (z : 0 < ε) : ∃ j, sent (φ.tower N θ j * N) - sent (φ.tower N θ j) ≤ 2 * ε - log θ := by
  by_contra! h
  have lower (j : ℕ) : sent (φ.tower N θ 0) + j * (2 * ε - log θ) ≤ sent (φ.tower N θ j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have : φ.tower N θ (j + 1) = φ.flow θ (φ.tower N θ j * N) := by
        simp only [tower, prod_range_succ', map_mul, map_prod, φ.flow_flow p (pow_pos p _), ← pow_succ', zero_add, pow_one]
      rw [this, φ.sent_flow p]; push_cast; linarith [h j]
  have one (n : ℕ) : 1 ≤ θ⁻¹ ^ n := one_le_pow₀ ((one_le_inv₀ p).2 lt.le)
  obtain ⟨C, upper⟩ := growth (e := 1 - rk N.kernel) (φ.steady m one) (fun n => (φ.keeps (by positivity)).bdl m) (by simp) (target_pos.2 N.is_kernel.ne_top) z
  obtain ⟨S, c, o⟩ := exists_on N.kernel
  obtain ⟨g, copies, -⟩ := exists_copies ℕ Set.countable_empty c Set.countable_empty (by simp)
  obtain ⟨d, d1, deg⟩ : ∃ d ≥ 1, θ / (1 - θ) * sdeg N ≤ d := ⟨_, le_max_left .., le_max_right ..⟩
  obtain ⟨j, j0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const z).eventually_gt_atTop
    (C + log d - sent (φ.tower N θ 0)))).exists
  have q : 0 < θ⁻¹ ^ j := by positivity
  let A (i : ℕ) := perm (g i) (φ.emb (θ⁻¹ ^ (j - (i + 1))) N.kernel)
  have ind : Pairwise fun a b => Indep (A a) (A b) := fun a b n => On.indep (On.image (SitedFieldEmbedding.on _ o) _) (On.image (SitedFieldEmbedding.on _ o) _) (copies.pairwise n)
  have is : (φ.flow (θ⁻¹ ^ j) (φ.tower N θ j)).Is ((range j).sup A) := by
    rw [tower, map_prod, prod_congr rfl (g := fun i => φ.flow (θ⁻¹ ^ (j - (i + 1))) N) fun i l => by
      rw [φ.flow_flow q (pow_pos p _), pow_sub₀ _ (by positivity) (mem_range.1 l)]; simp]
    exact Sys.is_prod _ (fun i => (φ.is_flow _ N.is_kernel).perm _) ind
  obtain ⟨fin, le⟩ := φ.systemDeg_tower p lt m j
  have := upper A (fun _ => ⟨_, _, rfl⟩) ind j j0 (θ⁻¹ ^ j * d) (one_le_mul_of_one_le_of_one_le (one j) d1)
    (by rw [← systemDeg_eq is ((bounded_kernel_iff is).1 (φ.flow_mem q fin)), φ.systemDeg_flow q fin]; grw [le, deg])
  rw [← sent_eq is, φ.sent_flow q, log_mul q.ne' (by positivity), log_pow, log_inv] at this
  linarith [lower j]

end
end Frob
end Grand.Base
