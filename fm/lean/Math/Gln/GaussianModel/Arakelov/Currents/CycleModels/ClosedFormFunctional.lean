import Gln.GaussianModel.Arakelov.Currents.CycleModels.KoszulDefects
import Gln.GaussianModel.Varieties.CycleClasses.RiemannRoch
import Gln.GaussianModel.Varieties.Descent.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Current
open Filter Topology Function Finset MulOpposite GaussianFoundations.Laurent Locus
open QuaternionForms hiding mean
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs Blocks Problem Embedded Λ)
open RamanujanBound (copyAlong IsHard)
open Fintype (card)
variable {F R E X α β : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {τ : Maass.Scale} [Divisible τ] {S : Blocks} [Nonempty S.ι]
  [Fintype α] [Fintype β] [moves : Fact (∀ i, S.moving i)]

variable (τ S) in
abbrev grid (e : Site ↪ Site := .refl _) := Grid.full S.locus τ (Fin.valEmbedding (n := S.dim) |>.trans (_root_.Infinite.natEmbedding _) |>.trans e)

instance (e) : (grid τ S e).Fits := ⟨moves.out, Fintype.card_fin _, Grid.sees_full _ (by simpa only [Fintype.card_fin] using exists_finrank moves.out)⟩

variable (S) in
abbrev Index := S.locus.Probe ⊕ {t : ℚ // |t| ≤ 1}

def read (v : MetrisedLineBundle S.Var S.ι → ℝ) (ρ : (S.ι → ℚ) → ℝ) : Index S → ℝ := Sum.elim (·.sum v) fun t => ρ (t.1 • 1)

namespace Infinite
open Sheaf
attribute [local irreducible] Sheaf.mean
variable (𝔓 : Infinite τ γ E) {Q : Grid X S.locus τ} [fits : Q.Fits] {W : Problem S F α} {φ : ∀ ⦃H : 𝔓.Host S.locus⦄, Sheaf H → (S.ι → ℚ) → ℝ} {n : ℕ} {a : S.ι → ℚ}

theorem good (l : S.room + 2 ≤ a) (h : ∀ b ≥ a, γ.defect W (b ·) = 0) : (𝔓.sheaf Q W).Good a := fun b le => by
  obtain ⟨n, H⟩ := 𝔓.exists_defect S
  have pos (k : ℕ) i : 0 < (b + k) i := add_pos_of_pos_of_nonneg ((room_pos S).trans_le (l.trans le i)) k.cast_nonneg
  have zero (k : ℕ) : γ.defect W (b · + k) = 0 := by simpa using h (b + k) (le_add_of_le_of_nonneg le k.cast_nonneg')
  simpa [zero] using ge_of_tendsto' ((ENNReal.tendsto_ofReal ((tendsto_finsetSum (Iic n) fun k _ => γ.tendsto_defect_part W (b · + k)).const_mul (n : ℝ))).add
    (tendsto_finsetSum univ fun (V : Finset (Fin (card S.Var + 1))) _ => ENNReal.tendsto_ofReal ((γ.tendsto_dim_part W ((b + #V) ·)).sub_const (γ.dim W ((b + #V) ·))))) fun s =>
      (defect_le (sheaf_anti (𝔓 := 𝔓) (Q := Q) (W.part_subset s))).trans (add_le_add (H Q (W.part_finite s) (l.trans le) fun k l =>
        single_le_sum (f := fun k : ℕ => γ.defect (W.part s) (b · + k)) (fun _ _ => γ.defect_nonneg) (mem_Iic.2 l)) (by simp only [𝔓.rank_sheaf Q _ (pos _), le_rfl]))

theorem eventually_good (h : γ.IsCycle W) (n : ℕ) : ∀ᶠ a : ℤ in atTop, ∀ {X} (Q : Grid X S.locus τ) [Q.Fits], (𝔓.sheaf Q W).Good (a - n) := by
  obtain ⟨o, h⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (S.room + 2 + n : ℤ), eventually_all.2 fun i => tendsto_intCast_atTop_atTop.eventually_ge_atTop (o i + n)] with a l k _ Q _
  exact 𝔓.good (fun _ => le_sub_iff_add_le.2 (show (S.room + 2 + n : ℚ) ≤ a from mod_cast l)) fun b l => h _ fun i =>
    (le_sub_iff_add_le.2 (k i)).trans (by simpa using Rat.cast_mono (K := ℝ) (l i))

variable {𝔓} in
theorem Sheaf.Adds.eventually_sheaf_grid_eq (h : Adds φ n) (c : γ.IsCycle W) : ∀ᶠ a : ℤ in atTop, φ (𝔓.sheaf (grid τ S) W) a = φ (𝔓.sheaf Q W) a := by
  filter_upwards [𝔓.eventually_good c n, eventually_gt_atTop (n : ℤ)] with a good big
  obtain ⟨u, form, coef, mem⟩ := 𝔓.exists_restrict (grid τ S).legs fits.sees (Fintype.equivFinOfCardEq fits.card).symm
  let g : (𝔓.sheaf (grid τ S) W).Hom (𝔓.sheaf Q W) := ⟨u.compLeft α, fun _ _ => funext fun _ => form .., fun _ _ => funext fun _ => coef.1 .., fun D v i => have i := mem_sheaf.1 i
    mem_sheaf.2 ⟨fun a => ⟨(mem _ _ _ (i.1 a).1).1, mem_integral.2 fun b f m => Set.mem_of_eq_of_mem (s := whole X E) (form ⟨f, m.1⟩ _).symm (coef.2 _ (mem_integral.1 (i.1 a).2 b f m))⟩,
      fun w m => by simpa [row_apply, coef.1] using (mem _ _ _ (i.2 w m)).1⟩⟩
  have ker D : g.ker.obj D = ⊥ := bot_unique fun v i => funext fun a => (mem _ _ _ ((mem_sheaf.1 i.1).1 a).1).2 (congrFun i.2 a)
  rw [h.add (S := g.ker) (.incl fun _ => inf_le_left) g injective_id (fun _ _ => And.right) fun b l =>
    ⟨⟨(good_of_bot ker b l).le, (good _ b l).le, (good _ b l).le⟩, ?_, by simp only [ker]; simp⟩, h.zero ker, zero_add]
  have pos i : 0 < b i := (sub_pos.2 (show (n : ℚ) < a from mod_cast big)).trans_le (l i)
  rw [← ENNReal.ofReal_toReal (Sheaf.rk_ne_top _ le_rfl _), g.rank_coker, adds_rank.zero ker, 𝔓.rank_sheaf _ _ pos, 𝔓.rank_sheaf _ _ pos]; simp

variable (X) in
def matrix (g : Matrix α β F) : (α → X → E) →ₗ[(𝒪 E)ᵐᵒᵖ] β → X → E := .pi fun b => 𝔓.row (copyAlong (half 1) ∘ (g · b))

theorem matrix_form (g : Matrix α β F) (f v) : 𝔓.matrix X g ((𝔓.host α Q).space.form f v) = (𝔓.host β Q).space.form f (𝔓.matrix X g v) :=
  funext fun _ => by simp only [matrix, LinearMap.pi_apply, row_apply, map_sum, Space.comm, Space.pi_form]

theorem matrix_const (g : Matrix α β F) (t v) : 𝔓.matrix X g (𝔓.consts (half 0) t • v) = 𝔓.consts (half 0) t • 𝔓.matrix X g v := funext fun b => by
  have k x : Commute (𝔓.consts (half 0) t) (𝔓.coef (op (copyAlong (half 1) x))) := ((𝔓.consts_lie _ t).apart (𝔓.coef_lie (RamanujanBound.lies_copyAlong ..)) (disjoint_half.preimage _)).commute
  simp [matrix, row_apply, smul_sum, smul_smul, (k _).eq]

theorem row_matrix (g : Matrix α β F) (c : β → F) (v) : 𝔓.row (copyAlong (half 1) ∘ g.mulVec c) v = 𝔓.row (copyAlong (half 1) ∘ c) (𝔓.matrix X g v) := by
  simp [matrix, row_apply, Matrix.mulVec, dotProduct, sum_smul, smul_sum, mul_smul]; exact sum_comm

theorem mark_bot (a) : 𝔓.mark Q ⊥ a = ⊥ := bot_unique <| mark_le.2 fun f ⟨_, h⟩ c => (Submodule.mem_bot _).2 <| funext fun x => by
  have e : Legs.ofMatrix Q.legs (Q.table f x) = Legs.ofMatrix Q.legs 0 := Legs.mk_eq.2 (h.mono fun i h => by
    simp [show Q.table f x i = 0 by ext; simp [Grid.table, show f i _ = 0 from (h _).1]])
  simp [vector, e]

variable {𝔓} in
theorem mem_sheaf_union {U : Problem S F α} {D v} : v ∈ (𝔓.sheaf Q (W ∪ U)).obj D ↔ v ∈ (𝔓.sheaf Q W).obj D ∧ ∀ w ∈ U, 𝔓.row (copyAlong (half 1) ∘ w.2) v ∈ 𝔓.mark Q (marked w.1) D.1 := by
  rw [mem_sheaf, mem_sheaf]; simp only [Set.mem_union, or_imp, forall_and, and_assoc]

variable {𝔓} in
theorem Sheaf.exists_comap {H H' : 𝔓.Host S.locus} (A : Sheaf H) (B : Sheaf H') (G : H.M →ₗ[(𝒪 E)ᵐᵒᵖ] H'.M) (form : ∀ f m, G (H.space.form f m) = H'.space.form f (G m))
    (const : ∀ t m, G (𝔓.consts (half 0) t • m) = 𝔓.consts (half 0) t • G m) : ∃ (V : Sheaf H) (f : V.Hom B), f.map = G ∧ ∀ D v, v ∈ V.obj D ↔ v ∈ A.obj D ∧ G v ∈ B.obj D :=
  ⟨⟨fun D => A.obj D ⊓ (B.obj D).comap G, ⟨And.left, fun h D v m => ⟨A.stable.mem h D v m.1, Set.mem_of_eq_of_mem (s := B.obj _) (form ..) (B.stable.mem h D _ m.2)⟩⟩,
    fun t D v m => ⟨A.fixed t D v m.1, Set.mem_of_eq_of_mem (s := B.obj _) (const ..) (B.fixed t D _ m.2)⟩, fun D m => (A.embeds D m).of _ (Submodule.inclusion_injective inf_le_left)⟩,
    ⟨G, form, const, fun _ _ => And.right⟩, rfl, fun _ _ => .rfl⟩

variable (Q W) in
theorem exists_hom (g : Matrix α β F) (W' : Problem S F β) : ∃ (V : Sheaf (𝔓.host α Q)) (f : V.Hom (𝔓.sheaf Q W')), V.obj ≤ (𝔓.sheaf Q W).obj ∧ f.ker = 𝔓.sheaf Q (W ∪ .ker g) ∧
    ∀ a, V.rank a = (𝔓.sheaf Q (W ∪ W'.comap g)).rank a := by
  obtain ⟨V, f, eq, mem⟩ := exists_comap (𝔓.sheaf Q W) (𝔓.sheaf Q W') (𝔓.matrix X g) (𝔓.matrix_form g) (𝔓.matrix_const g)
  have le : V.obj ≤ (𝔓.sheaf Q (W ∪ W'.comap g)).obj := fun D v m => mem_sheaf_union.2 ⟨((mem D v).1 m).1, Set.forall_mem_image.2 fun w i => by
    rw [Prod.map_snd, row_matrix]; exact (mem_sheaf.1 ((mem D v).1 m).2).2 w i⟩
  refine ⟨V, f, fun D v m => ((mem D v).1 m).1, Sheaf.ext (funext fun D => Submodule.ext fun v => ?_), fun a => (rank_mono le a).antisymm ?_⟩
  · have e : (∀ w ∈ Problem.ker (S := S) g, 𝔓.row (copyAlong (half 1) ∘ w.2) v ∈ 𝔓.mark Q (marked w.1) D.1) ↔ 𝔓.matrix X g v = 0 := by
      rw [Problem.ker, Set.forall_mem_range, funext_iff]; simp only [marked_zero, mark_bot, Submodule.mem_bot, matrix, LinearMap.pi_apply, Pi.zero_apply]
    rw [mem_sheaf_union, e, Hom.ker_obj, Submodule.mem_inf, mem, eq, LinearMap.mem_ker]
    exact and_congr_left fun z => and_iff_left (by rw [z]; exact zero_mem _)
  rw [← sub_nonpos, ← ENNReal.ofReal_eq_zero, ← rk_eq le, ← Submodule.span_eq ((𝔓.sheaf Q (W ∪ W'.comap g)).obj (a, 0)), Rk.span_eq_zero]
  intro v m
  obtain ⟨m, k⟩ := mem_sheaf_union.1 m
  have top b : 𝔓.matrix X g v b ∈ 𝔓.mark Q ⊤ a := by rw [matrix, LinearMap.pi_apply, row_apply]; exact sum_mem fun i _ => coef_mem_mark _ ((mem_sheaf.1 m).1 i).1
  obtain ⟨d, one, int⟩ := 𝔓.exists_integral fits.sees top
  suffices op d • v ∈ V.obj (a, 0) from bot_unique ((Bezout.Rk_span_le this).trans (by rw [one]; simp))
  rw [mem, mem_sheaf (W := W'), LinearMap.map_smul]
  refine ⟨Submodule.smul_mem _ _ m, fun b => ⟨Submodule.smul_mem _ _ (top b), integral_degree.ge (int b)⟩, fun w i => ?_⟩
  rw [LinearMap.map_smul, ← row_matrix]; exact Submodule.smul_mem _ _ (k (w.1, g.mulVec w.2) ⟨w, i, rfl⟩)

variable [Theta.Multipliers R]

set_option maxHeartbeats 800000 in
theorem eventually_test (p : S.locus.Probe) (o : S.ι → ℝ) : ∀ᶠ a : ℤ in atTop, ∃ s C, (∀ b ∈ s, o ≤ b) ∧ γ.IsTest (fun _ _ W => mean p (𝔓.sheaf (grid τ S) W) a) s C := by
  classical
  obtain ⟨⟨n, H⟩, ⟨C₁, bound⟩, ⟨C₂, sub⟩, C₃, near⟩ := 𝔓.exists_defect S, exists_mean_le 𝔓 p, exists_mean_sub 𝔓 p, exists_near 𝔓 p
  generalize (𝔓.test S.locus).n = N at *
  filter_upwards [eventually_ge_atTop (N + S.room + 2 : ℤ), eventually_all.2 fun i => eventually_ge_atTop (⌈o i⌉ + N)] with a big high
  let s := (Icc (a - N) (a + N + n + (card S.Var + 1))).image fun (k : ℤ) (_ : S.ι) => (k : ℝ)
  have one {f : _ → ℝ} (h : ∀ k ∈ s, 0 ≤ f k) (k : ℤ) (l : k ∈ Set.Icc (a - N) (a + N + n + (card S.Var + 1))) := single_le_sum h (mem_image_of_mem _ (mem_Icc.2 l))
  have rank {α : Type} [Fintype α] (W : Problem S F α) {k : ℤ} (l : a - N ≤ k) : (𝔓.sheaf (grid τ S) W).rank k = γ.dim W fun _ => k := by
    simpa using 𝔓.rank_sheaf _ W (a := k) (by simp; omega)
  let M : ℝ := n + 2 ^ (card S.Var + 1)
  refine ⟨s, max C₁ ((C₂ + C₃) * M), forall_mem_image.2 fun k m i => Int.ceil_le.1 (by linarith [high i, mem_Icc.1 m]), fun {α _ W} _ => ?_, fun {α β _ _ W W'} g fin fin' => ?_⟩
  · refine (bound (𝔓.sheaf (grid τ S) W) (a := a) (ε := ∑ b ∈ s, γ.dim W b) fun k l => ?_).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sum_nonneg fun _ _ => γ.dim_nonneg))
    rw [abs_le] at l; rw [← Int.cast_add, rank _ (by omega)]; exact one (f := γ.dim W) (fun _ _ => γ.dim_nonneg) (a + k) ⟨by omega, by omega⟩
  obtain ⟨V, f, le, ker, eq⟩ := 𝔓.exists_hom (grid τ S) W g W'
  have gap {k : ℤ} (l : a - N ≤ k) : γ.gap W g W' (fun _ => k) = (𝔓.sheaf (grid τ S) W).rank k - V.rank k + (Rk ((𝔓.sheaf (grid τ S) W').obj (k, 0)) ((V.obj (k, 0)).map f.map)).toReal := by
    simp only [f.rank_coker, ker, eq, rank _ l, Germs.gap]; ring
  have pos {k : ℤ} (l : a - N ≤ k) := (add_nonneg (sub_nonneg.2 (rank_mono le _)) ENNReal.toReal_nonneg).trans (gap l).ge
  have d {α : Type} [Fintype α] (W : Problem S F α) (k : ℤ) : 0 ≤ γ.defect W fun _ => k := γ.defect_nonneg
  have all : ∀ b ∈ s, 0 ≤ γ.defect W b + γ.defect (W ∪ .ker g) b + γ.defect W' b + γ.gap W g W' b :=
    forall_mem_image.2 fun k m => by linarith [pos (mem_Icc.1 m).1, d W k, d W' k, d (W ∪ .ker g) k]
  have ε0 := sum_nonneg all
  replace one := one all
  generalize ∑ b ∈ s, (γ.defect W b + γ.defect (W ∪ .ker g) b + γ.defect W' b + γ.gap W g W' b) = ε at *
  have defect {α : Type} [Fintype α] {W : Problem S F α} (fin : W.Finite) (h : ∀ k : ℤ, k ∈ Set.Icc (a - N) (a + N + n + (card S.Var + 1)) → γ.defect W (fun _ => k) ≤ ε) (k : ℤ) (l : |k| ≤ N) :=
    have := abs_le.1 l
    H (grid τ S) fin (a := a + k) (ε := ε) (fun _ => show (S.room + 2 : ℚ) ≤ a + k by norm_cast; omega) fun j _ => by simpa using h (a + k + j) ⟨by omega, by omega⟩
  have diff (k : ℤ) (l : k ∈ Set.Icc (a - N) (a + N + n + (card S.Var + 1))) : (𝔓.sheaf (grid τ S) W).rank k - V.rank k ≤ ε := by
    linarith [one k l, d W k, d W' k, d (W ∪ .ker g) k, (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (gap l.1).ge]
  have dW := defect fin fun k l => by linarith [one k l, pos l.1, d W' k, d (W ∪ .ker g) k]
  have dV (k : ℤ) (l : |k| ≤ N) : V.defect (a + k) ≤ .ofReal (M * ε) := by
    have := abs_le.1 l
    grw [defect_le le, dW k l, sum_le_card_nsmul _ _ (ENNReal.ofReal ε) fun U _ => ENNReal.ofReal_le_ofReal (by
      simpa using diff (a + k + #U) ⟨by omega, by have := card_finset_fin_le U; omega⟩), ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    simp [M, add_mul]
  have up : ENNReal.ofReal (n * ε) ≤ .ofReal (M * ε) := by gcongr; simp [M]
  have up' : ε ≤ M * ε := le_mul_of_one_le_left ε0 (le_add_of_nonneg_of_le n.cast_nonneg (one_le_pow₀ one_le_two))
  have x := sub (a := a) le (ε0.trans up') fun k l => ⟨dV k l, (dW k l).trans up, by rw [abs_le] at l; rw [← Int.cast_add]; exact (diff _ ⟨by omega, by omega⟩).trans up'⟩
  have y := near (S := f.ker) (a := a) (.incl fun _ => inf_le_left) f (ε0.trans up') injective_id (fun _ _ => And.right) fun k l =>
    ⟨⟨ker ▸ (defect (fin.union (Set.finite_range _)) (fun k l => by linarith! [one k l, pos l.1, d W' k, d W k]) k l).trans up, dV k l,
      (defect fin' (fun k l => by linarith [one k l, pos l.1, d W k, d (W ∪ .ker g) k]) k l).trans up⟩, ?_, (Rk.eq_zero (Submodule.map_id _).ge).trans_le bot_le⟩
  · grw [← le_max_right]; rw [ker] at y; rw [abs_le] at x y ⊢; constructor <;> linarith
  rw [abs_le] at l
  rw [ENNReal.le_ofReal_iff_toReal_le (Sheaf.rk_ne_top _ le_rfl _) (ε0.trans up'), ← Int.cast_add]
  linarith [one (a + k) ⟨by omega, by omega⟩, d W (a + k), d W' (a + k), d (W ∪ .ker g) (a + k), gap (k := a + k) (by omega), rank_mono le (a + k : ℤ)]

theorem eventually_parts (p : S.locus.Probe) (h : γ.IsCycle W) :
    ∀ᶠ a : ℤ in atTop, Tendsto (fun s => mean p (𝔓.sheaf (grid τ S) (W.part s)) a) atTop (𝓝 (mean p (𝔓.sheaf (grid τ S) W) a)) := by
  obtain ⟨⟨n, H⟩, ⟨C, sub⟩, o, zero⟩ := 𝔓.exists_defect S, exists_mean_sub 𝔓 p, eventually_atTop.1 h
  generalize (𝔓.test S.locus).n = N at *
  filter_upwards [𝔓.eventually_good h N, eventually_ge_atTop (N + S.room + 2 : ℤ), eventually_all.2 fun i => eventually_ge_atTop (⌈o i⌉ + N)] with a good big high
  refine Metric.tendsto_nhds.2 fun δ pos => ?_
  obtain ⟨ε, pos, lt⟩ := exists_pos_mul_lt pos C
  obtain ⟨η, η0, le⟩ := exists_pos_mul_lt pos n
  refine ((eventually_all_finset (Icc (-N : ℤ) N)).2 fun k m => ?_).mono fun s h => (sub (a := a) (sheaf_anti (W.part_subset s)) pos.le fun k l => h k (mem_Icc.2 (abs_le.1 l))).trans_lt lt
  rw [mem_Icc] at m
  have two : (S.room + 2 : S.ι → ℚ) ≤ a + k := fun _ => show (S.room + 2 : ℚ) ≤ a + k by norm_cast; omega
  simp only [𝔓.rank_sheaf _ _ fun i => (room_pos S).trans_le (two i), sub_le_iff_le_add]
  filter_upwards [(eventually_all_finset (Iic n)).2 fun j _ => (γ.tendsto_defect_part W fun _ => (a + k + j : ℤ)).eventually_le_const
    ((zero _ fun i => Int.ceil_le.1 (by have := high i; omega)).trans_lt η0), (γ.tendsto_dim_part W _).eventually_le_const (lt_add_of_pos_left _ pos)] with s d l
  exact ⟨(good _ _ fun _ => show (a - N : ℚ) ≤ a + k by norm_cast; omega).trans_le bot_le,
    (H _ (W.part_finite s) two (by simpa using d)).trans (ENNReal.ofReal_le_ofReal le.le), l⟩

def reads (i : Index S) ⦃H : 𝔓.Host S.locus⦄ (T : Sheaf H) (a : S.ι → ℚ) : ℝ := i.elim (mean · T a) fun t => T.rank (a + t.1 • 1)

theorem adds_reads : ∀ i : Index S, Adds (𝔓.reads i) ((𝔓.test S.locus).n + 1)
  | .inl p => (adds_mean p).mono (by simp)
  | .inr t => (adds_rank_at (n := 1) t.2).mono (by simp)

variable [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] [γ.HasSections] (Z : RamanujanBound.Variety Qbar) [Embedded Z S]

open Polynomial in
theorem _root_.Arakelov.Current.exists_hilbert (x : Λ Z γ) : ∃ p : ℝ[X], (∀ t, p.eval t = Λ.chi (Λ.line Z γ (fun _ => t) * x)) ∧ p.eval 0 = Λ.chi x := by
  refine ⟨∑ k ∈ range (S.dim + 1), monomial k ((k.factorial : ℝ)⁻¹ * Λ.chi ((∑ j, Λ.ω Z γ j) ^ k * x)), fun t => ?_, by simp [eval_finsetSum, sum_range_succ']⟩
  simp only [Λ.line, ← smul_sum, _root_.smul_pow, sum_mul, smul_mul_assoc, map_sum, map_smul, eval_finsetSum, eval_monomial, smul_eq_mul]; congr! 1; ring

theorem exists_reading_linearForm (i : Index S) : ∃ s : Λ Z γ →ₗ[ℝ] ℝ, (∀ t x, i = .inr t → s x = Λ.chi (Λ.line Z γ (fun _ => t.1) * x)) ∧
    ∀ {α : Type} [Fintype α] {W : Problem S F α}, γ.IsCycle W → Value (fun k => 𝔓.reads i (𝔓.sheaf (grid τ S) W) k) (s (γ.cl Z W)) := by
  obtain p | t := i
  · let C := Σ (α : Type) (_ : Fintype α), {W : Problem S F α // γ.IsCycle W}
    let _ (W : C) := W.2.1
    have this (W : C) : ∃ x, Value (fun k => mean p (𝔓.sheaf (grid τ S) W.2.2.1) k) x := by
      obtain ⟨o, good⟩ := (𝔓.eventually_good W.2.2.2 (𝔓.test S.locus).n).exists
      obtain ⟨b, -, e⟩ := exists_lagrange (card S.Var) o
      exact ⟨_, (Value.sum (fun j => ⟨b j, rfl, .of_forall fun _ => rfl⟩) ..).congr (.symm (eventually_atTop.2 ⟨_, e _ <| by
        simpa using (adds_mean p).recurs (a := 0) (o := o) unimodular_axes (by simpa using good (grid τ S))⟩))⟩
    choose x h using this
    obtain ⟨s, e⟩ := (Finsupp.linearCombination ℝ fun W : C => γ.cl Z W.2.2.1).range_dualMap_eq_dualAnnihilator_ker.ge <|
      (Submodule.mem_dualAnnihilator (Finsupp.linearCombination ℝ x)).2 fun c z => show ∑ W ∈ c.support, c W * x W = 0 from
        (Value.sum h c.support c).unique (g := 0) (y := 0) ⟨0, by simp⟩ <| by
        obtain ⟨o, H⟩ := (Germs.tests_sum_eq_zero_iff_sum_cl_eq_zero (X := Z) (γ := γ) (α := fun W : C => W.1) (W := fun W => W.2.2.1) c.support c (·.2.2.2)).2 z
        filter_upwards [𝔓.eventually_test p o, (eventually_all_finset c.support).2 fun W _ => 𝔓.eventually_parts p W.2.2.2] with a ⟨s, C, l, test⟩ lim
        rw [Pi.zero_apply, ← H _ s C l test]; exact sum_congr rfl fun W m => by rw [(lim W m).limUnder_eq]
    exact ⟨s, by simp, fun {α f W} c => by convert! h ⟨α, f, W, c⟩; simpa using congr($e (.single ⟨α, f, W, c⟩ 1))⟩
  refine ⟨Λ.chi.toLinearMap ∘ₗ .mulLeft ℝ (Λ.line Z γ fun _ => t.1), by rintro _ _ ⟨⟩; rfl, fun {α _ W} c => ?_⟩
  obtain ⟨⟨p, e, -⟩, o, h⟩ := exists_hilbert Z (γ.cl Z W), eventually_atTop.1 c
  refine ⟨p.taylor (t.1 : ℝ), by simp [Polynomial.taylor_eval, e], ?_⟩
  filter_upwards [eventually_gt_atTop 1, eventually_all.2 fun i => tendsto_intCast_atTop_atTop.eventually_ge_atTop (o i - t.1)] with a l k
  refine (𝔓.rank_sheaf _ W fun _ => by qify at l; simp; linarith [abs_le.1 t.2]).trans ((Germs.dim_eq_chi (X := Z) fun b l => h b (le_trans (fun i => by simpa using k i) l)).trans ?_)
  simp [Polynomial.taylor_eval, e, moves.out]

def reading : Λ Z γ →ₗ[ℝ] Index S → ℝ := .pi fun i => (𝔓.exists_reading_linearForm Z i).choose

theorem reading_inr_eq_chi (x t) : 𝔓.reading Z x (.inr t) = Λ.chi (Λ.line Z γ (fun _ => t.1) * x) := (𝔓.exists_reading_linearForm Z _).choose_spec.1 t x rfl

theorem value_reads_sheaf_reading (Q : Grid X S.locus τ) [Q.Fits] (c : γ.IsCycle W) (i) : Value (fun k => 𝔓.reads i (𝔓.sheaf Q W) k) (𝔓.reading Z (γ.cl Z W) i) :=
  ((𝔓.exists_reading_linearForm Z i).choose_spec.2 c).congr ((𝔓.adds_reads i).eventually_sheaf_grid_eq c)

variable (S) in
def _root_.Arakelov.Current.volumes : Submodule ℝ ((Index S → ℝ) × Module.Dual ℂ (Hodge.Form S)) := .span ℝ {(read v ρ, current h) | (v) (ρ) (h : S.locus.IsVolume v ρ)}

def has : Submodule ℝ (Λ Z γ × Module.Dual ℂ (Hodge.Form S)) := (volumes S).comap ((𝔓.reading Z).prodMap .id)

end Infinite
end Arakelov.Current
