import Gln.GaussianModel.Cohomology.Classes.Sheaf.Koszul
import Gln.GaussianModel.Cohomology.Rank.Main

namespace RamanujanBound.Variety.Rep
open CategoryTheory Function GaussianCohomology Filter Finset TensorProduct

variable {k : Type} [Field k] {X : Variety k} {g h : X.G} {i n w : ℕ} {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] {E F G : X.Rep R}

theorem Like.dimH (e : E.Like F) : E.dimH = F.dimH := funext₂ fun i g => realModuleDim_congr (e.nonempty_cohomology_part_equiv i g).some
@[simp] theorem dimH_twist (E : X.Rep R) (h : X.G) (i : ℕ) (g : X.G) : (E.twist h).dimH i g = E.dimH i (g + h) := realModuleDim_congr (E.twistH ..)
theorem dimH_of_good (h : E.Good g) : E.dimH 0 g = rdim R (E.Part g) := (realModuleDim_congr (.ofBijective _ (bijective_toCohomology_part h))).symm
theorem dimH_of_bot (z : E.cohomologyDegreePart i g = ⊥) : E.dimH i g = 0 := have := degreeCohomology_eq_bot_iff.1 z; realDim_of_subsingleton
theorem dimH_nonneg (E : X.Rep R) (i : ℕ) (g : X.G) : 0 ≤ E.dimH i g := realModuleDim_nonneg

variable [X.Projective]

theorem dimH_times (V : Type) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] [Module.Finite R V]
    {M : X.Mod} (c : X.Coherent M) (i : ℕ) (g : X.G) : (M.times R V).dimH i g = M.h i g * rdim R V := by
  exact (realModuleDim_congr (powerH R V c i g)).trans (by simp)

theorem dimH_of_width (E : X.Rep R) (l : X.width ≤ i) (g : X.G) : E.dimH i g = 0 := dimH_of_bot (E.degreeCohomology_eq_bot_of_width_le l g)

theorem Fine.sum (f : E.Fine g) (c : ℝ) : ∑ i ∈ range X.width, c ^ i * E.dimH i g = E.dimH 0 g := by
  have := sum_range_succ (fun i => c ^ i * E.dimH i g) X.width
  simpa [sum_range_succ', dimH_of_bot (f.higher _), E.dimH_of_width le_rfl] using this.symm

theorem Fine.total (f : E.Fine g) : E.total g = E.dimH 0 g := by simpa [Rep.total] using f.sum 1
theorem Fine.chi (f : E.Fine g) : E.chi g = E.dimH 0 g := f.sum _
theorem total_nonneg (E : X.Rep R) (g : X.G) : 0 ≤ E.total g := sum_nonneg fun _ _ => E.dimH_nonneg ..
@[simp] theorem total_twist (E : X.Rep R) (h g : X.G) : (E.twist h).total g = E.total (g + h) := by simp only [total, dimH_twist]
@[simp] theorem chi_twist (E : X.Rep R) (h g : X.G) : (E.twist h).chi g = E.chi (g + h) := by simp only [chi, dimH_twist]

theorem dimH_le_total (E : X.Rep R) (i : ℕ) (g : X.G) : E.dimH i g ≤ E.total g := by
  obtain l | l := le_or_gt X.width i
  exacts [(E.dimH_of_width l g).trans_le (E.total_nonneg g), single_le_sum (f := (E.dimH · g)) (fun _ _ => E.dimH_nonneg ..) (mem_range.2 l)]

theorem size_nonneg (E : X.Rep R) : 0 ≤ E.size := sum_nonneg fun _ _ => E.total_nonneg _

theorem total_le_size (E : X.Rep R) (l : n < X.width) : E.total (n • X.pol) ≤ E.size :=
  single_le_sum (f := fun n : ℕ => E.total (n • X.pol)) (fun _ _ => E.total_nonneg _) (mem_range.2 l)

theorem Like.size (e : E.Like F) : E.size = F.size := by simp only [Rep.size, total, e.dimH]
theorem Like.chi (e : E.Like F) : E.chi g = F.chi g := by simp only [Rep.chi, e.dimH]

namespace Short
variable (s : E.Short F G)
include s

theorem ranks (x : E.IsSheaf) (z : G.IsSheaf) (g : X.G) : ∃ a b c : ℕ → ℝ, c 0 = 0 ∧ ∀ i, 0 ≤ a i ∧ 0 ≤ b i ∧ 0 ≤ c i ∧
    c i + a i = E.dimH i g ∧ a i + b i = F.dimH i g ∧ b i + c (i + 1) = G.dimH i g := by
  obtain ⟨l⟩ := s.long g
  have := x.finite; have := z.finite; have := (s.isSheaf₂ x z).finite
  refine ⟨fun i => linearMapRealRank (l.a i), fun i => linearMapRealRank (l.b i), fun i => rdim R (l.a i).ker, ?_, fun i =>
    ⟨realModuleDim_nonneg, realModuleDim_nonneg, realModuleDim_nonneg, realDim_ker_add_lrank _, linearMapRealRank_add_of_exact (l.ab i), ?_⟩⟩ <;> dsimp only
  · rw [LinearMap.ker_eq_bot.2 l.inj]; exact realDim_of_subsingleton
  · rw [(l.δa i).linearMap_ker_eq]; exact linearMapRealRank_add_of_exact (l.bδ i)

theorem dimH (x : E.IsSheaf) (z : G.IsSheaf) (i : ℕ) (g : X.G) : E.dimH 0 g ≤ F.dimH 0 g ∧ E.dimH (i + 1) g ≤ F.dimH (i + 1) g + G.dimH i g ∧
    F.dimH i g ≤ E.dimH i g + G.dimH i g ∧ G.dimH i g ≤ E.dimH (i + 1) g + F.dimH i g := by
  obtain ⟨a, b, c, z, h⟩ := s.ranks x z g
  have := h 0; have := h i; have := h (i + 1)
  clear h; grind

theorem total (x : E.IsSheaf) (z : G.IsSheaf) (g : X.G) :
    E.total g ≤ F.total g + G.total g ∧ F.total g ≤ E.total g + G.total g ∧ G.total g ≤ E.total g + F.total g := by
  have e (E : X.Rep R) : ∑ i ∈ range X.width, E.dimH (i + 1) g + E.dimH 0 g = E.total g := by
    rw [← sum_range_succ' (E.dimH · g), sum_range_succ, E.dimH_of_width le_rfl, add_zero, Rep.total]
  have a := sum_le_sum (s := range X.width) fun i _ => (s.dimH x z i g).2.1
  have b := sum_le_sum (s := range X.width) fun i _ => (s.dimH x z i g).2.2.1
  have c := sum_le_sum (s := range X.width) fun i _ => (s.dimH x z i g).2.2.2
  simp only [sum_add_distrib, Rep.total] at *
  exact ⟨by linarith [e E, e F, (s.dimH x z 0 g).1], b, by linarith [e E, E.dimH_nonneg 0 g]⟩

theorem size₁ (a : F.IsSheaf) (b : G.IsSheaf) : E.size ≤ F.size + G.size :=
  (sum_le_sum fun _ _ => (s.total (s.isSheaf₁ a b) b _).1).trans_eq sum_add_distrib

theorem size₂ (a : E.IsSheaf) (b : G.IsSheaf) : F.size ≤ E.size + G.size := (sum_le_sum fun _ _ => (s.total a b _).2.1).trans_eq sum_add_distrib

theorem size₃ (a : E.IsSheaf) (b : F.IsSheaf) : G.size ≤ E.size + F.size :=
  (sum_le_sum fun _ _ => (s.total a (s.isSheaf₃ a b) _).2.2).trans_eq sum_add_distrib

end Short

theorem additive_chi (g : X.G) : Additive fun E : X.Rep R => E.chi g := fun E F G s x _ z => by
  obtain ⟨a, b, c, z, h⟩ := s.ranks x z g
  have top : c X.width = 0 := by have := h X.width; have := E.dimH_of_width le_rfl g; clear h; grind
  refine (sub_eq_zero.1 ?_).symm
  simp only [chi, ← sum_add_distrib, ← sum_sub_distrib]
  refine (sum_congr rfl fun i _ => ?_).trans ((sum_range_sub' (fun i => (-1) ^ i * c i) _).trans (by simp [z, top]))
  obtain ⟨-, -, -, p, q, r⟩ := h i
  rw [← p, ← q, ← r]; ring

theorem cost_sizeBound_of_triangle_inequalities {ν : X.Rep R → ℝ} (null : ∀ E : X.Rep R, X.Null E → ν E = 0)
    (h : ∀ E F G : X.Rep R, E.Short F G → E.IsSheaf → G.IsSheaf → ν E ≤ ν F + ν G ∧ ν F ≤ ν E + ν G ∧ ν G ≤ ν E + ν F) :
    Cost fun E c => E.IsSheaf ∧ ν E ≤ c where
  left s a b _ := ⟨s.isSheaf₁ a.1 b.1, by linarith [(h _ _ _ s (s.isSheaf₁ a.1 b.1) b.1).1, a.2, b.2]⟩
  middle s a b _ := ⟨s.isSheaf₂ a.1 b.1, by linarith [(h _ _ _ s a.1 b.1).2.1, a.2, b.2]⟩
  right s a b _ := ⟨s.isSheaf₃ a.1 b.1, by linarith [(h _ _ _ s a.1 (s.isSheaf₃ a.1 b.1)).2.2, a.2, b.2]⟩
  null n := ⟨isSheaf_of_null n, (null _ n).le⟩

theorem dimH_koszul (s : E.IsSheaf) (S : X.System (Fin w)) (p i : ℕ) (g : X.G) : (E.koszul S.form p).dimH i g ≤ 2 ^ w * E.dimH i (g + p • S.deg) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_subsets w p) (E.dimH_nonneg ..))
  refine (pi_induction _ (fun t F => F.IsSheaf ∧ F.dimH i g ≤ #t * E.dimH i (g + p • S.deg))
    (fun _ n => ⟨isSheaf_of_null n, by simp [dimH_of_bot (Null.H_eq_bot n i g)]⟩) fun _ T n _ _ t a => ⟨t.isSheaf₂ a.1 (s.twist _), ?_⟩).2
  have := (t.dimH a.1 (s.twist _) i g).2.2.1
  rw [dimH_twist, S.sum_deg', T.2] at this
  rw [card_insert_of_notMem n]; push_cast; linarith [a.2]

theorem exists_total_le_window (S : X.System (Fin w)) (hS : X.Ample S.deg) (a g : X.G) : ∃ C ≥ (0 : ℝ),
    ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R), E.IsSheaf → E.total g ≤ C * ∑ n ∈ range w, E.total (a + n • S.deg) := by
  suffices ∀ n i, X.width ≤ i + n → ∀ g, ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R),
      E.IsSheaf → E.dimH i g ≤ C * ∑ n ∈ range w, E.total (a + n • S.deg) by
    choose C h0 H using fun i => this X.width i (by omega) g
    exact ⟨∑ i ∈ range X.width, C i, sum_nonneg fun i _ => h0 i, fun R _ _ _ _ E s => by rw [sum_mul]; exact sum_le_sum fun i _ => H i R E s⟩
  intro n
  induction n with
  | zero => exact fun i l g => ⟨0, le_rfl, fun R _ _ _ _ E _ => by simp [E.dimH_of_width (i := i) l]⟩
  | succ n ih =>
    intro i l g
    obtain ⟨m, gen⟩ := (hS.eventually_generated (g - a)).exists
    obtain ⟨v, T, e⟩ := gen.exists_fin
    have key (p : ℕ) (hp : p < v) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R),
        E.IsSheaf → E.dimH (i + (v - (p + 1))) (g - v • T.deg + p • T.deg) ≤ C * ∑ n ∈ range w, E.total (a + n • S.deg) := by
      obtain d | rfl := ne_or_eq v (p + 1)
      · exact ih _ (by omega) _
      refine ⟨(w * 2 ^ w + 1) ^ ((-m : ℤ).natAbs + 1), by positivity, fun R _ _ _ _ E s => (E.dimH_le_total ..).trans ?_⟩
      have cost := cost_sizeBound_of_triangle_inequalities (ν := fun E : X.Rep R => E.total 0) (fun _ n => sum_eq_zero fun i _ => dimH_of_bot (Null.H_eq_bot n i 0))
        fun _ _ _ t x z => t.total x z 0
      refine le_trans (le_of_eq ?_) (cost.window (E := E) (g := a) S (sum_nonneg fun _ _ => E.total_nonneg _) (fun j l => ⟨s.twist _, ?_⟩) (-m)).2
      · rw [total_twist, e]; congr 1; module
      · rw [total_twist, zero_add]
        exact single_le_sum (f := fun n : ℕ => E.total (a + n • S.deg)) (fun _ _ => E.total_nonneg _) (mem_range.2 l)
    choose! C h0 H using key
    refine ⟨∑ p ∈ range v, 2 ^ v * C p, sum_nonneg fun p l => mul_nonneg (by positivity) (h0 p (mem_range.1 l)), fun R _ _ _ _ E s => ?_⟩
    obtain ⟨Z, t, x, -, -, y⟩ := E.exists_koszul (f := T.form) T.irr_le
    rw [T.sum_deg', card_univ, Fintype.card_fin] at y
    suffices ∀ p ≤ v, (Z p).dimH (i + (v - p)) (g - v • T.deg) ≤ (∑ p ∈ range p, 2 ^ v * C p) * ∑ n ∈ range w, E.total (a + n • S.deg) by
      simpa [y.dimH] using this v le_rfl
    intro p hp
    induction p with
    | zero => simp [dimH_of_bot (Null.H_eq_bot x _ _)]
    | succ p ih =>
      refine ((t p).dimH (isSheaf_cycles s t x _) (isSheaf_cycles s t x _) _ _).2.2.2.trans ?_
      rw [sum_range_succ, add_mul, mul_assoc, show i + (v - (p + 1)) + 1 = i + (v - p) by omega]
      exact add_le_add (ih (by omega)) ((dimH_koszul s T ..).trans (by gcongr; exact H p hp R E s))

theorem exists_total_le (g : X.G) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R),
    E.IsSheaf → E.total g ≤ C * E.size := by simpa only [zero_add, size] using exists_total_le_window X.coordinates X.ample_pol 0 g

theorem exists_sum_le (N : ℕ) (g : ℕ → X.G) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R),
    E.IsSheaf → ∑ n ∈ range N, E.total (g n) ≤ C * E.size := by
  choose C h0 H using fun n => exists_total_le (g n)
  exact ⟨∑ i ∈ range N, C i, sum_nonneg fun i _ => h0 i, fun R _ _ _ _ E s => by rw [sum_mul]; exact sum_le_sum fun i _ => H i R E s⟩

theorem exists_size_twist_le (g : X.G) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R),
    E.IsSheaf → (E.twist g).size ≤ C * E.size := by simpa only [size, total_twist] using exists_sum_le X.width fun n => n • X.pol + g

theorem exists_size_le (hh : X.Ample h) (g : X.G) : ∃ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R),
    E.IsSheaf → E.size ≤ C * ∑ n ∈ range N, E.total (g + n • h) := by
  obtain ⟨m, w, S, n, e⟩ := hh.exists_system'
  choose C h0 H using fun j : ℕ => exists_total_le_window S (e ▸ hh.nsmul n) g (j • X.pol)
  refine ⟨w * m, ∑ i ∈ range X.width, C i, sum_nonneg fun i _ => h0 i, fun R _ _ _ _ E s => ?_⟩
  rw [sum_mul]
  refine sum_le_sum fun i _ => (H i R E s).trans (mul_le_mul_of_nonneg_left ?_ (h0 i))
  simp only [e, smul_smul]
  rw [← sum_image (f := fun n : ℕ => E.total (g + n • h)) (mul_left_injective₀ n).injOn]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun j l => by simpa [Nat.pos_of_ne_zero n] using l) fun _ _ _ => E.total_nonneg _

theorem exists_dimH_le (hh : X.Generated h) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R) g,
    E.IsSheaf → E.dimH 0 g ≤ C * E.dimH 0 (g + h) := by
  obtain ⟨w, S, rfl⟩ := hh.exists_fin
  refine ⟨2 ^ w, by positivity, fun R _ _ _ _ E g s => ?_⟩
  obtain ⟨Z, t, x, -, y, -⟩ := E.exists_koszul (f := S.form) S.irr_le
  simpa [y.dimH] using ((t 1).dimH (isSheaf_cycles s t x _) (isSheaf_cycles s t x _) 0 g).1.trans (dimH_koszul s S ..)

theorem eventually_size_le (hh : X.Ample h) (g : X.G) : ∀ᶠ n : ℕ in atTop, ∃ C ≥ (0 : ℝ),
    ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R), E.RegularFrom h g → E.size ≤ C * E.dimH 0 (g + n • h) := by
  obtain ⟨N, C, h0, H⟩ := exists_size_le hh g
  obtain ⟨m, gen⟩ := eventually_atTop.1 hh.generated
  filter_upwards [eventually_ge_atTop (N + m)] with n l
  choose! D d0 K using fun j (_ : j ∈ range N) => exists_dimH_le (gen (n - j) (by grind))
  refine ⟨C * ∑ j ∈ range N, D j, mul_nonneg h0 (sum_nonneg d0), fun R _ _ _ _ E r => (H R E (r.isSheaf hh)).trans ?_⟩
  rw [mul_assoc, sum_mul]
  gcongr with j hj
  have := K j hj R E (g + j • h) (r.isSheaf hh)
  rwa [add_assoc, ← add_smul, show j + (n - j) = n by grind, ← (r j).total] at this

theorem exists_size_free (g : X.G) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (V : Type) [AddCommGroup V] [Module k V]
    [Module R V] [IsScalarTower k R V], Module.Finite R V → (X.freeOn R V g).size = C * rdim R V :=
  ⟨∑ n ∈ range X.width, ∑ i ∈ range X.width, X.O.h i (n • X.pol + g), by positivity, fun R _ _ _ _ V _ _ _ _ _ => by
    simp only [size, total, dimH_twist, dimH_times V (M := X.O) .of_finite, sum_mul]⟩

theorem exists_resolution (hh : X.Ample h) (g : X.G) : ∃ (d : ℕ → X.G) (C : ℕ → ℝ), 0 ≤ C ∧
    ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R), E.RegularFrom h g → ∃ K : ℕ → X.Rep R, K 0 = E ∧ ∀ j,
      (K (j + 1)).Short (X.freeOn R (((K j).H 0).Part (d j)) (-d j)) (K j) ∧ (K j).RegularFrom X.pol (d j) ∧
        (K j).dimH 0 (d j) ≤ C j * E.size ∧ (K j).size ≤ C j * E.size := by
  obtain ⟨n, reg⟩ := (eventually_regularFrom hh X.ample_pol (.inr X.ample_pol) g 0).exists
  obtain ⟨d, H⟩ := exists_syzygies X.coordinates X.ample_pol (0 + n • X.pol)
  choose A a0 hA using fun j => exists_total_le (d j)
  choose B b0 hB using fun j => exists_size_free (-d j)
  have pos (j : ℕ) : 0 ≤ B j * A j + 1 := by have := a0 j; have := b0 j; positivity
  have pos' (j : ℕ) : 0 ≤ ∏ i ∈ range j, (B i * A i + 1) := prod_nonneg fun i _ => pos i
  refine ⟨d, fun j => (A j + 1) * ∏ i ∈ range j, (B i * A i + 1), fun j => mul_nonneg (by linarith [a0 j]) (pos' j), fun R _ _ _ _ E r => ?_⟩
  obtain ⟨K, rfl, s, r⟩ := H R E (reg R E r)
  have sh (j : ℕ) := (r j).isSheaf X.ample_pol
  have dim (j : ℕ) := ((K j).dimH_le_total 0 _).trans (hA j R _ (sh j))
  have size (j : ℕ) : (K j).size ≤ (∏ i ∈ range j, (B i * A i + 1)) * (K 0).size := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := (s j).size₁ (isFree_free _ ((sh j).space ..) _).isSheaf (sh j)
      rw [hB j R _ ((sh j).finite ..), ← dimH] at this
      rw [prod_range_succ]
      linarith [mul_le_mul_of_nonneg_left (dim j) (b0 j), mul_le_mul_of_nonneg_left ih (pos j)]
  refine ⟨K, rfl, fun j => ⟨s j, r j, ?_⟩⟩
  have := mul_le_mul_of_nonneg_left (size j) (a0 j)
  constructor <;> linarith [size j, dim j, (K j).size_nonneg, mul_nonneg (a0 j) (K j).size_nonneg]

theorem syzygy_of_resolution {K L : ℕ → X.Rep R} (s : ∀ j, (K (j + 1)).Short (L j) (K j)) (l : ∀ j, (L j).IsFree) : ∀ j, (K j).Syzygy j
  | 0 => isSheaf_of_resolution s (fun j => (l j).isSheaf) 0
  | j + 1 => ⟨_, _, s j, l j, syzygy_of_resolution s l j⟩

theorem cost_sizeBound_built (P : X.Rep R → Prop) : Cost (Built P) := ⟨.left, .middle, .right, fun n => .null n le_rfl⟩

theorem Built.cost {P : X.Rep R → Prop} {B : X.Rep R → ℝ → Prop} {a c : ℝ} (b : E.Built P a) (H : Cost B) (h0 : 0 ≤ c)
    (h : ∀ F, F.IsSheaf → P F → B F (c * F.size)) : B E (c * a) := by
  induction b with
  | of s p l => exact H.mono (h _ s p) (by gcongr)
  | left s _ _ l a b => exact H.left s a b (by rw [← mul_add]; gcongr)
  | middle s _ _ l a b => exact H.middle s a b (by rw [← mul_add]; gcongr)
  | right s _ _ l a b => exact H.right s a b (by rw [← mul_add]; gcongr)
  | null n l => exact H.mono (H.null n) (by positivity)

theorem exists_built_twist {h' : X.G} (hh' : X.Generated h' ∨ X.Ample h') (g g' : X.G) (d : ℕ) : ∃ C ≥ (0 : ℝ),
    ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R), E.RegularFrom X.pol g → E.Syzygy d →
      E.Built (fun F => F.Syzygy d ∧ F.RegularFrom h' g') (C * E.size) := by
  obtain ⟨n, reg⟩ := eventually_atTop.1 (eventually_regularFrom X.ample_pol X.ample_pol hh' g g')
  choose C h0 H using fun j : ℕ => exists_size_twist_le ((n + j) • X.pol)
  have pos : 0 ≤ ∑ j ∈ range X.width, C j := sum_nonneg fun j _ => h0 j
  refine ⟨(X.width * 2 ^ X.width + 1) ^ (n + 1) * ∑ j ∈ range X.width, C j, by positivity, fun R _ _ _ _ E r s => ?_⟩
  rw [mul_assoc]
  exact (cost_sizeBound_built _).untwist X.coordinates (mul_nonneg pos E.size_nonneg) fun j l =>
    .of (s.isSheaf.twist _) ⟨s.twist _, regularFrom_twist.2 (reg _ (by omega) R E r)⟩
      ((H j R E s.isSheaf).trans (mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => h0 j) (mem_range.2 l)) E.size_nonneg))

theorem exists_built {h' : X.G} (hh : X.Ample h) (hh' : X.Generated h' ∨ X.Ample h') (g g' : X.G) (d : ℕ) : ∃ C ≥ (0 : ℝ),
    ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R), E.RegularFrom h g →
      E.Built (fun F => F.Syzygy d ∧ F.RegularFrom h' g') (C * E.size) := by
  obtain ⟨e, C, c0, H⟩ := exists_resolution hh g
  obtain ⟨n, z⟩ := (X.ample_pol.eventually_ray (M := X.O) (.inr X.ample_pol) .of_finite 0).exists
  choose A a0 hA using fun g => exists_built_twist hh' g g' d
  choose B b0 hB using fun j => exists_size_free (-e j)
  refine ⟨A (e d) * C d + ∑ j ∈ range d, A (e j + n • X.pol) * B j * C j,
    add_nonneg (mul_nonneg (a0 _) (c0 d)) (sum_nonneg fun j _ => mul_nonneg (mul_nonneg (a0 _) (b0 j)) (c0 j)), fun R _ _ _ _ E r => ?_⟩
  obtain ⟨K, rfl, H⟩ := H R E r
  choose s r dim size using H
  have free (j : ℕ) : ((K j).cover (e j)).IsFree := isFree_free _ ((r j).fine.space 0) _
  suffices ∀ j c, (K j).Built (fun F => F.Syzygy d ∧ F.RegularFrom h' g') (c * (K 0).size) →
      (K 0).Built (fun F => F.Syzygy d ∧ F.RegularFrom h' g') ((c + ∑ j ∈ range j, A (e j + n • X.pol) * B j * C j) * (K 0).size) from
    this d _ ((cost_sizeBound_built _).mono (hA _ R _ (r d) (syzygy_of_resolution s free d)) (by rw [mul_assoc]; gcongr; exacts [a0 _, size d]))
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro c b
    rw [sum_range_succ_comm, ← add_assoc]
    refine ih _ (.right (s j) b (hA (e j + n • X.pol) R _ (fun m => fine_free _ ((r j).fine.space 0) fun i => ?_) ((free j).syzygy d)) ?_)
    · convert z m i using 2; module
    · rw [hB j R _ (r j).fine.finite, ← dimH]
      linarith [mul_le_mul_of_nonneg_left (dim j) (mul_nonneg (a0 (e j + n • X.pol)) (b0 j))]

end RamanujanBound.Variety.Rep
