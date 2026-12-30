import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Summit.Transport Filter Topology
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex)

def slowly : Filter (ℕ → ℕ) := .countableGenerate ((fun B => {M | Tendsto M atTop atTop ∧ M ≤ᶠ[atTop] B}) '' {B | Tendsto B atTop atTop})

instance : CountableInterFilter slowly := inferInstanceAs (CountableInterFilter (.countableGenerate _))

theorem exists_slow {p : ℕ → ℕ → Prop} (h : ∀ M, ∀ᶠ L in atTop, p M L) : ∃ B : ℕ → ℕ, Tendsto B atTop atTop ∧ ∀ L, ∀ M < B L, p M L := by
  classical
  exact ⟨fun L => L.findGreatest fun B => ∀ M < B, p M L, tendsto_atTop.2 fun B => ((eventually_ge_atTop B).and ((eventually_all_finite (Set.finite_Iio B)).2 fun M _ => h M)).mono
    fun _ k => Nat.le_findGreatest k.1 k.2, fun L => Nat.findGreatest_spec (P := fun B => ∀ M < B, p M L) L.zero_le nofun⟩

theorem eventually_slowly {p : ℕ → ℕ → Prop} (h : ∀ᶠ M in atTop, ∀ᶠ L in atTop, p M L) : ∀ᶠ M in slowly, ∀ᶠ L in atTop, p (M L) L := by
  obtain ⟨m, h⟩ := eventually_atTop.1 h
  obtain ⟨B, lim, all⟩ := exists_slow fun M => eventually_imp_distrib_left.2 (h M)
  exact mem_of_superset (f := slowly) (CountableGenerateSets.basic ⟨_, (tendsto_sub_atTop_nat 1).comp lim, rfl⟩) fun M k =>
    (k.2.and (k.1.eventually_gt_atTop m)).mono fun L l => all L _ (by have : M L ≤ B L - 1 := l.1; omega) l.2.le

theorem tendsto_slowly : ∀ᶠ M in slowly, Tendsto M atTop atTop :=
  (eventually_countable_forall.2 fun m => eventually_slowly ((eventually_ge_atTop m).mono fun _ l => .of_forall fun _ => l)).mono fun _ => tendsto_atTop.2

instance : slowly.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m => by
  obtain ⟨S, sub, count, le⟩ := mem_countableGenerate_iff.1 m
  choose! B lim eq using sub
  obtain ⟨σ, onto⟩ := Set.countable_iff_exists_subset_range.1 count
  obtain ⟨M, top, all⟩ := exists_slow fun M => (eventually_all_finite (Set.finite_Iic M)).2 fun j _ => eventually_imp_distrib_left.2 fun m : σ j ∈ S =>
    Tendsto.eventually_gt_atTop (lim m) M
  refine ⟨M, le fun A m => eq m ▸ ⟨top, ?_⟩⟩
  obtain ⟨j, rfl⟩ := onto m
  exact (top.eventually_gt_atTop j).mono fun L l => Nat.le_of_pred_lt (all L (M L - 1) (by omega) j (Nat.le_sub_one_of_lt l) m)

variable {P : Type} [Divisors P] {d r k : ℕ} {X : Summit.Model P d} {f U Q : P → ℝ} {s : Fin r → P → ℝ} {i : Fin r} {H : (Summit.convex P).Convex} {A B : ℝ}

variable {b : ℕ → ℕ → ℝ → P → ℝ} {t u : ℕ → ∀ H : (Summit.convex P).Convex, Test H}

variable (X k H b t A) in
def HasUniformTameNorm : Prop := ∀ m, ∀ κ > 0, ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ᶠ x in above H (b m L), OnTame X ((exp (L / 9) * x.1 ^ (k + 1)) • t L H) x.2 κ A ε

theorem OnTame.mono {t : Test H} {h κ κ' ε ε'} (b : OnTame X t h κ A ε) (c : ℝ) (slow : κ ≤ κ') (le : |c| * A ≤ B) (small : |c| * ε ≤ ε') : OnTame X (c • t) h κ' B ε' := by
  intro Y E m fine mod
  have pos := Polytope.IsSlim.nonneg mod
  have := size_nonneg h E
  refine (abs_mul ..).trans_le ((mul_le_mul_of_nonneg_left (b (m := m) fine fun x l => (mod x l).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge l.1 l.2 slow) pos)) (abs_nonneg c)).trans ?_)
  grw [mul_add, ← mul_assoc, ← mul_assoc, le, small]

namespace HasUniformTameNorm

theorem zero : HasUniformTameNorm k X H 0 b 0 := fun _ _ _ _ p => .of_forall fun _ => .of_forall fun _ _ _ _ _ mod => by simpa [value] using mul_nonneg p.le (Polytope.IsSlim.nonneg mod)

theorem add (p : HasUniformTameNorm k X H A b t) (q : HasUniformTameNorm k X H B b u) : HasUniformTameNorm k X H (A + B) b (t + u) := fun m κ z ε pos =>
  ((p m κ z _ (half_pos pos)).and (q m κ z _ (half_pos pos))).mono fun L h => (h.1.and h.2).mono fun x h Y E m fine mod => by
    rw [Pi.add_apply, Pi.add_apply, smul_add]
    exact (abs_add_le ..).trans ((add_le_add (h.1 fine mod) (h.2 fine mod)).trans_eq (by ring))

theorem smul (p : HasUniformTameNorm k X H A b t) (c : ℝ) (le : |c| * A ≤ B) : HasUniformTameNorm k X H B b (c • t) := fun m κ z _ pos =>
  let ⟨δ, pos, small⟩ := exists_pos_mul_lt pos |c|
  (p m κ z δ pos).mono fun L h => h.mono fun _ h => by rw [Pi.smul_apply, Pi.smul_apply, smul_comm]; exact h.mono c le_rfl le small.le

theorem sum {J : Type} {t : J → _} {A : J → ℝ} (h : ∀ j, HasUniformTameNorm k X H (A j) b (t j)) (S : Finset J) : HasUniformTameNorm k X H (∑ j ∈ S, A j) b (∑ j ∈ S, t j) :=
  S.cons_induction zero fun j _ _ k => by simpa only [Finset.sum_cons] using (h j).add k

theorem of_rational {J G : Type} {t : J → _} {μ : J → G → ℝ} (bdd : ∀ j, ∃ B, ∀ g, |μ j g| ≤ B)
    (h : ∀ (S : Finset J) (a : S → ℚ), (∀ g, |∑ j, a j * μ j g| ≤ 1) → HasUniformTameNorm k X H A b (∑ j, (a j : ℝ) • t j)) (S : Finset J) (a : J → ℝ)
    (le : ∀ g, |∑ j ∈ S, a j * μ j g| ≤ 1) : HasUniformTameNorm k X H (2 * A + 1) b (∑ j ∈ S, a j • t j) := by
  have each (j) : ∃ C, HasUniformTameNorm k X H C b (t j) := by
    obtain ⟨B, le⟩ := bdd j
    obtain ⟨q, lt⟩ := exists_rat_gt |B|
    have pos := (abs_nonneg B).trans_lt lt
    exact ⟨_, by simpa [smul_smul, pos.ne'] using (h {j} (fun _ => q⁻¹) fun g => by
      simpa [abs_of_pos pos, inv_mul_le_one₀ pos] using (le g).trans ((le_abs_self B).trans lt.le)).smul q le_rfl⟩
  choose C each using each
  choose B bdd using bdd
  have near (w : J → ℝ) : ∀ᶠ x : S → ℝ in 𝓝 (a · / 2), ∑ j : S, |a j - 2 * x j| * w j ≤ 1 :=
    (Continuous.tendsto' (by fun_prop) _ 0 (by simp [mul_div_cancel₀])).eventually_le_const one_pos
  obtain ⟨q, x, y⟩ := (DenseRange.piMap fun _ : S => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds ((near B).and (near C))
  have split {M : Type} [AddCommGroup M] [Module ℝ M] (v : J → M) : ∑ j ∈ S, a j • v j = (2 : ℝ) • ∑ j, (q j : ℝ) • v j + ∑ j : S, (a j - 2 * q j) • v j := by
    rw [← S.sum_coe_sort, Finset.smul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by module
  refine (congrArg _ (split t)).mpr ?_
  refine ((h S q fun g => ?_).smul 2 (by simp)).add (by simpa using (sum (fun j : S => (each j).smul (a j - 2 * q j) le_rfl) .univ).smul (B := 1) 1 (by simpa using! y))
  have err := ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun (j : S) _ =>
    (abs_mul (a j - 2 * q j) _).trans_le (mul_le_mul_of_nonneg_left (bdd j g) (abs_nonneg _)))).trans x
  have e := split (μ · g)
  simp only [smul_eq_mul] at e
  exact abs_le.2 (by constructor <;> linarith [abs_le.1 (le g), abs_le.1 err])

end HasUniformTameNorm

def Extras.rest (e : Extras X f s i) (U : P → ℝ) (M L : ℕ) (N : ℝ) : P → ℝ :=
  (M : ℝ)⁻¹ • (U + N • (e.W L + (exp (-(L / 2)) + exp (-(L / 4))) • f)) + (L : ℝ) • e.E L

variable (Q s i) in
def mainPart (a b L N : ℝ) : P → ℝ := b • Q + N • ∑ j, Function.update (fun _ => b) i (a * exp (L / 9)) j • s j

theorem eventually_hasUniformTameNorm {e : Extras X f s i} {a b : ℝ} {t} (pa : 0 < a) (pb : 0 < b)
    (h : ∀ᶠ M : ℕ in atTop, Polytope.IsTameFor e k (b • Q + (M : ℝ)⁻¹ • U) (M * a) (M * b) A t) : ∀ᶠ M in slowly, ∀ᶠ H in polars P, X.IsBig H.1 →
      HasUniformTameNorm k X H (A / (a * b ^ k)) (fun m L N => mainPart Q s i a b L N + (m + 1 : ℝ)⁻¹ • e.rest U (M L) L N) t := by
  have each (m n : ℕ) := eventually_slowly (((tendsto_id.const_mul_atTop' m.succ_pos).eventually h).mono fun _ h =>
    h _ (Nat.one_div_pos_of_nat (n := n)) _ (Nat.one_div_pos_of_nat (n := n)))
  filter_upwards [eventually_countable_forall.2 (eventually_countable_forall.2 <| each ·), tendsto_slowly] with M each lim
  choose L₀ each using fun m n => eventually_atTop.1 (each m n)
  filter_upwards [eventually_countable_forall.2 fun x : ℕ × ℕ × ℕ => eventually_imp_distrib_left.2 (each x.1 x.2.1 x.2.2)] with H each big m κ pκ ε pε
  obtain ⟨n, small⟩ := exists_nat_one_div_lt (show 0 < min κ (a * b ^ k * ε) by positivity)
  filter_upwards [eventually_ge_atTop (L₀ m n), lim.eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (m + 1 : ℝ)] with L late pos large
  refine eventually_above.2 fun c pc => ?_
  filter_upwards [(tendsto_id.atTop_div_const (show (0 : ℝ) < (m + 1) * M L by positivity)).eventually (eventually_above.1 (each (m, n, L) late big) c pc)] with N all g more
  have scale (j) : Function.update (fun _ => ((m + 1) * M L : ℝ) * b) i ((m + 1) * M L * a * exp (L / 9)) j = (m + 1) * M L * Function.update (fun _ => b) i (a * exp (L / 9)) j := by
    simp [Function.update_apply, mul_assoc]
  convert (all g ((more.add ((e.convex L).const_mul (c := L / (m + 1) - 1) (by rwa [sub_nonneg, one_le_div (by positivity)]))).congr fun p => ?_)).mono (a * b ^ k)⁻¹
    (lt_min_iff.1 small).1.le (B := A / (a * b ^ k)) (ε' := ε) (by rw [abs_of_pos (by positivity), inv_mul_eq_div])
    (by rw [abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]; exact (lt_min_iff.1 small).2.le) using 1
  · rw [smul_smul]; congr 1
    simp only [id, Nat.cast_mul, Nat.cast_succ, mul_pow, div_pow]; field_simp; ring
  simp only [least, mainPart, Extras.rest, id, Nat.cast_mul, Nat.cast_succ, scale, mul_smul ((m + 1) * M L : ℝ), ← Finset.smul_sum]
  dsimp; field_simp; ring

end FormsAsCovers.Summit.Fibres
