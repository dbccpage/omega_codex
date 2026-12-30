import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.TameSheaves

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Summit.Transport Filter Real
open Grand.Limit (Divisors IsConvex majorant)

variable {P : Type} [Divisors P] {d r k : ℕ} {X : Summit.Model P d} {f U : P → ℝ} {s : Fin r → P → ℝ} {i : Fin r} (grid : X.IsGrid f s)
include grid

theorem Extras.Bounds.of_le {a b : Extras X f s i} {m t} (h : a.Bounds k U m t) {c : ℝ} (mem : c ∈ Set.Ioc 0 1)
    (le : ∀ᶠ L : ℕ in atTop, IsConvex (b.W L - c • a.W L) ∧ IsConvex (b.E L - a.E L)) : b.Bounds k U (m + 1) t := fun p => by
  have pos := mem.1
  filter_upwards [h (p + 1), le, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop |(c ^ (k + 1))⁻¹|] with L h le z large
  filter_upwards [h] with H h big x px
  have sub : Tendsto (fun x : ℝ × Deg H => (c * x.1, x.2)) (beyond H (least f U s i (b.W L) (b.E L) L (exp (L / 9)) 1) x)
      (beyond H (least f U s i (a.W L) (a.E L) L (exp (L / 9)) 1) x) := fun _ m => eventually_beyond.2 <| by
    filter_upwards [(tendsto_id.const_mul_atTop pos).eventually (eventually_beyond.1 m), eventually_ge_atTop 0] with N k z g more
    have box := grid.convex_box (exp_pos (-(L / 2))).le (t := Function.update (fun _ => 1) i (exp (L / 9))) fun j => by rw [Function.update_apply]; split_ifs <;> positivity
    exact k g ((((more.add le.2).add (le.1.const_mul z)).add (box.const_mul (mul_nonneg (sub_nonneg.2 mem.2) z))).congr fun _ => by dsimp [least]; ring)
  have scale (N : ℝ) : (c ^ (k + 1))⁻¹ • (exp (L / 9) * (c * N) ^ (k + 1)) • t L H = (exp (L / 9) * N ^ (k + 1)) • t L H := by
    rw [smul_smul, mul_pow]; congr 1; field_simp
  refine ⟨?_, fun Z z dom => ?_⟩
  · simpa only [scale] using! deep_smul (h big x px).1 sub (c ^ (k + 1))⁻¹ (a' := L ^ (m + 1)) (by grw [large, pow_succ'])
  · simpa only [scale] using! deep_smul ((h big x px).2 Z z dom) sub (c ^ (k + 1))⁻¹ (a' := ((L : ℝ) ^ p)⁻¹) (by grw [large, pow_succ]; field_simp; rfl)

theorem Extras.exists_above (e : ℕ → Extras X f s i) :
    ∃ b : Extras X f s i, ∀ j, ∃ c ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ L : ℕ in atTop, IsConvex (b.W L - c • (e j).W L) ∧ IsConvex (b.E L - (e j).E L) := by
  classical
  have total (S : Finset ℕ) : ∑ j ∈ S, (1 / 2 : ℝ) ^ j ≤ 2 := sum_le_hasSum _ (fun _ _ => by positivity) hasSum_geometric_two
  have each (j : ℕ) : ∃ c ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ L : ℕ in atTop, IsBroad X f s i ((1 / 2) ^ j) L (c • (e j).W L) := by
    obtain ⟨K, one, h⟩ := (e j).exists_broad grid
    exact ⟨(1 / 2) ^ j / K, ⟨by positivity, (div_le_self (by positivity) one).trans (by bound)⟩,
      h.mono fun _ k => (k.smul (by positivity)).mono grid (div_mul_cancel₀ _ (by positivity)).le⟩
  choose c mem each using each
  have pick {α : Type} {l : Filter α} {n : α → ℕ} (lim : Tendsto n l atTop) {p : ℕ → α → Prop} (h : ∀ j, ∀ᶠ x in l, p j x) :
      ∃ S : α → Finset ℕ, (∀ x, ∀ j ∈ S x, p j x) ∧ ∀ j, ∀ᶠ x in l, j ∈ S x :=
    ⟨fun x => {j ∈ .range (n x) | p j x}, by simp, fun j => by simpa using (lim.eventually_gt_atTop j).and (h j)⟩
  obtain ⟨⟨S, wall, inS⟩, T, tiny, inT⟩ := And.intro (pick tendsto_id each) (pick tendsto_id fun j => (e j).tiny ((1 / 2) ^ j) (by positivity))
  have rest {S : Finset ℕ} {u : ℕ → P → ℝ} (h : ∀ j ∈ S, IsConvex (u j)) {j} (m : j ∈ S) : IsConvex (∑ j ∈ S, u j - u j) :=
    Finset.sum_erase_eq_sub (f := u) m ▸ (Summit.convex P).Convex.sum_mem fun j m => h j (Finset.mem_of_mem_erase m)
  refine ⟨⟨fun L => ∑ j ∈ S ⌊L⌋₊, c j • (e j).W L, fun L => ∑ j ∈ T L, (e j).E L,
    ⟨2, .of_forall fun L => by rw [Nat.floor_natCast]; exact (IsBroad.sum (wall L)).mono grid (total _)⟩,
    fun L => (Summit.convex P).Convex.sum_mem fun j _ => (e j).convex L, fun ε pos => ?_⟩, fun j => ⟨c j, mem j, ((inS j).and (inT j)).mono
      fun L m => ⟨by simpa only [Nat.floor_natCast] using rest (wall L · · |>.isConvex) m.1, rest (fun j _ => (e j).convex L) m.2⟩⟩⟩
  obtain ⟨F, tail⟩ := summable_geometric_two.vanishing (Iic_mem_nhds (half_pos pos))
  filter_upwards [F.eventually_all.2 fun j _ => (e j).tiny (ε / 4 * (1 / 2) ^ j) (by positivity)] with L head
  refine ⟨Finset.sum_nonneg (tiny L · · |>.1), ?_⟩
  rw [← Finset.sum_inter_add_sum_sdiff _ F]
  refine (add_le_add (Finset.sum_le_sum fun j m => (head j (Finset.mem_of_mem_inter_right m)).2) (Finset.sum_le_sum fun j m => (tiny L j (Finset.sdiff_subset m)).2)).trans ?_
  simp only [← Finset.sum_smul, ← Finset.sum_mul, ← Finset.mul_sum, ← add_smul, ← add_mul]
  exact smul_le_smul_of_nonneg_right (by gcongr; nlinarith [total (T L ∩ F), Set.mem_Iic.1 (tail (T L \ F) Finset.sdiff_disjoint)]) (Grand.Limit.majorant_pos · |>.le)

theorem exists_common {J : Type} [Countable J] {t : J → _} (h : ∀ j, t j ∈ wallBoundedTests k X f U s i) : ∃ e : Extras X f s i, ∀ j, ∃ m, e.Bounds k U m (t j) := by
  choose e m h using h
  obtain ⟨σ, inj⟩ := exists_injective_nat J
  refine (Extras.exists_above grid (σ.extend e default)).imp fun b k j => ?_
  obtain ⟨c, mem, le⟩ := inj.extend_apply e default j ▸ k (σ j)
  exact ⟨_, (h j).of_le grid mem le⟩

end FormsAsCovers.Summit.Fibres
