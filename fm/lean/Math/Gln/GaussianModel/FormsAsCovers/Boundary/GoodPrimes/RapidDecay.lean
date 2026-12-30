import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.Main
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.FiniteTubes
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.WeightTruncation
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LatticeAtlas

noncomputable section
namespace FormsAsCovers.Boundary.Good
open Grand Grand.Limit FormsAsCovers.Tests FormsAsCovers.Tests.Global NumberField Set Filter
open FormsAsCovers.Tube (view)
variable {n N : ℕ} {P : Type}

def Norms.IsGeneric {T : Sheaves P} (ν : Norms P (T.Ob → ℝ)) (𝒱 : PointedCone ℝ (P → ℝ)) (𝒮 : Set (P → ℝ)) (B : P → ℝ) : Prop :=
  ∀ D ∈ 𝒮, ∀ D' ∈ 𝒮, D - D' ∈ 𝒱 → ∀ t C, T.IsTest (T.LiesOn B) C t → ∀ a ≥ 0, (∀ M, T.LiesOn B M → T.LiesOn D' M → |t M| ≤ a * T.mass M) → ν.le D t a

variable [Divisors P] {S : Set P} {c : P → Chain n} {τ : P → ℝ → ℝ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n]
  (K : Charts S c τ N) {b : ℝ} {f : ℤ → Lattices n N → ℝ} {B : S → ℝ}

def IsRapid (b : ℝ) (f : ℤ → Lattices n N → ℝ) : Prop := ∃ a ≥ (1 : ℝ), ∀ k : ℕ, ∃ C > 0, ∀ j z, f j z ≠ 0 →
  ∃ x ∈ frames n, span N x = z ∧ ∃ r > 0, IsRound x.1 (b ^ j) r ∧ r ^ k * |f j z| ≤ (C * a ^ j.natAbs) ^ 2

theorem IsRapid.decays (h : IsRapid b f) (hb : 1 < b) (d : ℕ) : ∃ a ≥ (1 : ℝ), ∃ C > 0, ∀ j, K.net.Decays (f j) (2 * d) ((C * a ^ j.natAbs) ^ 2) := by
  obtain ⟨M, decays⟩ := K.net_decays
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨C, hC, h⟩ := h (M * (2 * d))
  have := NeZero.pos n
  refine ⟨b ^ (M * d) * a, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb.le) ha, (2 * n) ^ (M * d) * C, by positivity,
    fun j => decays _ _ _ (by positivity) fun z ne => ?_⟩
  obtain ⟨x, m, e, r, hr, round, le⟩ := h j z ne
  have pow {i : ℤ} (l : i ≤ j.natAbs) : b ^ i ≤ b ^ j.natAbs := (zpow_le_zpow_right₀ hb.le l).trans_eq (zpow_natCast ..)
  have size : size x.1 ≤ n * (r * b ^ j.natAbs) := max_le (norm_le (by positivity) fun i j => by grw [(round i j).1, pow Int.le_natAbs])
    (norm_le (by positivity) fun i k => by grw [(round i k).2, div_eq_mul_inv, ← zpow_neg, pow (i := -j) (by omega)])
  have := size_pos x.1
  refine ⟨x, m, e, ?_⟩
  calc _ ≤ (2 * n) ^ (M * (2 * d)) * (b ^ j.natAbs) ^ (M * (2 * d)) * (r ^ (M * (2 * d)) * |f j z|) := by grw [size]; exact le_of_eq (by ring)
    _ ≤ _ := by grw [le]; exact le_of_eq (by ring)

theorem exists_sees (hb : 1 < b) (rapid : IsRapid b f) (small : ∀ j, K.net.Rapid (f j).support (f j)) (admits : ∀ j, ∃ a, K.atlas.Admits (f j).support B a)
    (cv : (space S).ConvexOn {p | 0 < B p} (-B)) {𝒮 : Set (S → ℝ)} (countable : 𝒮.Countable) (div : 𝒮 ⊆ (space S).Div) :
    ∀ᶠ T in (space S).rich, ∀ a χ, T.IsTest (T.LiesOn B) a χ → ∃ a ≥ 1, ∀ k : ℕ, ∃ C ≥ 0, ∀ j (J : ℕ), ∀ D ∈ 𝒮,
      (∀ p : S, InTube (view (c p) 1) (b ^ j / b ^ J) (b ^ (-j) / b ^ J) → D p ≤ 0) →
      ∀ M, T.LiesOn B M → T.LiesOn D M → |K.net.test T (f j) B χ M| ≤ C * a ^ j.natAbs / (b ^ J) ^ k * T.mass M := by
  obtain ⟨H, m, bounded⟩ := K.net_bounded
  choose d E hE bound using exists_small K.net bounded
  choose a' ha' C' hC' decays using fun i => rapid.decays K hb (d i)
  obtain ⟨a, ha, rapid⟩ := rapid
  choose C hC rapid using fun k => rapid (2 * k)
  have := NeZero.pos n
  have := countable.to_subtype
  have all (i k : ℕ) (j : ℤ) (J : ℕ) (D : 𝒮) (misses : ∀ p : S, InTube (view (c p) 1) (b ^ j / b ^ J) (b ^ (-j) / b ^ J) → D.1 p ≤ 0) :=
    bound i (ε := C k * a ^ j.natAbs * (n / b ^ J) ^ k) (admits j).choose_spec cv (small j) (by have := hC' i; have := ha' i; positivity) (decays i j)
      (by have := hC k; positivity) (div D.2) fun i p pos q => by
      by_cases ne : f j (K.atlas.point i p) = 0
      · rw [ne, abs_zero]; positivity
      obtain ⟨x, -, e, r, hr, round, le⟩ := rapid k j _ ne
      have high : b ^ J ≤ n * r := le_of_not_gt fun l => pos.not_ge (misses p (zpow_neg b j ▸
        round.inTube (same_tube e.symm ((K.isChart i).stays q) ((K.isChart i).accurate q)).1 (zpow_pos (by positivity) j) (pow_pos (by positivity) J) l))
      grw [mul_pow, ← le, high]
      exact le_of_eq (by rw [div_mul_cancel_left₀ (by positivity), inv_pow]; field_simp; ring)
  filter_upwards [eventually_countable_forall.2 fun x : ℕ × ℕ × ℤ × ℕ × 𝒮 => eventually_imp_distrib_left.2 (all x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2),
    Space.eventually_div (Space.mem_div bounded.convex)] with T all div A χ test
  obtain ⟨R, one, -, nef⟩ := T.exists_dom div
  refine ⟨a * a' T.C, one_le_mul_of_one_le_of_one_le ha (ha' _), fun k => ⟨E T.C * R ^ d T.C * C k * n ^ k * C' T.C * A, ?_,
    fun j J D m misses M on lies => (all (T.C, k, j, J, ⟨D, m⟩) misses rfl R A χ one nef test M on lies).trans_eq (by simp only [div_pow]; ring)⟩⟩
  have := hE T.C; have := hC k; have := hC' T.C; have := test.nonneg
  positivity

theorem far_rapid {𝒱 : PointedCone ℝ (S → ℝ)} {h : P → ℝ} (v : IsBase 𝒱 fun p => view (c p) 1) (base : ∀ V ∈ 𝒱, V ∈ (space S).Div)
    (d : ∃ H, Dominates H h) (on : OnBoundary 𝒱 (fun p => view (c p) 1) (h ∘ Subtype.val)) (hb : 1 < b) (smooth : ∀ j, f j ∈ K.atlas.smooth)
    (quick : IsRapid b f) (admits : ∀ j, ∃ a, K.atlas.Admits (f j).support B a) (cv : (space S).ConvexOn {p | 0 < B p} (-B)) :
    ∃ 𝒮 : Set (S → ℝ), 𝒮.Countable ∧ 𝒮 ⊆ (space S).Div ∧ ∀ᶠ T in (space S).rich, ∀ (ν : Norms S (T.Ob → ℝ)) e a χ, T.IsTest (T.LiesOn B) a χ →
      ν.Cuts T e → ν.IsGeneric 𝒱 𝒮 B → ν.FarTestRecurrence (fun j => K.net.test T (f j) B χ) →
      ∀ j, ν.Rapid b (h ∘ Subtype.val) (majorant ∘ Subtype.val) (K.net.test T (f j) B χ) := by
  have U : HasUnits fun p => view (c p) 1 := ⟨(K.units.smul _).unit, (K.units.smul _).bound⟩
  obtain ⟨𝒮, countable, div, rich⟩ := rapid.{1} (Y := space S) (f := Subtype.val) (fun u h => ⟨u, h, rfl⟩) U v d on hb
  have := countable.to_subtype
  let I := {x : ℤ × ℕ × 𝒮 // ∃ V ∈ 𝒱, ∀ p : S, InTube (view (c p) 1) (b ^ x.1 / b ^ x.2.1) (b ^ (-x.1) / b ^ x.2.1) → x.2.2.1 p ≤ V p}
  choose V mem le using fun x : I => x.2
  have div' : (range fun x : I => x.1.2.2.1 - V x) ⊆ (space S).Div := range_subset_iff.2 fun x => sub_mem (div x.1.2.2.2) (base _ (mem x))
  have small (j : ℤ) : K.net.Rapid (f j).support (f j) := ⟨smooth j, subset_rfl, fun d => have ⟨_, _, _, _, h⟩ := quick.decays K hb d
    ⟨_, (h j).1, fun l x m => ((h j).2 l x m).trans (by gcongr; exacts [by simp, by omega])⟩⟩
  refine ⟨_, countable.union (countable_range _), union_subset div div', ?_⟩
  filter_upwards [rich, exists_sees K hb quick small admits cv (countable_range _) div',
    eventually_countable_forall.2 fun j => K.net.isTest K.net_bounded.choose_spec.choose_spec (admits j).choose_spec cv (small j)]
    with T rich sees tests ν e a χ test cuts generic recurs
  obtain ⟨A, hA, sees⟩ := sees a χ test
  refine rich ν e _ cuts ⟨⟨A, hA, fun k => (sees k).imp fun C ⟨hC, sees⟩ => ⟨hC, fun j J D m misses => ?_⟩⟩, recurs⟩
  let x : I := ⟨(j, J, ⟨D, m⟩), misses⟩
  exact generic D (.inl m) (D - V x) (.inr ⟨x, rfl⟩) (by simpa using mem x) _ _ ((tests j).choose_spec a χ test).2 _ (by positivity)
    (sees j J _ ⟨x, rfl⟩ fun p k => sub_nonpos.2 (le x p k))

end FormsAsCovers.Boundary.Good
