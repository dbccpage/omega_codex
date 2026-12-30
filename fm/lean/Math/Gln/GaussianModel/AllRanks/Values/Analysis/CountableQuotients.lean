import Gln.GaussianModel.AllRanks.Values.Defs
import Gln.GaussianModel.AllRanks.Values.Analysis.Convolution
import Gln.GaussianModel.AllRanks.Chain.Measures
import Gln.GaussianModel.AllRanks.TestFunctions.ExponentExpansion

noncomputable section

namespace Grand.Value.Analysis
open MeasureTheory Filter Topology Set 𝔸
open Chain (box)

variable {n : ℕ} {b b' : Test (Fin n) ℝ} {r s t : ℝ} {q : ℚ} {x y : Fin n → 𝔸}

theorem neg_mem_box : -x ∈ box r q ↔ x ∈ box r q := by simp [box]

theorem add_mem_box (a : x ∈ box r q) (b : y ∈ box s q) (l : r + s ≤ t) : x + y ∈ box t q :=
  ⟨(norm_add_le_of_le a.1 b.1).trans l, by simpa using add_mem a.2 b.2⟩

theorem sub_mem_box (a : x ∈ box r q) (b : y ∈ box s q) (l : r + s ≤ t) : x - y ∈ box t q := sub_eq_add_neg x y ▸ add_mem_box a (neg_mem_box.2 b) l

def step (j : ℕ) (q : ℚˣ) : 𝔸ˣ := idele (Units.mk0 2 two_ne_zero ^ j)⁻¹ q

@[simp] theorem step_smul (j q) (x : Fin n → 𝔸) : (step j q).1 • x = vec ((2 ^ j : ℝ)⁻¹ • real x) (q.1 • finite x) := by rw [step, idele_smul]; simp

@[simp] theorem step_inv_smul (j q) (x : Fin n → 𝔸) : (step j q)⁻¹.1 • x = vec ((2 ^ j : ℝ) • real x) (q.1⁻¹ • finite x) := by
  rw [step, idele_inv, idele_smul]; simp

structure Bump (b : Test (Fin n) ℝ) (r : ℝ) (q : ℚ) : Prop where
  nonneg (x : _) : 0 ≤ b x
  even (x : _) : b (-x) = b x
  mass : ∫ x, b x = 1
  mem {x : Fin n → 𝔸} : b x ≠ 0 → x ∈ box r q

namespace Bump
variable (h : Bump b r q)
include h

theorem subset : tsupport b ⊆ box r q := closure_minimal @h.mem (Chain.isCompact_box ..).isClosed

theorem compact : HasCompactSupport b := (Chain.isCompact_box ..).of_isClosed_subset isClosed_closure h.subset

theorem subset_translate (x) : tsupport (Test.translate x b) ⊆ (· - x) ⁻¹' box r q :=
  closure_minimal (fun _ => h.mem) ((Chain.isCompact_box ..).isClosed.preimage (continuous_sub_right x))

theorem isBump : IsBump b := { continuous := b.continuous, compact := h.compact, nonneg := h.nonneg, mass := h.mass, test := b.isTest }

theorem isBump_translate (x) : IsBump (Test.translate x b) :=
  { continuous := Test.continuous _, compact := compact_translate h.compact x, nonneg _ := h.nonneg _
    mass := (integral_sub_right_eq_self b x).trans h.mass, test := Test.isTest _ }

theorem disjoint (m : x ∉ box t q) (l : r + r ≤ t) : Disjoint (tsupport b) (tsupport (Test.translate x b)) :=
  disjoint_left.2 fun u a b => m (sub_sub_cancel u x ▸ sub_mem_box (h.subset a) (h.subset_translate x b) l)

theorem corr (f : Test (Fin n) ℝ) : corr f b = cv f b := by
  ext x; rw [convolution_comm₂, convolution_apply₃, ← integral_neg_eq_self]; simp [Value.corr, h.even, mul_comm, add_comm]

theorem zoom (j p) : Bump (zoom (step j p) b) ((2 ^ j)⁻¹ * r) (p * q) where
  nonneg _ := mul_nonneg (inv_nonneg.2 (pow_pos (inorm_pos _) _).le) (h.nonneg _)
  even x := by simp only [Analysis.zoom, Test.smul_apply, Test.dilate_apply, smul_neg, h.even]
  mass := by simp only [Analysis.zoom, Test.smul_apply, integral_smul, integral_dilate, h.mass]; simp [(inorm_pos _).ne']
  mem z := by
    obtain ⟨a, b⟩ := h.mem (right_ne_zero_of_mul z)
    exact ⟨by simpa [norm_smul, le_inv_mul_iff₀] using a, by simpa [smul_mem_lattice_iff] using b⟩

theorem cv (k : Bump b' s q) : Bump (cv b b') (r + s) q where
  nonneg _ := by rw [convolution_apply₃]; exact integral_nonneg fun _ => mul_nonneg (h.nonneg _) (k.nonneg _)
  even x := by rw [convolution_apply₃, convolution_apply₃, ← integral_neg_eq_self]; simp only [h.even, ← neg_sub', k.even]
  mass := by simpa [h.mass, k.mass] using mirror_convolution b k.even 0
  mem z := have ⟨_, a, _, b, e⟩ := exists_add_eq_of_convolution_ne_zero z; e ▸ add_mem_box (h.mem a) (k.mem b) le_rfl

end Bump

variable (μ : ℝ → ℝ → Measure (Fin n → 𝔸)) (G : Test (Fin n) ℝ →ₗ[ℝ] ℝ)

def GreenFunctionNotTendstoInfinity (f : Test (Fin n) ℝ) : Prop := ∃ C, ∃ᶠ t in atTop, ∫ x, f x ∂μ 0 t ≤ C

def Right (f : Test (Fin n) ℝ) : Prop := ∀ ε > 0, ∀ᶠ s in atBot, ∃ᶠ t in atTop, |∫ x, f x ∂μ s t - G f| ≤ ε

def Passes (d : Linked n) : Prop := HasCompactSupport d.div → ∀ φ : Test (Fin n) ℝ, HasCompactSupport φ → ∫ x, φ x = 0 →
  GreenFunctionNotTendstoInfinity μ (cv (Test.reflect φ) d.div) ∧ (Disjoint (tsupport φ) d.poles → Right μ G (cv (Test.reflect φ) d.div))

def BumpDifferenceGreenNotTendstoInfinity (B : Test (Fin n) ℝ) (x : Fin n → 𝔸) (U : Set (Fin n → 𝔸)) : Prop := ∀ φ : Test (Fin n) ℝ, HasCompactSupport φ → ∫ x, φ x = 0 →
  GreenFunctionNotTendstoInfinity μ (cv (φ - Test.translate x φ) B) ∧ ((∀ u ∈ U, φ u = 0 ∧ φ (u - x) = 0) → Right μ G (cv (φ - Test.translate x φ) B))

theorem exists_linked (h : Bump b r q) (o : 0 < r) (z : q ≠ 0) (l : 4 * r ≤ t) (m : x ∉ box t q) :
    ∃ d : Linked n, ∀ μ G, Passes μ G d → BumpDifferenceGreenNotTendstoInfinity μ G (cv (cv b b) b) x (box t q) := by
  have k := h.cv h
  refine ⟨⟨⟨_, _, _, k.isBump, k.isBump_translate x, h.isBump, k.disjoint m (by linarith)⟩, ⟨_, _, _, h.isBump, h.isBump_translate x, h.isBump, h.disjoint m (by linarith)⟩,
    (h.corr b).symm, by simp only [h.corr, translate_convolution], cv (cv b b) b - Test.translate x (cv (cv b b) b), by simp only [Triple.τ, h.corr, translate_convolution]; rfl⟩, fun μ G p φ c i => ?_⟩
  specialize p ((k.cv h).compact.sub (compact_translate (k.cv h).compact x)) (Test.reflect φ) (compact_dilate c _) (by simpa [integral_neg_eq_self φ])
  dsimp only at p
  rw [show Test.reflect (Test.reflect φ) = φ by ext; simp, convolution_comm₂, sub_convolution, translate_convolution, convolution_comm₂, ← translate_convolution, ← sub_convolution] at p
  refine ⟨p.1, fun v => p.2 (disjoint_right.2 ?_)⟩
  rintro _ ⟨y, a, w, b, rfl⟩
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [((continuous_sub_left (y - w)).tendsto' (y - w) 0 (sub_self _)) (Chain.box_mem_nhds o z)] with u e
  replace e := add_mem_box e (h.subset b) le_rfl
  obtain a | a := a
  · exact .trans (by simp; abel_nf) (v _ (sub_mem_box e (k.subset a) (by linarith))).1
  · exact .trans (by simp; abel_nf) (v _ (sub_mem_box e (k.subset_translate x a) (by linarith))).2

open TopologicalSpace in
structure AdmissibleBump (B : Test (Fin n) ℝ) : Prop extends Bump B 1 1 where
  level : B.level ∣ 1
  out (j : ℕ) (q : ℚˣ) (m : ℕ) {x : Fin n → 𝔸} : x = denseSeq _ m ∨ x = (step j q).1 • denseSeq _ m → x ∉ box (2 ^ j)⁻¹ q → BumpDifferenceGreenNotTendstoInfinity μ G (zoom (step j q) B) x (box (2 ^ j)⁻¹ q)

open TopologicalSpace in
theorem exists_list (n : ℕ) : ∃ (t : Set (Linked n)) (B : _), t.Countable ∧ ∀ μ G, (∀ d ∈ t, Passes μ G d) → AdmissibleBump μ G B := by
  obtain ⟨b, h, l⟩ : ∃ b : Test (Fin n) ℝ, Bump b 4⁻¹ 1 ∧ b.level ∣ 1 := by
    obtain ⟨b, l, -, i, p, s⟩ := Test.exists_bump (Fin n) (r := 4⁻¹) (by simp) one_ne_zero
    exact ⟨(∫ x, b x)⁻¹ • b, ⟨fun x => mul_nonneg (inv_nonneg.2 i.le) (p x).1, fun x => by simp [(p x).2.2], by simp [integral_const_mul, i.ne'],
      fun z => (s _ (right_ne_zero_of_mul z)).imp le_of_lt id⟩, (Test.level_smul_dvd ..).trans l⟩
  choose d p using fun j q x => exists_linked (x := x) (t := (2 ^ j)⁻¹) (h.zoom j q) (by positivity) (by simp) (by linarith)
  have : Countable ℚˣ := Units.val_injective.countable
  have k := (h.cv h).cv h
  refine ⟨⋃ (j) (q) (m) (x ∈ ({denseSeq _ m, (step j q).1 • denseSeq _ m} : Set _)), range (d j q x), _, by simp [countable_range],
    fun μ G a => ⟨⟨k.1, k.2, k.3, fun z => (k.4 z).imp (·.trans (by norm_num)) id⟩, level_convolution_dvd (level_convolution_dvd l l) l, fun j q m x e o => ?_⟩⟩
  simpa only [mul_one, zoom_convolution] using p j q x (by simpa) μ G (a _ (mem_iUnion₂.2 ⟨j, q, mem_iUnion.2 ⟨m, mem_iUnion₂.2 ⟨x, e, _, rfl⟩⟩⟩))

end Grand.Value.Analysis
