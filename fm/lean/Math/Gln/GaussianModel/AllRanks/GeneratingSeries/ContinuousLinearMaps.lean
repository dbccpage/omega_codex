import Gln.GaussianModel.AllRanks.Limit.MultilinearExtension
import Gln.GaussianModel.AllRanks.TestFunctions.PartialIntegrals

noncomputable section

namespace Grand.Series

open Limit 𝔸 Matrix
open Test (columns toComplex slide modulatedWindow)

variable {n N N' D D' : ℕ} {P ι ι' κ α : Type} [Classes n P] [Fintype ι] [Fintype ι'] [Fintype κ]

def Lin (N : ℕ) (f : Test ι ℂ → Class P) : Prop := ∃ k M, LinearAt f N k M
def Multi (N : ℕ) (T : (κ → Test ι ℝ) → Class P) : Prop := ∃ k M, MultiAt T N k M

def prodTest (φ : κ → Test ι ℝ) : Test (ι × κ) ℂ := toComplex (columns φ)

theorem prodTest_apply (φ : κ → Test ι ℝ) (x) : prodTest φ x = ∏ c, (φ c fun i => x (i, c) : ℂ) := by simp [prodTest]

theorem level_prodTest {φ : κ → Test ι ℝ} (h : ∀ c, (φ c).level ∣ N) : (prodTest φ).level ∣ N :=
  (Test.level_map_dvd _ _).trans (Test.level_columns_dvd h)

namespace Lin

variable {f g : Test ι ℂ → Class P} {φ ψ : Test ι ℂ}

theorem zero : Lin N fun _ : Test ι ℂ => (0 : Class P) := ⟨0, 0, le_rfl, by simp, by simp, by simp⟩

theorem add (h : Lin N f) (h' : Lin N g) : Lin N fun φ => f φ + g φ := by
  obtain ⟨⟨k, M, a⟩, l, M', b⟩ := And.intro h h'
  refine ⟨k + l, M + M', add_nonneg a.1 b.1, fun u v => by rw [a.2 u v, b.2 u v]; abel, fun c _ u => by rw [a.3 c u, b.3 c u, smul_add], fun u => ?_⟩
  exact (norm_add_le_of_le ((a.mono (k.le_add_right l) le_rfl).4 u) ((b.mono (l.le_add_left k) le_rfl).4 u)).trans (add_mul ..).ge

theorem mul_left (h : Lin N f) (x : Class P) : Lin N fun φ => x * f φ :=
  let ⟨k, M, a⟩ := h
  ⟨k, ‖x‖ * M, mul_nonneg (norm_nonneg _) a.1, fun u v => by rw [a.2 u v, mul_add], fun c _ u => by rw [a.3 c u, mul_smul_comm],
    fun u => (norm_mul_le_of_le le_rfl (a.4 u)).trans (mul_assoc ..).ge⟩

theorem mul_right (h : Lin N f) (x : Class P) : Lin N fun φ => f φ * x := by simpa only [mul_comm] using h.mul_left x
theorem smul (h : Lin N f) (c : ℂ) : Lin N fun φ => c • f φ := by simpa using h.mul_left (c • 1)
theorem sub (h : Lin N f) (h' : Lin N g) : Lin N fun φ => f φ - g φ := by simpa [sub_eq_add_neg] using h.add (h'.mul_left (-1))

theorem sum {s : Finset α} {f : α → Test ι ℂ → Class P} (h : ∀ a ∈ s, Lin N (f a)) : Lin N fun φ => ∑ a ∈ s, f a φ :=
  Finset.sum_fn s f ▸ Finset.sum_induction f (Lin N) (fun _ _ => add) zero h

theorem of_dvd (h : Lin N f) (d : N' ∣ N) : Lin N' f := h.imp fun _ => .imp fun _ a => a.of_dvd d
protected theorem map_add (h : Lin N f) (a : φ.level ∣ N) (b : ψ.level ∣ N) : f (φ + ψ) = f φ + f ψ := h.choose_spec.choose_spec.2 a b
protected theorem map_smul (h : Lin N f) (c : ℂ) (a : φ.level ∣ N) : f (c • φ) = c • f φ := h.choose_spec.choose_spec.3 c a

theorem hasSum (h : Lin N f) {c : α → ℂ} {ψ : α → Test ι ℂ} (l : ∀ a, (ψ a).level ∣ N) (s : Test.Sums (fun a => c a • ψ a) N φ) :
    HasSum (fun a => c a • f (ψ a)) (f φ) := (h.choose_spec.choose_spec.hasSum s).congr_fun fun a => (h.map_smul _ (l a)).symm

theorem comp (h : Lin N f) {L : Test ι' ℂ → Test ι ℂ} (lin : IsLinearMap ℂ L) (level : ∀ {φ}, φ.level ∣ N' → (L φ).level ∣ N)
    (bound : ∀ k, ∃ C ≥ 0, ∀ φ, (L φ).seminorm k ≤ C * φ.seminorm k) : Lin N' fun φ => f (L φ) := by
  obtain ⟨k, M, a⟩ := h
  obtain ⟨C, p, b⟩ := bound k
  have := a.1
  refine ⟨k, M * C ^ (root P : ℝ)⁻¹, by positivity, fun u v => by rw [lin.1, a.2 (level u) (level v)], fun c _ u => by rw [lin.2, a.3 c (level u)],
    fun {φ} u => (a.4 (level u)).trans ?_⟩
  rw [mul_assoc, ← Real.mul_rpow p (φ.seminorm_nonneg k)]
  gcongr; exacts [Test.seminorm_nonneg _ _, b φ]

theorem ext [NeZero N] {f g : Test (ι × κ) ℂ → Class P} (h : Lin N f) (h' : Lin N g)
    (e : ∀ φ : κ → Test ι ℝ, (∀ c, (φ c).level ∣ N) → f (prodTest φ) = g (prodTest φ)) {Ψ : Test (ι × κ) ℂ} (d : Ψ.level ∣ N) : f Ψ = g Ψ :=
  h.choose_spec.choose_spec.eq_of_waves h'.choose_spec.choose_spec (NeZero.ne N) (fun j l => Test.wave_eq_columns j ▸ e _ fun _ => (l.part _).level_dvd) d

end Lin

namespace Multi

variable {T S : (κ → Test ι ℝ) → Class P}

theorem add (h : Multi N T) (h' : Multi N S) : Multi N fun φ => T φ + S φ :=
  let ⟨⟨k, _, a⟩, l, _, b⟩ := And.intro h h'
  ⟨_, _, (a.mono (k.le_add_right l) le_rfl).add (b.mono (l.le_add_left k) le_rfl)⟩

theorem sum {s : Finset α} {T : α → (κ → Test ι ℝ) → Class P} (h : ∀ a ∈ s, Multi N (T a)) : Multi N fun φ => ∑ a ∈ s, T a φ :=
  Finset.sum_fn s T ▸ Finset.sum_induction T (Multi N) (fun _ _ => add) ⟨0, _, .zero⟩ h

theorem mul_left (h : Multi N T) (x : Class P) : Multi N fun φ => x * T φ := let ⟨_, _, a⟩ := h; ⟨_, _, a.mul_left x⟩

theorem prod [Nonempty κ] {L : κ → Test ι ℝ → Class P} (h : ∀ c, ∃ k M, LinearAt (L c) N k M) : Multi N fun φ => ∏ c, L c (φ c) := by
  choose k M a using h
  exact ⟨_, _, LinearAt.prod fun c => (a c).mono (Finset.le_sup (f := k) (Finset.mem_univ c)) le_rfl⟩

variable [NeZero N]

theorem lin (h : Multi N T) : Lin N (extension (𝕜 := ℂ) T) :=
  let ⟨l, _, g⟩ := h.choose_spec.choose_spec.grows (NeZero.ne N)
  let ⟨_, _, _, b⟩ := linearAt_waveSum P (ι × κ) ℂ l
  ⟨_, _, b g⟩

theorem extension_prod (h : Multi N T) {φ : κ → Test ι ℝ} (d : ∀ c, (φ c).level ∣ N) : extension T (prodTest φ) = T φ :=
  (waveSum_toComplex _).trans (by simpa using h.choose_spec.choose_spec.extension_columns (NeZero.ne N) d)

end Multi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ext_mat {Φ Ψ : Test (ι × κ) E} (h : ∀ X, Φ.mat X = Ψ.mat X) : Φ = Ψ := Test.ext fun x => h (of fun i c => x (i, c))

variable [DecidableEq ι] [DecidableEq κ] {γ γ' : GL κ 𝔸}

theorem slide_slide (g g' : GL ι 𝔸) (h h' : GL κ 𝔸) (Ψ : Test (ι × κ) E) : slide g h (slide g' h' Ψ) = slide (g' * g) (h * h') Ψ :=
  ext_mat fun X => by simp [Matrix.mul_assoc]

@[simp] theorem slide_one (Ψ : Test (ι × κ) E) : slide 1 1 Ψ = Ψ := ext_mat fun X => by simp

theorem seminorm_slide (g : GL ι 𝔸) (h : GL κ 𝔸) (k : ℕ) : ∃ C ≥ 0, ∀ Ψ : Test (ι × κ) E, (slide g h Ψ).seminorm k ≤ C * Ψ.seminorm k :=
  let ⟨_, _, d⟩ := Test.LevelSeminormBound.of_unit (Test.twoSidedMulGL g h)
  ⟨_, pow_nonneg (zero_le_one.trans d.one_le) k, fun Ψ => d.le (by simp [Test.slide_eq]) k⟩

theorem Lin.slide {f : Test (ι × κ) ℂ → Class P} (l : Lin N f) {g h} (level : ∀ {Ψ : Test (ι × κ) ℂ}, Ψ.level ∣ N' → (slide g h Ψ).level ∣ N) :
    Lin N' fun Ψ => f (slide g h Ψ) := l.comp ⟨fun _ _ => rfl, fun _ _ => rfl⟩ level (seminorm_slide g h)

structure Within (D : ℕ) (γ : GL κ 𝔸) : Prop where
  ne_zero : D ≠ 0
  mem : ∀ i j, (finiteGL γ).1 i j ∈ multiples (D : ℚ)⁻¹
  inv_mem : ∀ i j, (finiteGL γ)⁻¹.1 i j ∈ multiples (D : ℚ)⁻¹

theorem within_one (h : finiteGL γ ∈ integralGL κ) : Within 1 γ := ⟨one_ne_zero, by simpa using (mem_integralGL.1 h).1, by simpa using (mem_integralGL.1 h).2⟩

namespace Within

theorem inv (h : Within D γ) : Within D γ⁻¹ := ⟨h.1, h.3, h.2⟩
theorem mono (h : Within D γ) (d : D ∣ D') (n : D' ≠ 0) : Within D' γ := ⟨n, fun i j => multiples_inv_le d n (h.2 i j), fun i j => multiples_inv_le d n (h.3 i j)⟩
theorem congr (h : Within D γ) (e : finiteGL γ = finiteGL γ') : Within D γ' := ⟨h.1, e ▸ h.2, e ▸ h.3⟩

theorem mul (h : Within D γ) (h' : Within D' γ') : Within (D * D') (γ * γ') := by
  refine ⟨mul_ne_zero h.1 h'.1, fun i j => ?_, fun i j => ?_⟩
  · rw [map_mul, Nat.cast_mul, mul_inv]; exact sum_mem fun l _ => mul_mem_multiples (h.2 i l) (h'.2 l j)
  · rw [map_mul, Nat.cast_mul, _root_.mul_inv_rev, _root_.mul_inv_rev]; exact sum_mem fun l _ => mul_mem_multiples (h'.3 i l) (h.3 l j)

theorem level_slide {g : GL ι 𝔸} (h' : Within D' g) (h : Within D γ) {Ψ : Test (ι × κ) E} (l : Ψ.level ∣ N) : (slide g γ Ψ).level ∣ D' * D * N := by
  let G := Test.twoSidedMulGL g γ
  obtain ⟨A, a⟩ := Finite.exists_le fun p : (ι × κ) × (ι × κ) => max |(G.1 p.1 p.2).1| |(G⁻¹.1 p.1 p.2).1|
  refine ((Test.LevelSeminormBound.of_entries (P := G.1) (Q := G⁻¹.1) (A := A) (fun x => by rw [mulVec_mulVec, G.inv_mul, one_mulVec]) (mul_ne_zero h'.1 h.1)
    (fun i j => ⟨?_, le_of_max_le_left (a (i, j))⟩) fun i j => ⟨?_, le_of_max_le_right (a (i, j))⟩).dvd (φ := Ψ) (by simp [Test.slide_eq, G])).trans
    (mul_dvd_mul_left _ l) <;> rw [Nat.cast_mul, mul_inv]
  exacts [mul_mem_multiples (h'.2 _ _) (h.2 _ _), mul_mem_multiples (h'.3 _ _) (h.3 _ _)]

theorem level (h : Within D γ) {Ψ : Test (ι × κ) E} (l : Ψ.level ∣ N) : (slide 1 γ Ψ).level ∣ D * N := by
  simpa using (within_one (γ := 1) (by simp)).level_slide h l

end Within

theorem level_integral (h : finiteGL γ ∈ integralGL κ) {Ψ : Test (ι × κ) E} (l : Ψ.level ∣ N) : (slide 1 γ Ψ).level ∣ N := by
  simpa using (within_one h).level l

end Grand.Series
