import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.PartialSums
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.TailLengths

namespace FormsAsCovers.Infinity.True.ResonantSeries

open Newton Thom Filter Topology
open FormsAsCovers.Infinity.Norm (Size by₁ Atlas Fibre)
open Capelli (extend Mat Weights)
open Tail (commute_apply)
open Polar (convex_divisor_aux_of_bounded)
open scoped MatrixGroups

variable {P : Type} {Y : Tests.Space P} {F : Fibre Y} {n k d e q s : ℕ} {y₀ θ u : ℝ}

namespace Short

variable {A : Atlas n F} {X X' : ℕ → Point n → ExteriorFockSpace (Idx n)}

theorem of (C : ℝ) (b : ℕ) (θ0 : 0 < θ) (z : ∀ x, Tendsto (X · x) atTop (𝓝 0)) (h : ∀ {x t L}, Spot A x t L → ∀ j, Size (A.short x) d (X j x) (C * L ^ b * (t ^ e * θ ^ j))) :
    Short A θ d e X := ⟨(convex_divisor_aux_of_bounded fun L => C * L ^ b).mono fun _ l _ _ _ s j => (h s j).of_le (by have := s.pos; grw [l _ s.two]), z⟩

theorem congr (h : Short A θ d e X) (eq : ∀ j x, X' j x = X j x) : Short A θ d e X' := funext₂ eq ▸ h

theorem neg (h : Short A θ d e X) : Short A θ d e fun j x => -X j x := ⟨h.le.mono fun _ h _ _ _ s j => (h s j).neg, fun x => by simpa using (h.null x).neg⟩

variable (h : Short A θ d e X) (θ0 : 0 < θ)
include h θ0

theorem add (g : Short A θ d e X') : Short A θ d e fun j x => X j x + X' j x :=
  let ⟨b, p, q⟩ := (h.le.and g.le).exists; of 2 b θ0 (fun x => by simpa using (h.null x).add (g.null x)) fun s j => (p s j).add (q s j) (by linarith)

theorem weaken (l : q ≤ e) : Short A θ d q X :=
  ⟨h.le.mono fun _ h _ _ _ s j => (h s j).of_le (by have := s.two; grw [pow_le_pow_of_le_one s.pos.le s.one l]), h.null⟩

theorem dy (fit : Fit A y₀) (o) : Short A θ (d + 1) (e + 1) fun j x => by₁ (Thom.dyCovector o x) (X j x) := by
  obtain ⟨⟨b, le⟩, C, short⟩ := And.intro h.le.exists fit.short
  refine of (|C| + 1) (b + 1) θ0 (fun x => ((by₁ (Thom.dyCovector o x)).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).comp (h.null x))
    fun {x t L} s j => ((le s j).mul (show Size _ 1 _ ((|C| + 1) * L * t) from ?_)).of_le (le_of_eq (by ring))
  have := s.pos; have := s.two
  obtain h | h := s.base
  · refine (short x s.mem h.det t s.pos h.eq o).of_le ?_
    gcongr; exacts [by nlinarith [le_abs_self C, abs_nonneg C], pow_le_of_le_one s.pos.le s.one (by simp)]
  exact (h o).of_le (by gcongr; nlinarith [abs_nonneg C])

theorem exists_limit (θ1 : θ < 1) (sum : ∀ x, Summable (X · x)) (step : ∀ j x, X j x = X' (j + 1) x - X' j x) : ∃ w : Point n → _, Short A θ d e fun j x => w x - X' j x := by
  obtain ⟨b, h⟩ := h.le.exists
  have p := sub_pos.2 θ1
  have lim (x) : Tendsto (X' · x) atTop _ := ((sum x).hasSum.tendsto_sum_nat.add_const (X' 0 x)).congr fun i => by
    simp only [step]; rw [Finset.sum_range_sub (X' · x), sub_add_cancel]
  refine ⟨fun x => ∑' j, X j x + X' 0 x, of (2 / (1 - θ)) b θ0 (fun x => sub_self (∑' j, X j x + X' 0 x) ▸ (lim x).const_sub _) fun {x t L} s j => ?_⟩
  have := s.pos; have := s.two
  have all (i) : Size (A.short x) d (X' (i + j) x - X' j x) (L ^ b * t ^ e / (1 - θ) * (θ ^ j - θ ^ (i + j))) := by
    induction i with
    | zero => simpa using Size.zero
    | succ i ih =>
      rw [add_right_comm, ← sub_add_sub_cancel _ (X' (i + j) x), ← step]
      exact (h s _).add ih (le_of_eq (by field_simp; ring))
  refine Polar.size_limit (((lim x).comp (tendsto_add_atTop_nat j)).sub_const _) (fun i => (all i).of_le (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))) ?_
  exact (lt_two_mul_self (by positivity)).trans_eq (by ring)

end Short

variable {A : Atlas (k + 2) F}

structure Affords (y₀ u : ℝ) (A : Atlas (k + 2) F) (ht : SL(k + 2, ℂ) → ℝ) : Prop where
  fit : Fit A y₀
  half : u < 2⁻¹
  pos (g) : 0 < ht g
  sharp : ∀ d ≤ 2 * (k + 1) + 2, IsSharpPolarisation A ht d (d + (2⁻¹ - u))

theorem Affords.ratio {ht} (r : Affords y₀ u A ht) : ratio u ∈ Set.Ioo 0 1 := ⟨ratio_pos, Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [r.half])⟩

structure Sinks (A : Atlas (k + 2) F) (ht : SL(k + 2, ℂ) → ℝ) (d q : ℕ) (u : ℝ) (s : ℕ) (X : ℕ → ℂ → Forms (k + 2)) : Prop where
  hor (j) : ∀ b ≠ 0, IsHorizontalForm d (X j b)
  fixed (j b) : ∀ γ ∈ A.Γ, right γ (X j b) = X j b
  tails (L : Set ℂ) : IsCompact L → (∀ b ∈ L, b ≠ 0) → DecaysGeometrically q u s fun j (a : SL(k + 2, ℂ) × L) => (ht a.1 : ℂ)⁻¹ • right a.1 (X j a.2)

theorem exists_ring (n H) : ∃ L : Set ℂ, IsCompact L ∧ (∀ b ∈ L, b ≠ 0) ∧ ∀ {l} {x : Point n}, Tail.Natural H l x → detAt x ∈ L :=
  ⟨_, (isCompact_closedBall 0 H).inter_right (isClosed_le (continuous_const (y := 1)) (continuous_norm.const_mul H)), fun _ m z => by norm_num [z] at m, fun nat =>
    have ⟨_, _, a, b, _⟩ := Polar.size_parts nat.size
    ⟨by simpa, (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 nat.mem.2)).1 b⟩⟩

namespace Sinks

variable {ht : SL(k + 2, ℂ) → ℝ} {X : ℕ → ℂ → Forms (k + 2)}

theorem op (h : Sinks A ht d q u s X) {B} (b : B ∈ ops _) (hor : ∀ {U}, IsHorizontalForm d U → IsHorizontalForm e (B U))
    (tails : ∀ {κ} {X : ℕ → κ → _}, DecaysGeometrically q u s X → DecaysGeometrically q u s fun j i => B (X j i)) : Sinks A ht e q u s fun j b => B (X j b) :=
  ⟨fun j b z => hor (h.hor j b z), fun j _ γ m => by rw [commute_apply (right_ops γ b), h.fixed _ _ γ m],
    fun L c z => by simpa only [commute_apply (right_ops _ b), map_smul] using tails (h.tails L c z)⟩

theorem sinks_wedgeDy (h : Sinks A ht d q u s X) (o) : Sinks A ht (d + 1) q u s fun j b => wedgeDy o (X j b) := h.op (dY_mem_ops o) (·.isHorizontalForm_wedgeDy o) (decaysGeometrically_dY · o)

theorem iY (h : Sinks A ht (d + 1) q u s X) (o) : Sinks A ht d q u s fun j b => iY o (X j b) := h.op (iY_mem_ops o) (·.iY o) (decaysGeometrically_iY · o)

variable (r : Affords y₀ u A ht)
include r

theorem trails (h : Sinks A ht d q u s X) (deg : d ≤ s) : Trails ht (ratio u) (d + (2⁻¹ - u)) 0 X := fun L H => by
  obtain ⟨K, c, z, mem⟩ := exists_ring (k + 2) H
  refine ((h.tails K c z).mono le_rfl le_rfl deg [] (by simp) L H).imp fun C h j γ l x l1 nat => ?_
  simpa [abs_of_pos (r.pos γ), inv_mul_le_iff₀ (r.pos γ), mul_left_comm, Tail.naturalDerivativeProd] using h j (γ, ⟨_, mem nat⟩) l x l1 nat

theorem short (h : Sinks A ht d q u (2 * (k + 1) + 1) X) (deg : d ≤ 2 * (k + 1) + 1) :
    (Short A (ratio u) d 0 fun j x => X j (detAt x) x) ∧ ∀ x, Summable fun j => X j (detAt x) x :=
  have t := h.trails r deg
  ⟨r.sharp d (by omega) r.ratio h.hor h.fixed t, t.summable r.pos r.ratio fun j b z => (h.hor j b z).1⟩

theorem split (h : Sinks A ht (d + 1) q u (2 * (k + 1) + 1) X) (deg : d ≤ 2 * (k + 1) + 1) (le : e ≤ 1)
    (flat : Trails ht (ratio u) ((d + 1 : ℕ) + (2⁻¹ - u)) e fun j b => Thom.iY false (Thom.iY true (Thom.wedgeDy false (Thom.wedgeDy true (X j b))))) :
    Short A (ratio u) (d + 1) e fun j x => X j (detAt x) x := by
  have g := (((h.sinks_wedgeDy true).sinks_wedgeDy false).iY true).iY false
  refine (((((h.iY true).short r deg).1.dy ratio_pos r.fit true).add ratio_pos (((((h.sinks_wedgeDy true).iY true).iY false).short r deg).1.dy ratio_pos r.fit false)).weaken ratio_pos le).add
    ratio_pos (r.sharp _ (by omega) r.ratio g.hor g.fixed flat).neg |>.congr fun j x => ?_
  simp only [← dY_eq_dyCovector, ac_apply (ac_dY_iY _ _)]; simp; abel

theorem graph (h : Sinks A ht (d + 1) 1 u (2 * (k + 1) + 1) X) (deg : d ≤ 2 * (k + 1)) (zero : ∀ j, ∀ b ≠ 0, X j b ∈ ideal _ b 0) :
    Short A (ratio u) (d + 1) 1 fun j x => X j (detAt x) x := h.split r (by omega) le_rfl fun L H => by
  obtain ⟨K, c, z, mem⟩ := exists_ring (k + 2) H
  refine (tails_drop (d := d + 1) ((((((h.sinks_wedgeDy true).sinks_wedgeDy false).iY true).iY false).tails K c z).mono le_rfl le_rfl (by omega)) L H).imp fun C h j γ l x l1 nat => ?_
  simpa [abs_of_pos (r.pos γ), inv_mul_le_iff₀ (r.pos γ), mul_left_comm] using h j (γ, ⟨_, mem nat⟩) l x l1 nat (by
    rw [Forms.smul_apply, right_apply, iY_eq_zero_of_eq_zero _ (iY_eq_zero_of_eq_zero _ (value_of_mem (by rw [detAt_right]; exact zero j _ nat.mem.2) (by rw [yAt_right, yAt_drop nat.mem])))]; simp)

end Sinks

structure Flows (A : Atlas (k + 2) F) (ht : SL(k + 2, ℂ) → ℝ) (u : ℝ) (X : ℕ → ℂ → Forms (k + 2)) : Prop where
  leaf (j) : ∀ b ≠ 0, X j b ∈ Capelli.leafForms _ (2 * (k + 1))
  fixed (j b) : ∀ γ ∈ A.Γ, right γ (X j b) = X j b
  settles (L : Set ℂ) : IsCompact L → (∀ b ∈ L, b ≠ 0) → PartialSumsConverge 1 u fun j (a : SL(k + 2, ℂ) × L) => (ht a.1 : ℂ)⁻¹ • right a.1 (X j a.2)

namespace Flows

variable {ht : SL(k + 2, ℂ) → ℝ} {X : ℕ → ℂ → Forms (k + 2)} {D : FormOperator (k + 2)} (h : Flows A ht u X)
include h

theorem const {b} (z : b ≠ 0) : Flows A ht u fun j _ => X j b := by
  refine ⟨fun j _ _ => h.leaf j b z, fun j _ => h.fixed j b, fun L _ _ => ?_⟩
  have at_b {d} {Y : ℕ → SL(k + 2, ℂ) × ({b} : Set ℂ) → Forms (k + 2)} (w : DecaysGeometrically 1 u d Y) : DecaysGeometrically 1 u d fun j (a : SL(k + 2, ℂ) × L) => Y j (a.1, ⟨b, rfl⟩) :=
    fun D m L H => (w D m L H).imp fun _ h j _ => h j _
  have s := h.settles {b} isCompact_singleton (by simpa)
  exact ⟨at_b s.1, at_b s.2, at_b s.3, at_b s.4, at_b s.5⟩

theorem step : Sinks A ht (2 * (k + 1)) 1 u (2 * (k + 1) + 1) fun j b => X (j + 1) b - X j b :=
  ⟨fun j b z => IsDifferentialOfDegree.id.hor (sub_mem (h.leaf _ b z) (h.leaf _ b z)), fun j b γ m => by simp only [map_sub, h.fixed _ _ γ m],
    fun L c z => by simpa only [map_sub, smul_sub] using! (h.settles L c z).step⟩

theorem sinks (is : IsDifferentialOfDegree (e + 1) D) : Sinks A ht (2 * (k + 1) + (e + 1)) 1 u (2 * (k + 1) + 1) fun j b => D (X j b) := by
  refine ⟨fun j b z => is.hor (h.leaf j b z), fun j b γ m => by rw [commute_apply (right_ops γ is.mem), h.fixed _ _ γ m], fun L c z => ?_⟩
  simp only [commute_apply (right_ops _ is.mem), ← D.map_smul]
  have := h.settles L c z
  cases is; exacts [this.d₁, this.d₂, this.dd]

variable (r : Affords y₀ u A ht)
include r

theorem exists_limit : ∃ w : Point _ → _, Short A (ratio u) (2 * (k + 1)) 0 fun j x => w x - X j (detAt x) x :=
  have ⟨a, b⟩ := h.step.short r (by simp)
  a.exists_limit ratio_pos r.ratio.2 b fun _ _ => rfl

theorem null (is : IsDifferentialOfDegree (e + 1) D) : Short A (ratio u) (2 * (k + 1) + (e + 1)) 0 fun j x => D (X j (detAt x)) x := by
  have s := h.sinks is
  cases is
  iterate 2 exact (s.short r le_rfl).1
  have g := (s.sinks_wedgeDy true).sinks_wedgeDy false
  refine s.split r le_rfl zero_le_one ((((Sinks.mk (s := 2 * (k + 1) + 2) g.hor g.fixed fun L c z => ?_).iY true).iY false).trails (q := 0) r le_rfl)
  simpa only [map_smul, Module.End.mul_apply, commute_apply (right_ops _ (dY_mem_ops _)), commute_apply (right_ops _ d₁_mem), commute_apply (right_ops _ d₂_mem)]
    using tails_fibre (d := 2 * (k + 1) + 2) (h.settles L c z).fibre

end Flows

variable {ht : Mat (k + 2) → ℝ} {f : Weights (k + 2)} {π : Scheme (k + 2)} {U : Forms (k + 2)} {D : FormOperator (k + 2)}
  (h : Serves π u ht f) (fix : ∀ γ ∈ A.Γ, Fixes γ f)
include h fix

theorem Derived.flows (v : Derived f U) : Flows A (fun γ => ht (γ · ·)) u fun j b => π.op j (extend b U) :=
  ⟨fun j _ => (π.fine j).extend v.leaf, fun j b γ m => by rw [commute_apply ((π.fine j).right γ), commute_apply (Capelli.right_extend ..), v.fixed (fix γ m)], h v⟩

variable (r : Affords y₀ u A fun γ => ht (γ · ·))
include r

theorem Derived.exists_limit (v : Derived f U) : ∃ w : Point _ → _, Short A (ratio u) (2 * (k + 1)) 0 fun j x => w x - diag (π.op j) U x := by
  simpa only [diag_apply (total_fam π _)] using (v.flows h fix).exists_limit r

theorem exists_value : ∃ w : Point _ → _, Short A (ratio u) (2 * (k + 1)) 1 fun j x => w x - diag (π.op j) (W f) x :=
  have s := (Derived.self.flows h fix).step
  (s.graph (d := 2 * k + 1) r (by omega) fun j b z => by simpa using sub_mem (total_graph π (j + 1) f z) (total_graph π j f z)).exists_limit ratio_pos r.ratio.2
    (s.short r (by simp)).2 fun j x => by simp [diag_apply (total_fam π _)]

theorem Derived.null (v : Derived f U) (is : IsDifferentialOfDegree (e + 1) D) : Short A (ratio u) (2 * (k + 1) + (e + 1)) 0 fun j => diag (D * π.op j) U :=
  ((v.flows h fix).null r is).congr fun j _ => diag_apply (ops_fam is.mem (total_fam π j)) ..

end FormsAsCovers.Infinity.True.ResonantSeries
