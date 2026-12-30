import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Parts.Rows
import Gln.AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v

variable {X : Type u} {Y : Type v} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]

namespace Iso
variable {f : X → Y} (h : Iso f)
include h
theorem zero : f 0 = 0 := by rw [← HCone.zero_smul (0 : X), h.2.1, HCone.zero_smul]
theorem dist_eq (x y) : dist (f x) (f y) = dist x y := h.1.dist_eq x y
theorem cone_inner_map_map (x y) : ip (f x) (f y) = ip x y := map_coneInner h.1 h.zero x y
theorem nrm_eq (x) : nrm (f x) = nrm x := by rw [nrm, nrm, ← h.zero, h.dist_eq]
theorem smul (c : ℝ≥0) (x) : f (c • x) = c • f x := h.2.1 c x
theorem box (x y) : f (x ⊞₂ y) = f x ⊞₂ f y := h.2.2 x y
theorem boxSum (x : ℕ → X) (n) : f (boxSum x n) = boxSum (fun i => f (x i)) n := by
  induction n with
  | zero => exact h.zero
  | succ n ih => rw [HCone.boxSum, h.box, ih]; rfl
theorem comp {Z : Type*} [MetricSpace Z] [Hadamard Z] [HCone Z] {g : Z → X} (k : Iso g) : Iso fun z => f (g z) :=
  ⟨h.1.comp k.1, fun c x => by simp only [k.smul, h.smul], fun x y => by simp only [k.box, h.box]⟩
theorem on (K : Set X) : IsoOn K f := ⟨fun c x _ => h.smul c x, fun x _ y _ => ⟨h.dist_eq x y, h.box x y⟩⟩
end Iso
theorem Iso.id : Iso fun x : X => x := ⟨isometry_id, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Iso.of {f : X → Y} (h : Isometry f) (hs : ∀ (c : ℝ≥0) x, f (c • x) = c • f x) : Iso f :=
  ⟨h, hs, fun x y => map_box h.lipschitz hs (h.dist_eq x y)⟩
theorem isCone_fixedPoints {ι : Type*} {f : ι → X → X} (h : ∀ i, Iso (f i)) : IsClosedUnderAddSmul {x | ∀ i, f i x = x} :=
  ⟨fun i => (h i).zero, fun c x hx i => by rw [(h i).smul, hx i], fun x hx y hy i => by rw [(h i).box, hx i, hy i]⟩

theorem boxSum_congr {x y : ℕ → X} {n : ℕ} (h : ∀ i < n, x i = y i) : boxSum x n = boxSum y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [boxSum, boxSum, ih fun i hi => h i (by omega), h n (by omega)]
theorem dist_boxSum (x y : ℕ → X) (n : ℕ) : dist (boxSum x n) (boxSum y n) ≤ ∑ i ∈ Finset.range n, dist (x i) (y i) := by
  induction n with
  | zero => simp [boxSum]
  | succ n ih => rw [Finset.sum_range_succ]; exact (dist_box _ _ _ _).trans (by linarith)
theorem smul_boxSum (c : ℝ≥0) (x : ℕ → X) (n : ℕ) : c • boxSum x n = boxSum (fun i => c • x i) n := by
  induction n with
  | zero => exact HCone.smul_zero c
  | succ n ih => rw [boxSum, smul_box, ih]; rfl
theorem dist_box_left (x x' y : X) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by simpa using dist_box x y x' y
theorem dist_box_right (x y y' : X) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using dist_box x y x y'

namespace IsClosedUnderAddSmul
variable {K K' : Set X} (h : IsClosedUnderAddSmul K)
include h
theorem zero : (0 : X) ∈ K := h.1
theorem smul (c : ℝ≥0) {x} (hx : x ∈ K) : c • x ∈ K := h.2.1 c x hx
theorem box {x y} (hx : x ∈ K) (hy : y ∈ K) : x ⊞₂ y ∈ K := h.2.2 x hx y hy
theorem boxSum {x : ℕ → X} {n : ℕ} (hx : ∀ i < n, x i ∈ K) : boxSum x n ∈ K := by
  induction n with
  | zero => exact h.zero
  | succ n ih => exact h.box (ih fun i hi => hx i (by omega)) (hx n (by omega))
theorem inter (h' : IsClosedUnderAddSmul K') : IsClosedUnderAddSmul (K ∩ K') :=
  ⟨⟨h.zero, h'.zero⟩, fun c _ a => ⟨h.smul c a.1, h'.smul c a.2⟩, fun _ a _ b => ⟨h.box a.1 b.1, h'.box a.2 b.2⟩⟩
theorem geodesically_convex : Hadamard.GConvex K := geodesicConvex_of_box h.2.1 h.2.2
end IsClosedUnderAddSmul
theorem isCone_of_flatCone {K : Set X} (h : FlatCone K) : IsClosedUnderAddSmul K := ⟨h.zero, h.smul, h.box⟩
theorem isCone_inner_nonneg₂ (A : Set X) : IsClosedUnderAddSmul {x | ∀ y ∈ A, 0 ≤ ip y x} :=
  ⟨fun y _ => (coneInner_zero_right y).ge, fun c x hx y hy => by rw [coneInner_smul_right]; exact mul_nonneg c.2 (hx y hy),
    fun x hx z hz y hy => (add_nonneg (hx y hy) (hz y hy)).trans (coneInner_box_superadditive y x z)⟩
theorem isCone_ray₂ (x : X) : IsClosedUnderAddSmul (Set.range fun c : ℝ≥0 => c • x) :=
  ⟨⟨0, HCone.zero_smul x⟩, by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul _ _ _⟩,
    by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_box_smul _ _ _).symm⟩⟩
theorem flatCone_inner_boxSum {K : Set X} (h : FlatCone K) {z} (hz : z ∈ K) {x : ℕ → X} {n : ℕ} (hx : ∀ i < n, x i ∈ K) :
    ip z (boxSum x n) = ∑ i ∈ Finset.range n, ip z (x i) := by
  induction n with
  | zero => simp [boxSum]
  | succ n ih =>
    have a : ∀ i < n, x i ∈ K := fun i hi => hx i (by omega)
    rw [Finset.sum_range_succ, boxSum, h.add _ ((isCone_of_flatCone h).boxSum a) _ (hx n (by omega)) _ hz, ih a]
theorem eq_of_cone_inner_eq {x y : X} (h₁ : ip x x = ip x y) (h₂ : ip y x = ip y y) : x = y := by
  have := dist_sq_eq x y
  rw [← coneInner_self, ← coneInner_self, h₁, ← h₂, coneInner_comm y x] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

namespace IsoOn
variable {K : Set X} {f : X → Y} (h : IsoOn K f) (hK : IsClosedUnderAddSmul K)
include h
theorem dist_eq {x y} (hx : x ∈ K) (hy : y ∈ K) : dist (f x) (f y) = dist x y := (h.2 x hx y hy).1
theorem box {x y} (hx : x ∈ K) (hy : y ∈ K) : f (x ⊞₂ y) = f x ⊞₂ f y := (h.2 x hx y hy).2
theorem smul (c : ℝ≥0) {x} (hx : x ∈ K) : f (c • x) = c • f x := h.1 c x hx
include hK
theorem zero : f 0 = 0 := by rw [← HCone.zero_smul (0 : X), h.smul _ hK.zero, HCone.zero_smul]
theorem nrm_eq {x} (hx : x ∈ K) : nrm (f x) = nrm x := by rw [nrm, nrm, ← h.zero hK, h.dist_eq hx hK.zero]
theorem cone_inner_map_map_of_mem {x y} (hx : x ∈ K) (hy : y ∈ K) : ip (f x) (f y) = ip x y := by
  rw [ip, ip, h.nrm_eq hK hx, h.nrm_eq hK hy, h.dist_eq hx hy]
theorem boxSum {x : ℕ → X} {n : ℕ} (hx : ∀ i < n, x i ∈ K) : f (boxSum x n) = boxSum (fun i => f (x i)) n := by
  induction n with
  | zero => exact h.zero hK
  | succ n ih =>
    have a : ∀ i < n, x i ∈ K := fun i hi => hx i (by omega)
    rw [HCone.boxSum, h.box (hK.boxSum a) (hx n (by omega)), ih a]; rfl
theorem flat {C : Set X} (l : C ⊆ K) (hC : FlatCone C) : FlatCone (f '' C) where
  zero := ⟨0, hC.zero, h.zero hK⟩
  smul := by rintro a _ ⟨x, hx, rfl⟩; exact ⟨_, hC.smul a x hx, h.smul a (l hx)⟩
  box := by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨_, hC.box x hx y hy, h.box (l hx) (l hy)⟩
  add := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [← h.box (l hx) (l hy), h.cone_inner_map_map_of_mem hK (l hz) (l (hC.box x hx y hy)), h.cone_inner_map_map_of_mem hK (l hz) (l hx), h.cone_inner_map_map_of_mem hK (l hz) (l hy)]
    exact hC.add x hx y hy z hz
end IsoOn

theorem inner_le_of_short_map {f : X → Y} (h : LipschitzWith 1 f) (hn : ∀ x, nrm (f x) = nrm x) (x y : X) :
    ip x y ≤ ip (f x) (f y) := by
  have := pow_le_pow_left₀ dist_nonneg (h.dist_le_mul x y) 2
  rw [ip, ip, hn, hn]
  simp only [NNReal.coe_one, one_mul] at this
  linarith

namespace FamSys
variable {Sel : Type} {K : Set X} (φ : FamSys Sel K Y)
theorem dist_eq {y z c} (hy : φ.In y) (hz : φ.In z) (h : ∀ p, dist (y p) (z p) = c) : dist (φ.fam y) (φ.fam z) = c :=
  le_antisymm (φ.dist_le y z c hy hz fun p => (h p).le) (φ.le_dist y z c hy hz fun p => (h p).ge)
theorem congr {y z} (h : ∀ p, y p = z p) : φ.fam y = φ.fam z := congrArg _ (funext h)
theorem In.congr {φ : FamSys Sel K Y} {y z} (hy : φ.In y) (h : ∀ p, y p = z p) : φ.In z := funext h ▸ hy
theorem isoOn : IsoOn K fun x => φ.fam fun _ => x :=
  ⟨fun c x hx => (φ.smul c _ (φ.const x hx)).2, fun x hx y hy =>
    ⟨φ.dist_eq (φ.const x hx) (φ.const y hy) fun _ => rfl, (φ.box _ _ (φ.const x hx) (φ.const y hy)).2⟩⟩
theorem zero (hK : IsClosedUnderAddSmul K) : φ.fam (fun _ => 0) = 0 := φ.isoOn.zero hK
theorem nrm_eq (hK : IsClosedUnderAddSmul K) {y c} (hy : φ.In y) (h : ∀ p, nrm (y p) = c) : nrm (φ.fam y) = c := by
  rw [nrm, ← φ.zero hK]; exact φ.dist_eq hy (φ.const 0 hK.zero) h
theorem nrm_le (hK : IsClosedUnderAddSmul K) {y c} (hy : φ.In y) (h : ∀ p, nrm (y p) ≤ c) : nrm (φ.fam y) ≤ c := by
  rw [nrm, ← φ.zero hK]; exact φ.dist_le _ _ _ hy (φ.const 0 hK.zero) h
theorem boxSum (hK : IsClosedUnderAddSmul K) {y : ℕ → Sel → X} {n : ℕ} (hy : ∀ i < n, φ.In (y i)) :
    φ.In (fun p => boxSum (fun i => y i p) n) ∧ φ.fam (fun p => boxSum (fun i => y i p) n) = boxSum (fun i => φ.fam (y i)) n := by
  induction n with
  | zero => exact ⟨φ.const 0 hK.zero, φ.zero hK⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih fun i hi => hy i (by omega)
    obtain ⟨c, d⟩ := φ.box _ _ a (hy n (by omega))
    exact ⟨c, d.trans (by rw [b]; rfl)⟩
end FamSys

theorem mean_le {p : X} {y : ℕ → X} {c : ℝ} {n : ℕ} (h : ∀ i < n, c ≤ ip p (y i)) : n * c ≤ nrm p * nrm (boxSum y n) := by
  have a := Finset.card_nsmul_le_sum (Finset.range n) _ c fun i hi => h i (Finset.mem_range.1 hi)
  rw [Finset.card_range, nsmul_eq_mul] at a
  exact a.trans ((sum_ip_le_ip_boxSum₂ p y n).trans ((le_abs_self _).trans (abs_coneInner_le _ _)))
theorem mean_lim {p : X} {y : ℕ → X} {c m C : ℝ} (hm : 0 ≤ m) (h : ∀ i, c ≤ ip p (y i))
    (hn : ∀ n : ℕ, nrm (boxSum y n) ^ 2 ≤ n ^ 2 * m ^ 2 + C * n) : c ≤ nrm p * m := by
  have t : Tendsto (fun n : ℕ => nrm p * √(m ^ 2 + C / n)) atTop (𝓝 (nrm p * √(m ^ 2 + 0))) :=
    (((tendsto_const_div_atTop_nhds_zero_nat C).const_add _).sqrt).const_mul _
  rw [add_zero, Real.sqrt_sq hm] at t
  refine ge_of_tendsto t ((eventually_gt_atTop 0).mono fun n n0 => ?_)
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have a : nrm (boxSum y n) / n ≤ √(m ^ 2 + C / n) := Real.le_sqrt_of_sq_le (by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact (hn n).trans_eq (by field_simp))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (nrm_nonneg p))
  rw [← mul_div_assoc, le_div_iff₀' n1]
  exact mean_le fun i _ => h i
theorem mean_fix {p y : X} {g : ℕ → X → X} {m C : ℝ} (hm : 0 ≤ m) (hg : ∀ i, Iso (g i)) (hp : ∀ i, g i p = p)
    (hn : ∀ n : ℕ, nrm (boxSum (fun i => g i y) n) ^ 2 ≤ n ^ 2 * m ^ 2 + C * n) : ip p y ≤ nrm p * m :=
  mean_lim hm (fun i => by rw [← (hg i).cone_inner_map_map, hp]) hn
theorem mean_zero {p y : X} {g : ℕ → X → X} {C : ℝ} (hg : ∀ i, Iso (g i)) (hp : ∀ i, g i p = p)
    (hn : ∀ n : ℕ, nrm (boxSum (fun i => g i y) n) ^ 2 ≤ C * n) : ip p y ≤ 0 := by
  simpa using mean_fix (m := 0) (C := C) le_rfl hg hp (by simpa using hn)

section Chart
variable {ι : Type} [Fintype ι] {Ψ : (ι → ℝ≥0) → X} {c : ι → ℝ} (hs : ∀ (t : ℝ≥0) a, Ψ (t • a) = t • Ψ a)
  (hd : ∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ k, c k * ((a k : ℝ) - b k) ^ 2)
include hs
omit [Fintype ι] [Hadamard X] in
theorem chart_zero : Ψ 0 = 0 := by rw [← _root_.zero_smul ℝ≥0 (0 : ι → ℝ≥0), hs, HCone.zero_smul]
include hd
omit [Hadamard X] in
theorem chart_nrm (a) : nrm (Ψ a) ^ 2 = ∑ k, c k * (a k : ℝ) ^ 2 := by rw [nrm, ← chart_zero hs, hd]; simp
omit [Hadamard X] in
theorem chart_inner (a b) : ip (Ψ a) (Ψ b) = ∑ k, c k * (a k * b k) := by
  rw [ip, chart_nrm hs hd, chart_nrm hs hd, hd, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem chart_flat (ha : ∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) : FlatCone (Set.range Ψ) where
  zero := ⟨0, chart_zero hs⟩
  smul := by rintro t _ ⟨a, rfl⟩; exact ⟨_, hs t a⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨_, ha a b⟩
  add := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨z, rfl⟩
    rw [← ha, chart_inner hs hd, chart_inner hs hd, chart_inner hs hd, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply, NNReal.coe_add]; ring
omit hd [Fintype ι] in
theorem chart_boxSum (ha : ∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) (a : ℕ → ι → ℝ≥0) (n : ℕ) :
    boxSum (fun i => Ψ (a i)) n = Ψ (∑ i ∈ Finset.range n, a i) := by
  induction n with
  | zero => exact (chart_zero hs).symm
  | succ n ih => rw [Finset.sum_range_succ, ha, ← ih]; rfl
end Chart

end HeightLimitLattices
