import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.CuspForms
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.DiagonalExistence
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.ResonantSeries

namespace FormsAsCovers.Infinity.True.ResonantSeries

open Newton Tail Filter Topology
open Thom (wedgeDy iY drop)

noncomputable section

variable {n k q r d : ℕ} {κ : Type} {s σ ρ H l u v : ℝ} {X Y : ℕ → κ → Forms (k + 2)} {x : Point n}

def ratio (u : ℝ) : ℝ := 2 ^ ((u - 2⁻¹) / 2)

theorem ratio_pos : 0 < ratio u := by unfold ratio; positivity

def DecaysGeometrically (q : ℕ) (u : ℝ) (d : ℕ) (X : ℕ → κ → Forms n) : Prop := ∀ D : List _, D.length ≤ q → ∀ L H, ∃ C, ∀ j i l x, 1 ≤ l → Natural H l x →
  ‖word l x L (naturalDerivativeProd l D (X j i) x)‖ ≤ C * (ratio u ^ j / l ^ (d + (2⁻¹ - u)))

theorem DecaysGeometrically.mono {X : ℕ → κ → Forms n} {e} (h : DecaysGeometrically q u d X) (a : r ≤ q) (b : u ≤ v) (c : e ≤ d) : DecaysGeometrically r v e X := fun D m L H => by
  obtain ⟨C, h⟩ := h D (m.trans a) L H
  refine ⟨|C|, fun j i l x o nat => (h j i l x o nat).trans ?_⟩
  unfold ratio; gcongr; exacts [le_abs_self C, one_le_two]

theorem DecaysGeometrically.add (a : DecaysGeometrically q u d X) (b : DecaysGeometrically q u d Y) : DecaysGeometrically q u d fun j i => X j i + Y j i := fun D m L H =>
  let ⟨C, c⟩ := a D m L H; let ⟨E, e⟩ := b D m L H
  ⟨C + E, fun j i l x o h => by simpa [add_mul] using norm_add_le_of_le (c j i l x o h) (e j i l x o h)⟩

theorem DecaysGeometrically.smul {X : ℕ → κ → Forms n} (h : DecaysGeometrically q u d X) (c : ℂ) : DecaysGeometrically q u d fun j i => c • X j i := fun D m L H =>
  let ⟨C, h⟩ := h D m L H; ⟨‖c‖ * C, fun j i l x o nat => by simpa [mul_assoc] using norm_mul_le_of_le (le_refl ‖c‖) (h j i l x o nat)⟩

theorem tails_hull (h : DecaysGeometrically r u d X) {B : FormOperator _} (hull : ∀ (ι : Type) [Tail.Small ι], ∀ W ∈ Tail.bounded ι _ r, Hull (Tail.bounded ι _ q) fun i => B (W i)) :
    DecaysGeometrically q u d fun j i => B (X j i) := fun D m L H => by
  let _ : Tail.Small (ℕ × κ × Set.Ici (1 : ℝ)) := @Tail.Small.mk _ ⟨(·.2.2), (·.2.2.2)⟩ 1 (fun _ => one_pos) fun _ => le_rfl
  let amp (i : ℕ × κ × Set.Ici (1 : ℝ)) : ℝ := ratio u ^ i.1 / lam i ^ (d + (2⁻¹ - u))
  have key (i : ℕ × κ × Set.Ici (1 : ℝ)) (x L D) (V : Forms (k + 2)) (C : ℝ) :
      ‖pw 0 i * word (lam i) x L (naturalDerivativeProd (lam i) D ((amp i : ℂ)⁻¹ • V) x)‖ ≤ C ↔ ‖word (lam i) x L (naturalDerivativeProd (lam i) D V x)‖ ≤ C * amp i := by
    have : 0 < amp i := by have := lam_pos i; have := ratio_pos (u := u); positivity
    simp [abs_of_pos this, inv_mul_le_iff₀' this]
  refine ((hull _ (fun i => (amp i : ℂ)⁻¹ • X i.1 i.2.1) fun D d L H => (h D d L H).imp fun C c z w => (key ..).2 (c _ _ _ _ (Scale.one_le z.1) w.1)).bounded D m L H).imp
    fun C c j i l x o nat => (key (j, i, ⟨l, o⟩) ..).1 ?_
  rw [← B.map_smul]
  exact c ((j, i, ⟨l, o⟩), x, 0) ⟨nat, by simpa using (norm_nonneg _).trans (size_parts nat.size).1⟩

open Matrix in
theorem hull_right {ι : Type} [Tail.Small ι] {W} (w : W ∈ Tail.bounded ι n (q + 1)) (e a b) : Hull (Tail.bounded ι n q) fun i => (Capelli.weyl e).R a b (W i) := by
  let V : SmoothVectorField n := ⟨fun x => Tail.mk (gm x * single a b 1) 0 (x.2.2 ᵥ* single a b 1), fun _ _ => by
    simp only [Tail.mk, Matrix.mul_apply, gm_apply]; unfold vecMul dotProduct; fun_prop⟩
  have p := (linear_hull (S := Tail.bounded _ n q) (W := W)).field (X := fun _ => V)
    ((IsPointSymbol.mk (.const (single a b 1)) (.const 0) (sym_a.vecMul (.const (single a b 1)))).rough.congr fun z _ => by
      apply point_ext₂ <;> simp [V, aS, smul_vecMul]) e fun _ ⟨ξ, r⟩ => ⟨fun i => naturalVectorField (lam i) ξ, .mem (bounded_wd w e ξ), fun _ => r ▸ rfl⟩
  convert p.add (.op (.cliff true e (Pi.single (.inr a) 1)) (.op (.cliff false e (Pi.single (.inr b) 1)) (.mem (W := W) fun D d => w D (by omega)))) with i
  refine Forms.ext fun y m => ?_
  have v : V y = Capelli.rightField a b y := by
    ext <;> simp [V, Tail.mk, Capelli.rightField, Matrix.mul_apply, gm, vecMul, dotProduct, single_apply, ite_and]
  have z (a : Fin n) : (Pi.single (.inr a) 1 : Flat n) ∘ .inl = 0 := by ext; simp
  simp only [Pi.add_apply, Forms.add_apply, Capelli.R_apply e a b _ m, wd_apply m, v]
  simp [clOp_apply, clAt, cl, per_true, per_false, z, Pi.single_apply, apply_ite (tw e), ← Complex.coe_smul]

theorem hull_nat {ι : Type} [Tail.Small ι] {S W} {B : ι → FormOperator n} (b : IsNat 1 0 B) (w : W ∈ S) : Hull S fun i => B i (W i) :=
  (b.hull (S := S)).elim (·.2 rfl _ (.mem w)) fun e => e ▸ .zero

theorem decaysGeometrically_dY (h : DecaysGeometrically q u d X) (e) : DecaysGeometrically q u d fun j i => wedgeDy e (X j i) := tails_hull h fun _ _ _ => hull_nat ((nat_kept true).1.isNat e)

theorem decaysGeometrically_iY (h : DecaysGeometrically q u d X) (e) : DecaysGeometrically q u d fun j i => iY e (X j i) := tails_hull h fun _ _ _ => hull_nat ((nat_kept true).2.isNat e)

theorem tails_fibre (h : DecaysGeometrically q u d fun j i => dyWedgeOperator false (dyWedgeOperator true (X j i))) : DecaysGeometrically 0 u d fun j i => wedgeDy false (wedgeDy true (X j i)) := fun D m L H => by
  have eq (W : Forms (k + 2)) {x} (hx : x ∈ dom _) : wedgeDy false (wedgeDy true W) x = (tw false (detAt x) * tw true (detAt x))⁻¹ • dyWedgeOperator false (dyWedgeOperator true W) x := by
    rw [eq_inv_smul_iff₀ (by simpa using hx.2)]; simp [Thom.dyWedgeOperator_eq, Thom.wedgeDy_mul, mul_smul]
  obtain rfl : D = [] := by simpa using m
  obtain ⟨C, le⟩ := h [] (by simp) L H
  refine ⟨H * H * C, fun j i l x l1 nat => ?_⟩
  have det (e) : ‖(tw e (detAt x))⁻¹‖ ≤ H := by cases e <;> simpa [tw] using (Polar.size_parts nat.size).2.2.2.1
  change ‖word l x L (wedgeDy false _ x)‖ ≤ _
  rw [eq _ nat.mem, map_smul, mul_assoc (H * H), _root_.mul_inv]
  exact norm_mul_le_of_le (norm_mul_le_of_le (det _) (det _)) (le j i l x l1 nat)

def yTranslationField : SmoothVectorField n := ⟨fun x => (0, 0, (timesG dualP · x)), fun x hx => contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_pi.2 fun _ => Coef.smooth _ x hx))⟩

theorem tails_rise (h : DecaysGeometrically 1 u d X) (e) : DecaysGeometrically 0 u d fun j i => wd e yTranslationField (X j i) := tails_hull h fun ι _ W w => by
  obtain ⟨_, t, -, sym, eq⟩ := (nat_kept (ι := ι) (n := k + 2) true).2
  refine (linear_hull (W := W)).field (X := fun _ => yTranslationField) ((IsPointSymbol.mk (.const 0) (.const 0) sym).rough.congr fun z m => ?_) e
    fun _ ⟨ξ, r⟩ => ⟨fun i => naturalVectorField (lam i) ξ, .mem (bounded_wd w e ξ), fun _ => r ▸ rfl⟩
  ext a
  exacts [by simp [yTranslationField, natAt, Tail.mk], by simp [yTranslationField, natAt, Tail.mk], congrFun (eq z m) (.inr a)]

theorem tails_trade (h : Tails q s X) (sσ : s ≤ σ) (hρ : ρ ≤ 2 * (k + 1) + 2 * (σ - s)) (D : List _) (m : D.length ≤ q) (L H) :
    ∃ C, ∀ j i l x, 1 ≤ l → Natural H l x → ‖word l x L (naturalDerivativeProd l D (X j i) x)‖ ≤ C * ((2 ^ σ) ^ j / l ^ ρ) := by
  obtain ⟨⟨r, supp⟩, C, le⟩ := And.intro h.support (h.le D m L H)
  refine ⟨|C| * (|H| * (1 + |H| * (|r| * (1 + |H|)))) ^ (σ - s), fun j i l x l1 nat => ?_⟩
  have l0 : 0 < l := by linarith
  by_cases z : naturalDerivativeProd l D (X j i) x = 0
  · rw [z, map_zero, norm_zero]; positivity
  have H0 := (norm_nonneg _).trans (size_parts nat.size).1
  have far : l ^ 2 ≤ |H| * (1 + |H| * (|r| * (1 + |H|))) * 2 ^ j := 
      (nat.le_of_ne (diffOps_within (list_prod_mem (List.forall_mem_map.2 fun _ _ => wd_mem_diffOps _ _)) _ (supp j i)) z).trans (by
    rw [abs_of_nonneg H0, abs_mul, abs_pow, abs_two]; linarith [le_mul_of_one_le_right H0 (one_le_pow₀ (n := j) one_le_two)])
  have key : l ^ ρ ≤ l ^ (2 * (k + 1)) * ((|H| * (1 + |H| * (|r| * (1 + |H|)))) ^ (σ - s) * ((2 ^ j) ^ σ / (2 ^ j) ^ s)) := by
    grw [← Real.rpow_sub (by positivity), ← Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_le_rpow (sq_nonneg l) far (sub_nonneg.2 sσ),
      ← Real.rpow_natCast_mul l0.le, ← Real.rpow_natCast, ← Real.rpow_add l0]
    exact Real.rpow_le_rpow_of_exponent_le l1 (by simpa)
  refine (le j i l x l1 nat).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
  rw [← mul_div_assoc _ _ (l ^ ρ), le_div_iff₀ (by positivity), Real.rpow_pow_comm two_pos.le σ]; grw [key]; exact le_of_eq (by field_simp)

structure PartialSumsConverge (q : ℕ) (u : ℝ) (ω : ℕ → κ → Forms n) : Prop where
  step : DecaysGeometrically q u (2 * (n - 1) + 1) fun j i => ω (j + 1) i - ω j i
  d₁ : DecaysGeometrically q u (2 * (n - 1) + 1) fun j i => d₁ (ω j i)
  d₂ : DecaysGeometrically q u (2 * (n - 1) + 1) fun j i => d₂ (ω j i)
  dd : DecaysGeometrically q u (2 * (n - 1) + 1) fun j i => Newton.d₁ (Newton.d₂ (ω j i))
  fibre : DecaysGeometrically q u (2 * (n - 1) + 2) fun j i => dyWedgeOperator false (dyWedgeOperator true (Newton.d₁ (Newton.d₂ (ω j i))))

theorem partialSumsConverge_of_closes (h : Closes q u X) (half : u < 2⁻¹) : PartialSumsConverge q u X := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨tails_trade a ?_ ?_, tails_trade b ?_ ?_, tails_trade c ?_ ?_, tails_trade d ?_ ?_, tails_trade e ?_ ?_⟩ <;> push_cast <;> linarith

theorem PartialSumsConverge.mono (h : PartialSumsConverge q u X) (l : r ≤ q) : PartialSumsConverge r u X :=
  ⟨h.1.mono l le_rfl le_rfl, h.2.mono l le_rfl le_rfl, h.3.mono l le_rfl le_rfl, h.4.mono l le_rfl le_rfl, h.5.mono l le_rfl le_rfl⟩

theorem PartialSumsConverge.add (a : PartialSumsConverge q u X) (b : PartialSumsConverge q u Y) : PartialSumsConverge q u fun j i => X j i + Y j i := by
  constructor <;> simp only [map_add, add_sub_add_comm]; exacts [a.1.add b.1, a.2.add b.2, a.3.add b.3, a.4.add b.4, a.5.add b.5]

theorem PartialSumsConverge.smul {X : ℕ → κ → Forms n} (h : PartialSumsConverge q u X) (c : ℂ) : PartialSumsConverge q u fun j i => c • X j i := by
  constructor <;> simp only [map_smul, ← smul_sub]; exacts [h.1.smul c, h.2.smul c, h.3.smul c, h.4.smul c, h.5.smul c]

theorem PartialSumsConverge.exact (h : PartialSumsConverge q u X) (V : κ → Forms (k + 2)) : PartialSumsConverge q u fun j i => X j i - Newton.d₁ (Newton.d₂ (V i)) :=
  ⟨by simpa using h.1, by simpa using h.2, by simpa [d₂_d₁_apply] using h.3, by simpa [d₂_d₁_apply] using h.4, by simpa [d₂_d₁_apply] using h.5⟩

theorem PartialSumsConverge.right (c : PartialSumsConverge (q + 1) u X) (e) {a b} (h : a ≠ b) : PartialSumsConverge q u fun j i => (Capelli.weyl e).R a b (X j i) := by
  have s {B} (m : B ∈ ops (k + 2)) := special_apply (Capelli.ops_le_special m) e h
  have y (e : Bool) : dyWedgeOperator e ∈ ops (k + 2) := Thom.dyWedgeOperator_eq (n := k + 2) e ▸ mul_mem (isBase_detCoef.mem e) (Thom.dY_mem_ops e)
  obtain ⟨_, _, _, _, _⟩ := c
  constructor <;> simp only [s d₁_mem, s d₂_mem, s (y _), ← map_sub] <;> exact tails_hull (by assumption) fun _ _ _ w => hull_right w e a b

def path (x : Point n) (c : ℝ) : Point n := (x.1, x.2.1, fun k => x.2.2 k - c * yAt x * timesG dualP k x)

theorem βC_path (hx : x ∈ dom n) (c i) : βC i (path x c) = βC i x - c * yAt x * dualP i x :=
  Thom.βC_of (x := path x c) (s := fun i => βC i x - c * yAt x * dualP i x) hx (funext fun k => by
    simp [path, Matrix.vecMul, dotProduct, sub_mul, sum_βC_mul hx, timesG, Finset.mul_sum, mul_assoc]) i

theorem natural_path (n H) : ∃ K, ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ l ≥ 1, ∀ x : Point n, Natural H l x → Natural K l (path x c) := by
  refine ⟨H + (n + 1) * H ^ 3, fun c ⟨c0, c1⟩ l l1 x nat => ?_⟩
  obtain ⟨-, p, -, -, y⟩ := Polar.size_parts nat.size
  have H0 := (norm_nonneg _).trans y; have l0 : 0 < l := by linarith
  have dual (i) : ‖dualP i x‖ ≤ H := le_of_mul_le_mul_left (((Thom.len_mul_norm_dualP_le_one nat.mem.1 i).trans (one_le_len nat.mem nat.size)).trans_eq (mul_comm ..)) (len_pos nat.mem.1)
  have cy : ‖c * yAt x‖ ≤ H := by grw [norm_mul, Complex.norm_of_nonneg c0, c1, y, one_mul]
  obtain ⟨-, -, g, -, -, α, -⟩ := (Polar.natural_iff l0).1 nat
  obtain ⟨a₁, a₂, a₃, a₄, a₅, -⟩ := (Polar.natural_iff l0).1 (nat.mono (le_add_of_nonneg_right (show 0 ≤ (n + 1) * H ^ 3 by positivity)))
  refine (Polar.natural_iff l0).2 ⟨a₁, a₂.trans' (add_le_add le_rfl ?_), a₃, a₄, a₅, fun k => ?_, ?_⟩
  · have : yAt (path x c) = (1 - c : ℝ) * yAt x := by
      rw [yAt_eq]; simp only [βC_path nat.mem, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      simp only [path, Thom.sum_dualP_mul_eq_one nat.mem.1, ← yAt_eq]; push_cast; ring
    rw [this, norm_mul, Complex.norm_of_nonneg (by linarith)]; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  · have : ‖timesG dualP k x‖ ≤ n * (H * (H * l)) := by simpa [timesG] using norm_sum_le_of_le .univ fun i _ => norm_mul_le_of_le (dual i) (g.1 i k)
    exact (norm_sub_le_of_le (α k) (norm_mul_le_of_le cy this)).trans (by linarith [show 0 ≤ H ^ 3 * l by positivity])
  have : ‖(βC · x)‖ ≤ ‖(βC · (path x c))‖ + H * H := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (congrArg norm (by simp [βC_path nat.mem])).trans_le (norm_add_le_of_le (norm_le_pi_norm (βC · (path x c)) i) (norm_mul_le_of_le cy (dual i)))
  grw [nat.far, this, ← funext (βC_apply (path x c))]
  linarith [show 0 ≤ n * H ^ 3 + (n + 1) * H ^ 3 * ‖(βC · (path x c))‖ by positivity]

theorem tails_drop (h : DecaysGeometrically 1 u d X) (L H) :
    ∃ C, ∀ j i l x, 1 ≤ l → Natural H l x → X j i (drop x) = 0 → ‖word l x L (X j i x)‖ ≤ C * (‖yAt x‖ * (ratio u ^ j / l ^ (d + (2⁻¹ - u)))) := by
  obtain ⟨K, stays⟩ := natural_path (k + 2) H
  choose C le using fun e => tails_rise h e [] le_rfl L K
  simp only [naturalDerivativeProd, List.map_nil, List.prod_nil, Module.End.one_apply] at le
  generalize d + (2⁻¹ - u) = ρ at le ⊢
  refine ⟨C false + C true, fun j i l x l1 nat zero => ?_⟩
  have same (c) : word l (path x c) L = word l x L := by
    clear le
    induction L with
    | nil => rfl
    | cons a L ih => exact congrArg (· ∘ₗ _) ih
  have line : path x = fun c : ℝ => x + c • -yAt x • yTranslationField x := by ext <;> simp [path, yTranslationField, sub_eq_add_neg, mul_assoc]
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun c => word l x L (X j i (path x c))) (C := (C false + C true) * (‖yAt x‖ * (ratio u ^ j / l ^ ρ)))
    (f' := fun c => word l x L (fderiv ℝ (X j i) (path x c) (-yAt x • yTranslationField x)))
    (fun c _ => (((word l x L).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt c
      ((Smooth.diff (X j i).smooth (x := path x c) nat.mem).hasFDerivAt.comp_hasDerivAt c
        (by rw [line]; exact (((hasDerivAt_id c).smul_const _).const_add x).congr_deriv (one_smul ..)))).hasDerivWithinAt) fun c m => ?_
  · simpa only [show path x 1 = drop x by simp [path, drop], show path x 0 = x by simp [path], zero, map_zero, zero_sub, norm_neg] using this
  have this (e) : ‖word l x L (wirtingerDeriv e (X j i) (path x c) (yTranslationField x))‖ ≤ C e * (ratio u ^ j / l ^ ρ) := by
    have := le e j i l _ l1 (stays c (Set.Ico_subset_Icc_self m) l l1 x nat)
    rwa [same, wd_apply (x := path x c) nat.mem, show yTranslationField (path x c) = yTranslationField x by simp [yTranslationField, timesG, Thom.dualP_apply, path]] at this
  simp only [fderiv_eq_wirtinger_add, wirtinger_smul_right, map_add, map_smul]
  grw [norm_add_le, norm_smul, norm_smul, this, this]; simp only [norm_tw, norm_neg]; linarith

end

end FormsAsCovers.Infinity.True.ResonantSeries
