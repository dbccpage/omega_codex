import Gln.GaussianModel.AllRanks.CuspForms.DeterminantCentre
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.RapidDecay

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Grand.Zeta

open NumberField GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open Module (finrank)
open scoped ENNReal Classical

variable {E : Type} [Field E] [NumberField E] {n k : ℕ} {σ : ℝ} {a b : GA n E → ℝ≥0∞} {γ : GA n E}

variable (n E) in
theorem exists_classLevel : ∃ N : ℕ, N ≠ 0 ∧ ∃ C : Set (GA n E), IsCompact C ∧ (∀ c ∈ C, ∀ i j, N * c.1 i j ∈ integral E ∧ N * c⁻¹.1 i j ∈ integral E) ∧
    ∀ g, ∃ γ t, Antitone t ∧ ∃ c ∈ C, g = global γ * torus E t * c := by
  obtain ⟨C, c, r⟩ := RamanujanBound.Cusp.reduction n E
  obtain ⟨N, ne, h⟩ := exists_denominator_compact (isCompact_iUnion fun p : Fin n × Fin n => (c.union c.inv).image (Units.continuous_val.matrix_elem p.1 p.2))
  exact ⟨N, ne, C, c, fun g m i j => ⟨h _ (Set.mem_iUnion.2 ⟨(i, j), g, .inl m, rfl⟩), h _ (Set.mem_iUnion.2 ⟨(i, j), g⁻¹, .inr (by simpa), rfl⟩)⟩, r⟩

def classLevel (n : ℕ) (E : Type) [Field E] [NumberField E] : ℕ := (exists_classLevel E n).choose

def IsTidy (γ : GA n E) : Prop := ∀ i j, classLevel n E * γ.1 i j ∈ integral E ∧ classLevel n E * γ⁻¹.1 i j ∈ integral E

def ray (u : ℝ) : GA n E := scale (u / (n * finrank ℚ E))

def size (γ : GA n E) : ℝ := 1 + ∑ i, ∑ j, (‖arch (γ.1 i j)‖ + ‖arch (γ⁻¹.1 i j)‖)

structure IsFrame (γ : GA n E) : Prop where
  tidy : IsTidy γ
  det : detNorm γ = 1

def Slow (a : GA n E → ℝ≥0∞) : Prop := ∀ u, ∃ (K : ℕ) (C : ℝ), ∀ γ, IsFrame γ → a (ray u * γ) ≤ .ofReal (C * size γ ^ K)

def Moderate (σ : ℝ) (a : GA n E → ℝ≥0∞) : Prop :=
  ∃ K : ℕ, ∃ C ≥ 0, ∀ u γ, IsFrame γ → a (ray u * γ) ≤ .ofReal (C * Real.exp (σ * u) * size γ ^ K)

def IsSparse (a : GA n E → ℝ≥0∞) : Prop := ∃ᶠ σ in atBot, Moderate σ a

def IsDense (a : GA n E → ℝ≥0∞) : Prop := ∃ᶠ σ in atTop, Moderate σ a

theorem classLevel_ne_zero : classLevel n E ≠ 0 := (exists_classLevel E n).choose_spec.1

theorem IsTidy.inv (h : IsTidy γ) : IsTidy γ⁻¹ := fun i j => (h i j).symm

@[simp] theorem isTidy_inv : IsTidy γ⁻¹ ↔ IsTidy γ := ⟨.inv, .inv⟩

theorem isTidy_of_mem (m : γ ∈ unitsOff n ∅) : IsTidy γ := fun i j => (mem_unitsOff_empty.1 m i j).imp (mul_mem (natCast_mem ..)) (mul_mem (natCast_mem ..))

@[simp] theorem isTidy_one : IsTidy (1 : GA n E) := isTidy_of_mem (one_mem _)

theorem IsTidy.congr {δ : GA n E} (h : IsTidy γ) (e : ∀ v, comp v δ = comp v γ) : IsTidy δ := fun i j => by
  have {γ δ : GA n E} (e : ∀ v, comp v δ = comp v γ) (m : classLevel n E * γ.1 i j ∈ integral E) : classLevel n E * δ.1 i j ∈ integral E := fun v => by
    have q : ev v (classLevel n E * δ.1 i j) = ev v (classLevel n E * γ.1 i j) := by rw [map_mul, map_mul]; exact congr(_ * $(e v).1 i j)
    exact congr(‖$q‖).trans_le (m v)
  exact (h i j).imp (this e) (this fun v => by rw [map_inv, map_inv, e])

theorem IsTidy.torus_mul (h : IsTidy γ) (t) : IsTidy (torus E t * γ) := h.congr fun v => by
  rw [map_mul, mul_eq_right]; refine Units.ext (Matrix.ext fun i j => ?_)
  change ev v ((torus E t).1 i j) = _
  by_cases e : i = j <;> simp [coe_torus, e]

theorem isOpen_tidy : IsOpen {γ : GA n E | IsTidy γ} := by
  simp only [IsTidy, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (isOpen_nat_mul.preimage (Units.continuous_val.matrix_elem i j)).inter (isOpen_nat_mul.preimage (Units.continuous_coe_inv.matrix_elem i j))

variable (n E) in
theorem exists_siegel : ∃ C : Set (GA n E), IsCompact C ∧ (∀ c ∈ C, IsTidy c) ∧ ∀ g, ∃ γ t, Antitone t ∧ ∃ c ∈ C, g = global γ * torus E t * c :=
  (exists_classLevel E n).choose_spec.2

theorem exists_tidy (γ : GA n E) : ∃ δ, IsTidy (global δ * γ) := by
  obtain ⟨C, -, t, r⟩ := exists_siegel E n
  obtain ⟨δ, u, -, c, m, rfl⟩ := r γ
  exact ⟨δ⁻¹, by simpa [mul_assoc] using (t c m).torus_mul u⟩

variable (n E) in
theorem dimension_pos [NeZero n] : (0 : ℝ) < n * finrank ℚ E := mod_cast Nat.mul_pos (NeZero.pos n) Module.finrank_pos

theorem ray_add (u v : ℝ) : (ray (u + v) : GA n E) = ray u * ray v := by simp only [ray, add_div, scale_add]

@[simp] theorem ray_zero : (ray 0 : GA n E) = 1 := by simp [ray]

theorem ray_neg (u : ℝ) : (ray (-u) : GA n E) = (ray u)⁻¹ := by simp only [ray, neg_div, scale_neg]

theorem ray_comm (u : ℝ) (γ : GA n E) : Commute (ray u) γ := commute_scale ..

theorem ray_mul_apply (u : ℝ) (γ : GA n E) (i j) : (ray u * γ).1 i j = (dilate E (u / (n * finrank ℚ E))).1 * γ.1 i j := by
  rw [Units.val_mul, ray, scale_eq_torus, coe_torus, diagonal_mul]

@[fun_prop] theorem continuous_ray : Continuous (ray : ℝ → GA n E) := continuous_scale.comp (by fun_prop)

@[simp] theorem isTidy_ray_mul (u : ℝ) : IsTidy (ray u * γ) ↔ IsTidy γ :=
  have {γ : GA n E} (u) (h : IsTidy γ) : IsTidy (ray u * γ) := by rw [ray, scale_eq_torus]; exact h.torus_mul _
  ⟨fun h => by simpa [ray_neg] using this (-u) h, this u⟩

@[simp] theorem detNorm_ray [NeZero n] (u : ℝ) : detNorm (ray u : GA n E) = Real.exp u := by
  have := (dimension_pos E n).ne'
  have := left_ne_zero_of_mul this; have := right_ne_zero_of_mul (dimension_pos E n).ne'
  rw [ray, detNorm_scale]; congr 1; field_simp

theorem one_le_size (γ : GA n E) : 1 ≤ size γ := le_add_of_nonneg_right (by positivity)
theorem size_pos (γ : GA n E) : 0 < size γ := one_pos.trans_le (one_le_size γ)
@[simp] theorem size_inv (γ : GA n E) : size γ⁻¹ = size γ := by simp only [size, inv_inv]; congr! 3; exact add_comm ..

theorem le_size (γ : GA n E) (i j) : ‖arch (γ.1 i j)‖ ≤ size γ := le_add_of_nonneg_of_le zero_le_one <| by
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j))
  exact le_add_of_nonneg_right (norm_nonneg _)

theorem size_le {R : ℝ} (h : ∀ i j, ‖arch (γ.1 i j)‖ ≤ R ∧ ‖arch (γ⁻¹.1 i j)‖ ≤ R) : size γ ≤ 1 + n * (n * (R + R)) := by
  simpa [size, mul_add] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => add_le_add (h i j).1 (h i j).2

@[fun_prop] theorem continuous_size : Continuous (size : GA n E → ℝ) := continuous_const.add <| continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
  (continuous_arch.comp (Units.continuous_val.matrix_elem i j)).norm.add (continuous_arch.comp (Units.continuous_coe_inv.matrix_elem i j)).norm

theorem Slow.mono (h : Slow b) (l : ∀ γ, a γ ≤ b γ) : Slow a := fun u => have ⟨K, C, h⟩ := h u; ⟨K, C, fun γ m => (l _).trans (h γ m)⟩

namespace Moderate

theorem slow (h : Moderate σ a) : Slow a := fun u => have ⟨K, _, _, h⟩ := h; ⟨K, _, h u⟩
theorem mono (h : Moderate σ b) (l : ∀ γ, a γ ≤ b γ) : Moderate σ a := have ⟨K, C, p, h⟩ := h; ⟨K, C, p, fun u γ m => (l _).trans (h u γ m)⟩

theorem const_mul (h : Moderate σ a) (c : NNReal) : Moderate σ fun γ => c * a γ := by
  obtain ⟨K, C, p, h⟩ := h
  refine ⟨K, c * C, by positivity, fun u γ m => ?_⟩
  dsimp only; grw [h u γ m]; simp [mul_assoc, ENNReal.ofReal_mul c.coe_nonneg]

theorem common {τ : ℝ} (h : Moderate σ a) (k : Moderate τ b) : ∃ K : ℕ, ∃ C ≥ 0, ∀ u γ, IsFrame γ →
    a (ray u * γ) ≤ .ofReal (C * Real.exp (σ * u) * size γ ^ K) ∧ b (ray u * γ) ≤ .ofReal (C * Real.exp (τ * u) * size γ ^ K) := by
  obtain ⟨K, C, p, h⟩ := h
  obtain ⟨L, D, q, k⟩ := k
  refine ⟨max K L, max C D, le_max_of_le_left p, fun u γ m => ?_⟩
  have := one_le_size γ
  constructor
  · grw [h u γ m]; gcongr <;> simp
  · grw [k u γ m]; gcongr <;> simp

theorem add (h : Moderate σ a) (k : Moderate σ b) : Moderate σ fun γ => a γ + b γ := by
  obtain ⟨K, C, p, h⟩ := h.common k
  refine ⟨K, C + C, by positivity, fun u γ m => ?_⟩
  have := size_pos γ
  rw [add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (h u γ m).1 (h u γ m).2

theorem between {σ₁ σ₂ : ℝ} (h : Moderate σ₁ a) (k : Moderate σ₂ a) (l : σ₁ ≤ σ) (r : σ ≤ σ₂) : Moderate σ a := by
  obtain ⟨K, C, p, h⟩ := h.common k
  refine ⟨K, C, p, fun u γ m => ?_⟩
  have := size_pos γ
  obtain e | e := le_total 0 u
  · grw [(h u γ m).1]; gcongr
  · grw [(h u γ m).2, mul_le_mul_of_nonpos_right r e]

theorem log [NeZero n] (h : Moderate (σ - 1) a) (k : Moderate (σ + 1) a) : Moderate σ fun γ => ‖Real.log (detNorm γ)‖ₑ * a γ := by
  obtain ⟨K, C, p, h⟩ := h.common k
  refine ⟨K, C, p, fun u γ m => ?_⟩
  have e : a (ray u * γ) ≤ .ofReal (C * Real.exp (σ * u - |u|) * size γ ^ K) := by
    obtain e | e := abs_choice u <;> rw [e]
    · simpa only [sub_one_mul] using (h u γ m).1
    · simpa only [add_one_mul, sub_neg_eq_add] using (h u γ m).2
  have l : |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
  simp only [map_mul, detNorm_ray, m.det, mul_one, Real.log_exp, Real.enorm_eq_ofReal_abs]
  grw [e, ENNReal.ofReal_le_ofReal l, ← ENNReal.ofReal_mul (by positivity), Real.exp_sub]
  apply le_of_eq; congr 1; field_simp

end Moderate

theorem IsSparse.eventually (h : IsSparse a) : ∀ᶠ σ in atBot, Moderate σ a :=
  have ⟨τ, k⟩ := h.exists
  (eventually_le_atBot τ).mono fun σ r => have ⟨_, l, h⟩ := frequently_atBot.1 h σ; h.between k l r

theorem IsDense.eventually (h : IsDense a) : ∀ᶠ σ in atTop, Moderate σ a :=
  have ⟨τ, k⟩ := h.exists
  (eventually_ge_atTop τ).mono fun σ l => have ⟨_, r, h⟩ := frequently_atTop.1 h σ; k.between h l r

theorem IsSparse.moderate (h : IsSparse a) (k : IsDense a) (σ) : Moderate σ a :=
  have ⟨_, l, h⟩ := frequently_atBot.1 h σ; have ⟨_, r, k⟩ := frequently_atTop.1 k σ; h.between k l r

theorem IsSparse.slow (h : IsSparse a) : Slow a := h.exists.elim fun _ => Moderate.slow
theorem IsDense.slow (h : IsDense a) : Slow a := h.exists.elim fun _ => Moderate.slow
theorem IsSparse.mono (h : IsSparse b) (l : ∀ γ, a γ ≤ b γ) : IsSparse a := Frequently.mono h fun _ k => k.mono l
theorem IsDense.mono (h : IsDense b) (l : ∀ γ, a γ ≤ b γ) : IsDense a := Frequently.mono h fun _ k => k.mono l
theorem IsSparse.const_mul (h : IsSparse a) (c : NNReal) : IsSparse fun γ => c * a γ := Frequently.mono h fun _ k => k.const_mul c
theorem IsDense.const_mul (h : IsDense a) (c : NNReal) : IsDense fun γ => c * a γ := Frequently.mono h fun _ k => k.const_mul c
theorem IsSparse.add (h : IsSparse a) (k : IsSparse b) : IsSparse fun γ => a γ + b γ := (h.and_eventually k.eventually).mono fun _ k => k.1.add k.2
theorem IsDense.add (h : IsDense a) (k : IsDense b) : IsDense fun γ => a γ + b γ := (h.and_eventually k.eventually).mono fun _ k => k.1.add k.2

theorem IsSparse.log [NeZero n] (h : IsSparse a) : IsSparse fun γ => ‖Real.log (detNorm γ)‖ₑ * a γ :=
  have ⟨τ, h⟩ := eventually_atBot.1 h.eventually
  ((eventually_le_atBot (τ - 1)).mono fun σ l => (h _ (by linarith)).log (h _ (by linarith))).frequently

theorem IsDense.log [NeZero n] (h : IsDense a) : IsDense fun γ => ‖Real.log (detNorm γ)‖ₑ * a γ :=
  have ⟨τ, h⟩ := eventually_atTop.1 h.eventually
  ((eventually_ge_atTop (τ + 1)).mono fun σ l => (h _ (by linarith)).log (h _ (by linarith))).frequently

theorem abs_ray_mul_le (u : ℝ) (γ : GA n E) (i j) : ‖arch ((ray u * γ).1 i j)‖ ≤ Real.exp (u / (n * finrank ℚ E)) * size γ := by
  rw [ray_mul_apply, map_mul, arch_dilate, ← Algebra.smul_def, norm_smul, Real.norm_eq_abs, Real.abs_exp]; grw [le_size]

theorem isSparse_of_le [NeZero n] (h : ∃ᶠ K : ℕ in atTop, ∃ C : ℝ, ∀ γ, IsTidy γ →
    ∀ R, (∀ i j, ‖arch (γ⁻¹.1 i j)‖ ≤ R) → a γ ≤ .ofReal (C * R ^ K)) : IsSparse a := by
  refine (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_div_const (dimension_pos E n))).frequently (h.mono ?_)
  refine fun K ⟨C, h⟩ => ⟨K, |C|, abs_nonneg _, fun u γ m => ?_⟩
  have := size_pos γ
  grw [h (ray u * γ) (by simpa using m.1) (Real.exp (-u / (n * finrank ℚ E)) * size γ) fun i j => by
    rw [(ray_comm u γ).eq, _root_.mul_inv_rev, ← ray_neg, ← size_inv]; exact abs_ray_mul_le .., ← le_abs_self C]
  rw [mul_pow, ← Real.exp_nat_mul]; apply le_of_eq; simp only [Function.comp]; ring_nf

theorem isDense_of_le [NeZero n] (d : ℕ) (h : ∃ᶠ K : ℕ in atTop, ∃ C : ℝ, ∀ γ, IsTidy γ →
    ∀ R, (∀ i j, ‖arch (γ.1 i j)‖ ≤ R) → a γ ≤ .ofReal (C * R ^ K / detNorm γ ^ d)) : IsDense a := by
  refine ((tendsto_natCast_atTop_atTop.atTop_div_const (dimension_pos E n)).atTop_add (tendsto_const_nhds (x := -(d : ℝ)))).frequently (h.mono ?_)
  refine fun K ⟨C, h⟩ => ⟨K, |C|, abs_nonneg _, fun u γ m => ?_⟩
  have := size_pos γ
  grw [h (ray u * γ) (by simpa using m.1) _ (abs_ray_mul_le u γ), ← le_abs_self C]
  rw [map_mul, detNorm_ray, m.det, mul_one, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, add_mul, Real.exp_add, neg_mul, Real.exp_neg]
  apply le_of_eq; ring_nf

theorem size_ray_mul (T : ℝ) : ∃ C ≥ 0, ∀ u, |u| ≤ T → ∀ γ : GA n E, size (ray u * γ) ≤ C * size γ := by
  refine ⟨1 + n * (n * (2 * Real.exp (T / (n * finrank ℚ E)))), by positivity, fun u l γ => ?_⟩
  have := size_pos γ
  grw [size_le (R := Real.exp (T / (n * finrank ℚ E)) * size γ) fun i j => ⟨?_, ?_⟩]
  · linarith [one_le_size γ]
  · grw [abs_ray_mul_le, ← (le_abs_self u).trans l]
  · rw [(ray_comm u γ).eq, _root_.mul_inv_rev, ← ray_neg]; grw [abs_ray_mul_le, size_inv, ← (neg_le_abs u).trans l]

theorem slow_of_le {a : GA n E → ℝ≥0∞} {K : ℕ} {C : ℝ} (h : ∀ γ, IsTidy γ → a γ ≤ .ofReal (C * size γ ^ K)) : Slow a := fun u => by
  obtain ⟨D, p, l⟩ := size_ray_mul (n := n) (E := E) |u|
  refine ⟨K, |C| * D ^ K, fun γ m => ?_⟩
  have := size_pos (ray u * γ)
  grw [h _ (by simpa using m.1), le_abs_self C, l u le_rfl, mul_pow, mul_assoc]

end Grand.Zeta
