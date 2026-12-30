import Gln.GaussianModel.AllRanks.Laplacian.LaplacianConstruction

noncomputable section
namespace Grand.Laplace
open Set Filter Topology CappedLatticeSystems

namespace Setting
variable {Ω : Setting} {u u' v v' : Ω.W.Weight} {g : C(Ω.X, ℝ)} {m t ε δ M : ℝ}

theorem le_laplacian_sub_of_innerMass (e : u.sys = u'.sys) (p : 0 ≤ ε) (q : 0 ≤ M) (l : ∀ x, g x ∈ Icc (-ε) M) (tr : u'.deg - ε ≤ u'.trap {x | g x ≤ 2 * ε}) :
    -(ε * (3 * u'.deg + M)) ≤ Ω.Δ (u.fn - u'.fn) g := by
  have := Δ_le (bound_sub e le_rfl fun _ => le_rfl) (-g)
  rw [map_neg, neg_neg] at this
  linarith [deg_congr e ▸ u.upper_le (g := -g) fun x => neg_le.1 (l x).1,
    u'.upper_le_of_le_innerMass (M := M + 2 * ε) (fun x => by linarith [(l x).2]) (by linarith) tr le_rfl (by positivity)]

theorem le_Δ_of_le (e : u.sys = u'.sys) (e' : v.sys = v'.sys) (t0 : 0 < t) (p : 0 ≤ ε) (M0 : 0 ≤ M) (hv : ∀ x, v x ∈ Icc 0 (u x))
    (hv' : ∀ x, v' x ∈ Icc 0 (t * ε)) (hu : ∀ x, u x ≤ M * t) (hg : ∀ x, min (v x) t ≤ t * (g x + ε)) (tr : m ≤ v.trap {x | t ≤ v x})
    (tr' : v'.deg - δ ≤ v'.trap {x | u x ≤ t * ε}) (tu : u'.deg - ε ≤ u'.trap {x | g x ≤ ε}) :
    m - M * δ - ε * (v'.deg + 6 * u'.deg + 2 * (‖g‖ + ε)) ≤ Ω.Δ (u.fn - u'.fn) g := by
  let w := min v (Ω.W.plain 0 t)
  let f := t⁻¹ • (w.fn - v'.fn)
  have lo (x) : -ε ≤ f x := (le_inv_mul_iff₀ t0).2 (show _ ≤ min (v x) t - v' x by linarith [le_min (hv x).1 t0.le, (hv' x).2])
  have hi (x) : f x ≤ g x + ε := (inv_mul_le_iff₀ t0).2 ((sub_le_self _ (hv' x).1).trans (hg x))
  have a := le_laplacian_sub_of_innerMass (g := g - f) (M := ‖g‖ + ε) e p (by positivity)
    (fun x => by rw [ContinuousMap.sub_apply]; constructor <;> linarith [lo x, hi x, g.apply_le_norm x])
    (tu.trans (u'.capturedWeight_mono fun x h => show g x - f x ≤ _ by linarith [h.out, lo x]))
  have b := le_laplacian_sub_of_innerMass (u := Ω.W.plain u'.sys 0) (u' := u') (g := f) (M := ‖g‖ + ε) rfl p (by positivity)
    (fun x => ⟨lo x, by linarith [hi x, g.apply_le_norm x]⟩) (tu.trans (u'.capturedWeight_mono fun x h => show f x ≤ _ by linarith [h.out, hi x]))
  have c := Δ_le (bound_sub (u := w) (w := v') (by simp [w, e']) le_rfl fun _ => le_rfl) (-u.fn)
  rw [map_neg, neg_neg, Δ_symm (sub_mem w.mem_domain v'.mem_domain) u.mem_domain] at c
  have top := w.upper_le_of_le_innerMass (g := -u.fn) (s := -t) (fun x => neg_nonpos.2 ((hv x).1.trans (hv x).2)) (by linarith)
    ((tr.trans (v.trap_le_trap_min_left (Ω.W.plain 0 t) le_rfl)).trans (w.capturedWeight_mono fun x h => neg_le_neg (le_trans h.out (hv x).2))) le_rfl le_rfl
  have bot := v'.upper_le_of_le_innerMass (M := M * t + t * ε) (fun x => le_add_of_le_of_nonneg (hu x) (by positivity))
    (le_add_of_nonneg_left (by positivity)) tr' le_rfl (by positivity)
  have d : m - M * δ - ε * v'.deg ≤ Ω.Δ u.fn f := by rw [map_smul, smul_eq_mul, le_inv_mul_iff₀ t0]; linarith
  clear_value f
  simp at a b ⊢; linarith

end Setting

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {μ ν L : C(X, ℝ) →L[ℝ] ℝ} {Z Z' : Set X}

theorem le_of_layers (H : ∀ g h : C(X, ℝ), (∀ x, 0 ≤ g x) → (∀ x ∈ Z, g x = 0) → (∀ x, h x ∈ Icc 0 1) → (∀ x, 0 < h x → 1 ≤ g x) → μ h ≤ L g)
    (g : C(X, ℝ)) (p : ∀ x, 0 ≤ g x) (z : ∀ x ∈ Z, g x = 0) : μ g ≤ L g := by
  have c : Continuous fun δ : ℝ => μ ((g - δ • 1) ⊔ 0) := by fun_prop
  refine le_of_tendsto ((c.tendsto' 0 _ (congrArg μ (by ext; simp [p]))).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Ioi 0) fun δ (q : 0 < δ) => ?_)
  obtain ⟨n, l⟩ : ∃ n : ℕ, ∀ x, g x ≤ n • δ := (Archimedean.arch ‖g‖ q).imp fun _ l x => (g.apply_le_norm x).trans l
  clear c
  induction n generalizing g with
  | zero =>
    obtain rfl : g = 0 := ContinuousMap.ext fun x => le_antisymm (by simpa using l x) (p x)
    rw [show ((0 : C(X, ℝ)) - δ • 1) ⊔ 0 = 0 by ext; simp [q.le], map_zero, map_zero]
  | succ n ih => ?_
  set h := (g - δ • 1) ⊔ 0
  have a := ih h (by simp [h]) (by simp +contextual [h, z, q.le]) fun x => max_le (by simpa [add_mul] using l x) (nsmul_nonneg q.le n)
  have e (f : C(X, ℝ)) (x) : (δ⁻¹ • (f - (f - δ • 1) ⊔ 0)) x = δ⁻¹ * min δ (f x) := by simp [← min_sub_sub_left]
  have b := H (δ⁻¹ • (g - h)) (δ⁻¹ • (h - (h - δ • 1) ⊔ 0)) (fun x => by have := p x; rw [e]; positivity) (fun x m => by rw [e]; simp [z x m, q.le])
    (fun x => by rw [e]; simp [inv_mul_le_one₀, q, q.le, h]) fun x => by rw [e, e]; simpa [one_le_inv_mul₀, q, h] using le_of_lt
  simp only [map_smul, map_sub, smul_eq_mul] at b
  linarith [le_of_mul_le_mul_left b (inv_pos.2 q)]

theorem eq_of_parts [Nonempty X] (c : IsClosed Z) (c' : IsClosed Z') (j : Disjoint Z Z') (n : ‖L‖ ≤ 2) (one : μ 1 = 1) (one' : ν 1 = 1)
    (s : ∀ g h : C(X, ℝ), EqOn g h Z → μ g = μ h) (s' : ∀ g h : C(X, ℝ), EqOn g h Z' → ν g = ν h)
    (l : ∀ g : C(X, ℝ), (∀ x, 0 ≤ g x) → (∀ x ∈ Z', g x = 0) → μ g ≤ L g)
    (l' : ∀ g : C(X, ℝ), (∀ x, 0 ≤ g x) → (∀ x ∈ Z, g x = 0) → ν g ≤ -L g) (g) : L g = μ g - ν g := by
  obtain ⟨χ, a, b, i⟩ := exists_continuous_zero_one_of_isClosed c' c j.symm
  suffices ∀ g, μ g - ν g ≤ L g by have k := this (-g); simp only [map_neg] at k; linarith [this g]
  intro g
  have u := l (χ * (g + ‖g‖ • 1)) (fun x => mul_nonneg (i x).1 (by simp; linarith [g.neg_norm_le_apply x])) fun x m => by simp [a m]
  have v := l' ((1 - χ) * (‖g‖ • 1 - g)) (fun x => mul_nonneg (sub_nonneg.2 (i x).2) (by simpa using g.apply_le_norm x)) fun x m => by simp [b m]
  rw [s _ (g + ‖g‖ • 1) fun x m => by simp [b m]] at u
  rw [s' _ (‖g‖ • 1 - g) fun x m => by simp [a m]] at v
  have w := (abs_le.1 (L.le_of_opNorm_le_of_le (x := 1 - χ - χ) (b := 1) n
    (ContinuousMap.norm_le_of_abs fun x => show |1 - χ x - χ x| ≤ 1 from abs_le.2 ⟨by linarith [(i x).2], by linarith [(i x).1]⟩))).1
  have e : L g = L (χ * (g + ‖g‖ • 1) - (1 - χ) * (‖g‖ • 1 - g) + ‖g‖ • (1 - χ - χ)) := congrArg L (by ext; simp; ring)
  rw [map_add, map_sub, map_smul] at e
  simp only [map_add μ, map_sub ν, map_smul, one, one', smul_eq_mul] at u v e
  nlinarith [norm_nonneg g]

end Grand.Laplace
