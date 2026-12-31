import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
section
variable {C : Type} [NormedField C] {I E : Type} [NormedField E] [Algebra C E] {U : Ultrafilter I} {χ : (I → C) → E} {f g : I → C}
theorem bd_const (U : Ultrafilter I) (c : C) : Bd U fun _ => c := ⟨‖c‖, .of_forall fun _ => le_rfl⟩
theorem bd_add (h : Bd U f) (k : Bd U g) : Bd U (f + g) := by
  obtain ⟨M, h⟩ := h; obtain ⟨N, k⟩ := k
  exact ⟨M + N, (h.and k).mono fun i o => (norm_add_le _ _).trans (add_le_add o.1 o.2)⟩
theorem bd_mul (h : Bd U f) (k : Bd U g) : Bd U (f * g) := by
  obtain ⟨M, h⟩ := h; obtain ⟨N, k⟩ := k
  exact ⟨M * N, (h.and k).mono fun i o => (norm_mul_le _ _).trans (mul_le_mul o.1 o.2 (norm_nonneg _) ((norm_nonneg _).trans o.1))⟩
theorem bd_neg (h : Bd U f) : Bd U (-f) := by
  obtain ⟨M, h⟩ := h; exact ⟨M, h.mono fun i o => by simpa using o⟩
theorem bd_sub (h : Bd U f) (k : Bd U g) : Bd U (f - g) := by rw [sub_eq_add_neg]; exact bd_add h (bd_neg k)
theorem bd_congr (h : Bd U f) (e : ∀ᶠ i in U, f i = g i) : Bd U g := by
  obtain ⟨M, h⟩ := h; exact ⟨M, (h.and e).mono fun i o => o.2 ▸ o.1⟩
theorem chr_neg (c : Chr U χ) (h : Bd U f) : χ (-f) = - χ f := by
  have := (c.2.2 (fun _ => -1) f (bd_const U _) h).2.1
  rw [c.2.1] at this
  rw [show -f = (fun _ => -1) * f by ext; simp, this]; simp
theorem chr_sub (c : Chr U χ) (h : Bd U f) (k : Bd U g) : χ (f - g) = χ f - χ g := by
  rw [sub_eq_add_neg, (c.2.2 f _ h (bd_neg k)).1, chr_neg c k, sub_eq_add_neg]
theorem chr_norm (c : Chr U χ) (h : Bd U f) : Tendsto (fun i => ‖f i‖) U (𝓝 ‖χ f‖) := (c.2.2 f f h h).2.2
theorem chr_congr (c : Chr U χ) (h : Bd U f) (e : ∀ᶠ i in U, f i = g i) : χ f = χ g := by
  have k := bd_congr h e
  have := chr_norm c (bd_sub h k)
  rw [chr_sub c h k] at this
  have z : Tendsto (fun i => ‖(f - g) i‖) U (𝓝 0) := tendsto_const_nhds.congr' (e.mono fun i o => by simp [o])
  exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique this z))
theorem chr_map (c : Chr U χ) {F : Type} [NormedField F] [Algebra C F] (e : E →+* F) (i : Isometry e) (a : ∀ x, e (algebraMap C E x) = algebraMap C F x) :
    Chr U fun f : I → C => e (χ f) :=
  ⟨c.1, fun x => by simp only [c.2.1, a], fun f g h k => ⟨by simp only [(c.2.2 f g h k).1, map_add], by simp only [(c.2.2 f g h k).2.1, map_mul], by
    simp only [i.norm_map_of_map_zero (map_zero e)]; exact chr_norm c h⟩⟩
end
section
variable {C : Type} [NormedField C] {X : Type} {Y Y' : Set X} {f g : X → C}
theorem isNormBoundedOn_const (c : C) (Y : Set X) : IsNormBoundedOn (fun _ => c) Y := ⟨‖c‖, fun _ _ => le_rfl⟩
theorem isNormBoundedOn_add (h : IsNormBoundedOn f Y) (k : IsNormBoundedOn g Y) : IsNormBoundedOn (fun x => f x + g x) Y := by
  obtain ⟨M, h⟩ := h; obtain ⟨N, k⟩ := k
  exact ⟨M + N, fun i o => (norm_add_le _ _).trans (add_le_add (h i o) (k i o))⟩
theorem isNormBoundedOn_mul (h : IsNormBoundedOn f Y) (k : IsNormBoundedOn g Y) : IsNormBoundedOn (fun x => f x * g x) Y := by
  obtain ⟨M, h⟩ := h; obtain ⟨N, k⟩ := k
  exact ⟨M * N, fun i o => (norm_mul_le _ _).trans (mul_le_mul (h i o) (k i o) (norm_nonneg _) ((norm_nonneg _).trans (h i o)))⟩
theorem isNormBoundedOn_neg (h : IsNormBoundedOn f Y) : IsNormBoundedOn (fun x => - f x) Y := by
  obtain ⟨M, h⟩ := h; exact ⟨M, fun i o => by simpa using h i o⟩
theorem isNormBoundedOn_sub (h : IsNormBoundedOn f Y) (k : IsNormBoundedOn g Y) : IsNormBoundedOn (fun x => f x - g x) Y := by simp only [sub_eq_add_neg]; exact isNormBoundedOn_add h (isNormBoundedOn_neg k)
theorem isNormBoundedOn_congr (h : IsNormBoundedOn f Y) (e : ∀ x ∈ Y, f x = g x) : IsNormBoundedOn g Y := by
  obtain ⟨M, h⟩ := h; exact ⟨M, fun i o => e i o ▸ h i o⟩
theorem isNormBoundedOn_sum {J : Type} (s : Finset J) {f : J → X → C} (h : ∀ j ∈ s, IsNormBoundedOn (f j) Y) : IsNormBoundedOn (fun x => ∑ j ∈ s, f j x) Y := by
  induction s using Finset.induction_on with
  | empty => simpa using isNormBoundedOn_const (0 : C) Y
  | insert a s n ih => simp only [Finset.sum_insert n]; exact isNormBoundedOn_add (h a (by simp)) (ih fun j m => h j (by simp [m]))
theorem isNormBoundedOn_prod {J : Type} (s : Finset J) {f : J → X → C} (h : ∀ j ∈ s, IsNormBoundedOn (f j) Y) : IsNormBoundedOn (fun x => ∏ j ∈ s, f j x) Y := by
  induction s using Finset.induction_on with
  | empty => simpa using isNormBoundedOn_const (1 : C) Y
  | insert a s n ih => simp only [Finset.prod_insert n]; exact isNormBoundedOn_mul (h a (by simp)) (ih fun j m => h j (by simp [m]))
theorem isNormBoundedOn_pow (h : IsNormBoundedOn f Y) (n : ℕ) : IsNormBoundedOn (fun x => f x ^ n) Y := by
  simpa using isNormBoundedOn_prod (Finset.range n) (f := fun _ => f) fun _ _ => h
theorem isNormBoundedOn_polynomial_eval (h : IsNormBoundedOn f Y) (p : Polynomial C) : IsNormBoundedOn (fun x => p.eval (f x)) Y := by
  simp only [eval_eq_sum_range]; exact isNormBoundedOn_sum _ fun j _ => isNormBoundedOn_mul (isNormBoundedOn_const _ _) (isNormBoundedOn_pow h j)
theorem isNormBoundedOn_inv {δ : ℝ} (p : 0 < δ) (h : ∀ x ∈ Y, δ ≤ ‖f x‖) : IsNormBoundedOn (fun x => (f x)⁻¹) Y :=
  ⟨δ⁻¹, fun x m => by rw [norm_inv]; exact inv_anti₀ p (h x m)⟩
theorem ultrafilter_bounded_comp_of_isNormBoundedOn {I : Type} {U : Ultrafilter I} {x : I → X} (h : IsNormBoundedOn f Y) (m : ∀ᶠ i in U, x i ∈ Y) : Bd U (f ∘ x) := by
  obtain ⟨M, h⟩ := h; exact ⟨M, m.mono fun i o => h _ o⟩
variable {E : Type} [NormedField E] [Algebra C E] {ξ : (X → C) → E}
theorem pt_mono (h : IsUltrafilterLimitPoint Y ξ) (l : Y ⊆ Y') : IsUltrafilterLimitPoint Y' ξ := by
  obtain ⟨I, U, x, χ, c, m, e⟩ := h; exact ⟨I, U, x, χ, c, m.mono fun i o => l o, e⟩
theorem pt_nonempty (h : IsUltrafilterLimitPoint Y ξ) : Y.Nonempty := by
  obtain ⟨I, U, x, χ, c, m, e⟩ := h; obtain ⟨i, o⟩ := m.exists; exact ⟨_, o⟩
theorem pt_map (h : IsUltrafilterLimitPoint Y ξ) {F : Type} [NormedField F] [Algebra C F] (e : E →+* F) (i : Isometry e) (a : ∀ x, e (algebraMap C E x) = algebraMap C F x) :
    IsUltrafilterLimitPoint Y fun f : X → C => e (ξ f) := by
  obtain ⟨I, U, x, χ, c, m, q⟩ := h; exact ⟨I, U, x, _, chr_map c e i a, m, fun f => by simp only [q]⟩
theorem pt_comp (h : IsUltrafilterLimitPoint Y ξ) {X' : Type} {Z : Set X'} (φ : X → X') (l : ∀ x ∈ Y, φ x ∈ Z) : IsUltrafilterLimitPoint Z fun f : X' → C => ξ fun x => f (φ x) := by
  obtain ⟨I, U, x, χ, c, m, q⟩ := h; exact ⟨I, U, φ ∘ x, χ, c, m.mono fun i o => l _ o, fun f => q _⟩
theorem pt_or (h : IsUltrafilterLimitPoint Y ξ) (Z : Set X) : IsUltrafilterLimitPoint (Y ∩ Z) ξ ∨ IsUltrafilterLimitPoint (Y \ Z) ξ := by
  obtain ⟨I, U, x, χ, c, m, q⟩ := h
  rcases U.em fun i => x i ∈ Z with o | o
  · exact .inl ⟨I, U, x, χ, c, m.and o, q⟩
  · exact .inr ⟨I, U, x, χ, c, m.and o, q⟩
theorem pt_fin (h : IsUltrafilterLimitPoint Y ξ) {J : Type} [Finite J] (P : J → X → Prop) (l : ∀ x ∈ Y, ∃ j, P j x) : ∃ j, IsUltrafilterLimitPoint (Y ∩ {x | P j x}) ξ := by
  obtain ⟨I, U, x, χ, c, m, q⟩ := h
  obtain ⟨j, o⟩ := Ultrafilter.eventually_exists_iff.1 (m.mono fun i o => l _ o)
  exact ⟨j, I, U, x, χ, c, m.and o, q⟩
theorem pt_const (h : IsUltrafilterLimitPoint Y ξ) (c : C) : ξ (fun _ => c) = algebraMap C E c := by
  obtain ⟨I, U, x, χ, k, m, q⟩ := h; rw [q]; exact k.2.1 c
theorem pt_congr (h : IsUltrafilterLimitPoint Y ξ) (b : IsNormBoundedOn f Y) (e : ∀ x ∈ Y, f x = g x) : ξ f = ξ g := by
  obtain ⟨I, U, x, χ, k, m, q⟩ := h; rw [q, q]; exact chr_congr k (ultrafilter_bounded_comp_of_isNormBoundedOn b m) (m.mono fun i o => e _ o)
theorem pt_add (h : IsUltrafilterLimitPoint Y ξ) (a : IsNormBoundedOn f Y) (b : IsNormBoundedOn g Y) : ξ (fun x => f x + g x) = ξ f + ξ g := by
  obtain ⟨I, U, x, χ, k, m, q⟩ := h; rw [q, q, q]; exact (k.2.2 _ _ (ultrafilter_bounded_comp_of_isNormBoundedOn a m) (ultrafilter_bounded_comp_of_isNormBoundedOn b m)).1
theorem pt_mul (h : IsUltrafilterLimitPoint Y ξ) (a : IsNormBoundedOn f Y) (b : IsNormBoundedOn g Y) : ξ (fun x => f x * g x) = ξ f * ξ g := by
  obtain ⟨I, U, x, χ, k, m, q⟩ := h; rw [q, q, q]; exact (k.2.2 _ _ (ultrafilter_bounded_comp_of_isNormBoundedOn a m) (ultrafilter_bounded_comp_of_isNormBoundedOn b m)).2.1
theorem pt_neg (h : IsUltrafilterLimitPoint Y ξ) (a : IsNormBoundedOn f Y) : ξ (fun x => - f x) = - ξ f := by
  obtain ⟨I, U, x, χ, k, m, q⟩ := h; rw [q, q]; exact chr_neg k (ultrafilter_bounded_comp_of_isNormBoundedOn a m)
theorem pt_sub (h : IsUltrafilterLimitPoint Y ξ) (a : IsNormBoundedOn f Y) (b : IsNormBoundedOn g Y) : ξ (fun x => f x - g x) = ξ f - ξ g := by
  obtain ⟨I, U, x, χ, k, m, q⟩ := h; rw [q, q, q]; exact chr_sub k (ultrafilter_bounded_comp_of_isNormBoundedOn a m) (ultrafilter_bounded_comp_of_isNormBoundedOn b m)
theorem pt_sum (h : IsUltrafilterLimitPoint Y ξ) {J : Type} (s : Finset J) {f : J → X → C} (b : ∀ j ∈ s, IsNormBoundedOn (f j) Y) : ξ (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, ξ (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using pt_const h 0
  | insert a s n ih =>
    simp only [Finset.sum_insert n]
    rw [pt_add h (b a (by simp)) (isNormBoundedOn_sum s fun j m => b j (by simp [m])), ih fun j m => b j (by simp [m])]
theorem pt_prod (h : IsUltrafilterLimitPoint Y ξ) {J : Type} (s : Finset J) {f : J → X → C} (b : ∀ j ∈ s, IsNormBoundedOn (f j) Y) : ξ (fun x => ∏ j ∈ s, f j x) = ∏ j ∈ s, ξ (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using pt_const h 1
  | insert a s n ih =>
    simp only [Finset.prod_insert n]
    rw [pt_mul h (b a (by simp)) (isNormBoundedOn_prod s fun j m => b j (by simp [m])), ih fun j m => b j (by simp [m])]
theorem pt_pow (h : IsUltrafilterLimitPoint Y ξ) (b : IsNormBoundedOn f Y) (n : ℕ) : ξ (fun x => f x ^ n) = ξ f ^ n := by
  simpa using pt_prod h (Finset.range n) (f := fun _ => f) fun _ _ => b
theorem pt_poly (h : IsUltrafilterLimitPoint Y ξ) (b : IsNormBoundedOn f Y) (p : Polynomial C) : ξ (fun x => p.eval (f x)) = aeval (ξ f) p := by
  simp only [eval_eq_sum_range, aeval_eq_sum_range]
  rw [pt_sum h _ fun j _ => isNormBoundedOn_mul (isNormBoundedOn_const _ _) (isNormBoundedOn_pow b j)]
  exact Finset.sum_congr rfl fun j _ => by rw [pt_mul h (isNormBoundedOn_const _ _) (isNormBoundedOn_pow b j), pt_const h, pt_pow h b, Algebra.smul_def]
theorem pt_le_mul (h : IsUltrafilterLimitPoint Y ξ) (a : IsNormBoundedOn f Y) (b : IsNormBoundedOn g Y) {M N : ℝ} (l : ∀ x ∈ Y, M * ‖f x‖ ≤ N * ‖g x‖) : M * ‖ξ f‖ ≤ N * ‖ξ g‖ := by
  obtain ⟨I, U, x, χ, k, m, q⟩ := h; rw [q, q]
  exact le_of_tendsto_of_tendsto ((chr_norm k (ultrafilter_bounded_comp_of_isNormBoundedOn a m)).const_mul M) ((chr_norm k (ultrafilter_bounded_comp_of_isNormBoundedOn b m)).const_mul N) (m.mono fun i o => l _ o)
theorem pt_norm_le (h : IsUltrafilterLimitPoint Y ξ) {M : ℝ} (l : ∀ x ∈ Y, ‖f x‖ ≤ M) : ‖ξ f‖ ≤ M := by
  obtain ⟨I, U, x, χ, k, m, q⟩ := h; rw [q]
  exact le_of_tendsto (chr_norm k (ultrafilter_bounded_comp_of_isNormBoundedOn ⟨M, l⟩ m)) (m.mono fun i o => l _ o)
theorem pt_le_norm (h : IsUltrafilterLimitPoint Y ξ) (a : IsNormBoundedOn f Y) {M : ℝ} (l : ∀ x ∈ Y, M ≤ ‖f x‖) : M ≤ ‖ξ f‖ := by
  obtain ⟨I, U, x, χ, k, m, q⟩ := h; rw [q]
  exact ge_of_tendsto (chr_norm k (ultrafilter_bounded_comp_of_isNormBoundedOn a m)) (m.mono fun i o => l _ o)
theorem pt_lt (h : IsUltrafilterLimitPoint Y ξ) (a : IsNormBoundedOn f Y) {M : ℝ} (l : ‖ξ f‖ < M) : IsUltrafilterLimitPoint (Y ∩ {x | ‖f x‖ < M}) ξ :=
  (pt_or h _).resolve_right fun o => l.not_ge (pt_le_norm o (by obtain ⟨N, a⟩ := a; exact ⟨N, fun x m => a x m.1⟩) fun x m => not_lt.1 m.2)
theorem pt_gt (h : IsUltrafilterLimitPoint Y ξ) {M : ℝ} (l : M < ‖ξ f‖) : IsUltrafilterLimitPoint (Y ∩ {x | M < ‖f x‖}) ξ :=
  (pt_or h _).resolve_right fun o => l.not_ge (pt_norm_le o fun x m => not_lt.1 m.2)
theorem pt_inv (h : IsUltrafilterLimitPoint Y ξ) (a : IsNormBoundedOn f Y) (n : ξ f ≠ 0) : ξ (fun x => (f x)⁻¹) = (ξ f)⁻¹ := by
  have p := half_pos (norm_pos_iff.2 n)
  have o := pt_gt h (half_lt_self (norm_pos_iff.2 n))
  have a' : IsNormBoundedOn f (Y ∩ {x | ‖ξ f‖ / 2 < ‖f x‖}) := by obtain ⟨N, a⟩ := a; exact ⟨N, fun x m => a x m.1⟩
  have b := isNormBoundedOn_inv (Y := Y ∩ {x | ‖ξ f‖ / 2 < ‖f x‖}) (f := f) p fun x m => le_of_lt m.2
  have := pt_mul o a' b
  rw [← pt_congr o (isNormBoundedOn_const 1 _) fun x m => (mul_inv_cancel₀ (norm_pos_iff.1 (p.trans m.2))).symm, pt_const o, map_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm
theorem pt_div (h : IsUltrafilterLimitPoint Y ξ) (a : IsNormBoundedOn f Y) (b : IsNormBoundedOn g Y) (n : ξ g ≠ 0) : ξ (fun x => f x / g x) = ξ f / ξ g := by
  have p := half_pos (norm_pos_iff.2 n)
  have o := pt_gt h (half_lt_self (norm_pos_iff.2 n))
  have a' : IsNormBoundedOn f (Y ∩ {x | ‖ξ g‖ / 2 < ‖g x‖}) := by obtain ⟨N, a⟩ := a; exact ⟨N, fun x m => a x m.1⟩
  simp only [div_eq_mul_inv]
  rw [pt_mul o a' (isNormBoundedOn_inv p fun x m => le_of_lt m.2), pt_inv h b n]
theorem lim_mono {A A' : Set (X → C)} {R} (h : Lim Y A R) (l : Y' ⊆ Y) (k : A ⊆ A') : Lim Y' A' R :=
  fun E _ _ _ _ _ ξ ξ' a b e => h E ξ ξ' (pt_mono a l) (pt_mono b l) fun f m => e f (k m)
end
theorem ac_up {C E : Type} [NormedField C] [CharZero C] [NormedField E] [NormedAlgebra C E] {p : ℕ} (h : ‖(p : C)‖ = (p : ℝ)⁻¹) : CharZero E ∧ ‖(p : E)‖ = (p : ℝ)⁻¹ :=
  ⟨charZero_of_injective_algebraMap (algebraMap C E).injective, by rw [← h, ← map_natCast (algebraMap C E), norm_algebraMap']⟩
@[reducible] def normedAlgebraOfIsometry₂ {C F : Type} [NormedField C] [NormedField F] (e : C →+* F) (i : Isometry e) : NormedAlgebra C F :=
  { e.toAlgebra with
    norm_smul_le := fun c x => by
      change ‖e c * x‖ ≤ _
      rw [norm_mul, i.norm_map_of_map_zero (map_zero e)] }
end ProPGrothendieck.SurfaceActionLimitTower.A
