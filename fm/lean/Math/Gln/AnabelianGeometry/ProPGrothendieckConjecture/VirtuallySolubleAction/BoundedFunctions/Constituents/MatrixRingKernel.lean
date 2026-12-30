import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module Submodule Function
open scoped Classical
section
variable {C W ι : Type} [Field C] [AddCommGroup W] [Module C W] [FiniteDimensional C W] [Fintype ι] (a : ι → End C W) {Y : Type} {y : Y → End C W} (hy : span C (Set.range y) = ⊤)
include hy
theorem sum_smul_mul_mul_eq_zero_iff_forall_dual {κ : Type} [Fintype κ] (μ : ι × κ → C) (b : κ → End C W) : (∀ s, ∑ x, μ x • (a x.1 * y s * b x.2) = 0) ↔ ∀ f : Dual C (End C W), ∑ k, (∑ i, f (a i) * μ (i, k)) • b k = 0 := by
  refine ⟨fun h f => LinearMap.ext fun w => (forall_dual_apply_eq_zero_iff C _).1 fun φ => ?_, fun h s => ?_⟩
  · have k := LinearMap.ext_on_range hy (f := ∑ x, μ x • LinearMap.mulLeftRight C (a x.1, b x.2)) (g := 0) (by simpa using h)
    have : ∑ x, (μ x * φ (b x.2 w)) • a x.1 = 0 := LinearMap.ext fun v => by simpa [mul_smul] using congrArg (· (φ.smulRight v) w) k
    have := congrArg f this
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul, map_zero, Fintype.sum_prod_type_right] at this ⊢
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring).trans this
  · have : ∑ α, finBasis C _ α * y s * ∑ k, (∑ i, (finBasis C _).coord α (a i) * μ (i, k)) • b k = 0 := by simp only [h, mul_zero, Finset.sum_const_zero]
    rw [← this, Fintype.sum_prod_type_right]
    simp only [Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm (γ := Fin _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm (γ := Fin _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← (finBasis C _).sum_repr (a i)]
    simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, Basis.coord_apply, mul_comm]
theorem c0_p4 (μ : ι × ι × ι × ι → C) : (∀ r s t, ∑ x, μ x • (a x.1 * y t * (a x.2.1 * y s * (a x.2.2.1 * y r * a x.2.2.2))) = 0) ↔
    ∀ f g h l : Dual C (End C W), ∑ n, l (a n) * ∑ k, h (a k) * ∑ j, g (a j) * ∑ i, f (a i) * μ (i, j, k, n) = 0 := by
  have e1 r s := sum_smul_mul_mul_eq_zero_iff_forall_dual a hy μ fun x => a x.1 * y s * (a x.2.1 * y r * a x.2.2)
  have e2 r (f : Dual C (End C W)) := sum_smul_mul_mul_eq_zero_iff_forall_dual a hy (fun k => ∑ i, f (a i) * μ (i, k)) fun x => a x.1 * y r * a x.2
  have e3 (f g : Dual C (End C W)) := sum_smul_mul_mul_eq_zero_iff_forall_dual a hy (fun k => ∑ j, g (a j) * ∑ i, f (a i) * μ (i, j, k)) a
  have e4 (c : ι → C) : ∑ n, c n • a n = 0 ↔ ∀ l : Dual C (End C W), ∑ n, l (a n) * c n = 0 := by simp [← forall_dual_apply_eq_zero_iff C (∑ n, c n • a n), mul_comm]
  exact ⟨fun H f g h => (e4 _).1 ((e3 f g).1 (fun r => (e2 r f).1 (fun s => (e1 r s).1 (H r s) f) g) h), fun H r s => (e1 r s).2 fun f => (e2 r f).2 (fun g => (e3 f g).2 (fun h => (e4 _).2 (H f g h)) r) s⟩
end
variable {C B ι Λ : Type} [Field C] [Ring B] [Algebra C B] [Fintype ι]
theorem c0_one {W : Type} [AddCommGroup W] [Module C W] [FiniteDimensional C W] {π : B →ₐ[C] End C W} (s : Surjective π) {b} (n : π b ≠ 0) : ∃ (k : ℕ) (x y : Fin k → B), π (∑ i, x i * b * y i) = 1 := by
  obtain ⟨w, n⟩ := DFunLike.ne_iff.1 n
  obtain ⟨φ, e⟩ := Projective.exists_dual_eq_one C n
  choose g s using s
  exact ⟨_, fun i => g (φ.smulRight (finBasis C W i)), fun i => g (((finBasis C W).coord i).smulRight w), LinearMap.ext fun v => by simp [s, e]⟩
def isMatrixRingKernel (P : Submodule C B) : Prop := ∃ (W : Type) (_ : AddCommGroup W) (_ : Module C W) (_ : FiniteDimensional C W) (_ : Nontrivial W) (π : B →ₐ[C] End C W), Surjective π ∧ ∀ b, b ∈ P ↔ π b = 0
theorem c0_tw {P : Submodule C B} (g : isMatrixRingKernel P) {b} (m : b ∈ P) (x) : x * b ∈ P ∧ b * x ∈ P := by
  obtain ⟨W, _, _, _, _, π, -, h⟩ := g
  simp [h, (h b).1 m]
theorem c0_cm {P P' : Submodule C B} (g : isMatrixRingKernel P) (g' : isMatrixRingKernel P') (n : P' ≠ P) : ∃ a ∈ P, 1 - a ∈ P' := by
  have k {P P' : Submodule C B} (g : isMatrixRingKernel P) (g' : isMatrixRingKernel P') (n : ¬ P ≤ P') : ∃ a ∈ P, 1 - a ∈ P' := by
    obtain ⟨b, m, n⟩ := SetLike.not_le_iff_exists.1 n
    obtain ⟨W, _, _, _, _, π, s, h⟩ := g'
    obtain ⟨k, x, y, e⟩ := c0_one s (mt (h b).2 n)
    exact ⟨_, sum_mem fun i _ => (c0_tw g (c0_tw g m (x i)).1 (y i)).2, (h _).2 (by rw [map_sub, e, map_one, sub_self])⟩
  by_cases l : P ≤ P'
  · obtain ⟨a, u, v⟩ := k g' g fun o => n (o.antisymm l)
    exact ⟨_, v, by simpa⟩
  exact k g g' l
variable (T : B →ₗ[C] C) (D : Λ → B →ₗ[C] C) (F : Set (Submodule C B))
def memOtherKernels (P : Submodule C B) (b : B) : Prop := ∀ P' ∈ F, P' ≠ P → b ∈ P'
def hasRankAtLeastTwo (P : Submodule C B) : Prop := ∃ j k a b c d, memOtherKernels F P a ∧ memOtherKernels F P b ∧ memOtherKernels F P c ∧ memOtherKernels F P d ∧ D j (a * b) * D k (c * d) ≠ D k (a * b) * D j (c * d)
structure c0H : Prop where
  tr : ∀ x y, T (x * y) = T (y * x)
  dt : ∀ j x y, D j (x * y) = D j (y * x)
  gd : ∀ P ∈ F, isMatrixRingKernel P
  rd : ∀ b, (∀ x, T (b * x) = 0) ↔ ∀ P ∈ F, b ∈ P
  dr : ∀ j a b, (∀ x, T (a * x) = 0) → (∀ x, T (b * x) = 0) → D j (a * b) = 0
def isDualFamily {R A : Type} [CommRing R] [Ring A] (T : A → R) (Δ : R) (u v : ι → A) : Prop := ∀ x y, Δ * T (x * y) = ∑ i, T (x * v i) * T (u i * y)
def c0m {R A : Type} [CommRing R] [Ring A] [Module R A] (D E : A → R) (u v : ι → A) (z z' r s t : A) : A :=
  ∑ x : ι × ι × ι × ι, (D (u x.1 * z * u x.2.1) * E (u x.2.2.1 * z' * u x.2.2.2) - E (u x.1 * z * u x.2.1) * D (u x.2.2.1 * z' * u x.2.2.2)) • (v x.1 * t * (v x.2.1 * s * (v x.2.2.1 * r * v x.2.2.2)))
variable {T D F} (H : c0H T D F) {Δ : C} {u v : ι → B} (d0 : Δ ≠ 0) (q : isDualFamily T Δ u v) {P : Submodule C B} (m : P ∈ F)
include H
theorem c0_r {a} (i : memOtherKernels F P a) (o : a ∈ P) (x) : T (a * x) = 0 := (H.rd a).2 (fun P' n => (em (P' = P)).elim (· ▸ o) (i P' n)) x
theorem c0_i {a} (i : memOtherKernels F P a) (x) : memOtherKernels F P (x * a) ∧ memOtherKernels F P (a * x) := ⟨fun P' n o => (c0_tw (H.gd _ n) (i P' n o) x).1, fun P' n o => (c0_tw (H.gd _ n) (i P' n o) x).2⟩
include d0 q m
theorem c0_e {W : Type} [AddCommGroup W] [Module C W] [FiniteDimensional C W] [Nontrivial W] {π : B →ₐ[C] End C W} (s : Surjective π) (h : ∀ b, b ∈ P ↔ π b = 0) :
    (∀ f : Dual C (End C W), memOtherKernels F P (∑ i, f (π (v i)) • u i)) ∧ ∃ f : Dual C (End C W), π (∑ i, f (π (v i)) • u i) = 1 := by
  have k (f : Dual C (End C W)) a : T ((∑ i, f (π (v i)) • u i) * a) = Δ * f (π a) := by
    have := congrArg f ((h _).1 ((H.rd (Δ • a - ∑ i, T (u i * a) • v i)).1 (fun x => by simp [sub_mul, Finset.sum_mul, H.tr _ x, q x a, mul_comm]) P m))
    simp only [map_sub, map_sum, map_smul, map_zero, sub_eq_zero, Finset.sum_mul, smul_mul_assoc, smul_eq_mul] at this ⊢
    simp only [this, mul_comm]
  have i (f : Dual C (End C W)) : memOtherKernels F P (∑ i, f (π (v i)) • u i) := fun P' n o => by
    obtain ⟨a, a1, a2⟩ := c0_cm (H.gd _ m) (H.gd _ n) o
    simpa [mul_sub] using add_mem (c0_tw (H.gd _ n) a2 (∑ i, f (π (v i)) • u i)).1 ((H.rd ((∑ i, f (π (v i)) • u i) * a)).1 (fun x => by rw [mul_assoc, k, map_mul, (h a).1 a1]; simp) P' n)
  obtain ⟨f, e⟩ := Projective.exists_dual_eq_one C (one_ne_zero (α := End C W))
  obtain ⟨n, x, y, e⟩ := c0_one s fun o => d0 (by simpa [e] using (k f 1).symm.trans (c0_r H (i f) ((h _).2 o) 1))
  have ia : memOtherKernels F P _ := fun P' n o => sum_mem (t := Finset.univ) fun j _ => (c0_i H (c0_i H (i f) (x j)).1 (y j)).2 P' n o
  generalize ∑ j, x j * _ * y j = a at e ia
  obtain ⟨g, hg⟩ := π.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s)
  have l z : T (a * g (π z)) = T (a * z) := by
    simpa [mul_sub, sub_eq_zero] using c0_r H (c0_i H ia (g (π z) - z)).2 (c0_tw (H.gd _ m) ((h _).2 (by rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun hg _)) a).1 1
  refine ⟨i, Δ⁻¹ • T ∘ₗ LinearMap.mulLeft C a ∘ₗ g, ?_⟩
  have := (h _).1 ((H.rd (Δ • a - ∑ i, T (a * v i) • u i)).1 (fun x => by simp [sub_mul, Finset.sum_mul, q a x]) P m)
  rw [map_sub, map_smul, e, sub_eq_zero, ← eq_inv_smul_iff₀ d0] at this
  simp [this, l, Finset.smul_sum, smul_smul]
variable {Y : Type} {y : Y → B} (hy : span C (Set.range y) = ⊤)
include hy
theorem mem_of_trace_vanishes_iff_not_forall_mem (S : Set B) : (∀ c : ι → C, (∀ s ∈ S, ∀ a b, T ((∑ i, c i • u i) * (y a * s * y b)) = 0) → ∑ i, c i • u i ∈ P) ↔ ¬ ∀ s ∈ S, s ∈ P := by
  obtain ⟨W, _, _, _, _, π, s, h⟩ := H.gd P m
  obtain ⟨i, f, e⟩ := c0_e H d0 q m s h
  refine ⟨fun k o => one_ne_zero (e.symm.trans ((h _).1 (k _ fun t n a b => ?_))), fun o c k => ?_⟩
  · rw [← mul_assoc]
    exact c0_r H (c0_i H (i f) _).2 (by simp [h, (h t).1 (o t n)]) _
  push Not at o
  obtain ⟨t, n, o⟩ := o
  obtain ⟨_, x, z, e⟩ := c0_one s (mt (h t).2 o)
  generalize ∑ i, c i • u i = b at k
  have l a := LinearMap.ext_on_range hy (f := T ∘ₗ LinearMap.mulLeft C (b * y a * t)) (g := 0) (by simpa [mul_assoc] using k t n a)
  have := LinearMap.congr_fun (LinearMap.ext_on_range hy (f := π.toLinearMap ∘ₗ LinearMap.mulLeftRight C (b, t)) (g := 0) fun a => (h _).1 ((H.rd _).1 (LinearMap.congr_fun (l a)) P m))
  rw [h, ← mul_one (π b), ← e, ← map_mul, Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [← mul_assoc, ← mul_assoc, map_mul, show π (b * x j * t) = 0 from this (x j), zero_mul]
theorem forall_minor_mem_iff_not_hasRankAtLeastTwo : (∀ j k z z' r s t, c0m (D j) (D k) u v (y z) (y z') (y r) (y s) (y t) ∈ P) ↔ ¬ hasRankAtLeastTwo D F P := by
  obtain ⟨W, _, _, _, _, π, s, h⟩ := H.gd P m
  obtain ⟨i, f, e⟩ := c0_e H d0 q m s h
  have p4 := c0_p4 (π ∘ v) (y := π ∘ y) (by rw [Set.range_comp, ← AlgHom.coe_toLinearMap, ← map_span, hy, Submodule.map_top, LinearMap.range_eq_top.2 s])
  obtain ⟨ε, hε⟩ : ∃ ε : Dual C (End C W) → B, ∀ f, ∑ i, f (π (v i)) • u i = ε f := ⟨_, fun _ => rfl⟩
  have ex j z f g : D j (ε f * z * ε g) = ∑ b, ∑ a, g (π (v b)) * (f (π (v a)) * D j (u a * z * u b)) := by
    rw [← hε g, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [← hε f, Finset.sum_mul, Finset.mul_sum]
  have E j k z z' : (∀ r s t, c0m (D j) (D k) u v z z' (y r) (y s) (y t) ∈ P) ↔ ∀ f g h l : Dual C (End C W), D j (ε f * z * ε g) * D k (ε h * z' * ε l) = D k (ε f * z * ε g) * D j (ε h * z' * ε l) := by
    simp only [h, c0m, map_sum, map_smul, map_mul]
    refine (p4 _).trans (forall₄_congr fun f g h l => ?_)
    rw [← sub_eq_zero (a := D j _ * D k _)]
    refine Eq.congr_left ?_
    simp only [ex, comp_apply, Finset.mul_sum]
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  simp only [E]
  simp only [hε] at i e
  refine ⟨fun k ⟨j, j', a, b, c, d, ia, ib, ic, id, n⟩ => n ?_, fun n j k z z' f g h l => by_contra fun o => n ⟨j, k, _, _, _, _, (c0_i H (i f) _).2, i g, (c0_i H (i h) _).2, i l, o⟩⟩
  replace k := fun z z' => k j j' z z' f f f f
  generalize ε f = w at k e
  have r j a b (ia : memOtherKernels F P a) (ib : memOtherKernels F P b) : D j (a * b) = D j (w * (a * b + a * b - w * (a * b) * w) * w) := by
    have := H.dr j _ _ (c0_r H (c0_i H ia (1 - w * w)).1 (by simp [h, e])) (c0_r H (c0_i H ib (1 - w * w)).2 (by simp [h, e]))
    have k1 := H.dt j w (w * (a * b))
    have k2 := H.dt j w (a * b * w)
    simp only [mul_sub, sub_mul, mul_add, add_mul, map_sub, map_add, mul_assoc, one_mul, mul_one] at *
    linear_combination this + k1 - k2
  rw [r j a b ia ib, r j' a b ia ib, r j c d ic id, r j' c d ic id]
  let L j := D j ∘ₗ LinearMap.mulLeftRight C (w, w)
  have l z := LinearMap.congr_fun (LinearMap.ext_on_range hy (f := L j (y z) • L j') (g := L j' (y z) • L j) (k z))
  exact LinearMap.congr_fun (LinearMap.ext_on_range hy (f := (L j).smulRight (L j' _)) (g := (L j').smulRight (L j _)) fun z => l z _) _
end ProPGrothendieck.VirtuallySolubleAction
