import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements

noncomputable section
namespace ProPGrothendieck.IR
open Matrix TrivSqZeroExt
theorem r1_lift {A R : Type} (K : Type) [CommRing A] [CommRing R] [IsDomain R] [Algebra A R] [Field K] [Algebra R K] [IsFractionRing R K] (D : Derivation A R R) :
    ∃ Φ : K →+* DualNumber K, (∀ a, (Φ a).fst = a) ∧ ∀ f, (Φ (algebraMap R K f)).snd = algebraMap R K (D f) := by
  let F : R →+* DualNumber K :=
    { toFun f := inl (algebraMap R K f) + inr (algebraMap R K (D f))
      map_one' := by simp
      map_mul' f g := by ext <;> simp [-DualNumber.inr_eq_smul_eps, mul_comm]
      map_zero' := by simp
      map_add' f g := by ext <;> simp [-DualNumber.inr_eq_smul_eps] }
  have hF : ∀ y : nonZeroDivisors R, IsUnit (F y) := fun y => isUnit_iff_isUnit_fst.2 (by simp [F])
  refine ⟨IsLocalization.lift hF, fun a => ?_, fun f => by simp [F, -DualNumber.inr_eq_smul_eps]⟩
  exact DFunLike.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors R) (j := (fstHom K K K).toRingHom.comp (IsLocalization.lift hF)) (k := .id K)
    (RingHom.ext fun f => by simp [F])) a
section
variable {K : Type} [Field K] {Φ : K →+* DualNumber K} (f : ∀ a, (Φ a).fst = a) {r : ℕ}
include f
theorem r1_mul (A B : Matrix (Fin r) (Fin r) K) : (A * B).map (fun a => (Φ a).snd) = A.map (fun a => (Φ a).snd) * B + A * B.map fun a => (Φ a).snd := by
  ext i j
  simp [Matrix.mul_apply, snd_sum, f, Finset.sum_add_distrib, add_comm]
theorem r1_jac (A B : Matrix (Fin r) (Fin r) K) (h : A * B = 1) : (Φ A.det).snd = A.det * (B * A.map fun a => (Φ a).snd).trace := by
  let ι := algebraMap K (DualNumber K)
  have : A.map Φ = A.map ι * (1 + (DualNumber.eps : DualNumber K) • (B * A.map fun a => (Φ a).snd).map ι) := by
    rw [mul_add, mul_one, Matrix.mul_smul, ← Matrix.map_mul, ← mul_assoc, h, one_mul]
    ext i j <;> simp [ι, f, algebraMap_eq_inl]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, this, det_mul, det_one_add_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← AddMonoidHom.map_trace, sq, DualNumber.eps_mul_eps]
  simp [ι, algebraMap_eq_inl]
theorem r1_der [CharZero K] (b1 : B1) (r0 : r ≠ 0) {N : Type} [Group N] (ρ : N →* Matrix (Fin r) (Fin r) K) (M : Subgroup N) [n : M.Normal] (sp : Submodule.span K (ρ '' M) = ⊤)
    (H : ∀ u ∈ M, (ρ u).trace ≠ 0 ∧ ∃ γ, γ * (ρ u).det = (ρ u).trace ^ r ∧ (Φ γ).snd = 0) (u : N) (γ : K) (e : γ * (ρ u).det = (ρ u).trace ^ r) : (Φ γ).snd = 0 := by
  have r1 : (r : K) ≠ 0 := Nat.cast_ne_zero.2 r0
  have i1 u : ρ u * ρ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have i2 u : ρ u⁻¹ * ρ u = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  obtain ⟨D, hD⟩ : ∃ D : N → _, ∀ u, D u = (ρ u).map fun a => (Φ a).snd := ⟨_, fun _ => rfl⟩
  have d1 u v : D (u * v) = D u * ρ v + ρ u * D v := by simp only [hD, map_mul, r1_mul f]
  obtain ⟨l, hl⟩ : ∃ l : N → K, ∀ u, (ρ u⁻¹ * D u).trace = r * l u := ⟨fun u => (ρ u⁻¹ * D u).trace / r, fun u => by field_simp⟩
  have l1 u v : l (u * v) = l u + l v := mul_left_cancel₀ r1 (by
    rw [mul_add, ← hl, ← hl, ← hl, d1, _root_.mul_inv_rev, map_mul, mul_add, trace_add, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, i1, one_mul, mul_assoc, ← mul_assoc (ρ u⁻¹), i2, one_mul])
  obtain ⟨F, hF⟩ : ∃ F : N → _, ∀ u, F u = D u - l u • ρ u := ⟨_, fun _ => rfl⟩
  have f1 u v : F (u * v) = F u * ρ v + ρ u * F v := by
    simp only [hF, d1, l1, map_mul, add_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; abel
  have k u γ (e : γ * (ρ u).det = (ρ u).trace ^ r) : (Φ γ).snd * (ρ u).det = r * (ρ u).trace ^ (r - 1) * (F u).trace := by
    have := congrArg (fun a => (Φ a).snd) e
    have t : (Φ (ρ u).trace).snd = (D u).trace := by simp [hD, trace, snd_sum]
    simp only [map_mul, map_pow, DualNumber.snd_mul, snd_pow, f, r1_jac f _ _ (i1 u), ← hD, hl, t, smul_eq_mul, nsmul_eq_mul, Nat.pred_eq_sub_one] at this
    rw [← pow_sub_one_mul r0] at e
    rw [hF, trace_sub, trace_smul, smul_eq_mul]
    linear_combination this - r * l u * e
  obtain ⟨Z, hZ⟩ := b1 K M Unit r (fun _ => ρ.comp M.subtype) (fun _ u => F u) (by
    refine top_unique fun A _ => ?_
    have : Submodule.span K (ρ '' M) ≤ (Submodule.span K (Set.range fun (u : M) (_ : Unit) => ρ.comp M.subtype u)).comap (LinearMap.pi fun _ => .id) :=
      Submodule.span_le.2 (by rintro _ ⟨u, m, rfl⟩; exact Submodule.subset_span ⟨⟨u, m⟩, rfl⟩)
    exact this (sp.ge (Submodule.mem_top (x := A ())))) (fun _ u v => f1 u v) (fun u => by
    obtain ⟨t, γ, e, z⟩ := H u u.2
    have := k u γ e
    simpa [z, r1, t] using this) ()
  replace hZ : ∀ u ∈ M, F u = Z * ρ u - ρ u * Z := fun u m => hZ ⟨u, m⟩
  obtain ⟨s, hs⟩ := (mem_range_scalar_iff_commute_single' (M := ρ u⁻¹ * (F u - (Z * ρ u - ρ u * Z)))).2 fun i j => by
    have : Submodule.span K (ρ '' M) ≤ LinearMap.eqLocus (LinearMap.mulRight K (ρ u⁻¹ * (F u - (Z * ρ u - ρ u * Z)))) (LinearMap.mulLeft K (ρ u⁻¹ * (F u - (Z * ρ u - ρ u * Z)))) :=
      Submodule.span_le.2 (by
        rintro _ ⟨v, m, rfl⟩
        have a := f1 (u * v * u⁻¹) u
        have b : ρ (u * v * u⁻¹) * ρ u = ρ u * ρ v := by rw [← map_mul, inv_mul_cancel_right, map_mul]
        have c : ρ u⁻¹ * ρ (u * v * u⁻¹) = ρ v * ρ u⁻¹ := by rw [← map_mul, ← map_mul]; group
        rw [inv_mul_cancel_right, f1, hZ v m, hZ _ (n.conj_mem v m u)] at a
        generalize ρ (u * v * u⁻¹) = w at a b c
        change ρ v * _ = _ * ρ v
        rw [← mul_assoc, ← c, mul_assoc, mul_assoc]
        congr 1
        simp only [mul_sub, sub_mul, mul_assoc, b] at a ⊢
        simp only [← mul_assoc, b] at a ⊢
        rw [← sub_eq_zero] at a ⊢
        rw [← neg_eq_zero, ← a]
        abel)
    exact this (sp.ge trivial)
  have s0 : s = 0 := by
    have := congrArg trace hs
    rw [mul_sub, mul_sub, hF, mul_sub, trace_sub, trace_sub, trace_sub, hl, mul_smul_comm, i2, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, i1, i2] at this
    simpa [r0, mul_comm] using this
  have : F u = Z * ρ u - ρ u * Z := by
    rw [← sub_eq_zero, ← one_mul (_ - _), ← i1 u, mul_assoc, ← hs, s0, map_zero, mul_zero]
  have t := k u γ e
  rw [this, trace_sub, trace_mul_comm, sub_self, mul_zero] at t
  exact (mul_eq_zero.1 t).resolve_right (det_ne_zero_of_right_inverse (i1 u))
end
theorem r1_vec {R S : Type} [CommRing R] [Nontrivial R] (w : S → Fin 2 → R) (h : ∀ s t, w s 0 * w t 1 = w t 0 * w s 1) : ∃ v : Fin 2 → R, v ≠ 0 ∧ ∀ s, v 0 * w s 0 + v 1 * w s 1 = 0 := by
  by_cases a : ∀ s, w s 0 = 0
  · exact ⟨![1, 0], by simp, fun s => by simp [a]⟩
  obtain ⟨t, a⟩ := not_forall.1 a
  exact ⟨![-w t 1, w t 0], fun o => a (congrFun o 1), fun s => by simp; linear_combination h t s⟩
theorem r1_sum {I J R : Type} [CommRing R] [Fintype J] {k : ℕ∞} {f : J → MvPowerSeries I R} (h : ∀ j, k ≤ (f j).order) : k ≤ (∑ j, f j).order :=
  Finset.sum_induction f (fun g => k ≤ g.order) (fun _ _ a b => (le_min a b).trans MvPowerSeries.min_order_le_add) (by simp) fun j _ => h j
end ProPGrothendieck.IR
