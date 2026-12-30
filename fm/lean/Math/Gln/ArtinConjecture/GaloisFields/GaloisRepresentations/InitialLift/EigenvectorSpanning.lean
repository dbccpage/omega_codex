import Mathlib
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.InitialLiftForm

set_option linter.unusedSectionVars false
section eig
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {p : ℕ} [Fact p.Prime] {ζ : K}

def geo (c : K) (T : V →ₗ[K] V) (p : ℕ) (v : V) : V := ∑ a ∈ Finset.range p, c ^ a • (T ^ a) v

theorem pow_eig {T : V →ₗ[K] V} {μ : K} {v : V} (h : T v = μ • v) (a : ℕ) : (T ^ a) v = μ ^ a • v := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]

theorem geo_eig {T : V →ₗ[K] V} {μ c : K} {v : V} (h : T v = μ • v) :
    geo c T p v = (∑ a ∈ Finset.range p, (c * μ) ^ a) • v := by
  simp [geo, pow_eig h, smul_smul, mul_pow, Finset.sum_smul]

theorem sum_root (hζ : IsPrimitiveRoot ζ p) (i j : Fin p) :
    ∑ a ∈ Finset.range p, ((ζ ^ (i:ℕ))⁻¹ * ζ ^ (j:ℕ)) ^ a = if i = j then (p : K) else 0 := by
  have h0 : ζ ≠ 0 := hζ.ne_zero (Fact.out : p.Prime).ne_zero
  split_ifs with h
  · subst h; simp [inv_mul_cancel₀ (pow_ne_zero _ h0)]
  · have hne : (ζ ^ (i:ℕ))⁻¹ * ζ ^ (j:ℕ) ≠ 1 := fun e => h (Fin.ext (hζ.pow_inj i.2 j.2
      (eq_of_inv_mul_eq_one e)))
    rw [geom_sum_eq hne, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (i:ℕ), mul_comm (j:ℕ), pow_mul,
      pow_mul, hζ.pow_eq_one]
    simp

theorem eig_top [FiniteDimensional K V] (hdim : Module.finrank K V = p * p) (hζ : IsPrimitiveRoot ζ p)
    (hp : (p : K) ≠ 0) (T U : V →ₗ[K] V) (h : Fin p × Fin p → V) (hne : ∀ k, h k ≠ 0)
    (hT : ∀ k, T (h k) = ζ ^ (k.1 : ℕ) • h k) (hU : ∀ k, U (h k) = ζ ^ (k.2 : ℕ) • h k)
    (W : Submodule K V) (WT : ∀ w ∈ W, T w ∈ W) (WU : ∀ w ∈ W, U w ∈ W) (v : V) (hv : v ∈ W)
    (L : Fin p × Fin p → V →ₗ[K] K) (LT : ∀ k w, L k (T w) = ζ ^ (k.1 : ℕ) * L k w)
    (LU : ∀ k w, L k (U w) = ζ ^ (k.2 : ℕ) * L k w) (Lv : ∀ k, L k v ≠ 0) : W = ⊤ := by
  classical
  have h0 : ζ ≠ 0 := hζ.ne_zero (Fact.out : p.Prime).ne_zero
  let P : Fin p × Fin p → V →ₗ[K] V := fun k =>
    (∑ a ∈ Finset.range p, ((ζ ^ (k.1:ℕ))⁻¹) ^ a • T ^ a) * (∑ a ∈ Finset.range p, ((ζ ^ (k.2:ℕ))⁻¹) ^ a • U ^ a)
  have hP : ∀ k w, P k w = geo (ζ ^ (k.1:ℕ))⁻¹ T p (geo (ζ ^ (k.2:ℕ))⁻¹ U p w) := fun k w => by
    simp only [P, geo, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  have hPh : ∀ k l, P k (h l) = if k = l then ((p : K) * p) • h l else 0 := fun k l => by
    rw [hP, geo_eig (hU l), sum_root hζ]
    have : ∀ c : K, T (c • h l) = ζ ^ (l.1:ℕ) • (c • h l) := fun c => by
      rw [map_smul, hT, smul_comm]
    rw [geo_eig (this _), sum_root hζ, smul_smul]
    by_cases e1 : k.1 = l.1 <;> by_cases e2 : k.2 = l.2 <;> simp [Prod.ext_iff, e1, e2]
  have hli : LinearIndependent K h := Fintype.linearIndependent_iff.2 fun g hg k => by
    have := congrArg (P k) hg
    simp only [map_sum, map_smul, map_zero, hPh, smul_ite, smul_zero] at this
    rw [Finset.sum_ite_eq] at this
    simpa [smul_smul, hne k, hp] using this
  have hsp : Submodule.span K (Set.range h) = ⊤ := hli.span_eq_top_of_card_eq_finrank' (by simp [hdim])
  have hmem : ∀ k, h k ∈ W := fun k => by
    have stab : ∀ (T : V →ₗ[K] V), (∀ w ∈ W, T w ∈ W) → ∀ (c : K) w, w ∈ W → geo c T p w ∈ W :=
      fun T hT c w hw => W.sum_mem fun a _ => W.smul_mem _ (by
        induction a with
        | zero => simpa using hw
        | succ a ih => rw [pow_succ', Module.End.mul_apply]; exact hT _ (ih (by simp_all; omega)))
    have hm : P k v ∈ W := hP k v ▸ stab T WT _ _ (stab U WU _ _ hv)
    have hr : ∀ w, P k w ∈ Submodule.span K {h k} := fun w => by
      have hw : w ∈ Submodule.span K (Set.range h) := hsp ▸ Submodule.mem_top
      obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
      simp only [map_sum, map_smul, hPh, smul_ite, smul_zero]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hr v)
    have hL : L k (P k v) = ((p : K) * p) * L k v := by
      have pw : ∀ (T : V →ₗ[K] V) (μ : K), μ ≠ 0 → (∀ w, L k (T w) = μ * L k w) → ∀ w,
          L k (geo μ⁻¹ T p w) = p * L k w := fun T μ hμ hT w => by
        have : ∀ a, L k ((T ^ a) w) = μ ^ a * L k w := fun a => by
          induction a with
          | zero => simp
          | succ a ih => rw [pow_succ', Module.End.mul_apply, hT, ih, pow_succ', mul_assoc]
        simp only [geo, map_sum, map_smul, this, smul_eq_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ,
          one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hP, pw T _ (pow_ne_zero _ h0) (LT k), pw U _ (pow_ne_zero _ h0) (LU k), mul_assoc]
    have c0 : c ≠ 0 := fun e => by
      subst e; rw [zero_smul] at hc; rw [← hc, map_zero] at hL
      exact mul_ne_zero (mul_ne_zero hp hp) (Lv k) hL.symm
    rw [← inv_smul_smul₀ c0 (h k), hc]
    exact W.smul_mem _ hm
  exact top_unique (hsp ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hmem))
end eig

section mat
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
abbrev M (K : Type) (p : ℕ) := Matrix (Fin p) (Fin p) K

def cj (x : GL (Fin p) K) : M K p →ₗ[K] M K p := LinearMap.mulLeft K x.val ∘ₗ LinearMap.mulRight K x⁻¹.val

theorem conj_apply_eq_mul_mul_inv₂ (x : GL (Fin p) K) (w : M K p) : cj x w = x.val * (w * x⁻¹.val) := rfl

def trF (g : GL (Fin p) K) : M K p →ₗ[K] K := Matrix.traceLinearMap (Fin p) K K ∘ₗ LinearMap.mulLeft K g⁻¹.val

theorem cj_eq_smul_and_trF_cj {x g : GL (Fin p) K} {μ : K} (h : x.val * g.val = μ • (g.val * x.val)) :
    cj x g.val = μ • g.val ∧ ∀ w, trF g (cj x w) = μ * trF g w := by
  refine ⟨by rw [conj_apply_eq_mul_mul_inv₂, ← mul_assoc, h, smul_mul_assoc, Units.mul_inv_cancel_right], fun w => ?_⟩
  have h1 : g⁻¹.val * x.val = μ • (x.val * g⁻¹.val) := by
    calc g⁻¹.val * x.val = g⁻¹.val * (x.val * g.val) * g⁻¹.val := by rw [mul_assoc, Units.mul_inv_cancel_right]
      _ = μ • (x.val * g⁻¹.val) := by rw [h, mul_smul_comm, smul_mul_assoc, Units.inv_mul_cancel_left]
  simp only [trF, LinearMap.comp_apply, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply, conj_apply_eq_mul_mul_inv₂]
  rw [← mul_assoc, h1, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_assoc, Matrix.trace_mul_comm,
    mul_assoc, mul_assoc, Units.inv_mul, mul_one]

theorem comm_pow {x y : GL (Fin p) K} {μ : K} (h : x.val * y.val = μ • (y.val * x.val)) (i : ℕ) :
    x.val * (y ^ i).val = μ ^ i • ((y ^ i).val * x.val) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Units.val_mul, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      pow_succ, mul_assoc]

theorem mat_top (hp : (p : K) ≠ 0) (x y : GL (Fin p) K) {ζ : K} (hxy : x.val * y.val = ζ • (y.val * x.val))
    (hne : ζ ≠ 1) (W : Submodule K (M K p)) (Wx : ∀ w ∈ W, cj x w ∈ W) (Wy : ∀ w ∈ W, cj y w ∈ W) (v : M K p)
    (hv : v ∈ W) (Lv : ∀ i j : ℕ, trF (y ^ i * x⁻¹ ^ j) v ≠ 0) : W = ⊤ := by
  have hdet : ζ ^ p = 1 := by
    have := congrArg Matrix.det hxy
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det y.val), Fintype.card_fin] at this
    have h0 : x.val.det * y.val.det ≠ 0 :=
      mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 y.isUnit).ne_zero
    exact (mul_eq_right₀ h0).1 this.symm
  have hζ : IsPrimitiveRoot ζ p := by
    simpa [orderOf_eq_prime hdet hne] using IsPrimitiveRoot.orderOf ζ
  have hyx : y.val * x⁻¹.val = ζ • (x⁻¹.val * y.val) := by
    calc y.val * x⁻¹.val = x⁻¹.val * (x.val * y.val) * x⁻¹.val := by rw [Units.inv_mul_cancel_left]
      _ = ζ • (x⁻¹.val * y.val) := by rw [hxy, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_right]
  let g : Fin p × Fin p → GL (Fin p) K := fun k => y ^ (k.1:ℕ) * x⁻¹ ^ (k.2:ℕ)
  have ex : ∀ k, x.val * (g k).val = ζ ^ (k.1:ℕ) • ((g k).val * x.val) := fun k => by
    have c : x.val * (x⁻¹ ^ (k.2:ℕ)).val = (x⁻¹ ^ (k.2:ℕ)).val * x.val := by
      have : Commute x (x⁻¹ ^ (k.2:ℕ)) := ((Commute.refl x).inv_right).pow_right _
      simpa only [Units.val_mul] using congrArg Units.val this.eq
    simp only [g, Units.val_mul]
    rw [← mul_assoc, comm_pow hxy, smul_mul_assoc, mul_assoc, c, mul_assoc]
  have ey : ∀ k, y.val * (g k).val = ζ ^ (k.2:ℕ) • ((g k).val * y.val) := fun k => by
    have c : y.val * (y ^ (k.1:ℕ)).val = (y ^ (k.1:ℕ)).val * y.val := by
      have : Commute y (y ^ (k.1:ℕ)) := (Commute.refl y).pow_right _
      simpa only [Units.val_mul] using congrArg Units.val this.eq
    simp only [g, Units.val_mul]
    rw [← mul_assoc, c, mul_assoc, comm_pow hyx, mul_smul_comm, mul_assoc]
  exact eig_top (by simp [Module.finrank_matrix]) hζ hp (cj x) (cj y) (fun k => (g k).val)
    (fun k => (g k).ne_zero) (fun k => (cj_eq_smul_and_trF_cj (ex k)).1) (fun k => (cj_eq_smul_and_trF_cj (ey k)).1) W Wx Wy v hv
    (fun k => trF (g k)) (fun k => (cj_eq_smul_and_trF_cj (ex k)).2) (fun k => (cj_eq_smul_and_trF_cj (ey k)).2) (fun k => Lv _ _)
end mat

theorem central_of_pow {R : Type} [CommRing R] {n : ℕ} (A X : Matrix (Fin n) (Fin n) R) (m : ℕ)
    (hm : IsUnit (m : R)) (hA : ∀ i j, (A - 1) i j ∈ Ring.jacobson R) (hc : Commute (A ^ m) X) :
    Commute A X := by
  classical
  obtain ⟨C, hC⟩ : ∃ C, C = A * X - X * A := ⟨_, rfl⟩
  let I : Ideal R := Ideal.span (Set.range fun q : Fin n × Fin n => C q.1 q.2)
  have key : ∀ k : ℕ, ∃ D : Matrix (Fin n) (Fin n) R, A ^ k * X - X * A ^ k = (k : R) • C + D ∧
      ∀ i j, D i j ∈ Ring.jacobson R • I := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp, fun i j => by simp⟩
    | succ k ih =>
      obtain ⟨D, hD, hm'⟩ := ih
      refine ⟨A ^ k * C - C + ((k : R) • (C * A - C) + D * A), ?_, fun i j => ?_⟩
      · calc A ^ (k+1) * X - X * A ^ (k+1) = A ^ k * C + (A ^ k * X - X * A ^ k) * A := by
              rw [hC, pow_succ]; noncomm_ring
          _ = _ := by
              rw [hD, add_mul, smul_mul_assoc, Nat.cast_succ, add_smul, one_smul, smul_sub]; abel
      · have hI : ∀ a b, C a b ∈ I := fun a b => Ideal.subset_span ⟨(a, b), rfl⟩
        have hk : ∀ a b, (A ^ k - 1) a b ∈ Ring.jacobson R := fun a b => by
          have h1 : (Ideal.Quotient.mk (Ring.jacobson R)).mapMatrix A = 1 := by
            ext a b
            have := Ideal.Quotient.eq_zero_iff_mem.2 (hA a b)
            by_cases e : a = b <;> simp_all [Matrix.one_apply, sub_eq_zero]
          have h2 : (Ideal.Quotient.mk (Ring.jacobson R)).mapMatrix (A ^ k - 1) = 0 := by
            rw [map_sub, map_pow, h1, one_pow, map_one, sub_self]
          exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using congrFun (congrFun h2 a) b)
        have hl : ∀ a b, (A ^ k * C - C) a b ∈ Ring.jacobson R • I := fun a b => by
          rw [show A ^ k * C - C = (A ^ k - 1) * C by noncomm_ring, Matrix.mul_apply]
          exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem_smul (hk a c) (hI c b)
        have hr : ∀ a b, (C * A - C) a b ∈ Ring.jacobson R • I := fun a b => by
          rw [show C * A - C = C * (A - 1) by noncomm_ring, Matrix.mul_apply]
          refine Submodule.sum_mem _ fun c _ => ?_
          rw [mul_comm]; exact Submodule.smul_mem_smul (hA c b) (hI a c)
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := D)]
        exact add_mem (hl i j) (add_mem (Ideal.mul_mem_left _ _ (hr i j))
          (Submodule.sum_mem _ fun c _ => Ideal.mul_mem_right _ _ (hm' i c)))
  obtain ⟨D, hD, hm'⟩ := key m
  rw [hc.eq, sub_self] at hD
  have hle : I ≤ Ring.jacobson R • I := Ideal.span_le.2 (by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    have e : (m : R) * C a b = - D a b := by
      have := congrFun (congrFun hD a) b
      simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    obtain ⟨u, hu⟩ := hm
    have : C a b = (↑u⁻¹ : R) * (-D a b) := by rw [← e, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    show C a b ∈ Ring.jacobson R • I
    rw [this]; exact Ideal.mul_mem_left _ _ (neg_mem (hm' a b)))
  have hb : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
    (Submodule.fg_span (Set.finite_range _)) hle (by rw [Ideal.jacobson_bot])
  refine sub_eq_zero.1 ?_
  ext a b
  have : C a b ∈ I := Ideal.subset_span ⟨(a, b), rfl⟩
  rw [hb] at this
  simpa [hC] using this

end ArtinGaloisProofs.InitialLiftForm
