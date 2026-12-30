import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Germs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Large
open Matrix ProP.Count

variable {J k : Type} [Field k] {r : ℕ}

def adjoint : Mat r k →* Module.End k (Mat r k) where
  toFun u := LinearMap.mulLeftRight k (u, u⁻¹)
  map_one' := LinearMap.ext fun X => by simp
  map_mul' u v := LinearMap.ext fun X => (Germs.adjoint_mul u v X).symm

theorem adjoint_apply (u X : Mat r k) : adjoint u X = u * X * u⁻¹ := rfl

theorem adjoint_one {u : Mat r k} (hu : IsUnit u) : adjoint u 1 = 1 := by
  have := hu.invertible
  simp [adjoint_apply]

def bracket : Mat r k →ₗ[k] Module.End k (Mat r k) :=
  LinearMap.mul k (Mat r k) - (LinearMap.mul k (Mat r k)).flip

theorem bracket_apply (Z X : Mat r k) : bracket Z X = Z * X - X * Z := rfl

def rankOne : Mat r k →ₗ[k] Mat r k →ₗ[k] Module.End k (Mat r k) :=
  (LinearMap.smulRightₗ ∘ₗ (LinearMap.mul k (Mat r k)).compr₂ (traceLinearMap (Fin r) k k)).flip

theorem rankOne_apply (v w X : Mat r k) : rankOne v w X = (w * X).trace • v := rfl

def traceless : Module.End k (Mat r k) := 1 - (r : k)⁻¹ • rankOne 1 1

theorem traceless_apply (X : Mat r k) : traceless X = X - ((r : k)⁻¹ * X.trace) • 1 := by
  simp [traceless, rankOne_apply, mul_smul]

theorem traceless_eq_self {X : Mat r k} (h : X.trace = 0) : traceless X = X := by
  simp [traceless_apply, h]

@[simp] theorem trace_traceless [CharZero k] (X : Mat r k) : (traceless X).trace = 0 := by
  obtain rfl | hr := eq_or_ne r 0
  · simp
  · simp [traceless_apply, mul_right_comm _ X.trace, hr]

theorem trace_traceless_mul (w X : Mat r k) : (traceless w * X).trace = (w * traceless X).trace := by
  simp [traceless_apply, sub_mul, mul_sub, mul_right_comm]

theorem bracket_traceless (X : Mat r k) : bracket (traceless X) = bracket X :=
  LinearMap.ext fun Y => by simp [traceless_apply, bracket_apply]

theorem traceless_adjoint {u : Mat r k} (hu : IsUnit u) (X : Mat r k) :
    traceless (adjoint u X) = adjoint u (traceless X) := by
  rw [traceless_apply, traceless_apply, map_sub, map_smul, adjoint_one hu, adjoint_apply, trace_conj hu]

theorem sum_smul_single (X : Mat r k) : ∑ a : Fin r × Fin r, X a.1 a.2 • single a.1 a.2 1 = X := by
  simpa [Fintype.sum_prod_type] using (matrix_eq_sum_single X).symm

theorem sum_rankOne (f : Module.End k (Mat r k)) :
    ∑ a : Fin r × Fin r, rankOne (f (single a.1 a.2 1)) (traceless (single a.2 a.1 1)) = f * traceless := by
  refine LinearMap.ext fun X => ?_
  simp only [LinearMap.sum_apply, rankOne_apply, trace_traceless_mul, trace_single_mul, one_smul,
    ← f.map_smul, ← map_sum, sum_smul_single, Module.End.mul_apply]

theorem bracket_single_sq {a b : Fin r} (h : a ≠ b) :
    bracket (single a b (1 : k)) * bracket (single a b 1) = (-2 : k) • rankOne (single a b 1) (single a b 1) := by
  refine LinearMap.ext fun X => ?_
  have square : single a b (1 : k) * single a b 1 = 0 := single_mul_single_of_ne _ _ _ _ h.symm _
  have middle : single a b 1 * X * single a b 1 = X b a • single a b (1 : k) := by simp
  simp only [Module.End.mul_apply, bracket_apply, mul_sub, sub_mul, ← mul_assoc, mul_assoc X, square, middle,
    LinearMap.smul_apply, rankOne_apply, trace_single_mul, one_smul, zero_mul]
  rw [mul_zero]
  module

theorem rankOne_bracket (v w Z : Mat r k) : rankOne v (bracket Z w) = rankOne v w * bracket (-Z) := by
  refine LinearMap.ext fun X => ?_
  simp only [Module.End.mul_apply, rankOne_apply, bracket_apply]
  simp [sub_mul, mul_sub, mul_assoc, trace_mul_comm Z, neg_add_eq_sub]

theorem mul_rankOne (f : Module.End k (Mat r k)) (v w : Mat r k) : f * rankOne v w = rankOne (f v) w :=
  LinearMap.ext fun _ => f.map_smul ..

theorem traceless_eq_zero_iff [CharZero k] {X : Mat r k} : traceless X = 0 ↔ ∀ Y, Commute X Y := by
  refine ⟨fun h Y => sub_eq_zero.1 ?_, fun h => ?_⟩
  · rw [← bracket_apply, ← bracket_traceless, h]
    simp
  · obtain ⟨c, rfl⟩ := mem_range_scalar_of_commute_single (M := X) fun _ _ _ => (h _).symm
    ext a b
    simp [traceless_apply, a.pos.ne', diagonal_apply, one_apply]

theorem mem_of_single_mem [CharZero k] {U : Submodule k (Mat r k)} (ideal : ∀ Z, ∀ X ∈ U, bracket Z X ∈ U)
    {a b : Fin r} (hab : a ≠ b) (h : single a b 1 ∈ U) {X : Mat r k} (hX : X.trace = 0) : X ∈ U := by
  have column {a b c : Fin r} (h : single a b 1 ∈ U) (hc : c ≠ b) : single c b 1 ∈ U := by
    simpa [bracket_apply, hc.symm] using ideal (single c a 1) _ h
  have row {a b c : Fin r} (h : single a b 1 ∈ U) (hc : a ≠ c) : single a c 1 ∈ U := by
    simpa [bracket_apply, hc.symm] using ideal (single b c 1) _ h
  have swap : single b a 1 ∈ U := by
    have := ideal (single b a 1) _ (ideal (single b a 1) _ h)
    rw [← Module.End.mul_apply, bracket_single_sq hab.symm, LinearMap.smul_apply,
      U.smul_mem_iff (by norm_num)] at this
    simpa [rankOne_apply] using this
  have off {c d : Fin r} (hcd : c ≠ d) : single c d 1 ∈ U := by
    obtain rfl | hc := eq_or_ne c b
    exacts [row swap hcd, row (column h hc) hcd]
  have all (c d : Fin r) : U.mkQ (single c d 1) = if c = d then U.mkQ (single a a 1) else 0 := by
    split_ifs with hcd
    · obtain rfl | hc := eq_or_ne a c
      · rw [hcd]
      · simpa [← hcd, bracket_apply, Submodule.Quotient.eq] using ideal (single c a 1) _ (off hc)
    · simpa using off hcd
  generalize U.mkQ (single a a 1) = y at all
  have : U.mkQ X = X.trace • y := by
    conv_lhs => rw [← sum_smul_single X]
    simp only [map_sum, map_smul, all]
    simp [Fintype.sum_prod_type, trace, Finset.sum_smul]
  simpa [hX] using this

def envelope (T : Set (J → Mat r k)) : Subalgebra k (J → Module.End k (Mat r k)) :=
  Algebra.adjoin k (adjoint.compLeft J '' T)

def tangent (T : Set (J → Mat r k)) : Submodule k (J → Mat r k) :=
  (envelope T).toSubmodule.comap (bracket.compLeft J)

variable {T T' : Set (J → Mat r k)} {X u : J → Mat r k} {i : J}

theorem adjoint_mem_envelope (h : u ∈ T) : (fun i => adjoint (u i)) ∈ envelope T :=
  Algebra.subset_adjoin ⟨u, h, rfl⟩

theorem envelope_le {A : Subalgebra k (J → Module.End k (Mat r k))}
    (h : ∀ u ∈ T, (fun i => adjoint (u i)) ∈ A) : envelope T ≤ A :=
  Algebra.adjoin_le (Set.image_subset_iff.2 h)

theorem envelope_range {G : Type} [Monoid G] (ρ : G →* J → Mat r k) :
    (envelope (Set.range ρ)).toSubmodule = .span k (Set.range fun σ i => adjoint (ρ σ i)) := by
  rw [envelope, Algebra.adjoin_eq_span, ← Set.range_comp]
  rw [← MonoidHom.coe_comp, ← MonoidHom.coe_mrange, Submonoid.closure_eq]
  rfl

theorem mem_tangent : X ∈ tangent T ↔ (fun i => bracket (X i)) ∈ envelope T := .rfl

theorem map_mem_tangent {k' : Type} [Field k'] {T' : Set (J → Mat r k')} (θ : k → k')
    (Φ : J → Mat r k ≃+* Mat r k') (smul : ∀ i (c : k) Y, Φ i (c • Y) = θ c • Φ i Y)
    (maps : ∀ u ∈ T, (fun i => Φ i (u i)) ∈ T') (h : X ∈ tangent T) : (fun i => Φ i (X i)) ∈ tangent T' := by
  have inv (i) (u : Mat r k) : Φ i u⁻¹ = (Φ i u)⁻¹ := by
    by_cases hu : IsUnit u
    · have := hu.invertible
      exact (inv_eq_left_inv (by simp [← map_mul])).symm
    · simp [nonsing_inv_eq_ringInverse, hu]
  have key (a) (ha : a ∈ envelope T) : ∃ a' ∈ envelope T', ∀ i Y, a' i (Φ i Y) = Φ i (a i Y) := by
    induction ha using Algebra.adjoin_induction with
    | mem _ hu =>
      obtain ⟨u, hu, rfl⟩ := hu
      exact ⟨_, adjoint_mem_envelope (maps u hu), by simp [adjoint_apply, inv]⟩
    | algebraMap c => exact ⟨_, algebraMap_mem _ (θ c), by simp [smul]⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := And.intro ha hb
      exact ⟨_, add_mem ha hb, by simp [ea, eb]⟩
    | mul _ _ _ _ ha hb =>
      obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := And.intro ha hb
      exact ⟨_, mul_mem ha hb, by simp [ea, eb]⟩
  obtain ⟨a, ha, ea⟩ := key _ (mem_tangent.1 h)
  rw [mem_tangent]
  convert ha with i
  exact LinearMap.ext ((Φ i).surjective.forall.2 fun Y => by simp [ea, bracket_apply])

def inner {u : Mat r k} (hu : IsUnit u) : Mat r k ≃+* Mat r k where
  __ := Germs.adjoint hu
  map_mul' X Y := by have := hu.invertible; simp [mul_assoc]

theorem adjoint_mem_tangent (hu : IsUnit u) (normal : ∀ n ∈ T, ∃ n' ∈ T, u * n = n' * u)
    (h : X ∈ tangent T) : (fun i => adjoint (u i) (X i)) ∈ tangent T := by
  refine map_mem_tangent id (fun i => inner (hu.apply i)) (fun i => (adjoint (u i)).map_smul) (fun n hn => ?_) h
  obtain ⟨n', hn', e⟩ := normal n hn
  convert hn' with i
  have := (hu.apply i).invertible
  exact (mul_inv_eq_iff_eq_mul_of_invertible ..).2 (congrFun e i)

variable [DecidableEq J]

def IsLargeAt (T : Set (J → Mat r k)) (i : J) : Prop := ∀ Z, Pi.single i Z ∈ tangent T

theorem single_mem_tangent {Z : Mat r k} : Pi.single i Z ∈ tangent T ↔ Pi.single i (bracket Z) ∈ envelope T := by
  rw [mem_tangent, Pi.single_op (fun _ => bracket) fun _ => map_zero _]

theorem IsLargeAt.mono (h : IsLargeAt T i) (le : envelope T ≤ envelope T') : IsLargeAt T' i :=
  fun Z => le (h Z)

theorem IsLargeAt.map {k' : Type} [Field k'] {T' : Set (J → Mat r k')} (h : IsLargeAt T i) (θ : k → k')
    (Φ : J → Mat r k ≃+* Mat r k') (smul : ∀ i (c : k) Y, Φ i (c • Y) = θ c • Φ i Y)
    (maps : ∀ u ∈ T, (fun i => Φ i (u i)) ∈ T') : IsLargeAt T' i :=
  (Φ i).surjective.forall.2 fun Z => by
    rw [Pi.single_op (fun i => Φ i) fun _ => map_zero _]
    exact map_mem_tangent θ Φ smul maps (h Z)

variable [CharZero k]

theorem isLargeAt_of_traceless (h : ∀ Z : Mat r k, Z.trace = 0 → Pi.single i Z ∈ tangent T) : IsLargeAt T i :=
  fun Z => by simpa only [single_mem_tangent, bracket_traceless] using h _ (trace_traceless Z)

variable [Nontrivial (Fin r)]

theorem rankOne_mem_of_bracket_mem (A : Submodule k (Module.End k (Mat r k))) (mul : ∀ f ∈ A, ∀ f' ∈ A, f * f' ∈ A)
    (mem : ∀ Z, bracket Z ∈ A) {v w : Mat r k} (hv : v.trace = 0) (hw : w.trace = 0) : rankOne v w ∈ A := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Fin r)
  have left := mem_of_single_mem (U := A.comap (rankOne.flip (single a b 1))) (a := a) (b := b) (X := v)
  have right := mem_of_single_mem (U := A.comap (rankOne v)) (a := a) (b := b) (X := w)
  simp only [Submodule.mem_comap, LinearMap.flip_apply] at left right
  refine right (fun Z w hw => ?_) hab (left (fun Z v hv => ?_) hab ?_ hv) hw
  · rw [rankOne_bracket]
    exact mul _ hw _ (mem _)
  · rw [← mul_rankOne]
    exact mul _ (mem Z) _ hv
  · rw [← A.smul_mem_iff (by norm_num : (-2 : k) ≠ 0), ← bracket_single_sq hab]
    exact mul _ (mem _) _ (mem _)

theorem IsLargeAt.rankOne_mem (h : IsLargeAt T i) {v w : Mat r k} (hv : v.trace = 0) (hw : w.trace = 0) :
    Pi.single i (rankOne v w) ∈ envelope T := by
  have := rankOne_mem_of_bracket_mem (v := v) (w := w)
    ((envelope T).toSubmodule.comap (LinearMap.single k (fun _ : J => Module.End k (Mat r k)) i))
  simp only [Submodule.mem_comap, LinearMap.single_apply, Subalgebra.mem_toSubmodule, Pi.single_mul] at this
  exact this (fun _ hf _ hf' => mul_mem hf hf') (fun Z => single_mem_tangent.1 (h Z)) hv hw

theorem adjoint_mem_of_isLargeAt [Fintype J] (h : ∀ i, IsLargeAt T i) (hu : IsUnit u) :
    (fun i => adjoint (u i)) ∈ envelope T := by
  have each (i) : Pi.single i (adjoint (u i) - 1) ∈ envelope T := by
    have : adjoint (u i) - 1 = (adjoint (u i) - 1) * traceless :=
      LinearMap.ext fun X => by simp [traceless_apply, adjoint_one (hu.apply i)]
    rw [this, ← sum_rankOne, ← LinearMap.single_apply k, map_sum]
    exact sum_mem fun a _ => (h i).rankOne_mem (by simp [adjoint_apply, trace_conj (hu.apply i)]) (by simp)
  convert add_mem (sum_mem fun i (_ : i ∈ Finset.univ) => each i) (one_mem _) with i
  simp

theorem IsLargeAt.of_normal (h : IsLargeAt T' i) (unit : ∀ u ∈ T', IsUnit u)
    (normal : ∀ u ∈ T', ∀ n ∈ T, ∃ n' ∈ T, u * n = n' * u) (hX : X ∈ tangent T) (hi : traceless (X i) ≠ 0) :
    IsLargeAt T i := by
  have stable (a) (ha : a ∈ envelope T') : ∀ X ∈ tangent T, (fun i => a i (X i)) ∈ tangent T := by
    induction ha using Algebra.adjoin_induction with
    | mem _ hu =>
      obtain ⟨u, hu, rfl⟩ := hu
      exact fun X => adjoint_mem_tangent (unit u hu) (normal u hu)
    | algebraMap c => exact fun X => (tangent T).smul_mem c
    | add _ _ _ _ ha hb => exact fun X hX => add_mem (ha X hX) (hb X hX)
    | mul _ _ _ _ ha hb => exact fun X hX => ha _ (hb X hX)
  obtain ⟨w, hw⟩ : ∃ w, (traceless w * X i).trace ≠ 0 := by
    simpa [trace_traceless_mul] using mt ext_iff_trace_mul_left.2 hi
  refine isLargeAt_of_traceless fun Z hZ => ((tangent T).smul_mem_iff hw).1 ?_
  convert stable _ (h.rankOne_mem hZ (trace_traceless w)) X hX with j
  by_cases hj : j = i <;> simp [hj, rankOne_apply]

end MainClauses.AnabelianReciprocity.ProP.Index.Large
