import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Adjoint

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open Matrix TrivSqZeroExt

variable {ι L H : Type} [Fintype ι] [DecidableEq ι] [Field L] [Group H] {D : L →+ L}
  (hD : ∀ a b, D (a * b) = a * D b + b * D a)

private def dualHom : L →+* DualNumber L where
  toFun a := inl a + inr (D a)
  map_one' := by simp [show D 1 = 0 by simpa using hD 1 1]
  map_mul' a b := by ext <;> simp [hD, mul_comm]
  map_zero' := by simp
  map_add' a b := by ext <;> simp

include hD

omit [DecidableEq ι] in
private theorem map_mul_derivation (x y : Matrix ι ι L) : (x * y).map D = x.map D * y + x * y.map D := by
  ext i j
  simp [mul_apply, hD, Finset.sum_add_distrib, add_comm, mul_comm]

private theorem trace_map_mul_eq_zero {x y : Matrix ι ι L} (h : x * y = 1) (hy : y.det = 1) :
    (x.map D * y).trace = 0 := by
  have hx : x.det = 1 := by simpa [hy] using congrArg det h
  let i := (algebraMap L (DualNumber L)).mapMatrix (m := ι)
  have h₁ : (dualHom hD).mapMatrix x = i x + (DualNumber.eps : DualNumber L) • i (x.map D) := by
    ext <;> simp [i, dualHom, algebraMap_eq_inl]
  have h₂ : ((dualHom hD).mapMatrix x * i y).det = 1 := by
    rw [det_mul, ← RingHom.map_det, ← RingHom.map_det, hx, hy, map_one, map_one, one_mul]
  rw [h₁, add_mul, smul_mul_assoc, ← map_mul, ← map_mul, h, map_one, det_one_add_smul, sq,
    DualNumber.eps_mul_eps, mul_zero, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace] at h₂
  simpa [algebraMap_eq_inl] using congrArg snd h₂

theorem exists_map_eq_commutator {r : H →* Matrix ι ι L} (h : Submodule.span L (Set.range r) = ⊤)
    (h0 : ∀ e, D (r e).trace = 0) : ∃ z, ∀ e, (r e).map D = z * r e - r e * z := by
  let r' : H →* Matrix ι ι (DualNumber L) := (dualHom hD).mapMatrix.toMonoidHom.comp r
  have hs := Burnside.span_map_eq_top (algebraMap L (DualNumber L)) h
  obtain ⟨u, hu⟩ := Burnside.exists_conj_of_trace_eq (baseChange (DualNumber L) r) r' hs fun e => by
    change ((r e).map (dualHom hD)).trace = _
    rw [baseChange_apply, ← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace]
    simp [dualHom, h0, algebraMap_eq_inl]
  let f := dualNumberEquiv (R := L) (n := ι)
  have hf (e : H) : (inl (r e) + inr ((r e).map D)) * f u = f u * inl (r e) := by
    have := congrArg f (u.eq_mul_inv_iff_mul_eq.1 (hu e))
    rwa [map_mul, map_mul] at this
  have h₁ : (f u).fst * (f ↑u⁻¹).fst = 1 := by rw [← fst_mul, ← map_mul, u.mul_inv, map_one, fst_one]
  refine ⟨(f u).snd * (f ↑u⁻¹).fst, fun e => ?_⟩
  have h₂ := mul_eq_one_comm.1 h₁
  have h₃ : r e * (f u).fst = (f u).fst * r e := by simpa using congrArg fst (hf e)
  have h₄ : r e * (f u).snd + (r e).map D * (f u).fst = (f u).snd * r e := by
    simpa using congrArg snd (hf e)
  have h₅ : r e * (f ↑u⁻¹).fst = (f ↑u⁻¹).fst * r e := Commute.units_inv_right (u := ⟨_, _, h₁, h₂⟩) h₃
  rw [mul_assoc, ← h₅, ← mul_assoc, ← h₄, add_mul, mul_assoc, mul_assoc, h₁, mul_one, add_sub_cancel_left]

theorem exists_invariant_connection {V : Type} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {r : H →* Module.End L V} (h : Submodule.span L (Set.range r) = ⊤)
    (h0 : ∀ e, D (LinearMap.trace L V (r e)) = 0) :
    ∃ δ : V →+ V, (∀ (a : L) v, δ (a • v) = a • δ v + D a • v) ∧ ∀ e v, δ (r e v) = r e (δ v) := by
  let b := Module.finBasis L V
  let r' := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp r
  obtain ⟨z, hz⟩ := exists_map_eq_commutator hD (r := r')
    ((Burnside.span_linearEquiv_eq_top_iff (LinearMap.toMatrix b b) r).2 h)
    fun e => (congrArg D (LinearMap.trace_eq_matrix_trace L b _)).symm.trans (h0 e)
  have hr (e : H) (v : V) : b.equivFun (r e v) = r' e *ᵥ b.equivFun v :=
    (LinearMap.toMatrix_mulVec_repr b b _ v).symm
  generalize b.equivFun = c at hr
  refine ⟨.mk' (fun v => c.symm (D.compLeft _ (c v) - z *ᵥ c v)) fun v w => ?_,
    fun a v => c.injective ?_, fun e v => c.injective ?_⟩
  · simp only [map_add, mulVec_add, map_sub]
    abel
  · ext i
    simp [mulVec_smul, hD]
    ring
  · have : D.compLeft _ (r' e *ᵥ c v) = r' e *ᵥ D.compLeft _ (c v) + (r' e).map D *ᵥ c v := by
      ext i
      simp [mulVec, dotProduct, hD, Finset.sum_add_distrib, mul_comm]
    simp only [AddMonoidHom.mk'_apply, hr, c.apply_symm_apply, this, hz, sub_mulVec, mulVec_sub,
      mulVec_mulVec]
    abel

omit hD in
theorem derivation_trace_eq_zero (hι : (Fintype.card ι : L) ≠ 0) {σ : H →* Matrix ι ι L}
    (h : Submodule.span L (Set.range (adjoint σ)) = ⊤) {D : L →+ L}
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) (h0 : ∀ e, D ((σ e).trace * (σ e⁻¹).trace) = 0) {e : H}
    (he : (σ e).det = 1) : D (σ e).trace = 0 := by
  have hD₁ : D 1 = 0 := by simpa using hD 1 1
  obtain ⟨δ, hδ, hδe⟩ := exists_invariant_connection hD h fun e => by
    rw [trace_adjoint hι, map_sub, h0, hD₁, sub_zero]
  obtain ⟨Z, hZ⟩ : ∃ Z : Module.End L (traceless ι L), ∀ y, (Z y).1 = y.1.map D - δ y := by
    have (y : traceless ι L) : y.1.map D - δ y ∈ traceless ι L :=
      sub_mem (by rw [mem_traceless, ← AddMonoidHom.map_trace, mem_traceless.1 y.2, map_zero]) (δ y).2
    refine ⟨⟨⟨fun y => ⟨_, this y⟩, fun x y => ?_⟩, fun a y => ?_⟩, fun _ => rfl⟩
    · ext
      simp [add_sub_add_comm]
    · ext
      simp [hδ, hD]
      ring
  have h₁ : σ e⁻¹ * σ e = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h₂ := mul_eq_one_comm.1 h₁
  have hc : adjoint σ e * sandwich hι 1 (σ e) = sandwich hι 1 (σ e) * adjoint σ e :=
    LinearMap.ext fun y => Subtype.ext <| by
      simp [sandwich_apply, coe_tracelessProjection, mul_sub, sub_mul, mul_assoc, h₁, h₂,
        trace_mul_comm y.1]
  have hs : sandwich hι ((σ e).map D) 1 + sandwich hι (σ e) ((σ e⁻¹).map D * σ e) =
      sandwich hι 1 (σ e) * (Z * adjoint σ e - adjoint σ e * Z) := LinearMap.ext fun y => by
    simp only [LinearMap.add_apply, Module.End.mul_apply, sandwich_apply, ← map_add]
    congr 1
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_sub, hZ, hδe, coe_adjoint,
      map_mul_derivation hD]
    noncomm_ring [h₁]
  have h₃ : σ e * ((σ e⁻¹).map D * σ e) = -(σ e).map D := by
    have : (1 : Matrix ι ι L).map D = 0 := by simpa using map_mul_derivation hD (1 : Matrix ι ι L) 1
    rw [← h₁, map_mul_derivation hD, add_eq_zero_iff_eq_neg] at this
    rw [this, mul_neg, ← mul_assoc, h₂, one_mul]
  have ht := congrArg (LinearMap.trace L _) hs
  rw [mul_sub, map_sub, ← mul_assoc, LinearMap.trace_mul_cycle, ← mul_assoc, hc, sub_self, map_add,
    trace_sandwich, trace_sandwich, h₃, trace_map_mul_eq_zero hD h₁ he] at ht
  simpa [hι, AddMonoidHom.map_trace] using ht

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
