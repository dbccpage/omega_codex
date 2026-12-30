import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside
import Gln.AnabelianGeometry.CoveringTowers.Exact.Classes.Twisted

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Classes

open Matrix

variable {U R K : Type} [Group U] [MonoidWithZero R] [Field K]

structure IsHomOn (H : Subgroup U) (φ : U → R) : Prop where
  one : φ 1 = 1
  mul : ∀ x ∈ H, ∀ y ∈ H, φ (x * y) = φ x * φ y
  zero : ∀ x ∉ H, φ x = 0

theorem isHomOn_extendByZero (Q : Subgroup U) {L : Subgroup U} (σ : L →* R) :
    IsHomOn (L.subgroupOf Q) (extendByZero Q σ) where
  one := (extendByZero_of_mem σ L.one_mem).trans σ.map_one
  mul x hx y hy := by
    rw [extendByZero_of_mem σ hx, extendByZero_of_mem σ hy, ← map_mul]
    exact extendByZero_of_mem σ (x := x * y) (L.mul_mem hx hy)
  zero _ := extendByZero_of_notMem σ

namespace IsHomOn

variable {H : Subgroup U} {φ : U → R} (hφ : IsHomOn H φ)
include hφ

theorem mul_left {x : U} (hx : x ∈ H) (y : U) : φ (x * y) = φ x * φ y := by
  by_cases hy : y ∈ H
  · exact hφ.mul x hx y hy
  · rw [hφ.zero y hy, mul_zero, hφ.zero _ (by rwa [H.mul_mem_cancel_left hx])]

theorem mul_right (x : U) {y : U} (hy : y ∈ H) : φ (x * y) = φ x * φ y := by
  by_cases hx : x ∈ H
  · exact hφ.mul x hx y hy
  · rw [hφ.zero x hx, zero_mul, hφ.zero _ (by rwa [H.mul_mem_cancel_right hy])]

theorem out_inv_mul {y : U ⧸ H} {x : U} (h : y ≠ x) : φ (y.out⁻¹ * x) = 0 :=
  hφ.zero _ (mt out_inv_mul_mem_iff.1 h)

end IsHomOn

theorem sum_out_mul {W : Subgroup U} [W.Normal] [Fintype (U ⧸ W)] {f : U → K}
    (hf : ∀ x, ∀ w ∈ W, f (x * w) = f x) (a b : U) :
    ∑ y : U ⧸ W, f (a * y.out * b) = ∑ y : U ⧸ W, f y.out := by
  refine Fintype.sum_equiv ((Equiv.mulLeft (a : U ⧸ W)).trans (.mulRight (b : U ⧸ W))) _ _ fun y => ?_
  simpa using hf ((a * y.out * b : U) : U ⧸ W).out _ (out_inv_mul_mem W (a * y.out * b))

theorem exists_eq_trace_of_eigenfunction [IsAlgClosed K] [CharZero K] [Fintype U] (t : U → K)
    (ht : ∀ z : U → K, (∀ x y, z (x * y) = z (y * x)) → ∃ c, ∀ x, ∑ u, z u * t (u * x) = c * t x) :
    ∃ (n : ℕ) (V : U →* Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin n) K), 0 < n ∧
      Submodule.span K (Set.range V) = ⊤ ∧ ∀ x, t x = (V x * B).trace := by
  classical
  obtain ⟨k, d, hd, ⟨F⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (MonoidAlgebra K U)
  let b := MonoidAlgebra.basis U K
  have hb (x : U) : b x = .single x 1 := by simp [b]
  let l : MonoidAlgebra K U →ₗ[K] K := b.constr K t
  have hl (x : U) : l (b x) = t x := b.constr_basis K t x
  have central (i : Fin k) : ∃ c, ∀ a, l (F.symm (Pi.single i (F a i))) = c * l a := by
    set z := F.symm (Pi.single i 1) with hz
    have h₁ (a) : z * a = F.symm (Pi.single i (F a i)) := F.injective (by simp [hz, ← Pi.single_mul_left])
    have h₂ (a) : a * z = F.symm (Pi.single i (F a i)) := F.injective (by simp [hz, ← Pi.single_mul_right])
    obtain ⟨c, hc⟩ := ht z.coeff fun x y => by
      simpa using congr(($((h₁ (.single x⁻¹ 1)).trans (h₂ _).symm)).coeff y).symm
    have : l ∘ₗ LinearMap.mulLeft K z = c • l := b.ext fun x => by
      change l (z * b x) = c * l (b x)
      conv_lhs => rw [← b.sum_repr z, Finset.sum_mul, map_sum]
      rw [hl, ← hc]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [smul_mul_assoc, map_smul, ← hl, hb, hb, hb, MonoidAlgebra.single_mul_single, mul_one]
      rfl
    exact ⟨c, fun a => h₁ a ▸ congr($this a)⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ a, l a = l (F.symm (Pi.single i (F a i))) := by
    by_cases! h : ∃ i m, l (F.symm (Pi.single i m)) ≠ 0
    · obtain ⟨i, m, hm⟩ := h
      obtain ⟨c, hc⟩ := central i
      have : c = 1 := by simpa [hm] using hc (F.symm (Pi.single i m))
      exact ⟨i, fun a => by rw [hc, this, one_mul]⟩
    · obtain ⟨i, -⟩ := Function.ne_iff.1 (F.injective.ne one_ne_zero)
      refine ⟨i, fun a => ?_⟩
      rw [h, ← F.symm_apply_apply a, ← Finset.univ_sum_single (F a)]
      simp [h]
  let π := (Pi.evalAlgHom K _ i).comp F.toAlgHom
  let l' := l ∘ₗ F.symm.toLinearMap ∘ₗ LinearMap.single K _ i
  refine ⟨d i, (π : MonoidAlgebra K U →* _).comp (MonoidAlgebra.of K U), .of fun r s => l' (.single s r 1),
    NeZero.pos _, ?_, fun x => ?_⟩
  · have := congrArg (Submodule.map π.toLinearMap) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      LinearMap.range_eq_top.2 ((Function.surjective_eval i).comp F.surjective)] at this
    simpa [Function.comp_def, hb] using this
  · rw [← hl, hi, hb]
    change l' (π (.single x 1)) = (π (.single x 1) * _).trace
    generalize π _ = A
    clear_value l'
    conv_lhs => rw [A.matrix_eq_sum_single]
    simp only [map_sum, trace, diag, mul_apply, of_apply, ← smul_eq_mul (α := K), ← map_smul, smul_single]
    simp

def inertia (φ : U → K) : Subgroup U where
  carrier := {s | ∀ x, φ (s * x) = φ (x * s)}
  one_mem' := by simp
  mul_mem' {a b} ha hb x := by rw [mul_assoc, ha, mul_assoc, hb, mul_assoc]
  inv_mem' {a} ha x := by simpa [mul_assoc] using (ha (a⁻¹ * x * a⁻¹)).symm

variable {W : Subgroup U} [hW : W.Normal] {α : MulAut U} {φ : U → K}

theorem exists_lang [Finite (U ⧸ W)] {S : Subgroup U} (hαW : ∀ x ∈ W, α x ∈ W) (hαS : ∀ x ∈ S, α x ∈ S)
    (hfree : ∀ s ∈ S, α s * s⁻¹ ∈ W → s ∈ W) {s : U} (hs : s ∈ S) :
    ∃ u ∈ S, s⁻¹ * (u * (α u)⁻¹) ∈ W := by
  let β := QuotientGroup.map W W α.toMonoidHom hαW
  have h := (Set.toFinite (QuotientGroup.mk '' S)).injOn_iff_bijOn_of_mapsTo (f := fun u => u * (β u)⁻¹)
    (by rintro _ ⟨u, hu, rfl⟩; exact ⟨_, S.mul_mem hu (inv_mem (hαS u hu)), rfl⟩)
  obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := (h.1 <| by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ (he : ((u * (α u)⁻¹ : U) : U ⧸ W) = (v * (α v)⁻¹ : U))
    refine QuotientGroup.eq.2 (hfree _ (S.mul_mem (inv_mem hu) hv) ?_)
    simpa [mul_assoc] using hW.conj_mem' _ (QuotientGroup.eq.1 he.symm) (α u)).surjOn ⟨s, hs, rfl⟩
  exact ⟨u, hu, QuotientGroup.eq.1 he.symm⟩

namespace IsHomOn

variable (hφ : IsHomOn W φ) (hα : ∀ x, φ (α x) = φ x)
include hφ

omit hW in
theorem mem_iff {x : U} : x ∈ W ↔ φ x ≠ 0 :=
  ⟨fun h => left_ne_zero_of_mul_eq_one (b := φ x⁻¹) (by rw [← hφ.mul_left h, mul_inv_cancel, hφ.one]),
    not_imp_comm.1 (hφ.zero x)⟩

include hα

omit hW in
theorem apply_mem (x : U) (h : x ∈ W) : α x ∈ W := by rwa [hφ.mem_iff, hα, ← hφ.mem_iff]

theorem sum_twisted [Fintype (U ⧸ W)] (x a b : U) :
    ∑ y : U ⧸ W, φ ((a * y.out * b)⁻¹ * x * α (a * y.out * b)) = twistedInduction W α φ x := by
  rw [twistedInduction, finsum_eq_sum_of_fintype]
  refine sum_out_mul (f := fun y => φ (y⁻¹ * x * α y)) (fun y w hw => ?_) a b
  rw [map_mul, ← mul_assoc, hφ.mul_right _ (hφ.apply_mem hα w hw), hα, mul_comm, ← hφ.mul_left hw]
  simp [mul_assoc]

variable (hfree : ∀ s ∈ inertia φ, α s * s⁻¹ ∈ W → s ∈ W)
include hfree

theorem exists_sum_eq_mul [Fintype (U ⧸ W)] {f : U → K} (hl : ∀ w ∈ W, ∀ x, f (w * x) = φ w * f x)
    (hr : ∀ w ∈ W, ∀ x, f (x * w) = f x * φ w) :
    ∃ c, ∀ x, ∑ y : U ⧸ W, f (y.out⁻¹ * x * α y.out) = c * twistedInduction W α φ x := by
  have expand (x : U) : f x = ∑ s : U ⧸ W, f s.out * φ (s.out⁻¹ * x) := by
    rw [Fintype.sum_eq_single (x : U ⧸ W) fun s hs => by rw [hφ.out_inv_mul hs, mul_zero],
      ← hr _ (out_inv_mul_mem W x), mul_inv_cancel_left]
  have term (s : U) : ∃ c, ∀ x,
      ∑ y : U ⧸ W, f s * φ (s⁻¹ * (y.out⁻¹ * x * α y.out)) = c * twistedInduction W α φ x := by
    by_cases h0 : f s = 0
    · exact ⟨0, by simp [h0]⟩
    have hs : s ∈ inertia φ := fun x => by
      by_cases hx : s * x ∈ W
      · refine mul_right_cancel₀ h0 ?_
        rw [← hl _ hx, mul_assoc, hr _ (hW.mem_comm hx), mul_comm]
      · rw [hφ.zero _ hx, hφ.zero _ (mt hW.mem_comm hx)]
    have hS (u : U) (hu : u ∈ inertia φ) : α u ∈ inertia φ :=
      α.surjective.forall.2 fun x => by simpa only [← map_mul, hα] using hu x
    obtain ⟨u, hu, hw⟩ := exists_lang (hφ.apply_mem hα) hS hfree hs
    refine ⟨f s * φ (s⁻¹ * (u * (α u)⁻¹)), fun x => ?_⟩
    rw [← hφ.sum_twisted hα x 1 u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, ← mul_assoc _ _ (α u), ← hS u hu, mul_assoc (f s), ← hφ.mul_left hw]
    simp [mul_assoc]
  choose c hc using term
  refine ⟨∑ s : U ⧸ W, c s.out, fun x => ?_⟩
  simp only [Finset.sum_mul, ← hc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => expand _

theorem exists_eq_trace [IsAlgClosed K] [CharZero K] (N : Subgroup U) [N.Normal] [N.FiniteIndex]
    (hN : ∀ x ∈ N, φ x = 1) :
    ∃ (n : ℕ) (V : U →* Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin n) K), 0 < n ∧ N ≤ V.ker ∧
      Submodule.span K (Set.range V) = ⊤ ∧ (∀ x, V (α x) * B = B * V x) ∧
        ∀ x, twistedInduction W α φ x = (V x * B).trace := by
  have hNW : N ≤ W := fun x hx => hφ.mem_iff.2 (by simp [hN x hx])
  have := Subgroup.finiteIndex_of_le hNW
  have := Fintype.ofFinite (U ⧸ W)
  have := Fintype.ofFinite (U ⧸ N)
  have hcongr {x y : U} (h : (x : U ⧸ N) = y) : φ x = φ y := by
    rw [QuotientGroup.eq] at h
    rw [← mul_inv_cancel_left x y, hφ.mul_right _ (hNW h), hN _ h, mul_one]
  have tcongr {x y : U} (h : (x : U ⧸ N) = y) : twistedInduction W α φ x = twistedInduction W α φ y :=
    finsum_congr fun _ => hcongr (by simp [h])
  obtain ⟨n, V, B, hn, hV, ht⟩ := exists_eq_trace_of_eigenfunction
    (fun x : U ⧸ N => twistedInduction W α φ x.out) fun z hz => by
      have central (a b : U) : ∑ u, z u * φ (u.out * (a * b)) = ∑ u, z u * φ (a * (u.out * b)) :=
        Fintype.sum_equiv (MulAut.conj (a : U ⧸ N)⁻¹).toEquiv _ _ fun u => congrArg₂ _
          (by simpa [mul_assoc] using hz (u * a) (a : U ⧸ N)⁻¹) (hcongr (by simp [mul_assoc]))
      obtain ⟨c, hc⟩ := hφ.exists_sum_eq_mul hα hfree (f := fun x => ∑ u, z u * φ (u.out * x))
        (fun w hw x => by rw [central]; simp only [hφ.mul_left hw, Finset.mul_sum, mul_left_comm])
        (fun w hw x => by simp only [← mul_assoc, hφ.mul_right _ hw, Finset.sum_mul])
      refine ⟨c, fun x => ?_⟩
      rw [← hc]
      simp only [twistedInduction, finsum_eq_sum_of_fintype, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_assoc, central]
      exact Finset.sum_congr rfl fun u _ => congrArg _ (hcongr (by simp [mul_assoc]))
  have ht' (x : U) : twistedInduction W α φ x = (V x * B).trace := (tcongr (by simp)).trans (ht x)
  have hV' : Submodule.span K (Set.range (V.comp (QuotientGroup.mk' N))) = ⊤ := by
    rwa [MonoidHom.coe_comp, (QuotientGroup.mk'_surjective N).range_comp]
  refine ⟨n, V.comp (QuotientGroup.mk' N), B, hn, fun x hx => ?_, hV', fun x => ?_, ht'⟩
  · simp [(QuotientGroup.eq_one_iff x).2 hx]
  refine Burnside.eq_of_trace_mul_eq hV' fun y => ?_
  rw [trace_mul_cycle, mul_assoc B, trace_mul_comm B, ← map_mul, ← map_mul]
  refine (ht' _).symm.trans (.trans ?_ (ht' _))
  rw [← hφ.sum_twisted hα _ 1 1, ← hφ.sum_twisted hα _ x 1]
  simp [mul_assoc]

end IsHomOn

end MainClauses.AnabelianReciprocity.Tower.Exact.Classes
