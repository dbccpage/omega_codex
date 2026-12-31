import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Matrix
open scoped Classical
section
variable {C U M : Type} [Field C] [Group U] [AddCommGroup M] [Module C M] (H : Subgroup U) [Fintype (U ⧸ H)] (ρ : U →* Module.End C M)
omit [Module C M] in
theorem sum_quotient_out_comp_surjective {G : U → M} (g : ∀ s, ∀ h ∈ H, G (s * h) = G s) {e : U → U} (s : e.Surjective) (k : ∀ a b, a⁻¹ * b ∈ H → (e a)⁻¹ * e b ∈ H) : ∑ q : U ⧸ H, G (e q.out) = ∑ q : U ⧸ H, G q.out := by
  have b : Function.Surjective fun q : U ⧸ H => (e q.out : U ⧸ H) := fun q => by
    obtain ⟨a, m⟩ := s q.out
    exact ⟨a, (QuotientGroup.eq.2 (k _ _ (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))).trans (m ▸ QuotientGroup.out_eq' q)⟩
  rw [← (Finite.surjective_iff_bijective.1 b).sum_comp fun q => G q.out]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨h, m⟩ := QuotientGroup.mk_out_eq_mul H (e q.out)
  rw [m, g _ _ h.2]
def crT : (U → M) →ₗ[C] U → M := LinearMap.pi fun x => (Fintype.card (U ⧸ H) : C)⁻¹ • ∑ q : U ⧸ H, (ρ q.out).comp (LinearMap.proj (R := C) (φ := fun _ : U => M) (q.out⁻¹ * x) - LinearMap.proj (R := C) (φ := fun _ : U => M) q.out⁻¹)
theorem cosetMean_apply (β : U → M) (x : U) : crT H ρ β x = (Fintype.card (U ⧸ H) : C)⁻¹ • ∑ q : U ⧸ H, ρ q.out (β (q.out⁻¹ * x) - β q.out⁻¹) := by simp [crT]
theorem rep_apply_apply_eq_mul (x y : U) (a : M) : ρ x (ρ y a) = ρ (x * y) a := by rw [map_mul]; rfl
variable {H ρ} {β : U → M}
omit [Fintype (U ⧸ H)] in
theorem coset_term_mul_mem_eq (h : ∀ u ∈ H, ∃ a, ∀ x, β (u * x) = a + ρ u (β x)) (x s : U) : ∀ u ∈ H, ρ (s * u) (β ((s * u)⁻¹ * x) - β (s * u)⁻¹) = ρ s (β (s⁻¹ * x) - β s⁻¹) := fun u m => by
  obtain ⟨a, k⟩ := h _ (inv_mem m)
  rw [_root_.mul_inv_rev, mul_assoc, k, k, add_sub_add_left_eq_sub, ← map_sub, rep_apply_apply_eq_mul, mul_inv_cancel_right]
theorem cosetMean_mul (h : ∀ u ∈ H, ∃ a, ∀ x, β (u * x) = a + ρ u (β x)) (x y : U) : crT H ρ β (x * y) = crT H ρ β x + ρ x (crT H ρ β y) := by
  rw [cosetMean_apply, cosetMean_apply, cosetMean_apply, ← sum_quotient_out_comp_surjective H (G := fun s => ρ s (β (s⁻¹ * y) - β s⁻¹)) (coset_term_mul_mem_eq h y) (mul_left_surjective x⁻¹) (by simp [mul_assoc]), map_smul, map_sum, ← smul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
  rw [rep_apply_apply_eq_mul, mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv, mul_assoc, ← map_add, sub_add_sub_cancel']
theorem cosetMean_eq_coboundary (h : ∀ u ∈ H, ∀ x, β (u * x) = ρ u (β x)) : ∃ a, ∀ x, crT H ρ β x = ρ x a - a := by
  refine ⟨(Fintype.card (U ⧸ H) : C)⁻¹ • ∑ q : U ⧸ H, ρ q.out (β q.out⁻¹), fun x => ?_⟩
  have := sum_quotient_out_comp_surjective H (G := fun s => ρ s (β s⁻¹)) (fun s u m => by rw [_root_.mul_inv_rev, h _ (inv_mem m), rep_apply_apply_eq_mul, mul_inv_cancel_right]) (mul_left_surjective x⁻¹) (by simp [mul_assoc])
  rw [cosetMean_apply, map_smul, ← smul_sub]
  nth_rw 1 [← this]
  simp only [map_sum, map_sub, Finset.sum_sub_distrib, rep_apply_apply_eq_mul, mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv]
theorem cosetMean_eq_self_of_cocycle [CharZero C] (h : ∀ u x, β (u * x) = β u + ρ u (β x)) : crT H ρ β = β := funext fun x => by
  simp only [cosetMean_apply, h, add_sub_cancel_left, rep_apply_apply_eq_mul, mul_inv_cancel, map_one, Module.End.one_apply, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul C, inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
theorem cosetMean_comp_mulEquiv (h : ∀ u ∈ H, ∃ a, ∀ x, β (u * x) = a + ρ u (β x)) (k : U ≃* U) (m : ∀ u ∈ H, k u ∈ H) (e : ∀ x, ρ (k x) = ρ x) : crT H ρ β ∘ k = crT H ρ (β ∘ k) := funext fun x => by
  rw [Function.comp, cosetMean_apply, cosetMean_apply, ← sum_quotient_out_comp_surjective H (G := fun s => ρ s (β (s⁻¹ * k x) - β s⁻¹)) (coset_term_mul_mem_eq h _) k.surjective fun a b c => by simpa using m _ c]
  simp [e]
end
theorem continuous_and_cocycle_of_mem_Zr {A U S : Type} [CommRing A] [Fintype S] [Group U] [TopologicalSpace U] [TopologicalSpace A] [IsTopologicalRing A] {ρ : U → Matrix S S A} {b} (h : b ∈ MatrixCocycles₃ ρ) :
    Continuous b ∧ ∀ x y, b (x * y) = b x + ρ x *ᵥ b y := by
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_const, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun u v => by simp only [Pi.add_apply, a.2, b.2, mulVec_add]; abel⟩
  | smul r _ _ a => exact ⟨a.1.const_smul r, fun u v => by simp only [Pi.smul_apply, a.2, mulVec_smul, smul_add]⟩
theorem mem_matrixCoboundaries_iff₂ {A U S : Type} [CommRing A] [Fintype S] {ρ : U → Matrix S S A} {b} : b ∈ MatrixCoboundaries₂ ρ ↔ ∃ a, ∀ x, b x = ρ x *ᵥ a - a :=
  exists_congr fun a => by simp [funext_iff (g := b), eq_comm]
theorem thirdAuxiliaryStatement_holds : CocycleTransferStatement := by
  intro p _ U O S _ _ _ _ _ _ _ j ρ oj cρ r1 rm
  have o : IsOpen (j.range : Set U) := oj.isOpen_range
  have := j.range.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (U ⧸ j.range)
  have := QuotientGroup.discreteTopology o
  let σ : U →* Module.End ℂ_[p] (S → ℂ_[p]) := ⟨⟨fun x => (ρ x).mulVecLin, by rw [r1, mulVecLin_one]; rfl⟩, fun x y => (congrArg mulVecLin (rm x y)).trans (mulVecLin_mul _ _)⟩
  have hσ x a : σ x a = ρ x *ᵥ a := rfl
  choose r hr using fun x : U => show ∃ y, j y = x * ((x⁻¹ : U) : U ⧸ j.range).out by
    obtain ⟨⟨_, y, rfl⟩, m⟩ := QuotientGroup.mk_out_eq_mul j.range x⁻¹
    exact ⟨y, by rw [m, mul_inv_cancel_left]⟩
  have cr : Continuous r := oj.isInducing.continuous_iff.2 ((continuous_id.mul (continuous_of_discreteTopology.comp (QuotientGroup.continuous_mk.comp continuous_inv))).congr fun x => (hr x).symm)
  have mr y x : r (j y * x) = y * r x := oj.injective (by rw [map_mul, hr, hr, _root_.mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (j.range.inv_mem ⟨y, rfl⟩), mul_assoc])
  have bo {β : U → S → ℂ_[p]} (h : ∀ y x, β (j y * x) = ρ (j y) *ᵥ β x) : crT j.range σ β ∈ MatrixCoboundaries₂ ρ := mem_matrixCoboundaries_iff₂.2 (cosetMean_eq_coboundary (by rintro _ ⟨y, rfl⟩; exact h y))
  refine ⟨fun b m k => ?_, (crT j.range σ).comp (LinearMap.funLeft _ _ r), fun b m => ?_, fun b m => ?_⟩
  · obtain ⟨a, k⟩ := mem_matrixCoboundaries_iff₂.1 k
    have := bo (β := fun x => b x + a) fun y x => by rw [(continuous_and_cocycle_of_mem_Zr m).2, show b (j y) = _ from k y, mulVec_add, Function.comp]; abel
    rwa [show crT j.range σ (fun x => b x + a) = crT j.range σ b from funext fun x => by simp only [cosetMean_apply, add_sub_add_right_eq_sub], cosetMean_eq_self_of_cocycle (continuous_and_cocycle_of_mem_Zr m).2] at this
  · have := bo (β := b ∘ j ∘ r - b) fun y x => by simp [mr, (continuous_and_cocycle_of_mem_Zr m).2, mulVec_sub]
    rwa [map_sub, cosetMean_eq_self_of_cocycle (β := b) (continuous_and_cocycle_of_mem_Zr m).2] at this
  obtain ⟨cb, hb⟩ := continuous_and_cocycle_of_mem_Zr m
  have P : ∀ u ∈ j.range, ∃ a, ∀ x, (b ∘ r) (u * x) = a + σ u ((b ∘ r) x) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨b y, fun x => (congrArg b (mr y x)).trans (hb _ _)⟩
  refine ⟨Submodule.subset_span ⟨Continuous.congr ?_ fun x => (cosetMean_apply _ σ (b ∘ r) x).symm, cosetMean_mul P⟩, fun k k' _ e f => ?_, fun i ψ c zc d e => ?_⟩
  · refine Continuous.fun_const_smul (continuous_finsetSum _ fun q _ => ?_) _
    exact (continuous_const (y := ρ q.out)).matrix_mulVec (((cb.comp cr).comp (continuous_const_mul _)).sub continuous_const)
  · replace e y : k (j y) = j (k' y) := (congrFun e y).symm
    replace f x : ρ (k x) = ρ x := congrFun f x
    have km y z : k' (y * z) = k' y * k' z := oj.injective (by simp [← e])
    have f' y : ρ (j (k' y)) = ρ (j y) := by rw [← e, f]
    have := bo (β := b ∘ k' ∘ r - (b ∘ r) ∘ k) fun y x => by simp [mr, hb, km, e, f', mulVec_sub]
    rwa [map_sub, ← cosetMean_comp_mulEquiv P k (by rintro _ ⟨y, rfl⟩; exact ⟨_, (e y).symm⟩) fun x => congrArg mulVecLin (f x)] at this
  · let ω : U →* Module.End ℂ_[p] ℂ_[p] := (Algebra.lmul ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ
    have hω x a : ω x a = ψ x * a := rfl
    have hc := (continuous_and_cocycle_of_mem_Zc₂ zc).2
    obtain ⟨a, k⟩ := cosetMean_eq_coboundary (H := j.range) (ρ := ω) (β := c ∘ j ∘ r - c) (by rintro _ ⟨y, rfl⟩ x; simp [mr, hc, hω, mul_sub])
    rw [map_sub, cosetMean_eq_self_of_cocycle (ρ := ω) hc] at k
    refine Submodule.mem_span_singleton.2 ⟨a, funext fun x => ?_⟩
    have : crT j.range σ (b ∘ r) x i = crT j.range ω (c ∘ j ∘ r) x := by
      simp [cosetMean_apply, hσ, hω, Finset.sum_apply, mulVec, d, mul_sub, show ∀ y, b y i = c (j y) from congrFun e]
    exact (by rw [hω, Pi.smul_apply, smul_eq_mul]; ring : _ = ω x a - a).trans ((k x).symm.trans (congrArg (· - c x) this.symm))
end ProPGrothendieck.VirtuallySolubleAction
