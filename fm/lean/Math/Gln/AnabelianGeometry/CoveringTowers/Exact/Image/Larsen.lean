import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Averaging
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Defs
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Symplectic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open Matrix PowerSeries First.ScalarLevel Averaging

variable {ι l F H : Type} [Fintype ι] [DecidableEq ι] [Fintype l] [DecidableEq l] [Field F] [Group H]
  {L : Type} [Field L] [Algebra F⟦X⟧ L] [IsFractionRing F⟦X⟧ L]

namespace Larsen

theorem trace_reduce (x : Matrix ι ι F⟦X⟧) : (reduce x).trace = constantCoeff x.trace :=
  (AddMonoidHom.map_trace _ x).symm

def reduction (V : Submodule F⟦X⟧ (Matrix ι ι F⟦X⟧)) : Submodule F (Matrix ι ι F) where
  carrier := reduce '' (V : Set _)
  zero_mem' := ⟨0, V.zero_mem, map_zero _⟩
  add_mem' := fun ⟨x, hx, h⟩ ⟨y, hy, h'⟩ => ⟨x + y, V.add_mem hx hy, by rw [map_add, h, h']⟩
  smul_mem' := fun c _ ⟨x, hx, h⟩ =>
    ⟨(C c : F⟦X⟧) • x, V.smul_mem _ hx, by rw [reduce_smul, constantCoeff_C, h]⟩

variable (F) in
def integralPart (W : Submodule L (traceless ι L)) : Submodule F⟦X⟧ (Matrix ι ι F⟦X⟧) :=
  ((W.map (traceless ι L).subtype).restrictScalars F⟦X⟧).comap (Algebra.linearMap F⟦X⟧ L).mapMatrix

variable {W W' : Submodule L (traceless ι L)}

omit [DecidableEq ι] [IsFractionRing F⟦X⟧ L] in
theorem mem_integralPart {x : Matrix ι ι F⟦X⟧} :
    x ∈ integralPart F W ↔ ∃ y ∈ W, y.1 = x.map (algebraMap F⟦X⟧ L) := .rfl

theorem trace_eq_zero {x : Matrix ι ι F} (h : x ∈ reduction (integralPart F W)) : x.trace = 0 := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, -, hy⟩ := mem_integralPart.1 hx
  have h := mem_traceless.1 y.2
  rw [hy, ← AddMonoidHom.map_trace, IsFractionRing.to_map_eq_zero_iff] at h
  rw [trace_reduce, h, map_zero]

theorem exists_eq_X_smul {x : Matrix ι ι F⟦X⟧} (hx : x ∈ integralPart F W) (h : reduce x = 0) :
    ∃ y ∈ integralPart F W, x = (X : F⟦X⟧) • y := by
  obtain ⟨y, rfl⟩ := exists_of_reduce_eq (h.trans (map_zero reduce).symm)
  refine ⟨y, ?_, zero_add _⟩
  rwa [zero_add, integralPart, Submodule.mem_comap, map_smul, Submodule.restrictScalars_mem,
    ← algebraMap_smul L, Submodule.smul_mem_iff _ (IsFractionRing.to_map_eq_zero_iff.not.2 X_ne_zero)] at hx

theorem le_of_reduction_le (hW : W ≤ W') (h : reduction (integralPart F W') ≤ reduction (integralPart F W)) :
    W' ≤ W := by
  have hle : integralPart F W' ≤ integralPart F W := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.maximalIdeal_le_jacobson _) fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := h ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hxz⟩ := exists_eq_X_smul (W := W') (x := x - y)
      (sub_mem hx (Submodule.map_mono hW hy)) (by rw [map_sub, hxy, sub_self])
    rw [sub_eq_iff_eq_add'.1 hxz]
    exact Submodule.add_mem_sup hy (Submodule.smul_mem_smul X_irreducible.not_isUnit hz)
  intro x hx
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors F⟦X⟧)
    fun q : ι × ι => x.1 q.1 q.2
  choose y hy using hs
  have he : (algebraMap F⟦X⟧ L s • x).1 = (Matrix.of fun i j => y (i, j)).map (algebraMap F⟦X⟧ L) := by
    ext i j
    simp [hy]
  obtain ⟨z, hz, hzx⟩ := mem_integralPart.1 (hle (mem_integralPart.2 ⟨_, W'.smul_mem _ hx, he⟩))
  rw [Subtype.ext (hzx.trans he.symm)] at hz
  exact (W.smul_mem_iff (IsLocalization.map_units L s).ne_zero).1 hz

theorem exists_projection (h : ∀ x ∈ reduction (integralPart F W),
      (∀ y ∈ reduction (integralPart F W), (x * y).trace = 0) → x = 0) :
    ∃ π : Module.End F⟦X⟧ (Matrix ι ι F⟦X⟧), ∀ x z, π x = z ↔
      z ∈ integralPart F W ∧ ∀ y ∈ integralPart F W, (z * y).trace = (x * y).trace := by
  obtain ⟨n, b⟩ := Submodule.basisOfPid (stdBasis F⟦X⟧ ι ι) (integralPart F W)
  obtain ⟨β, hβ⟩ : ∃ β : Matrix ι ι F⟦X⟧ →ₗ[F⟦X⟧] Module.Dual F⟦X⟧ (integralPart F W),
      ∀ x y, β x y = (x * y.1).trace :=
    ⟨((LinearMap.mul F⟦X⟧ _).compr₂ (traceLinearMap ι F⟦X⟧ F⟦X⟧)).compl₂ (integralPart F W).subtype,
      fun _ _ => rfl⟩
  have hu : IsUnit (LinearMap.toMatrix b b.dualBasis (β ∘ₗ (integralPart F W).subtype)).det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det, isUnit_iff_ne_zero, Ne, ← exists_mulVec_eq_zero_iff]
    rintro ⟨v, hv, hv0⟩
    obtain ⟨x, rfl⟩ : ∃ x, constantCoeff ∘ b.repr x = v :=
      ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm (C ∘ v)), by ext; rw [LinearEquiv.apply_symm_apply]; simp⟩
    have hb (i : Fin n) : constantCoeff (β x (b i)) = 0 := by
      have := congrFun hv0 i
      rwa [RingHom.mapMatrix_apply, ← RingHom.map_mulVec, LinearMap.toMatrix_mulVec_repr,
        Module.Basis.dualBasis_repr] at this
    obtain ⟨z, hz, hxz⟩ := exists_eq_X_smul x.2 (h _ ⟨x, x.2, rfl⟩ fun _ ⟨y, hy, he⟩ => by
      rw [← he, ← map_mul, trace_reduce, ← hβ x ⟨y, hy⟩, ← b.sum_repr ⟨y, hy⟩]
      simp only [map_sum, map_smul, smul_eq_mul, map_mul, hb, mul_zero, Finset.sum_const_zero])
    refine hv (funext fun i => ?_)
    rw [show x = (X : F⟦X⟧) • ⟨z, hz⟩ from Subtype.ext hxz, map_smul]
    simp
  have key (x : Matrix ι ι F⟦X⟧) (z : integralPart F W) : (LinearEquiv.ofIsUnitDet hu).symm (β x) = z ↔
      ∀ y ∈ integralPart F W, (z.1 * y).trace = (x * y).trace := by
    rw [LinearEquiv.symm_apply_eq, eq_comm]
    simp [LinearMap.ext_iff, hβ]
  refine ⟨(integralPart F W).subtype ∘ₗ (LinearEquiv.ofIsUnitDet hu).symm.toLinearMap ∘ₗ β, fun x z =>
    ⟨?_, fun hz => congrArg Subtype.val ((key x ⟨z, hz.1⟩).2 hz.2)⟩⟩
  rintro rfl
  exact ⟨Subtype.property _, (key x _).1 rfl⟩

theorem exists_equivariant_lift {σ : H →* Matrix ι ι F⟦X⟧}
    (hW : ∀ e, ∀ x ∈ integralPart F W, σ e * x * σ e⁻¹ ∈ integralPart F W) (f : Matrix ι ι F → Matrix ι ι F)
    (hf : ∀ x, f x ∈ reduction (integralPart F W))
    (ho : ∀ x, ∀ y ∈ reduction (integralPart F W), (f x * y).trace = (x * y).trace) :
    ∃ π : Module.End F⟦X⟧ (Matrix ι ι F⟦X⟧), (∀ x, reduce (π x) = f (reduce x)) ∧
      ∀ e x, π (σ e * x * σ e⁻¹) = σ e * π x * σ e⁻¹ := by
  have h (x) (hx : x ∈ reduction (integralPart F W))
      (h : ∀ y ∈ reduction (integralPart F W), (x * y).trace = 0) : x = 0 :=
    ext_iff_trace_mul_left.2 fun z => by rw [← ho z x hx, trace_mul_comm, h _ (hf z), mul_zero, trace_zero]
  obtain ⟨π, hπ⟩ := exists_projection h
  have hx := fun x => (hπ x _).1 rfl
  refine ⟨π, fun x => sub_eq_zero.1 (h _ (sub_mem ⟨_, (hx x).1, rfl⟩ (hf _)) fun y hy => ?_),
    fun e x => (hπ _ _).2 ⟨hW e _ (hx x).1, fun y hy => ?_⟩⟩
  · rw [sub_mul, trace_sub, ho _ y hy]
    obtain ⟨y, hy, rfl⟩ := hy
    simp only [← map_mul, trace_reduce, (hx x).2 y hy, sub_self]
  · simpa only [mul_assoc, trace_mul_comm (σ e), inv_inv] using (hx x).2 _ (hW e⁻¹ y hy)

theorem trace_eq_inv (hl : (Fintype.card (l ⊕ l) : F) ≠ 0) {σ : H →* Matrix (l ⊕ l) (l ⊕ l) F⟦X⟧}
    {W : Submodule L (traceless (l ⊕ l) L)}
    (hW : ∀ e, ∀ x ∈ integralPart F W, σ e * x * σ e⁻¹ ∈ integralPart F W) {ε : F} (hε : ε = 1 ∨ ε = -1)
    (h : ∀ x, x ∈ reduction (integralPart F W) ↔ x.trace = 0 ∧ involution x = ε • x) {e : H}
    (he : e ∈ commutator H) : (σ e).trace = (σ e⁻¹).trace := by
  have h2 : (2 : F) ≠ 0 := fun h => hl (by simp [← two_mul, h])
  obtain ⟨c, hc⟩ : ∃ c : F, c * Fintype.card (l ⊕ l) = 1 := ⟨_, inv_mul_cancel₀ hl⟩
  obtain ⟨π, hπ, hσ⟩ := exists_equivariant_lift hW
    (fun x => (2 : F)⁻¹ • (x + ε • involution x - ((1 + ε) * c * x.trace) • 1))
    (fun x => Submodule.smul_mem _ _ ((h _).2 ⟨by
      simp only [trace_sub, trace_add, trace_smul, trace_involution, trace_one, smul_eq_mul]
      linear_combination -(1 + ε) * x.trace * hc, by
      simp only [map_sub, map_add, map_smul, involution_involution, involution_one]
      obtain rfl | rfl := hε <;> module⟩))
    (fun x y hy => by
      obtain ⟨h0, hy⟩ := (h y).1 hy
      have : (involution x * y).trace = ε * (x * y).trace := by
        rw [← trace_involution, involution_mul, hy, trace_mul_comm]
        simp
      simp only [smul_mul_assoc, sub_mul, Matrix.add_mul, trace_sub, trace_add, trace_smul, this, one_mul, h0,
        smul_eq_mul]
      rw [inv_mul_eq_iff_eq_mul₀ h2]
      obtain rfl | rfl := hε <;> ring)
  refine trace_eq_inv_of_intertwines hl ((C ε : F⟦X⟧) • ((C 2 : F⟦X⟧) • π - 1 +
    (C ((1 + ε) * c) : F⟦X⟧) • (traceLinearMap _ F⟦X⟧ F⟦X⟧).smulRight 1)) (fun x => ?_) (fun e x => ?_) he <;>
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply,
      LinearMap.smulRight_apply, traceLinearMap_apply]
  · simp only [reduce_smul, reduce.map_add, map_sub, reduce.map_one, constantCoeff_C, hπ,
      ← trace_reduce, ← involution_apply, smul_inv_smul₀ h2]
    obtain rfl | rfl := hε <;> module
  · simp only [hσ, trace_conj, Matrix.mul_add, Matrix.add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, mul_eq_one_comm.1 (inv_mul_cancel_map σ e)]

end Larsen

open Larsen

variable {σ : H →* Matrix (l ⊕ l) (l ⊕ l) F⟦X⟧}

theorem adjoint_irreducible (hl : (Fintype.card (l ⊕ l) : F) ≠ 0)
    (hfull : ∀ v a, ∃ (e : H) (c : F), reduce (σ e) = c • Symplectic.transvection v a)
    (h : ∃ e ∈ commutator H, (σ e).trace ≠ (σ e⁻¹).trace) (W : Submodule L (traceless (l ⊕ l) L))
    (hW : ∀ e, ∀ x ∈ W, adjoint (baseChange L σ) e x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have hV (e : H) (x) (hx : x ∈ integralPart F W) : σ e * x * σ e⁻¹ ∈ integralPart F W := by
    obtain ⟨y, hy, hxy⟩ := mem_integralPart.1 hx
    exact mem_integralPart.2 ⟨_, hW e y hy, by simp [baseChange_apply, hxy]⟩
  obtain ⟨e, he, hne⟩ := h
  obtain h | h | h | h := stable_cases hl (W := reduction (integralPart F W)) (fun _ => trace_eq_zero) (by
    rintro v a _ ⟨x, hx, rfl⟩
    obtain ⟨e, c, he⟩ := hfull v a
    have hi : c • reduce (σ e⁻¹) = Symplectic.transvection v (-a) :=
      left_inv_eq_right_inv (a := Symplectic.transvection v a)
        (by rw [smul_mul_assoc, ← mul_smul_comm, ← he, ← map_mul, inv_mul_cancel_map, map_one])
        (by rw [Symplectic.transvection_mul]; simp [Symplectic.transvection])
    exact ⟨_, hV e x hx, by simp [← hi, he]⟩)
  · exact .inl (bot_unique (le_of_reduction_le bot_le (h.le.trans bot_le)))
  · refine (hne (trace_eq_inv hl hV (.inr rfl) (fun x => ?_) he)).elim
    rw [neg_one_smul]
    exact ⟨fun hx => ⟨trace_eq_zero hx, (h x).1 hx⟩, fun hx => (h x).2 hx.2⟩
  · exact (hne (trace_eq_inv hl hV (.inl rfl) (fun x => by rw [one_smul]; exact h x) he)).elim
  · exact .inr (top_unique (le_of_reduction_le le_top fun x hx => (h x).2 (trace_eq_zero hx)))

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
