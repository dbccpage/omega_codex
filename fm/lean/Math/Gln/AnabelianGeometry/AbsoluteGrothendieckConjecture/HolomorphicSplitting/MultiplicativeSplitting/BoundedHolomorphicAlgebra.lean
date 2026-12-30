import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.Statement

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.MultiplicativeSplitting
open Filter Topology BoundedContinuousFunction
noncomputable section
variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E]

open scoped Classical in
def ex (W : Set ℂ) (φ : W →ᵇ E) : ℂ → E := fun z : ℂ => if h : z ∈ W then φ ⟨z, h⟩ else 0

omit [NormedAlgebra ℂ E] in
theorem extendBounded_apply_of_mem (W : Set ℂ) (φ : W →ᵇ E) (z : ℂ) (h : z ∈ W) : ex W φ z = φ ⟨z, h⟩ := dif_pos h

variable (E) in
def BoundedHolomorphicSubalgebra (W : Set ℂ) : Subalgebra ℂ (W →ᵇ E) where
  carrier := {φ : W →ᵇ E | DifferentiableOn ℂ (ex W φ) W}
  mul_mem' := by
    intro φ ψ h1 h2
    refine (DifferentiableOn.mul h1 h2).congr fun z hz => ?_
    simp [extendBounded_apply_of_mem W _ z hz]
  add_mem' := by
    intro φ ψ h1 h2
    refine (DifferentiableOn.add h1 h2).congr fun z hz => ?_
    simp [extendBounded_apply_of_mem W _ z hz]
  algebraMap_mem' := by
    intro c
    refine (differentiableOn_const (c • (1 : E))).congr fun z hz => ?_
    simp [extendBounded_apply_of_mem W _ z hz]

theorem mem_boundedHolomorphic_iff (W : Set ℂ) (φ : W →ᵇ E) : φ ∈ BoundedHolomorphicSubalgebra E W ↔ DifferentiableOn ℂ (ex W φ) W := Iff.rfl

theorem isClosed_boundedHolomorphic [CompleteSpace E] (W : Set ℂ) (hW : IsOpen W) : IsClosed (BoundedHolomorphicSubalgebra E W : Set (W →ᵇ E)) := by
  refine isClosed_of_closure_subset fun φ hφ => ?_
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.mp hφ
  have h1 := tendsto_iff_tendstoUniformly.mp hl
  have h2 : TendstoUniformlyOn (fun n : ℕ => ex W (x n)) (ex W φ) atTop W := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    convert h1 using 1
    · funext n w
      exact extendBounded_apply_of_mem W _ w.1 w.2
    · funext w
      exact extendBounded_apply_of_mem W _ w.1 w.2
  exact h2.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hx) hW

theorem completeSpace_boundedHolomorphic [CompleteSpace E] (W : Set ℂ) (hW : IsOpen W) : CompleteSpace (BoundedHolomorphicSubalgebra E W) :=
  (isClosed_boundedHolomorphic W hW).completeSpace_coe

theorem boundedHolomorphic_ex (W : Set ℂ) (φ : BoundedHolomorphicSubalgebra E W) : IsBoundedHolomorphicOn W (ex W φ.1) :=
  ⟨φ.2, ‖φ.1‖, fun u hu => by rw [extendBounded_apply_of_mem W _ u hu]; exact norm_coe_le_norm _ _⟩

theorem exists_HH_of_boundedHolomorphic (W : Set ℂ) (f : ℂ → E) (h : IsBoundedHolomorphicOn W f) : ∃ φ : BoundedHolomorphicSubalgebra E W, ∀ w : W, φ.1 w = f w.1 := by
  obtain ⟨hd, C, hC⟩ := h
  refine ⟨⟨ofNormedAddCommGroup (fun w : W => f w.1) hd.continuousOn.domRestrict C (fun w : W => hC w.1 w.2), ?_⟩,
    fun w => rfl⟩
  exact hd.congr fun z hz => extendBounded_apply_of_mem W _ z hz

def ev (W : Set ℂ) (w : W) : BoundedHolomorphicSubalgebra E W →+* E where
  toFun := fun φ : BoundedHolomorphicSubalgebra E W => φ.1 w
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem continuous_eval_boundedHolomorphic (W : Set ℂ) (w : W) : Continuous (ev (E := E) W w) :=
  (continuous_eval_const w).comp continuous_subtype_val

def res (U W : Set ℂ) (h : W ⊆ U) : BoundedHolomorphicSubalgebra E U →L[ℂ] BoundedHolomorphicSubalgebra E W :=
  LinearMap.mkContinuous
    { toFun := fun φ : BoundedHolomorphicSubalgebra E U => ⟨φ.1.compContinuous ⟨Set.inclusion h, continuous_inclusion h⟩,
        (DifferentiableOn.mono φ.2 h).congr fun z hz => by
          rw [extendBounded_apply_of_mem W _ z hz, extendBounded_apply_of_mem U _ z (h hz)]; rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    fun φ : BoundedHolomorphicSubalgebra E U => by
      rw [one_mul]; exact norm_compContinuous_le φ.1 _

theorem restrict_boundedHolomorphic_apply (U W : Set ℂ) (h : W ⊆ U) (φ : BoundedHolomorphicSubalgebra E U) (w : W) :
    (res U W h φ).1 w = ex U φ.1 w.1 := by
  rw [extendBounded_apply_of_mem U _ w.1 (h w.2)]; rfl

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.MultiplicativeSplitting
