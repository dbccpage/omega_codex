import Gln.AnabelianGeometry.CoveringTowers.Action.Independent
import Gln.AnabelianGeometry.CoveringTowers.Action.RegularMeasures

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem exists_penultimateTerm (h : Standing ρ X) (hk : 2 ≤ k) :
    ∃ D ≤ X.kernel, D.Normal ∧ CompactSpace D ∧
      (∀ x y : D, (x * y * x⁻¹ * y⁻¹).1 ∈ lastTerm X) ∧
      ∃ φ : D →ₜ* Multiplicative (Fin 4 → ℤ_[p]), Function.Surjective φ ∧
        ∀ x : D, x.1 ∈ lastTerm X → φ x = 1 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨φ, hφ⟩ := exists_surjection_derived h (i := i) (by omega)
  have hP := Profinite.isClosed_ker X.proj
  exact ⟨derived X.kernel i, derived_le hP i, inferInstance,
    Profinite.compactSpace_of_isClosed (isClosed_derived hP i),
    fun x y => commutator_mem_derived x.2 y.2, φ, hφ, fun _ => Layer.apply_eq_one φ⟩

theorem groupRing_lowCohomologyVanishes (h : Standing ρ X) (hk : 2 ≤ k) {F : Type} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F]
    (π : X.kernel →ₜ* F) (hπ : Function.Surjective π) (hker : ∀ x, π x = 1 ↔ x.1 ∈ lastTerm X) :
    LowCohomologyVanishes fun (x : F) (a : Iwasawa p F) => Iwasawa.of p x * a := by
  obtain ⟨D, hD, _, _, hcomm, φ, hφ, hφV⟩ := exists_penultimateTerm h hk
  let ψ : D →* F := π.toMonoidHom.comp (Subgroup.inclusion hD)
  have hψ (x y : D) : Commute (ψ x) (ψ y) := by
    have : ψ (x * y * x⁻¹ * y⁻¹) = 1 := (hker _).2 (hcomm x y)
    rwa [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  let _ : MulAction D F := .compHom F ψ
  have : ContinuousSMul D F :=
    MulAction.continuousSMul_compHom (f := ψ) (π.continuous.comp (continuous_inclusion hD))
  have : SMulCommClass D D F := ⟨fun x y => (hψ x y).left_comm⟩
  let σ : Representation ℤ_[p] F (Iwasawa p F) := (Algebra.lmul _ _).toMonoidHom.comp (Iwasawa.of p)
  have hreg := hasRegularSequence_measures (Z := (∅ : Set F)) (by simp) φ hφ
    (fun d y _ hy => hφV d ((hker _).1 (mul_eq_right.1 hy))) (fun d => σ (ψ d))
    (fun _ => continuous_const.mul continuous_id) fun d y => (map_mul (Iwasawa.of p) (ψ d) y).symm
  rw [Set.image_empty, Submodule.span_empty,
    IsClosed.submodule_topologicalClosure_eq (s := ⊥) isClosed_singleton] at hreg
  refine HasRegularSequence.lowCohomologyVanishes (π := .id) hreg Function.surjective_id σ ψ ?_ hψ
    fun _ _ => rfl
  rw [MonoidHom.range_comp, Subgroup.inclusion_range]
  exact .map inferInstance _ hπ

end MainClauses.AnabelianReciprocity.Tower.Action
