import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.AlgebraicElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.Gal

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField

variable {p : ℕ} [hp : Fact p.Prime]

theorem coe_mem_algebraicOverUnramifiedClosure (a : PadicAlgCl p) : (a : ℂ_[p]) ∈ algebraicOverUnramifiedClosure p :=
  mem_algebraicOverUnramifiedClosure_iff.2 (isAlgebraic_completedMaxUnramified_coe a).isIntegral

variable (p) in
def algClosureToAlgebraicElements : PadicAlgCl p →+* algebraicOverUnramifiedClosure p :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).codRestrict (algebraicOverUnramifiedClosure p) coe_mem_algebraicOverUnramifiedClosure

theorem algClosureToAlgebraicElements_coe (a : PadicAlgCl p) : ((algClosureToAlgebraicElements p a : algebraicOverUnramifiedClosure p) : ℂ_[p]) = (a : ℂ_[p]) := rfl

theorem algHom_maps_padicAlgCl_into_self (ψ : algebraicOverUnramifiedClosure p →ₐ[completedMaxUnramified p] ℂ_[p]) (a : PadicAlgCl p) :
    ∃ b : PadicAlgCl p, (b : ℂ_[p]) = ψ (algClosureToAlgebraicElements p a) := by
  apply exists_padicAlgCl_coe_eq_of_isIntegral
  obtain ⟨f, hf0, hf⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) a
  have hc : (algebraMap (completedMaxUnramified p) ℂ_[p]).comp padicToCompletedUnramified = algebraMap ℚ_[p] ℂ_[p] := by
    ext q; rfl
  have key : ∀ x : ℂ_[p], Polynomial.aeval x (f.map padicToCompletedUnramified) = Polynomial.aeval x f := by
    intro x
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.aeval_def]
  have h1 : Polynomial.aeval (algClosureToAlgebraicElements p a) (f.map padicToCompletedUnramified) = 0 := by
    apply Subtype.val_injective
    have h := Polynomial.aeval_algHom_apply (algebraicOverUnramifiedClosure p).val (algClosureToAlgebraicElements p a) (f.map padicToCompletedUnramified)
    rw [IntermediateField.coe_val] at h
    rw [← h, algClosureToAlgebraicElements_coe, key, PadicComplex.coe_eq, Polynomial.aeval_algebraMap_apply, hf, map_zero]
    rfl
  have h2 : Polynomial.aeval (ψ (algClosureToAlgebraicElements p a)) f = 0 := by
    rw [← key, Polynomial.aeval_algHom_apply, h1, map_zero]
  exact (IsAlgebraic.isIntegral ⟨f, hf0, h2⟩).tower_top

theorem padicAlgCl_coe_injective : Function.Injective (fun a : PadicAlgCl p => (a : ℂ_[p])) :=
  UniformSpace.Completion.coe_injective _

theorem padicAlgCl_coe_mul (x y : PadicAlgCl p) : ((x * y : PadicAlgCl p) : ℂ_[p]) = x * y :=
  map_mul (algebraMap (PadicAlgCl p) ℂ_[p]) x y

theorem padicAlgCl_coe_add (x y : PadicAlgCl p) : ((x + y : PadicAlgCl p) : ℂ_[p]) = x + y :=
  map_add (algebraMap (PadicAlgCl p) ℂ_[p]) x y

def algHomRestrictAlgClosure (ψ : algebraicOverUnramifiedClosure p →ₐ[completedMaxUnramified p] ℂ_[p]) : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p where
  toFun a := Classical.choose (algHom_maps_padicAlgCl_into_self ψ a)
  map_one' := padicAlgCl_coe_injective <| by
    show ((Classical.choose (algHom_maps_padicAlgCl_into_self ψ 1) : PadicAlgCl p) : ℂ_[p]) = ((1 : PadicAlgCl p) : ℂ_[p])
    rw [Classical.choose_spec (algHom_maps_padicAlgCl_into_self ψ 1), map_one, map_one]; rfl
  map_mul' a b := padicAlgCl_coe_injective <| by
    show ((Classical.choose (algHom_maps_padicAlgCl_into_self ψ (a * b)) : PadicAlgCl p) : ℂ_[p]) =
      ((Classical.choose (algHom_maps_padicAlgCl_into_self ψ a) * Classical.choose (algHom_maps_padicAlgCl_into_self ψ b) : PadicAlgCl p) : ℂ_[p])
    rw [Classical.choose_spec (algHom_maps_padicAlgCl_into_self ψ (a * b)), map_mul, map_mul, padicAlgCl_coe_mul,
      Classical.choose_spec (algHom_maps_padicAlgCl_into_self ψ a), Classical.choose_spec (algHom_maps_padicAlgCl_into_self ψ b)]
  map_zero' := padicAlgCl_coe_injective <| by
    show ((Classical.choose (algHom_maps_padicAlgCl_into_self ψ 0) : PadicAlgCl p) : ℂ_[p]) = ((0 : PadicAlgCl p) : ℂ_[p])
    rw [Classical.choose_spec (algHom_maps_padicAlgCl_into_self ψ 0), map_zero, map_zero]; rfl
  map_add' a b := padicAlgCl_coe_injective <| by
    show ((Classical.choose (algHom_maps_padicAlgCl_into_self ψ (a + b)) : PadicAlgCl p) : ℂ_[p]) =
      ((Classical.choose (algHom_maps_padicAlgCl_into_self ψ a) + Classical.choose (algHom_maps_padicAlgCl_into_self ψ b) : PadicAlgCl p) : ℂ_[p])
    rw [Classical.choose_spec (algHom_maps_padicAlgCl_into_self ψ (a + b)), map_add, map_add, padicAlgCl_coe_add,
      Classical.choose_spec (algHom_maps_padicAlgCl_into_self ψ a), Classical.choose_spec (algHom_maps_padicAlgCl_into_self ψ b)]
  commutes' q := padicAlgCl_coe_injective <| by
    show ((Classical.choose (algHom_maps_padicAlgCl_into_self ψ (algebraMap ℚ_[p] (PadicAlgCl p) q)) : PadicAlgCl p) :
      ℂ_[p]) = ((algebraMap ℚ_[p] (PadicAlgCl p) q : PadicAlgCl p) : ℂ_[p])
    rw [Classical.choose_spec (algHom_maps_padicAlgCl_into_self ψ _)]
    have hj : algClosureToAlgebraicElements p (algebraMap ℚ_[p] (PadicAlgCl p) q) =
        algebraMap (completedMaxUnramified p) (algebraicOverUnramifiedClosure p) (padicToCompletedUnramified q) := by
      apply Subtype.val_injective
      show algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] (PadicAlgCl p) q) =
        algebraMap ℚ_[p] ℂ_[p] q
      rw [← IsScalarTower.algebraMap_apply]
    rw [hj, ψ.commutes, PadicComplex.coe_eq, ← IsScalarTower.algebraMap_apply]
    rfl

theorem algHomRestrictAlgClosure_spec (ψ : algebraicOverUnramifiedClosure p →ₐ[completedMaxUnramified p] ℂ_[p]) (a : PadicAlgCl p) :
    ((algHomRestrictAlgClosure ψ a : PadicAlgCl p) : ℂ_[p]) = ψ (algClosureToAlgebraicElements p a) :=
  Classical.choose_spec (algHom_maps_padicAlgCl_into_self ψ a)

def galoisElementOfAlgHom (ψ : algebraicOverUnramifiedClosure p →ₐ[completedMaxUnramified p] ℂ_[p]) : padicAbsGaloisGroup p :=
  AlgEquiv.ofBijective (algHomRestrictAlgClosure ψ) (Algebra.IsAlgebraic.algHom_bijective _)

theorem galoisElementOfAlgHom_apply (ψ : algebraicOverUnramifiedClosure p →ₐ[completedMaxUnramified p] ℂ_[p]) (a : PadicAlgCl p) :
    galoisElementOfAlgHom ψ a = algHomRestrictAlgClosure ψ a := rfl

theorem galoisElementOfAlgHom_mem (ψ : algebraicOverUnramifiedClosure p →ₐ[completedMaxUnramified p] ℂ_[p]) : galoisElementOfAlgHom ψ ∈ padicInertiaSubgroup p := by
  rw [padicInertiaSubgroup, IntermediateField.mem_fixingSubgroup_iff]
  intro a ha
  apply padicAlgCl_coe_injective
  show ((algHomRestrictAlgClosure ψ a : PadicAlgCl p) : ℂ_[p]) = (a : ℂ_[p])
  have hK : (a : ℂ_[p]) ∈ completedMaxUnramified p :=
    Subfield.le_topologicalClosure _ (Subfield.mem_map.2 ⟨a, ha, rfl⟩)
  have hj : algClosureToAlgebraicElements p a = algebraMap (completedMaxUnramified p) (algebraicOverUnramifiedClosure p) ⟨(a : ℂ_[p]), hK⟩ :=
    Subtype.val_injective rfl
  rw [algHomRestrictAlgClosure_spec, hj, ψ.commutes]
  rfl

theorem exists_inertia_smul_eq_algHom (ψ : algebraicOverUnramifiedClosure p →ₐ[completedMaxUnramified p] ℂ_[p]) :
    ∃ σ : padicInertiaSubgroup p, ∀ z : algebraicOverUnramifiedClosure p, σ • (z : ℂ_[p]) = ψ z := by
  refine ⟨⟨galoisElementOfAlgHom ψ, galoisElementOfAlgHom_mem ψ⟩, fun z => ?_⟩
  show galoisElementOfAlgHom ψ • (z : ℂ_[p]) = ψ z
  refine (eq_of_forall_dist_le fun ε hε => ?_).symm
  obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt (z : ℂ_[p]) (half_pos hε)
  set w : algebraicOverUnramifiedClosure p := z - algClosureToAlgebraicElements p a with hw
  have hz : z = w + algClosureToAlgebraicElements p a := by rw [hw, sub_add_cancel]
  have hwn : ‖(w : ℂ_[p])‖ < ε / 2 := by
    have : (w : ℂ_[p]) = (z : ℂ_[p]) - (a : ℂ_[p]) := rfl
    rw [this, ← dist_eq_norm]; exact ha
  have e1 : ψ z = ψ w + galoisElementOfAlgHom ψ • (a : ℂ_[p]) := by
    rw [hz, map_add, padicAbsGalois_smul_coe, galoisElementOfAlgHom_apply, algHomRestrictAlgClosure_spec]
  have e2 : galoisElementOfAlgHom ψ • (z : ℂ_[p]) = galoisElementOfAlgHom ψ • (w : ℂ_[p]) + galoisElementOfAlgHom ψ • (a : ℂ_[p]) := by
    have : (z : ℂ_[p]) = (w : ℂ_[p]) + (a : ℂ_[p]) := by rw [hz]; rfl
    rw [this, padicAbsGalois_smul_def, padicAbsGalois_smul_def, padicAbsGalois_smul_def, map_add]
  rw [dist_eq_norm, e1, e2, add_sub_add_right_eq_sub]
  calc ‖ψ w - galoisElementOfAlgHom ψ • (w : ℂ_[p])‖ ≤ ‖ψ w‖ + ‖galoisElementOfAlgHom ψ • (w : ℂ_[p])‖ := norm_sub_le _ _
    _ = ‖(w : ℂ_[p])‖ + ‖(w : ℂ_[p])‖ := by rw [norm_algHom_algebraicOverUnramifiedClosure, norm_padicAbsGalois_smul]
    _ ≤ ε := by linarith

end AbsoluteGrothendieck.PadicGaloisTowers.Gal
