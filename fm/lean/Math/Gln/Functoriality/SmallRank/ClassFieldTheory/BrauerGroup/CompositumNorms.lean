import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HasseNorm
import Gln.ForMathlib.Compatibility.ShortNames
open scoped TensorProduct
open Polynomial Matrix
namespace SimpleTraceFormula.BrauerLocalSplitting
theorem conv_norm {E L F F' : Type} [Field E] [Field L] [Field F] [Field F'] [Algebra E L] [FiniteDimensional E L]
    [IsGalois E L] [Algebra E F] [Algebra F F'] [Algebra L F'] [Algebra E F'] [IsScalarTower E F F']
    [IsScalarTower E L F'] [FiniteDimensional F F'] [IsGalois F F']
    (hi : ∀ δ : F' ≃ₐ[F] F', (∀ x : L, δ (algebraMap L F' x) = algebraMap L F' x) → δ = 1) (b : F') :
    ∃ y : F ⊗[E] L, Algebra.norm F y = Algebra.norm F b := by
  classical
  let θ : F ⊗[E] L →ₐ[F] F' := Algebra.TensorProduct.lift (Algebra.ofId F F') (IsScalarTower.toAlgHom E L F')
    fun _ _ => Commute.all _ _
  let ρ : (F' ≃ₐ[F] F') →* (L ≃ₐ[E] L) := (AlgEquiv.restrictNormalHom L).comp
    (MonoidHom.mk' (fun δ : F' ≃ₐ[F] F' => δ.restrictScalars E) fun _ _ => rfl)
  have hρ : ∀ δ x, algebraMap L F' (ρ δ x) = δ (algebraMap L F' x) := fun δ x =>
    AlgEquiv.restrictNormal_commutes (δ.restrictScalars E) L x
  have h : ∀ (δ : F' ≃ₐ[F] F') g y, δ (θ (DefiniteUnitaryGroup.CyclicAlgebraConstruction.T F g y)) = θ (DefiniteUnitaryGroup.CyclicAlgebraConstruction.T F (ρ δ * g) y) := by
    intro δ g y
    induction y with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul a x => simp [θ, DefiniteUnitaryGroup.CyclicAlgebraConstruction.T_tmul, hρ]
  have hinj : Function.Injective ρ := (injective_iff_map_eq_one _).2 fun δ e => hi δ fun x => by rw [← hρ, e]; rfl
  let Φ : F ⊗[E] L →ₗ[F] ((L ≃ₐ[E] L) ⧸ ρ.range → F') :=
    LinearMap.pi fun q => (θ.toLinearMap.comp (DefiniteUnitaryGroup.CyclicAlgebraConstruction.T F (q.out)⁻¹).toLinearMap)
  have sep0 : ∀ y, (∀ g, θ (DefiniteUnitaryGroup.CyclicAlgebraConstruction.T F g y) = 0) → y = 0 := fun y hy => by
    let bb := Algebra.TensorProduct.basis F (DefiniteUnitaryGroup.CyclicAlgebraConstruction.bG (E := E) (L := L))
    have e1 : ∀ g, θ (DefiniteUnitaryGroup.CyclicAlgebraConstruction.T F g y) = ∑ j, algebraMap F F' (bb.repr y j) * algebraMap L F' (g (DefiniteUnitaryGroup.CyclicAlgebraConstruction.bG j)) := by
      intro g
      conv_lhs => rw [← bb.sum_repr y]
      simp [bb, map_sum, Algebra.TensorProduct.basis_apply, DefiniteUnitaryGroup.CyclicAlgebraConstruction.T_tmul, θ, Algebra.smul_def]
    have hu := (DefiniteUnitaryGroup.CyclicAlgebraConstruction.unit_X (E := E) (L := L)).map (algebraMap L F').mapMatrix
    have hv : (algebraMap L F').mapMatrix (Matrix.of fun g h : L ≃ₐ[E] L => g (DefiniteUnitaryGroup.CyclicAlgebraConstruction.bG h)) *ᵥ
        (fun j => algebraMap F F' (bb.repr y j)) = 0 := funext fun g => by
      rw [Pi.zero_apply, ← hy g, e1]; simp [Matrix.mulVec, dotProduct, mul_comm]
    have := (Matrix.mulVec_injective_iff_isUnit.2 hu) (hv.trans (Matrix.mulVec_zero _).symm)
    rw [← bb.repr.injective.eq_iff, map_zero]
    exact Finsupp.ext fun j => (algebraMap F F').injective (by simpa using congrFun this j)
  have hΦi : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun y hy => sep0 y fun g => by
    obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul ρ.range g⁻¹
    obtain ⟨δ, hδ⟩ := t.2
    have e : g = ρ δ * ((QuotientGroup.mk g⁻¹ : _ ⧸ ρ.range).out)⁻¹ := by
      rw [ht, hδ, _root_.mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [e, ← h, show θ (DefiniteUnitaryGroup.CyclicAlgebraConstruction.T F _ y) = Φ y (QuotientGroup.mk g⁻¹) from rfl, hy]; simp
  have hΦs : Function.Surjective Φ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hΦi
    have c1 := IsGalois.card_aut_eq_finrank E L
    have c2 := IsGalois.card_aut_eq_finrank F F'
    have c3 := ρ.range.index_mul_card
    have c4 := Nat.card_range_of_injective hinj
    rw [Module.finrank_baseChange, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← c1, ← c2, ← c4, ← c3, Subgroup.index, Nat.card_eq_fintype_card (α := _ ⧸ _)]
    rfl
  obtain ⟨y, hy⟩ := hΦs fun q => if q = (QuotientGroup.mk 1 : _ ⧸ ρ.range) then b else 1
  refine ⟨y, (algebraMap F F').injective ?_⟩
  rw [Algebra.norm_eq_prod_automorphisms, ← θ.commutes, DefiniteUnitaryGroup.CyclicAlgebraConstruction.norm_eq, map_prod, ClassFieldsTheory.I.prod_coset ρ hinj]
  refine Finset.prod_congr rfl fun δ _ => ?_
  simp only [← h]
  rw [← map_prod]
  congr 1
  rw [Finset.prod_eq_single (QuotientGroup.mk 1) (fun q _ hq => by
    rw [show θ (DefiniteUnitaryGroup.CyclicAlgebraConstruction.T F _ y) = Φ y q from rfl, hy]; simp [hq]) (by simp)]
  rw [show θ (DefiniteUnitaryGroup.CyclicAlgebraConstruction.T F _ y) = Φ y (QuotientGroup.mk 1) from rfl, hy]; simp
end SimpleTraceFormula.BrauerLocalSplitting
