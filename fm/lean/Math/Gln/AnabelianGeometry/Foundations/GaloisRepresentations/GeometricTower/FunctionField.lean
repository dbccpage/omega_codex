import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.FieldConstruction
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FunctionField

noncomputable section

namespace PadicSections
namespace G

open B GeometricTowerFields

section
variable {p : ℕ} {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
  (s : Finset (HE.Cl K)) (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L']

def IntermediateInclusionAlgHom (hc : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) :
    L' →ₐ[kk p K] HE.Cl K :=
  { toRingHom := L'.val.toRingHom, commutes' := fun c => hc c }

theorem adjoinIsFunctionField_closed (hk : IsAlgClosed (kk p K)) (a : L') (ha : IsAlgebraic (kk p K) a) :
    a ∈ Set.range (algebraMap (kk p K) L') := by
  have hi : IsIntegral (kk p K) a := ha.isIntegral
  exact minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hi))

theorem adjoinIsFunctionField_trans (hp : p.Prime) (hc : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)
    (x : K) (hx : Transcendental ka x) : Transcendental (kk p K) (algebraMap K L' x) := by
  letI := constantExtensionAlgebra ka K
  have h1 := constantExtension_transcendental ka K x hx
  let ψ : ConstantFieldCompositum₃ ka K →ₐ[closureConstantSubfield ka K] AlgebraicClosure K :=
    { toRingHom := algebraMap (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K), commutes' := fun _ => rfl }
  have h2 : Transcendental (closureConstantSubfield ka K) (algebraMap K (AlgebraicClosure K) x) := by
    intro h
    exact h1 ((isAlgebraic_algHom_iff ψ (algebraMap (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K)).injective).1 h)
  have h3 : Transcendental (kk p K) (algebraMap K (HE.Cl K) x) :=
    (GeometricTowerConstants.constantsClosure_eq p ka K hp) ▸ h2
  intro h
  exact h3 ((isAlgebraic_algHom_iff (IntermediateInclusionAlgHom L' hc) L'.val.injective).2 h)


theorem adjoinIsFunctionField_alg (hp : p.Prime) (hc : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)
    (x : K) (hK : Algebra.IsAlgebraic (IntermediateField.adjoin ka {x}) K) :
    Algebra.IsAlgebraic (IntermediateField.adjoin (kk p K) {algebraMap K L' x}) L' := by
  let F := IntermediateField.adjoin (kk p K) {algebraMap K L' x}
  let φ := IntermediateInclusionAlgHom L' hc
  let G' := F.map φ
  let G : Subfield (HE.Cl K) := G'.toSubfield
  have hcG0 : kk p K ≤ G := fun c hc0 => G'.algebraMap_mem ⟨c, hc0⟩
  have hcG : closureConstantSubfield ka K ≤ G := (GeometricTowerConstants.constantsClosure_eq p ka K hp) ▸ hcG0
  have hxG : algebraMap K (AlgebraicClosure K) x ∈ G :=
    ⟨algebraMap K L' x, IntermediateField.mem_adjoin_simple_self _ _, rfl⟩
  have hK' : ∀ k0 : K, IsAlgebraic G (algebraMap K (AlgebraicClosure K) k0) :=
    isAlgebraic_algebraMap_of_constants_le ka K x hK G hcG hxG
  let C := algebraicClosure G (HE.Cl K)
  let ψ : K →+* C :=
    { toFun := fun k0 => ⟨algebraMap K (HE.Cl K) k0, mem_algebraicClosure_iff.2 (hK' k0)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  have hyG : ∀ y : HE.Cl K, IsAlgebraic G y := by
    intro y
    have hi : IsIntegral K y := Algebra.IsIntegral.isIntegral y
    have hC : IsAlgebraic C y := by
      refine ⟨(minpoly K y).map ψ, Polynomial.map_ne_zero (minpoly.ne_zero hi), ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have : (algebraMap C (HE.Cl K)).comp ψ = algebraMap K (HE.Cl K) := RingHom.ext fun _ => rfl
      rw [this, ← Polynomial.aeval_def, minpoly.aeval]
    exact hC.restrictScalars G
  let e := IntermediateField.equivMap F φ
  letI : Algebra F (HE.Cl K) :=
    ((algebraMap L' (HE.Cl K)).comp (algebraMap F L')).toAlgebra
  refine ⟨fun y => ?_⟩
  have hy2 : IsAlgebraic F (algebraMap L' (HE.Cl K) y) :=
    (hyG (y : HE.Cl K)).ringHom_of_comp_eq (S := F) (B := HE.Cl K)
      (e.symm.toRingEquiv.toRingHom : G →+* F) (RingHom.id _) e.symm.injective (by
        ext z
        exact congrArg Subtype.val (e.apply_symm_apply (z : G')))
  show IsAlgebraic F y
  obtain ⟨q, hq0, hq⟩ := hy2
  refine ⟨q, hq0, (algebraMap L' (HE.Cl K)).injective ?_⟩
  rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
  exact hq

theorem adjoinIsFunctionField_fg (hp : p.Prime) (hc : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)
    (hL : L' = IntermediateField.adjoin K (((LL p K : IntermediateField K (HE.Cl K)) : Set (HE.Cl K)) ∪
      (s : Set (HE.Cl K))))
    (hK : (⊤ : IntermediateField ka K).FG) : (⊤ : IntermediateField (kk p K) L').FG := by
  obtain ⟨t, ht⟩ := hK
  have hsL : ∀ z ∈ s, z ∈ L' := fun z hz => by
    rw [hL]; exact IntermediateField.subset_adjoin _ _ (Or.inr hz)
  let t' : Set L' := (algebraMap K L') '' (t : Set K) ∪ {y | (y : HE.Cl K) ∈ s}
  have ht' : t'.Finite := (t.finite_toSet.image _).union
    (s.finite_toSet.preimage Subtype.coe_injective.injOn)
  rw [IntermediateField.fg_def]
  refine ⟨t', ht', ?_⟩
  let F := IntermediateField.adjoin (kk p K) t'
  let φ := IntermediateInclusionAlgHom L' hc
  let G' := F.map φ
  let G : Subfield (HE.Cl K) := G'.toSubfield
  have hcG0 : kk p K ≤ G := fun c hc0 => G'.algebraMap_mem ⟨c, hc0⟩
  have hcG : closureConstantSubfield ka K ≤ G := (GeometricTowerConstants.constantsClosure_eq p ka K hp) ▸ hcG0
  let C : IntermediateField ka K :=
    (G.comap (algebraMap K (AlgebraicClosure K))).toIntermediateField
      (fun c => hcG (algebraMap_algebraMap_mem_constants ka K c))
  have htC : IntermediateField.adjoin ka (↑t : Set K) ≤ C := IntermediateField.adjoin_le_iff.2
    (fun a ha => ⟨algebraMap K L' a, IntermediateField.subset_adjoin _ _ (Or.inl ⟨a, ha, rfl⟩), rfl⟩)
  rw [ht] at htC
  let GK : IntermediateField K (HE.Cl K) :=
    G.toIntermediateField (fun k0 => htC (IntermediateField.mem_top (x := k0)))
  have hLL : (LL p K : IntermediateField K (HE.Cl K)) ≤ GK :=
    IntermediateField.adjoin_le_iff.2 (fun c hc0 => hcG0 hc0)
  have hle' : IntermediateField.adjoin K (((LL p K : IntermediateField K (HE.Cl K)) : Set (HE.Cl K)) ∪
      (s : Set (HE.Cl K))) ≤ GK := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (hz | hz)
    · exact hLL hz
    · exact ⟨⟨z, hsL z hz⟩, IntermediateField.subset_adjoin _ _ (Or.inr hz), rfl⟩
  have hle := hL.le.trans hle'
  rw [eq_top_iff]
  intro y _
  obtain ⟨w, hw, hwy⟩ := (IntermediateField.mem_map F).1 (hle y.2)
  have : w = y := Subtype.ext hwy
  exact this ▸ hw

end

theorem adjoinIsFunctionField_holds : AdjoinIsFunctionField := by
  intro p hp ka K _ _ _ _ _ hK s L' _ hc hL
  obtain ⟨hfg, ⟨x, hx, halg⟩, -⟩ := hK
  have hk : IsAlgClosed (kk p K) := by
    rw [GeometricTowerConstants.constantsClosure_eq p ka K hp]; exact isAlgClosed_closureConstantSubfield ka K
  exact ⟨adjoinIsFunctionField_fg s L' hp hc hL hfg, ⟨algebraMap K L' x, adjoinIsFunctionField_trans L' hp hc x hx,
    adjoinIsFunctionField_alg L' hp hc x halg⟩, fun a ha => adjoinIsFunctionField_closed L' hk a ha⟩

end G
end PadicSections
