import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs
import Gln.AnabelianGeometry.Foundations.Assembly.Ultraproduct.LimitFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Closed
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

theorem isFunField_of_finiteDimensional₄ {K M E : Type} [Field K] [Field M] [Field E] [Algebra K M] [Algebra K E]
    [Algebra M E] [IsScalarTower K M E] [FiniteDimensional M E] (hK : IsAlgClosed K)
    (hM : IsFunField K M) : IsFunField K E := by
  obtain ⟨hfg, ⟨t, ht, halg⟩, -⟩ := hM
  refine ⟨?_, ⟨algebraMap M E t, ?_, ?_⟩, ?_⟩
  · have : Algebra.EssFiniteType K M := IntermediateField.fg_top_iff.1 hfg
    have : Algebra.EssFiniteType K E := Algebra.EssFiniteType.comp K M E
    exact IntermediateField.fg_top_iff.2 this
  · exact (transcendental_algebraMap_iff (algebraMap M E).injective).2 ht
  · let R0 := IntermediateField.adjoin K ({t} : Set M)
    haveI : Algebra.IsAlgebraic R0 M := halg
    haveI : Algebra.IsAlgebraic M E := Algebra.IsAlgebraic.of_finite M E
    have h1 : Algebra.IsAlgebraic R0 E := Algebra.IsAlgebraic.trans R0 M E
    let φ := IsScalarTower.toAlgHom K M E
    have hmap : R0.map φ = IntermediateField.adjoin K ({algebraMap M E t} : Set E) := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      rfl
    rw [← hmap]
    let e := IntermediateField.equivMap R0 φ
    letI : Algebra R0 (R0.map φ) := e.toRingEquiv.toRingHom.toAlgebra
    haveI : IsScalarTower R0 (R0.map φ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact Algebra.IsAlgebraic.extendScalars (R := R0) (S := R0.map φ) (A := E) e.injective
  · intro a ha
    exact minpoly.mem_range_of_degree_eq_one K a
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible ha.isIntegral))

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem limit_pic_torsion_count_of_algClosed
    (hPA : ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (p l : ℕ) (g : ℤ),
      IsAlgClosed K → p.Prime → CharP K p → l.Prime → l ≠ p →
      B.IsFunField K F → B.IsGenus K F g →
        PicHyp K F ∧ Nat.card (B.Pic0Tors K F l) = l ^ (2 * g.toNat)) :
    LimitExtensionPicTorsionGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro h E hfin _hsub
  obtain ⟨hstd, hp, hchar, -, hl, hl0, -, -, hiota, -⟩ := h
  haveI hK : IsAlgClosed (UP U k) := ultraproductAlgClosed_U1 U k (fun i => (hstd i).1)
  have hcK : CharP (UP U k) p := ultraproductAlgClosed_U1c U k p hchar
  have hlp : l ≠ p := by
    rintro rfl
    exact hl0 0 (CharP.cast_eq_zero (k 0) l)
  obtain ⟨S', pl', hS', ⟨hFF, -⟩, -, -⟩ := ultralimit_function_field U g hstd
  have hrange : ∀ x : Sf, iota x ∈ S' := fun x => by
    have : iota x ∈ (S' : Set (UP U L)) := by rw [hS', ← hiota]; exact ⟨x, rfl⟩
    exact this
  let f : Sf →+* S' :=
    { toFun := fun x => ⟨iota x, hrange x⟩
      map_one' := Subtype.ext (map_one iota)
      map_mul' := fun x y => Subtype.ext (map_mul iota x y)
      map_zero' := Subtype.ext (map_zero iota)
      map_add' := fun x y => Subtype.ext (map_add iota x y) }
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => iota.toRingHom.injective (congrArg Subtype.val hxy), fun z => ?_⟩
    have : (z : UP U L) ∈ Set.range iota := by rw [hiota, ← hS']; exact z.2
    obtain ⟨x, hx⟩ := this
    exact ⟨x, Subtype.ext hx⟩
  have hSf : IsFunField (UP U k) Sf :=
    UnivA.isFunField_transfer (RingEquiv.refl _) (RingEquiv.ofBijective f hbij).symm
      (fun c => by
        apply (RingEquiv.ofBijective f hbij).injective
        rw [RingEquiv.apply_symm_apply]
        exact Subtype.ext (iota.commutes c).symm) hFF
  letI : Algebra (UP U k) E := ((algebraMap Sf E).comp (algebraMap (UP U k) Sf)).toAlgebra
  haveI : IsScalarTower (UP U k) Sf E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hE : IsFunField (UP U k) E := isFunField_of_finiteDimensional₄ hK hSf
  obtain ⟨gE0, hgE0⟩ := PadicSections.K.exists_isGenus_of_isFunField (UP U k) E hE
  exact ⟨(hPA (UP U k) E p l gE0 hK hp hcK hl hlp hE hgE0).1,
    fun gE hgE => (hPA (UP U k) E p l gE hK hp hcK hl hlp hE hgE).2⟩


theorem limitPicardTorsionCount_of_picard_counts
    (hPA : ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (p l : ℕ) (g : ℤ),
      IsAlgClosed K → p.Prime → CharP K p → l.Prime → l ≠ p →
      B.IsFunField K F → B.IsGenus K F g →
        PicHyp K F ∧ Nat.card (B.Pic0Tors K F l) = l ^ (2 * g.toNat)) :
    LimitPicardTorsionCount (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact limit_pic_torsion_count_of_algClosed S nu ze Sf iota pl As hPA ⟨h1, h2, h3, h4, h5, h6, h8, h9, h10, h11, h12, h13, h14, h15⟩

end UltralimitFunctionField
end G
end PadicSections
