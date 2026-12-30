import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Algebraicity
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.GenusPlacesStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G

open B

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem constExtFunField_algAll (x : K) (hK : Algebra.IsAlgebraic (IntermediateField.adjoin ka {x}) K) :
    letI := constantExtensionAlgebra ka K
    Algebra.IsAlgebraic (IntermediateField.adjoin (closureConstantSubfield ka K) {algebraMap K (ConstantFieldCompositum₃ ka K) x}) (ConstantFieldCompositum₃ ka K) := by
  letI := constantExtensionAlgebra ka K
  let F := IntermediateField.adjoin (closureConstantSubfield ka K) {algebraMap K (ConstantFieldCompositum₃ ka K) x}
  let φ : ConstantFieldCompositum₃ ka K →ₐ[closureConstantSubfield ka K] AlgebraicClosure K :=
    { toRingHom := algebraMap (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K), commutes' := fun _ => rfl }
  let G' := F.map φ
  let G : Subfield (AlgebraicClosure K) := G'.toSubfield
  have hcG : closureConstantSubfield ka K ≤ G := fun c hc =>
    ⟨algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) ⟨c, hc⟩, F.algebraMap_mem _, rfl⟩
  have hxG : algebraMap K (AlgebraicClosure K) x ∈ G :=
    ⟨algebraMap K (ConstantFieldCompositum₃ ka K) x, IntermediateField.mem_adjoin_simple_self _ _, rfl⟩
  let Cl : IntermediateField K (AlgebraicClosure K) :=
    (algebraicClosure G (AlgebraicClosure K)).toSubfield.toIntermediateField
      (fun k => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap_of_constants_le ka K x hK G hcG hxG k))
  have hKk : ConstantFieldCompositum₃ ka K ≤ Cl := IntermediateField.adjoin_le_iff.2 (fun c hc =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨c, hcG (Subfield.subset_closure hc)⟩ : G)))
  let e := IntermediateField.equivMap F φ
  letI : Algebra F (AlgebraicClosure K) :=
    ((algebraMap (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K)).comp (algebraMap F (ConstantFieldCompositum₃ ka K))).toAlgebra
  refine ⟨fun y => ?_⟩
  have hy : IsAlgebraic G (y : AlgebraicClosure K) := mem_algebraicClosure_iff.1 (hKk y.2)
  have hy2 : IsAlgebraic F (algebraMap (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) y) :=
    hy.ringHom_of_comp_eq (S := F) (B := AlgebraicClosure K) (e.symm.toRingEquiv.toRingHom : G →+* F)
      (RingHom.id _) e.symm.injective (by
        ext z
        exact congrArg Subtype.val (e.apply_symm_apply (z : G')))
  show IsAlgebraic F y
  obtain ⟨p, hp0, hp⟩ := hy2
  refine ⟨p, hp0, (algebraMap (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K)).injective ?_⟩
  rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
  exact hp

end

end G
end PadicSections

namespace PadicSections
namespace G

open B

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem constantExtension_fg (hK : (⊤ : IntermediateField ka K).FG) :
    letI := constantExtensionAlgebra ka K
    (⊤ : IntermediateField (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)).FG := by
  letI := constantExtensionAlgebra ka K
  obtain ⟨t, ht⟩ := hK
  classical
  refine ⟨t.image (algebraMap K (ConstantFieldCompositum₃ ka K)), ?_⟩
  let F := IntermediateField.adjoin (closureConstantSubfield ka K) (↑(t.image (algebraMap K (ConstantFieldCompositum₃ ka K))) : Set (ConstantFieldCompositum₃ ka K))
  let φ : ConstantFieldCompositum₃ ka K →ₐ[closureConstantSubfield ka K] AlgebraicClosure K :=
    { toRingHom := algebraMap (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K), commutes' := fun _ => rfl }
  let G' := F.map φ
  let G : Subfield (AlgebraicClosure K) := G'.toSubfield
  have hcG : closureConstantSubfield ka K ≤ G := fun c hc =>
    ⟨algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) ⟨c, hc⟩, F.algebraMap_mem _, rfl⟩
  let C : IntermediateField ka K :=
    (G.comap (algebraMap K (AlgebraicClosure K))).toIntermediateField
      (fun c => hcG (algebraMap_algebraMap_mem_constants ka K c))
  have htC : IntermediateField.adjoin ka (↑t : Set K) ≤ C := IntermediateField.adjoin_le_iff.2
    (fun s hs => ⟨algebraMap K (ConstantFieldCompositum₃ ka K) s,
      IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs)), rfl⟩)
  rw [ht] at htC
  let GK : IntermediateField K (AlgebraicClosure K) :=
    G.toIntermediateField (fun k => htC (IntermediateField.mem_top (x := k)))
  have hKk : ConstantFieldCompositum₃ ka K ≤ GK := IntermediateField.adjoin_le_iff.2 (fun c hc => hcG (Subfield.subset_closure hc))
  rw [eq_top_iff]
  intro y _
  obtain ⟨w, hw, hwy⟩ := (IntermediateField.mem_map F).1 (hKk y.2)
  have : w = y := Subtype.ext hwy
  exact this ▸ hw

theorem constantExtension_isFunField (hK : IsFunField ka K) :
    letI := constantExtensionAlgebra ka K
    IsFunField (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) := by
  letI := constantExtensionAlgebra ka K
  obtain ⟨hfg, ⟨x, hx, halg⟩, -⟩ := hK
  exact ⟨constantExtension_fg ka K hfg, ⟨algebraMap K (ConstantFieldCompositum₃ ka K) x, constantExtension_transcendental ka K x hx,
    constExtFunField_algAll ka K x halg⟩, fun a ha => constExtFunField_closed ka K a ha⟩

end

end G
end PadicSections

namespace PadicSections
namespace G

open B

theorem global_towHyp (hG : ConstExtGenusGe) (hP : ConstExtPlacesCard) (p l : ℕ) (ka K : Type) [Field ka]
    [Finite ka] [Field K] [Algebra ka K] (S : Finset (HPlace ka K)) (g : ℤ) (hp : p.Prime)
    (hl : l.Prime) (hlp : l ≠ p) (hc : CharP ka p) (hK : IsFunField ka K) (hg : IsGenus ka K g)
    (hS : 0 < 2 * g - 2 + hcDegS S) :
    letI := constantExtensionAlgebra ka K
    twTowHyp (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) l (constantExtensionPlacesOver ka K S) := by
  letI := constantExtensionAlgebra ka K
  have hcA : CharP (AlgebraicClosure K) p :=
    charP_of_injective_algebraMap (algebraMap ka (AlgebraicClosure K)).injective p
  have hl0 : (l : closureConstantSubfield ka K) ≠ 0 := by
    intro h
    have h1 : (l : AlgebraicClosure K) = 0 := by
      rw [← map_natCast (closureConstantSubfield ka K).subtype l, h, map_zero]
    have h2 := (CharP.cast_eq_zero_iff (AlgebraicClosure K) p l).1 h1
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h2).symm
  exact ⟨isAlgClosed_closureConstantSubfield ka K, closureConstantSubfield_isAlgebraicOverFiniteField ka K, constantExtension_isFunField ka K hK, inferInstance,
    Algebra.IsAlgebraic.tower_top (K := K) (ConstantFieldCompositum₃ ka K), hl, hl0, global_hypS hG hP ka K S g hK hg hS⟩

end G
end PadicSections

end
