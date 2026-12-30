import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.CongruentToConstant

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem constant_eq_of_valuation_sub_lt_one (W : ValuationSubring (ConstantFieldCompositum₃ ka K)) (x : ConstantFieldCompositum₃ ka K) (c d : closureConstantSubfield ka K)
    (hc : W.valuation (x - ConstantInConstExt ka K c) < 1) (hd : W.valuation (x - ConstantInConstExt ka K d) < 1) :
    c = d := by
  by_contra hne
  have h1 : W.valuation (ConstantInConstExt ka K (c - d)) = 1 := valuation_constantInConstExt W _ (sub_ne_zero.2 hne)
  have e : ConstantInConstExt ka K (c - d) = (x - ConstantInConstExt ka K d) - (x - ConstantInConstExt ka K c) := by
    rw [constantInConstExt_sub]; ring
  have : W.valuation (ConstantInConstExt ka K (c - d)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hd hc)
  rw [h1] at this; exact lt_irrefl _ this

variable (V : HPlace ka K) [FiniteDimensional ka (V.ring ⧸ (V.max).comap V.ring.subtype)]
  (W : ValuationSubring (ConstantFieldCompositum₃ ka K)) (hW : W.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1)

def ResidueConstant (a : V.1) : closureConstantSubfield ka K := Classical.choose (exists_valuation_sub_constant_lt_one V W hW a.1 a.2)

theorem valuation_sub_residueConstant_lt_one (a : V.1) :
    W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) a - ConstantInConstExt ka K (ResidueConstant V W hW a)) < 1 :=
  Classical.choose_spec (exists_valuation_sub_constant_lt_one V W hW a.1 a.2)

theorem valuation_sub_lt_one_iff_eq_residueConstant (a : V.1) (c : closureConstantSubfield ka K) :
    W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) a - ConstantInConstExt ka K c) < 1 ↔ c = ResidueConstant V W hW a := by
  constructor
  · intro h; exact constant_eq_of_valuation_sub_lt_one W _ _ _ h (valuation_sub_residueConstant_lt_one V W hW a)
  · rintro rfl; exact valuation_sub_residueConstant_lt_one V W hW a

theorem algebraMap_mem_constExt_of_comap_eq (hW : W.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1) (a : V.1) : algebraMap K (ConstantFieldCompositum₃ ka K) a ∈ W := by
  rw [← ValuationSubring.mem_comap (f := algebraMap K (ConstantFieldCompositum₃ ka K)), hW]; exact a.2

def ResidueConstantHom : V.1 →+* closureConstantSubfield ka K where
  toFun := ResidueConstant V W hW
  map_one' := by
    symm; rw [← valuation_sub_lt_one_iff_eq_residueConstant]
    rw [show ConstantInConstExt ka K 1 = 1 from Subtype.ext rfl]
    simp
  map_mul' := fun a b => by
    symm; rw [← valuation_sub_lt_one_iff_eq_residueConstant, constantInConstExt_mul]
    have e : algebraMap K (ConstantFieldCompositum₃ ka K) ((a * b : V.1) : K) -
        ConstantInConstExt ka K (ResidueConstant V W hW a) * ConstantInConstExt ka K (ResidueConstant V W hW b) =
        algebraMap K (ConstantFieldCompositum₃ ka K) a * (algebraMap K (ConstantFieldCompositum₃ ka K) b - ConstantInConstExt ka K (ResidueConstant V W hW b)) +
        ConstantInConstExt ka K (ResidueConstant V W hW b) *
          (algebraMap K (ConstantFieldCompositum₃ ka K) a - ConstantInConstExt ka K (ResidueConstant V W hW a)) := by
      rw [MulMemClass.coe_mul, map_mul]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      calc _ ≤ 1 * W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) b - ConstantInConstExt ka K (ResidueConstant V W hW b)) :=
            mul_le_mul_left ((ValuationSubring.valuation_le_one_iff _ _).2 (algebraMap_mem_constExt_of_comap_eq V W hW a)) _
        _ < 1 := by rw [one_mul]; exact valuation_sub_residueConstant_lt_one V W hW b
    · rw [map_mul]
      calc _ ≤ 1 * W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) a - ConstantInConstExt ka K (ResidueConstant V W hW a)) :=
            mul_le_mul_left ((ValuationSubring.valuation_le_one_iff _ _).2 (constantInConstExt_mem_valuationSubring W _)) _
        _ < 1 := by rw [one_mul]; exact valuation_sub_residueConstant_lt_one V W hW a
  map_zero' := by
    symm; rw [← valuation_sub_lt_one_iff_eq_residueConstant]
    rw [show ConstantInConstExt ka K 0 = 0 from Subtype.ext rfl]
    simp
  map_add' := fun a b => by
    symm; rw [← valuation_sub_lt_one_iff_eq_residueConstant, constantInConstExt_add]
    have e : algebraMap K (ConstantFieldCompositum₃ ka K) ((a + b : V.1) : K) -
        (ConstantInConstExt ka K (ResidueConstant V W hW a) + ConstantInConstExt ka K (ResidueConstant V W hW b)) =
        (algebraMap K (ConstantFieldCompositum₃ ka K) a - ConstantInConstExt ka K (ResidueConstant V W hW a)) +
        (algebraMap K (ConstantFieldCompositum₃ ka K) b - ConstantInConstExt ka K (ResidueConstant V W hW b)) := by
      rw [AddMemClass.coe_add, map_add]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (valuation_sub_residueConstant_lt_one V W hW a) (valuation_sub_residueConstant_lt_one V W hW b))

end G
end PadicSections

end

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
  (V : HPlace ka K) [FiniteDimensional ka (V.ring ⧸ (V.max).comap V.ring.subtype)]
  (W : ValuationSubring (ConstantFieldCompositum₃ ka K)) (hW : W.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1)

theorem isLocalHom_residueConstantHom : IsLocalHom (ResidueConstantHom V W hW) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ IsLocalRing.maximalIdeal V.1 := hna
  rw [ValuationSubring.valuation_lt_one_iff] at hm
  have h1 : W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) a) < 1 := (valuation_algebraMap_lt_one_iff_of_comap_eq₄ V.1 W hW _).2 hm
  have h0 : (0 : closureConstantSubfield ka K) = ResidueConstant V W hW a := by
    rw [← valuation_sub_lt_one_iff_eq_residueConstant, show ConstantInConstExt ka K 0 = 0 from Subtype.ext rfl, sub_zero]; exact h1
  have : ResidueConstantHom V W hW a = 0 := h0.symm
  rw [this] at ha
  exact not_isUnit_zero ha

def ResidueFieldEmbedding :
    letI := PlaceResidueAlgebra V
    letI := ConstantsAlgebra₂ ka K
    IsLocalRing.ResidueField V.1 →ₐ[ka] closureConstantSubfield ka K :=
  letI := PlaceResidueAlgebra V
  letI := ConstantsAlgebra₂ ka K
  haveI := isLocalHom_residueConstantHom V W hW
  AlgHom.mk (IsLocalRing.ResidueField.lift (ResidueConstantHom V W hW)) (fun c => by
    show IsLocalRing.ResidueField.lift (ResidueConstantHom V W hW)
      (IsLocalRing.residue V.1 (BaseToValuationRing V c)) = _
    rw [IsLocalRing.ResidueField.lift_residue_apply]
    symm
    show _ = ResidueConstant V W hW _
    rw [← valuation_sub_lt_one_iff_eq_residueConstant]
    have : algebraMap K (ConstantFieldCompositum₃ ka K) (BaseToValuationRing V c) - ConstantInConstExt ka K (algebraMap ka (closureConstantSubfield ka K) c) = 0 := by
      apply Subtype.ext
      show algebraMap K (AlgebraicClosure K) (algebraMap ka K c) - algebraMap ka (AlgebraicClosure K) c = 0
      rw [← IsScalarTower.algebraMap_apply, sub_self]
    rw [this, map_zero]; exact zero_lt_one)

theorem residueFieldEmbedding_res (a : V.1) :
    ResidueFieldEmbedding V W hW (IsLocalRing.residue V.1 a) = ResidueConstant V W hW a := by
  haveI := isLocalHom_residueConstantHom V W hW
  exact IsLocalRing.ResidueField.lift_residue_apply _ a

end G
end PadicSections

end
