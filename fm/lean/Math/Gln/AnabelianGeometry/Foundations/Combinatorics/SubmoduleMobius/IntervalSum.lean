import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.OrbitSums
import Gln.AnabelianGeometry.Foundations.Algebra.SymmetricFunctions.Part02
noncomputable section
open Classical Module Order Set
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

def SubspaceMoebiusWeight (q : ℕ) (n : ℕ∞) : ℤ := (-1) ^ n.toNat * (q : ℤ) ^ n.toNat.choose 2

theorem finsum_subspaceMoebiusWeight_coheight (k V : Type) [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    [Nontrivial V] : ∑ᶠ W : Submodule k V, SubspaceMoebiusWeight (Nat.card k) (coheight W) = 0 := by
  rw [← SymmetricFunctionAlgebra.subspaceMoebiusSum_holds k V]
  refine finsum_congr fun W => ?_
  rw [← length_quotient, length_eq_finrank]; simp [SubspaceMoebiusWeight]

theorem finsum_subspaceMoebiusWeight_height (k V : Type) [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    [Nontrivial V] : ∑ᶠ W : Submodule k V, SubspaceMoebiusWeight (Nat.card k) (height W) = 0 := by
  rw [← finsum_subspaceMoebiusWeight_coheight k (Dual k V)]
  let e := Subspace.orderIsoFiniteDimensional (K := k) (V := V)
  refine finsum_eq_of_bijective (fun W => OrderDual.ofDual (e W)) (OrderDual.ofDual.bijective.comp e.bijective) fun W => ?_
  rw [coheight_ofDual, height_orderIso]

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

def QuotientSubmoduleOrderIsoIcc (A B : Submodule R V) (h : A ≤ B) : Submodule R (B ⧸ A.submoduleOf B) ≃o Icc A B :=
  (Submodule.comapMkQRelIso _).trans
  { toFun := fun W => ⟨W.1.map B.subtype, fun x hx => ⟨⟨x, h hx⟩, W.2 hx, rfl⟩, Submodule.map_subtype_le _ _⟩
    invFun := fun W => ⟨W.1.submoduleOf B, fun _ hx => W.2.1 hx⟩
    left_inv := fun W => Subtype.ext (Submodule.comap_map_eq_of_injective B.injective_subtype _)
    right_inv := fun W => Subtype.ext (by
      simp only [Submodule.submoduleOf, Submodule.map_comap_subtype]; exact inf_eq_right.2 W.2.2)
    map_rel_iff' := fun {a b} => Submodule.map_le_map_iff_of_injective B.injective_subtype _ _ }

theorem length_quotient_eq_coheight_Icc {A B : Submodule R V} (W : Icc A B) :
    length R (B ⧸ W.1.submoduleOf B) = coheight W := by
  apply WithBot.coe_injective
  rw [coheight_eq_krullDim_Ici, coe_length, krullDim_eq_of_orderIso (QuotientSubmoduleOrderIsoIcc _ _ W.2.2)]
  exact krullDim_eq_of_orderIso
    { toFun := fun X => ⟨⟨X.1, W.2.1.trans X.2.1, X.2.2⟩, X.2.1⟩
      invFun := fun X => ⟨X.1.1, X.2, X.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

theorem length_quotient_eq_height_Icc {A B : Submodule R V} (W : Icc A B) :
    length R (W.1 ⧸ A.submoduleOf W.1) = height W := by
  apply WithBot.coe_injective
  rw [height_eq_krullDim_Iic, coe_length, krullDim_eq_of_orderIso (QuotientSubmoduleOrderIsoIcc _ _ W.2.1)]
  exact krullDim_eq_of_orderIso
    { toFun := fun X => ⟨⟨X.1, X.2.1, X.2.2.trans W.2.2⟩, X.2.2⟩
      invFun := fun X => ⟨X.1.1, X.1.2.1, X.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

theorem finsum_subspaceMoebiusWeight_eq_zero [IsLocalRing R] [Finite (IsLocalRing.ResidueField R)] {A B : Submodule R V} (h : A ≤ B)
    (hB : B.FG) (hm : ∀ c ∈ IsLocalRing.maximalIdeal R, ∀ x ∈ B, c • x ∈ A) :
    Finite (Icc A B) ∧ (A ≠ B →
      ∑ᶠ W : Icc A B, SubspaceMoebiusWeight (Nat.card (IsLocalRing.ResidueField R)) (length R (B ⧸ W.1.submoduleOf B)) = 0 ∧
      ∑ᶠ W : Icc A B, SubspaceMoebiusWeight (Nat.card (IsLocalRing.ResidueField R)) (length R (W.1 ⧸ A.submoduleOf W.1)) = 0) := by
  have hT : IsTorsionBySet R (B ⧸ A.submoduleOf B) (IsLocalRing.maximalIdeal R) := by
    rintro x ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 (hm c hc x.1 x.2)
  letI : Module (IsLocalRing.ResidueField R) (B ⧸ A.submoduleOf B) := hT.module
  haveI : IsScalarTower R (IsLocalRing.ResidueField R) (B ⧸ A.submoduleOf B) := hT.isScalarTower
  haveI : Module.Finite R B := Module.Finite.iff_fg.2 hB
  haveI : Module.Finite (IsLocalRing.ResidueField R) (B ⧸ A.submoduleOf B) :=
    Module.Finite.of_restrictScalars_finite R _ _
  haveI : Finite (B ⧸ A.submoduleOf B) := Module.finite_of_finite (IsLocalRing.ResidueField R)
  let e := (Submodule.orderIsoOfAlgebraMapSurjective (R := R) (S := IsLocalRing.ResidueField R)
    (M := B ⧸ A.submoduleOf B) IsLocalRing.residue_surjective).trans (QuotientSubmoduleOrderIsoIcc A B h)
  refine ⟨Finite.of_equiv _ e.toEquiv, fun hne => ?_⟩
  haveI : Nontrivial (B ⧸ A.submoduleOf B) := by
    refine Submodule.Quotient.nontrivial_iff.2 fun ht => hne (le_antisymm h fun x hx => ?_)
    have : (⟨x, hx⟩ : B) ∈ A.submoduleOf B := ht ▸ Submodule.mem_top
    exact this
  constructor
  · rw [← finsum_subspaceMoebiusWeight_coheight (IsLocalRing.ResidueField R) (B ⧸ A.submoduleOf B)]
    refine (finsum_eq_of_bijective e e.bijective fun W => ?_).symm
    rw [length_quotient_eq_coheight_Icc, coheight_orderIso]
  · rw [← finsum_subspaceMoebiusWeight_height (IsLocalRing.ResidueField R) (B ⧸ A.submoduleOf B)]
    refine (finsum_eq_of_bijective e e.bijective fun W => ?_).symm
    rw [length_quotient_eq_height_Icc, height_orderIso]
end PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics
