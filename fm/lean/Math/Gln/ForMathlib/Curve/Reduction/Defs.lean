import Gln.ForMathlib.Curve.Defs
import Gln.ForMathlib.Valuation.Place.Composite
import Gln.ForMathlib.Valuation.Extension.Basic
import Gln.ForMathlib.Valuation.Gauss.Family

open IsLocalRing Module

noncomputable section

namespace Curve

variable {F : Type*} [Field F] (O : ValuationSubring F) (K : Type*) [Field K] [Algebra F K]

@[ext]
structure ConstantReduction where
  ring : ValuationSubring K
  comap_ring : ring.comap (algebraMap F K) = O
  exists_isGaussFamily : ∃ z, ring.valuation.IsGaussFamily F fun _ : Unit ↦ z

namespace ConstantReduction

variable {O K} (V : ConstantReduction O K)

theorem algebraMap_mem_iff (a : F) : algebraMap F K a ∈ V.ring ↔ a ∈ O := by
  rw [← ValuationSubring.mem_comap, V.comap_ring]

instance : Algebra O V.ring :=
  ((algebraMap O K).codRestrict V.ring fun a ↦ (V.algebraMap_mem_iff a).2 a.2).toAlgebra

instance : IsScalarTower O V.ring K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance : IsLocalHom (algebraMap O V.ring) := by
  obtain ⟨W, rfl, _⟩ := V
  exact ⟨fun a unit ↦ (ValuationSubring.valuation_eq_one_iff _ a).2 <|
    (W.isEquiv_valuation_comap _).eq_one_iff_eq_one.2 ((W.valuation_eq_one_iff _).1 unit)⟩

abbrev Residue : Type _ := ResidueField V.ring

def red (f : K) : V.Residue := V.ring.reduce f

theorem red_of_mem {f : K} (hf : f ∈ V.ring) : V.red f = residue V.ring ⟨f, hf⟩ :=
  dif_pos hf

theorem isAlgHomOn_red : IsAlgHomOn O V.red V.ring where
  __ := IsRingHomOn.of_ringHom (residue V.ring) fun f ↦ V.red_of_mem f.2
  algebraMap_mem a := (algebraMap O V.ring a).2
  map_algebraMap a := V.red_of_mem (algebraMap O V.ring a).2

variable {V} in
theorem red_smul {f : K} (a : O) (hf : f ∈ V.ring) : V.red (a • f) = residue O a • V.red f :=
  (V.isAlgHomOn_red.map_smul a hf).trans (algebraMap_smul (ResidueField O) a _).symm

end ConstantReduction

end Curve
