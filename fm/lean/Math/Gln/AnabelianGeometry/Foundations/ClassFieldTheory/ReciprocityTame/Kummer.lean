import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Defs
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerRoots

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem tameCharacterIsKummer_holds : TameCharacterIsKummer := by
  intro p hp ka K _ _ _ _ _ hKf et hop n hn0 hpn hpow0
  classical
  let L := constantExtensionSubfield p K
  have hL : ClosureConstantField (K := K) p ≤ L := constantExtensionSubfield_k p K
  have hK : ∀ a : K, algebraMap K (Cl K) a ∈ L := fun a => constantExtensionSubfield_K a
  have hn : 1 ≤ n := hn0
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  obtain ⟨ζ, hζ, hζL⟩ := exists_root_of_closureConstantField_le p L hL n hn hpn
  have : NeZero n := ⟨by omega⟩
  let χ : GK K → Cl K := fun g => (et g : Cl K)
  have hmul : ∀ g ∈ GeometricGroupOfSubfield L, ∀ h ∈ GeometricGroupOfSubfield L, χ (g * h) = χ g * χ h := fun g _ h _ => by
    simp [χ]
  have hpow : ∀ g ∈ GeometricGroupOfSubfield L, χ g ^ n = 1 := fun g _ => by
    simp only [χ]; rw [← Units.val_pow_eq_pow_val, hpow0, Units.val_one]
  let N : Subgroup (GK K) := et.ker
  have hNo : IsOpen (N : Set (GK K)) := hop
  have hN : ∀ g ∈ N, g ∈ GeometricGroupOfSubfield L → χ g = 1 := fun g hg _ => by
    simp only [χ]; rw [MonoidHom.mem_ker.1 hg, Units.val_one]
  have h1 : (1 : GK K) ∈ GeometricGroupOfSubfield L := fun x _ => rfl
  have hχ1 : χ 1 = 1 := by simp [χ]
  let χ' : (Cl K ≃ₐ[L] Cl K) →* Multiplicative (ZMod n) :=
    { toFun := fun σ => Multiplicative.ofAdd (RootOfUnityDiscreteLog hζ (χ (RestrictScalarsAut L hK σ)))
      map_one' := by
        simp only [restrictScalarsAut_one₂, hχ1, rootOfUnityDiscreteLog_one, ofAdd_zero]
      map_mul' := fun σ τ => by
        simp only [restrictScalarsAut_mul]
        rw [hmul _ (restrictScalarsAut_geo L hK σ) _ (restrictScalarsAut_geo L hK τ),
          rootOfUnityDiscreteLog_mul hζ (hpow _ (restrictScalarsAut_geo L hK σ)) (hpow _ (restrictScalarsAut_geo L hK τ)),
          ofAdd_add] }
  obtain ⟨E, hEfd, hEN⟩ := (krullTopology_mem_nhds_one_iff K (Cl K) (N : Set (GK K))).mp
    (hNo.mem_nhds N.one_mem)
  let b := Module.finBasis K E
  let s : Finset (Cl K) := Finset.univ.image (fun i => ((b i : E) : Cl K))
  have hs : ∀ σ : Cl K ≃ₐ[L] Cl K, (∀ a ∈ s, σ a = a) → χ' σ = 1 := by
    intro σ hσ
    have hfix : ∀ i, RestrictScalarsAut L hK σ ((b i : E) : Cl K) = (b i : Cl K) := fun i =>
      hσ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hE : RestrictScalarsAut L hK σ ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have : x = ((⟨x, hx⟩ : E) : Cl K) := rfl
      rw [this, ← b.sum_repr ⟨x, hx⟩, IntermediateField.coe_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [IntermediateField.coe_smul, map_smul, hfix]
    have := hN _ (hEN hE) (restrictScalarsAut_geo L hK σ)
    show Multiplicative.ofAdd (RootOfUnityDiscreteLog hζ (χ (RestrictScalarsAut L hK σ))) = 1
    rw [this, rootOfUnityDiscreteLog_one]; rfl
  let ζL : L := ⟨ζ, hζL⟩
  have hζL' : IsPrimitiveRoot ζL n :=
    IsPrimitiveRoot.of_map_of_injective (f := L.subtype) hζ Subtype.val_injective
  obtain ⟨w, hw0, ⟨f, hf⟩, hσ⟩ :=
    kummerTheoryOrderDividing_holds L (Cl K) (isAlgClosure_subfield_of_algebraMap_mem L hK) n hn ζL hζL' χ' ⟨s, hs⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf
    exact hw0 ((pow_eq_zero_iff (by omega)).mp hf.symm)
  refine ⟨w, hw0, by rw [← hf]; exact f.2, fun g hg => ?_⟩
  have := hσ (GeometricElementAsAut L g hg)
  rw [geometricElementAsAut_apply] at this
  rw [this]
  congr 1
  show ζ ^ (RootOfUnityDiscreteLog hζ (χ (RestrictScalarsAut L hK (GeometricElementAsAut L g hg)))).val = χ g
  rw [restrictScalarsAut_psi]
  exact pow_rootOfUnityDiscreteLog hζ (hpow g hg)


end FunctionFieldLFunctionRoots
end G
end PadicSections
