import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.GeometricGroupAutomorphisms
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Kummer

noncomputable section

namespace PadicSections
namespace G

open HE

theorem exists_root_of_closureConstantField_le {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (Cl K) p]
    (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L) (n : ℕ) (hn : 1 ≤ n) (hpn : ¬ p ∣ n) :
    ∃ ζ : Cl K, IsPrimitiveRoot ζ n ∧ ζ ∈ L := by
  have : NeZero (n : Cl K) := ⟨by rw [Ne, CharP.cast_eq_zero_iff (Cl K) p]; exact hpn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Cl K) n
  refine ⟨ζ, hζ, hL (Subfield.subset_closure ?_)⟩
  have hco : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpn
  refine ⟨n.totient, Nat.totient_pos.mpr (by omega), ?_⟩
  have hm : p ^ n.totient ≡ 1 [MOD n] := Nat.ModEq.pow_totient hco
  rw [pow_eq_pow_mod_of_pow_eq_one₇ hζ.pow_eq_one, hm, ← pow_eq_pow_mod_of_pow_eq_one₇ hζ.pow_eq_one, pow_one]


theorem kummer_root_of_unramified_character : UnramifiedCharIsKummerChar := by
  intro p ka K _ _ _ _ _ L hL hctx n hn hpn χ hχ
  classical
  obtain ⟨hp, -, hK, -, -⟩ := hctx
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  obtain ⟨ζ, hζ, hζL⟩ := exists_root_of_closureConstantField_le p L hL n hn hpn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hmul, hpow, ⟨N, hNo, hN⟩, -⟩ := hχ
  have h1 : (1 : GK K) ∈ GeometricGroupOfSubfield L := fun x _ => rfl
  have hχ1 : χ 1 = 1 := by
    have e := hmul 1 h1 1 h1
    rw [one_mul] at e
    have h0 : χ 1 ≠ 0 := by
      intro h; have := hpow 1 h1; rw [h, zero_pow (by omega)] at this; exact zero_ne_one this
    exact (mul_eq_right₀ h0).mp e.symm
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
  refine ⟨f, hf0, w, hf.symm, fun g hg => ?_⟩
  have := hσ (GeometricElementAsAut L g hg)
  rw [geometricElementAsAut_apply] at this
  rw [this]
  congr 1
  show ζ ^ (RootOfUnityDiscreteLog hζ (χ (RestrictScalarsAut L hK (GeometricElementAsAut L g hg)))).val = χ g
  rw [restrictScalarsAut_psi]
  exact pow_rootOfUnityDiscreteLog hζ (hpow g hg)

end G
end PadicSections

end
