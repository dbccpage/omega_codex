import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.CompleteNakayama
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.AdicCompletionFacts
open IsLocalRing ArtinGalois.ReciprocityTheoremAssembly

section hat
variable {T : Type} [CommRing T] [IsNoetherianRing T] (𝔭 : Ideal T) [𝔭.IsPrime]

theorem toHat_eq (a : T) :
    toHat 𝔭 a = algebraMap (Localization.AtPrime 𝔭) (Hat 𝔭) (algebraMap T _ a) := rfl

theorem isUnit_toHat_iff (a : T) : IsUnit (toHat 𝔭 a) ↔ a ∉ 𝔭 := by
  rw [toHat_eq, isUnit_map_iff]
  exact IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔭 a

theorem toHat_mem_iff (a : T) : toHat 𝔭 a ∈ maximalIdeal (Hat 𝔭) ↔ a ∈ 𝔭 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_toHat_iff, not_not]

theorem maxHat_eq : maximalIdeal (Hat 𝔭) = 𝔭.map (toHat 𝔭) := by
  have e : toHat 𝔭 = (algebraMap (Localization.AtPrime 𝔭) (Hat 𝔭)).comp (algebraMap T _) := RingHom.ext fun _ => rfl
  rw [AdicCompletion.maximalIdeal_eq_map, e, ← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal]

end hat

section overS
variable {S T : Type} [CommRing S] [CommRing T] [IsNoetherianRing S] [IsNoetherianRing T] [Algebra S T]
  [Module.Finite S T] (𝔮 : Ideal S) [𝔮.IsPrime] (𝔭 : Ideal T) [𝔭.IsPrime]

theorem comap_eq (F : Hat 𝔮 →+* Hat 𝔭) (hF : IsHatMap (algebraMap S T) 𝔮 𝔭 F) :
    𝔭.comap (algebraMap S T) = 𝔮 := by
  ext a
  have h1 := isUnit_toHat_iff 𝔮 a
  have h2 := isUnit_toHat_iff 𝔭 (algebraMap S T a)
  haveI := hF.1
  have h3 : IsUnit (toHat 𝔭 (algebraMap S T a)) ↔ IsUnit (toHat 𝔮 a) := by
    rw [← hF.2]; exact isUnit_map_iff F _
  rw [Ideal.mem_comap]
  exact not_iff_not.1 (h2.symm.trans (h3.trans h1))

theorem exists_inv (h : 𝔭.comap (algebraMap S T) = 𝔮) (s : T) (hs : s ∉ 𝔭) :
    ∃ u : S, u ∉ 𝔮 ∧ ∃ t : T, algebraMap S T u - s * t ∈ 𝔭 := by
  have hlt := CompatibilityTheory.Ideal.comap_lt_comap_of_integral_mem_sdiff (R := S) (I := 𝔭) (J := 𝔭 ⊔ Ideal.span {s})
    le_sup_left (x := s) ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton_self s), hs⟩
    (Algebra.IsIntegral.isIntegral s)
  obtain ⟨u, hu, hu'⟩ := SetLike.exists_of_lt hlt
  rw [h] at hu'
  rw [Ideal.mem_comap] at hu
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hu
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  refine ⟨u, hu', t, ?_⟩
  rw [← e]; convert hy using 1; ring

theorem exists_pow_le (h : 𝔭.comap (algebraMap S T) = 𝔮) :
    ∃ k, maximalIdeal (Localization.AtPrime 𝔭) ^ k ≤
      (𝔮.map (algebraMap S T)).map (algebraMap T (Localization.AtPrime 𝔭)) := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro P ⟨hJP, hP⟩
  let P' := P.comap (algebraMap T (Localization.AtPrime 𝔭))
  have hP'le : P' ≤ 𝔭 := fun x hx =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔭 x).1 (IsLocalRing.le_maximalIdeal hP.ne_top hx)
  have hq : 𝔮 ≤ P'.comap (algebraMap S T) := fun a ha =>
    hJP (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha))
  have heq : P' = 𝔭 := by
    by_contra hne
    obtain ⟨x, hx, hx'⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hP'le hne)
    have hlt := CompatibilityTheory.Ideal.comap_lt_comap_of_integral_mem_sdiff (R := S) hP'le (x := x) ⟨hx, hx'⟩
      (Algebra.IsIntegral.isIntegral x)
    rw [h] at hlt
    exact absurd hq (not_le_of_gt hlt)
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  exact (Ideal.map_mono heq.ge).trans Ideal.map_comap_le

variable {𝔮 𝔭} in
theorem maxHat_pow_le (F : Hat 𝔮 →+* Hat 𝔭) (hF : IsHatMap (algebraMap S T) 𝔮 𝔭 F) :
    ∃ k, maximalIdeal (Hat 𝔭) ^ k ≤ (maximalIdeal (Hat 𝔮)).map F := by
  obtain ⟨k, hk⟩ := exists_pow_le 𝔮 𝔭 (comap_eq 𝔮 𝔭 F hF)
  refine ⟨k, ?_⟩
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
  refine (Ideal.map_mono hk).trans (le_of_eq ?_)
  rw [maxHat_eq 𝔮, Ideal.map_map, Ideal.map_map, Ideal.map_map]
  exact congrArg (fun f => Ideal.map f 𝔮) (RingHom.ext fun a => (hF.2 a).symm)

end overS
end ArtinGaloisProofs.AdicCompletionFacts
