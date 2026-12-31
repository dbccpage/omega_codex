import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.AdicCompletion.Noetherian
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompletedLocalRing
set_option autoImplicit false
noncomputable section
open IsLocalRing

namespace ArtinGaloisProofs.LocalCompletionUniversal
open ArtinGalois.ReciprocityTheoremAssembly

theorem approx {L : Type} [CommRing L] [IsLocalRing L] [IsNoetherianRing L]
    (x : AdicCompletion (maximalIdeal L) L) (n : ℕ) :
    ∃ l : L, x - algebraMap L _ l ∈ maximalIdeal (AdicCompletion (maximalIdeal L) L) ^ n := by
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
  obtain ⟨l, hl⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal L) n x)
  refine ⟨l, ?_⟩
  rw [← Submodule.restrictScalars_mem L, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal L).fg_of_isNoetherianRing, LinearMap.mem_ker, map_sub, sub_eq_zero]
  obtain ⟨y, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal L) L x
  simp only [AdicCompletion.evalₐ_mk] at hl
  simp only [AdicCompletion.algebraMap_apply]
  have h : (l : L) - y n ∈ (maximalIdeal L ^ n • ⊤ : Submodule L L) := by
    simpa using Ideal.Quotient.eq.1 hl
  refine (Eq.symm ?_)
  change Submodule.Quotient.mk (l : L) = Submodule.Quotient.mk (y n)
  exact (Submodule.Quotient.eq _).2 h

variable {T : Type} [CommRing T] [IsNoetherianRing T] (𝔭 : Ideal T) [𝔭.IsPrime]

local instance instIsNoetherianRingAtPrime : IsNoetherianRing (Localization.AtPrime 𝔭) :=
  IsLocalization.isNoetherianRing 𝔭.primeCompl _ inferInstance

omit [IsNoetherianRing T] in
theorem toHat_eq (a : T) : toHat 𝔭 a =
    algebraMap (Localization.AtPrime 𝔭) (Hat 𝔭) (algebraMap T (Localization.AtPrime 𝔭) a) := rfl

theorem completion_isCompleteNoetherianLocal : IsCompleteNoetherianLocal₆ (Hat 𝔭) :=
  ⟨AdicCompletion.isNoetherianRing_of_isNoetherianRing _, inferInstance,
    AdicCompletion.isAdicComplete_of_fg (maximalIdeal (Localization.AtPrime 𝔭)).fg_of_isNoetherianRing⟩

theorem unit_iff (a : T) : IsUnit (toHat 𝔭 a) ↔ a ∉ 𝔭 :=
  ArtinSoluble.CompletedLocal.isUnit_iff 𝔭 a

theorem injective [IsDomain T] : Function.Injective (toHat 𝔭) := by
  intro a b h
  exact IsLocalization.injective (Localization.AtPrime 𝔭) 𝔭.primeCompl_le_nonZeroDivisors
    (AdicCompletion.of_injective (maximalIdeal (Localization.AtPrime 𝔭)) (Localization.AtPrime 𝔭)
      (by simpa only [toHat_eq, AdicCompletion.algebraMap_apply, ← AdicCompletion.of_apply] using h))

theorem residue (x : Hat 𝔭) : ∃ a, ∃ s ∉ 𝔭, ¬ IsUnit (x * toHat 𝔭 s - toHat 𝔭 a) := by
  obtain ⟨l, hl⟩ := approx x 1
  rw [pow_one] at hl
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔭.primeCompl l
  refine ⟨a, s, s.2, ?_⟩
  have : x * toHat 𝔭 s - toHat 𝔭 a =
      (x - algebraMap _ (Hat 𝔭) (IsLocalization.mk' (Localization.AtPrime 𝔭) a s)) * toHat 𝔭 s := by
    rw [sub_mul, toHat_eq 𝔭 a, toHat_eq 𝔭 s, ← map_mul, IsLocalization.mk'_spec]
  rw [this]
  exact Ideal.mul_mem_right _ _ hl

theorem ext_hom {R : Type} [CommRing R] [IsLocalRing R] [IsHausdorff (maximalIdeal R) R] (G G' : Hat 𝔭 →+* R)
    [IsLocalHom G] [IsLocalHom G'] (h : ∀ a, G (toHat 𝔭 a) = G' (toHat 𝔭 a)) : G = G' := by
  have hL : G.comp (algebraMap (Localization.AtPrime 𝔭) _) = G'.comp (algebraMap (Localization.AtPrime 𝔭) _) :=
    IsLocalization.ringHom_ext 𝔭.primeCompl (RingHom.ext h)
  ext x
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := maximalIdeal R) _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨l, hl⟩ := approx x n
  have key : ∀ (H : Hat 𝔭 →+* R), IsLocalHom H → ∀ y ∈ maximalIdeal (Hat 𝔭) ^ n, H y ∈ maximalIdeal R ^ n :=
    fun H hH y hy => by
      have h1 := Ideal.mem_map_of_mem H hy
      rw [Ideal.map_pow] at h1
      exact Ideal.pow_right_mono (((local_hom_TFAE H).out 1 3).1 hH) n h1
  have := sub_mem (key G ‹_› _ hl) (key G' ‹_› _ hl)
  have e : G (algebraMap _ (Hat 𝔭) l) = G' (algebraMap _ (Hat 𝔭) l) := RingHom.congr_fun hL l
  simpa [e] using this

theorem univ {R : Type} [CommRing R] (hR : IsCompleteNoetherianLocal₆ R) (g : T →+* R) (hg : ∀ a, IsUnit (g a) ↔ a ∉ 𝔭) :
    ∃! G : Hat 𝔭 →+* R, IsLocalHom G ∧ ∀ a, G (toHat 𝔭 a) = g a := by
  obtain ⟨_, _, _⟩ := hR
  obtain ⟨F, hF, hF'⟩ := ArtinSoluble.CompletedLocal.exists_lift 𝔭 g hg
  refine ⟨F, ⟨hF, hF'⟩, ?_⟩
  rintro G ⟨hG, hG'⟩
  exact @ext_hom T _ _ 𝔭 _ R _ _ _ G F hG hF fun a => (hG' a).trans (hF' a).symm

theorem functorial {S : Type} [CommRing S] [IsNoetherianRing S] (f : S →+* T) :
    ∃! F, IsHatMap f (𝔭.comap f) 𝔭 F :=
  univ (𝔭.comap f) (completion_isCompleteNoetherianLocal 𝔭) ((toHat 𝔭).comp f) fun a => unit_iff 𝔭 (f a)

end ArtinGaloisProofs.LocalCompletionUniversal

theorem ArtinGalois.ReciprocityTheoremAssembly.hatBasic_holds : ArtinGalois.ReciprocityTheoremAssembly.HatBasic := fun T _ _ 𝔭 _ =>
  ⟨ArtinGaloisProofs.LocalCompletionUniversal.completion_isCompleteNoetherianLocal 𝔭, fun _ => ArtinGaloisProofs.LocalCompletionUniversal.injective 𝔭, ArtinGaloisProofs.LocalCompletionUniversal.unit_iff 𝔭, ArtinGaloisProofs.LocalCompletionUniversal.residue 𝔭,
    fun R _ hR g hg => ArtinGaloisProofs.LocalCompletionUniversal.univ 𝔭 hR g hg, fun S _ _ f => ArtinGaloisProofs.LocalCompletionUniversal.functorial 𝔭 f⟩
