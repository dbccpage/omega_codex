import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.GaussRing
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains

noncomputable section
namespace ArtinSoluble.R.SliceRing
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {d : ℕ} (A : SliceRing p d)
  (T : Type) [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T]

omit [IsMulTorsionFree T] in
theorem gaussPrime_eq : A.gaussPrime T = A.𝔓.map (algebraMap _ _) := by
  rw [gaussPrime, Iwasawa.ker_mapCoeff _ (Ideal.fg_of_isNoetherianRing _), Ideal.mk_ker]

theorem exists_uniformiser_𝔬 : ∃ ϖ : A.𝔬 T, maximalIdeal (A.𝔬 T) = Ideal.span {ϖ} := by
  have := CA.isDiscreteValuationRing_of_height_one A.𝔓 A.height_eq
  let f : A.Λ →+* A.𝔬 T := (algebraMap (Iwasawa A.Λ T) _).comp (algebraMap _ _)
  have hf (s : A.𝔓.primeCompl) : IsUnit (f s) := by
    simp only [f, RingHom.comp_apply]
    refine (CompletedLocal.isUnit_iff (A.gaussPrime T) _).2 fun h => s.2 ?_
    rw [gaussPrime, RingHom.mem_ker, Iwasawa.mapCoeff_algebraMap, FaithfulSMul.algebraMap_eq_zero_iff] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  let F : Localization.AtPrime A.𝔓 →+* A.𝔬 T := IsLocalization.lift hf
  obtain ⟨ϖ, h⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime A.𝔓)
  refine ⟨F ϖ, ?_⟩
  rw [← Set.image_singleton, ← Ideal.map_span, ← h.maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_map, IsLocalization.lift_comp, CompletedLocal.maximalIdeal_eq, ← Ideal.map_map, ← gaussPrime_eq]

theorem exists_𝔬_lift {B : Type} [CommRing B] [IsDomain B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]
    (hp : (p : B) ≠ 0) (f : Iwasawa A.Λ T →+* B)
    (hf : ∀ a, IsUnit (f a) ↔ Iwasawa.mapCoeff T (Ideal.Quotient.mk A.𝔓) a ≠ 0) :
    ∃ F : A.𝔬 T →+* B, IsLocalHom F ∧ Function.Injective F ∧ ∀ a, F (algebraMap _ _ a) = f a := by
  obtain ⟨F, h1, h2⟩ := CompletedLocal.exists_lift (A.gaussPrime T) f hf
  obtain ⟨ϖ, h⟩ := A.exists_uniformiser_𝔬 T
  refine ⟨F, h1, CompletedLocal.injective_of_principal h F (x := p) ?_ (by simpa using hp), h2⟩
  have : (p : Iwasawa A.Λ T) ∈ A.gaussPrime T := by simp [gaussPrime]
  rw [CompletedLocal.maximalIdeal_eq]
  simpa using Ideal.mem_map_of_mem (algebraMap _ (A.𝔬 T)) this

instance : CharZero (A.𝔬 T) := by
  have h1 : Function.Injective (CompletedLocal.ofLoc (A.gaussPrime T)) :=
    AdicCompletion.of_injective (maximalIdeal (Localization.AtPrime (A.gaussPrime T))) (Localization.AtPrime (A.gaussPrime T))
  have : CharZero (Localization.AtPrime (A.gaussPrime T)) :=
    charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective (Iwasawa A.Λ T) _)
  exact charZero_of_injective_ringHom h1

instance : IsDomain (A.𝔬 T) := by
  obtain ⟨ϖ, h⟩ := A.exists_uniformiser_𝔬 T
  have : ¬ IsNilpotent (p : A.𝔬 T) := fun ⟨n, hn⟩ => pow_ne_zero n (Fact.out : p.Prime).ne_zero (by exact_mod_cast hn)
  rw [nilpotent_iff_mem_prime] at this
  push Not at this
  obtain ⟨J, _, hJ⟩ := this
  refine (CompletedLocal.injective_of_principal h (Ideal.Quotient.mk J) (x := p) ?_
    (mt Ideal.Quotient.eq_zero_iff_mem.1 hJ)).isDomain _
  have : (p : Iwasawa A.Λ T) ∈ A.gaussPrime T := by simp [gaussPrime]
  rw [CompletedLocal.maximalIdeal_eq]
  simpa using Ideal.mem_map_of_mem (algebraMap _ (A.𝔬 T)) this

end ArtinSoluble.R.SliceRing
