import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas

noncomputable section
namespace ArtinSoluble
open IsLocalRing

variable {A : Type} [CommRing A] (𝔮 : Ideal A) [𝔮.IsPrime]

def CompletedLocal : Type := AdicCompletion (maximalIdeal (Localization.AtPrime 𝔮)) (Localization.AtPrime 𝔮)

namespace CompletedLocal

theorem exists_lift_adic {R S : Type} [CommRing R] [CommRing S] (J : Ideal R) (I : Ideal S) [IsAdicComplete I S]
    (f : R →+* S) (h : J ≤ I.comap f) : ∃ F : AdicCompletion J R →+* S, ∀ a, F (algebraMap R _ a) = f a := by
  have hle (n : ℕ) : J ^ n ≤ (I ^ n).comap f := (Ideal.pow_right_mono h n).trans (Ideal.le_comap_pow _ _)
  let g (n : ℕ) := (Ideal.quotientMap (I ^ n) f (hle n)).comp (AdicCompletion.evalₐ J n).toRingHom
  have hg (n a) : g n (algebraMap R _ a) = Ideal.Quotient.mk _ (f a) := by simp [g]
  refine ⟨IsAdicComplete.liftRingHom I g (fun {m n} hmn => RingHom.ext fun z => ?_), fun a => ?_⟩
  · obtain ⟨z, rfl⟩ := AdicCompletion.mk_surjective J R z
    have := congrArg (Ideal.quotientMap (I ^ m) f (hle m)) (AdicCompletion.Ideal.mk_eq_mk J hmn z)
    simpa [g] using this
  · rw [IsHausdorff.eq_iff_smodEq (I := I)]
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, IsAdicComplete.mk_liftRingHom, hg]

instance instCommRing : CommRing (CompletedLocal 𝔮) := inferInstanceAs (CommRing (AdicCompletion _ _))
instance instAlgebra : Algebra A (CompletedLocal 𝔮) := inferInstanceAs (Algebra A (AdicCompletion _ _))

def ofLoc : Localization.AtPrime 𝔮 →+* CompletedLocal 𝔮 := algebraMap _ (AdicCompletion _ (Localization.AtPrime 𝔮))

@[simp] theorem ofLoc_algebraMap (a : A) : ofLoc 𝔮 (algebraMap A _ a) = algebraMap A _ a := rfl

variable [IsNoetherianRing A]

instance instIsLocalRing : IsLocalRing (CompletedLocal 𝔮) :=
  inferInstanceAs (IsLocalRing (AdicCompletion (maximalIdeal (Localization.AtPrime 𝔮)) (Localization.AtPrime 𝔮)))

instance instIsAdicCompleteMaximalIdeal : IsAdicComplete (maximalIdeal (CompletedLocal 𝔮)) (CompletedLocal 𝔮) :=
  AdicCompletion.isAdicComplete_of_fg (maximalIdeal (Localization.AtPrime 𝔮)).fg_of_isNoetherianRing

instance : IsLocalHom (ofLoc 𝔮) :=
  AdicCompletion.algebraMap_isLocalHom_of_fg (maximalIdeal (Localization.AtPrime 𝔮)).fg_of_isNoetherianRing

theorem maximalIdeal_eq : maximalIdeal (CompletedLocal 𝔮) = 𝔮.map (algebraMap A _) := by
  have : maximalIdeal (CompletedLocal 𝔮) = (maximalIdeal _).map (ofLoc 𝔮) :=
    AdicCompletion.maximalIdeal_eq_map (R := Localization.AtPrime 𝔮)
  rw [this, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]; rfl

theorem isUnit_iff (a : A) : IsUnit (algebraMap A (CompletedLocal 𝔮) a) ↔ a ∉ 𝔮 := by
  rw [← ofLoc_algebraMap, isUnit_map_iff (ofLoc 𝔮)]
  exact IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔮 a

theorem exists_lift {B : Type} [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] (f : A →+* B)
    (hf : ∀ a, IsUnit (f a) ↔ a ∉ 𝔮) :
    ∃ F : CompletedLocal 𝔮 →+* B, IsLocalHom F ∧ ∀ a, F (algebraMap A _ a) = f a := by
  obtain ⟨F, hF⟩ : ∃ F : CompletedLocal 𝔮 →+* B, ∀ a, F (algebraMap A _ a) = f a := by
    obtain ⟨F, hF⟩ := exists_lift_adic (maximalIdeal (Localization.AtPrime 𝔮)) (maximalIdeal B)
      (IsLocalization.lift (M := 𝔮.primeCompl) (g := f) fun s => (hf s).2 s.2) (by
        rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
        intro a ha
        simpa [hf] using ha)
    exact ⟨F, fun a => (hF (algebraMap A _ a)).trans (by simp)⟩
  refine ⟨F, ((local_hom_TFAE F).out 1 4).2 ?_, hF⟩
  rw [maximalIdeal_eq, Ideal.map_le_iff_le_comap]
  intro a ha
  simpa [hF, hf] using ha

theorem injective_of_principal {O B : Type} [CommRing O] [IsLocalRing O] [IsHausdorff (maximalIdeal O) O] [CommRing B]
    [IsDomain B] {ϖ : O} (h : maximalIdeal O = Ideal.span {ϖ}) (F : O →+* B) {x : O} (hx : x ∈ maximalIdeal O)
    (hF : F x ≠ 0) : Function.Injective F := by
  have hϖ : F ϖ ≠ 0 := ne_zero_of_dvd_ne_zero hF (map_dvd F (Ideal.mem_span_singleton.1 (h ▸ hx)))
  rw [injective_iff_map_eq_zero]
  intro z hz
  refine IsHausdorff.haus ‹IsHausdorff (maximalIdeal O) O› z fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, h, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨t, rfl⟩ := ih
    have ht : F t = 0 := by simpa [hϖ] using hz
    have : t ∈ maximalIdeal O := fun hu => (hu.map F).ne_zero ht
    rw [pow_succ]
    exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 (h ▸ this))

end CompletedLocal
end ArtinSoluble
