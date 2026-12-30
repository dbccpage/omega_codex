import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.FittingIdeal
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.OfDivisibility
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.BigCohenMacaulay

namespace ArtinSoluble.R.Main

open IsLocalRing Iwasawa

section Ring

variable (R A : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A] [CA.IsBigCM R A]

abbrev nn : Ideal A := (maximalIdeal R).map (algebraMap R A)

theorem nn_complete : IsAdicComplete (nn R A) A :=
  (IsAdicComplete.map_algebraMap_iff _ _).2 (CA.IsBigCM.complete R A)

theorem nn_ne_top : nn R A ≠ ⊤ := CA.IsBigCM.map_ne_top A (maximalIdeal.isMaximal R).ne_top

theorem p_mem_nn (p : ℕ) [PComplete p R] : (p : A) ∈ nn R A := by
  simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap R A) (PComplete.mem_maximalIdeal p R)

theorem nn_nilpotent (a : A ⧸ nn R A) (h : ¬ IsUnit a) : IsNilpotent a := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨n, hn⟩ := CA.IsBigCM.pow_mem R a fun hu => h (hu.map _)
  exact ⟨n, by rwa [← map_pow, Ideal.Quotient.eq_zero_iff_mem]⟩

theorem algebraMap_injective_bigCohenMacaulay [IsDomain R] : Function.Injective (algebraMap R A) := by
  have := CA.IsBigCM.isLocalRing R A
  refine (injective_iff_map_eq_zero _).2 fun a ha => by_contra fun h => one_ne_zero (α := A) ?_
  exact CA.IsBigCM.isSMulRegular A h (by simp [Algebra.smul_def, ha])

end Ring

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : Type} [CommRing A] {n : ℕ} {lam : ℤ_[p]ˣ}

def InFitt {𝔫 : Ideal A} (C : Complexes (D.frame n lam) 𝔫) (t b : Bool) (S : Set (Place p))
    (x : Iwasawa A (Cl D.K.toSubgroup S)) : Prop :=
  ∀ (L : D.Adm n) (M : (C.S t).Matrix L), UnramOutside D.K L.L.U S → ∀ (R : Type) [CommRing R]
    (ψ : Iwasawa A (Cl D.K.toSubgroup S) →+* R) (m : ℕ), 𝔫 ^ m ≤ RingHom.ker (ψ.comp (algebraMap A _)) →
      ψ x ∈ M.fittT (ψ.comp (algebraMap A _)) fun g => D.branch R b g * ψ (of A (toCl _ S g))

theorem mainRep_of_input {X : Slice D} (hX : X.Laws) [Algebra (Iwasawa X.Λ D.Γ) A] [CA.IsBigCM (Iwasawa X.Λ D.Γ) A]
    {C : Complexes (D.frame n lam) (nn (Iwasawa X.Λ D.Γ) A)} {V : MatRep D.GK (ZMod p) A} (I : Input C.toPair V)
    (h : ∀ t b S (hS : D.IsLarge S), D.CStable S → ∀ x, InFitt C t b S x →
      mapCoeff _ (algebraMap _ A) (thetaΓ X t b hS) ∣ x) : Nonempty (MainRep X) := by
  have := nn_complete (Iwasawa X.Λ D.Γ) A
  have := CA.IsBigCM.isLocalRing (Iwasawa X.Λ D.Γ) A
  refine mainRep_of_big hX (algebraMap_injective_bigCohenMacaulay _ A) (Ideal.le_comap_map.trans Ideal.le_radical) I.isLift
    fun E j W hW e t b S hS hc => h t b S hS hc _ fun L M hL R _ ψ m hψ => ?_
  exact I.xi_mem_fittingIdeal M (nn_ne_top _ A) (CA.IsBigCM.pow_mem (Iwasawa X.Λ D.Γ)) (p_mem_nn _ A p) hS.toIsModulus hL
    (hW.isRep hS.toIsModulus) e b ψ hψ

end ArtinSoluble.R.Main
