import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
set_option autoImplicit false
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace ArtinGaloisProofs.PointRingIrreducibility

theorem gaussCoeff {A R : Type} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (φ : A →+* R) (hφ : Function.Injective φ) (Φ : A[X]) (hΦ : Φ.Monic) (f : (FractionRing A)[X])
    (hf : f.Monic) (hd : f ∣ Φ.map (algebraMap A (FractionRing A))) :
    ∃ f' : R[X], f'.Monic ∧ f' ∣ Φ.map φ ∧ f'.natDegree = f.natDegree ∧
      ∀ k (x y : A), f.coeff k * algebraMap A _ y = algebraMap A _ x → f'.coeff k * φ y = φ x := by
  have inj := IsFractionRing.injective R (FractionRing R)
  have hg : Function.Injective ((algebraMap R (FractionRing R)).comp φ) := inj.comp hφ
  let ψ : FractionRing A →+* FractionRing R := IsFractionRing.lift hg
  have e2 : ∀ z, ψ (algebraMap A (FractionRing A) z) = algebraMap R (FractionRing R) (φ z) := fun z => by
    simp [ψ]
  have hcomp : ψ.comp (algebraMap A (FractionRing A)) = (algebraMap R (FractionRing R)).comp φ := by
    ext z; exact e2 z
  have hd' : f.map ψ ∣ (Φ.map φ).map (algebraMap R (FractionRing R)) := by
    rw [Polynomial.map_map, ← hcomp, ← Polynomial.map_map]; exact Polynomial.map_dvd ψ hd
  obtain ⟨f', hf'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (FractionRing R) (hΦ.map φ) hd'
  rw [(hf.map ψ).leadingCoeff, C_1, mul_one] at hf'
  have hm : f'.Monic := inj.monic_map_iff.2 (hf' ▸ hf.map ψ)
  have hdv : f' ∣ Φ.map φ := by
    rw [← modByMonic_eq_zero_iff_dvd hm]
    apply Polynomial.map_injective _ inj
    rw [map_modByMonic _ hm, hf', Polynomial.map_zero, modByMonic_eq_zero_iff_dvd (hf.map ψ)]
    exact hd'
  refine ⟨f', hm, hdv, ?_, fun k x y h => inj ?_⟩
  · rw [← natDegree_map_eq_of_injective inj f', hf', natDegree_map_eq_of_injective ψ.injective]
  · have e1 : ψ (f.coeff k) = algebraMap R (FractionRing R) (f'.coeff k) := by
      rw [← coeff_map, ← hf', coeff_map]
    have h2 := congrArg ψ h
    rw [map_mul, e1, e2, e2] at h2
    rw [map_mul]; exact h2

theorem finite_monic_dvd {S : Type} [CommRing S] [IsDomain S] (Φ : S[X]) (hΦ : Φ.Monic) :
    {g : S[X] | g.Monic ∧ g ∣ Φ}.Finite := by
  classical
  let h : S →+* AlgebraicClosure (FractionRing S) :=
    (algebraMap (FractionRing S) (AlgebraicClosure (FractionRing S))).comp (algebraMap S (FractionRing S))
  have hinj : Function.Injective h :=
    (algebraMap (FractionRing S) (AlgebraicClosure (FractionRing S))).injective.comp (IsFractionRing.injective S _)
  have hF := Finset.finite_toSet ((Multiset.powerset (Φ.map h).roots).map
      fun s => (s.map fun a => X - C a).prod).toFinset
  refine (hF.preimage (Polynomial.map_injective h hinj).injOn).subset ?_
  rintro g ⟨hg, hgd⟩
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_powerset]
  exact ⟨(g.map h).roots, roots.le_of_dvd (hΦ.map h).ne_zero (Polynomial.map_dvd h hgd),
    ((IsAlgClosed.splits (g.map h)).eq_prod_roots_of_monic (hg.map h)).symm⟩

theorem integers_isNoetherianRing_and_integrallyClosed {p : ℕ} [Fact p.Prime] (E : Cf p) (fd : FiniteDimensional ℚ_[p] E) :
    IsNoetherianRing (OE E) ∧ IsIntegrallyClosed (OE E) := by
  obtain ⟨-, ⟨ϖ, h1, h2⟩, hn, -, hl, -, hm⟩ := LocalLiftingRing.oEx p E fd
  have nf : ¬ IsField (OE E) := fun h => by
    have e := IsLocalRing.isField_iff_maximalIdeal_eq.1 h
    have a : (p : OE E) ∈ IsLocalRing.maximalIdeal (OE E) := (hm _).2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    rw [e, Ideal.mem_bot] at a
    exact LocalLiftingRing.l_ne (l := p) (by simpa using congrArg Subtype.val a)
  have mp : (IsLocalRing.maximalIdeal (OE E)).IsPrincipal := ⟨ϖ, le_antisymm
    (fun o ho => Ideal.mem_span_singleton.2 (h2 o ((hm o).1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 ((hm _).2 h1))⟩
  have d : IsDiscreteValuationRing (OE E) := ((IsDiscreteValuationRing.TFAE (OE E) nf).out 1 5).2 mp
  exact ⟨hn, inferInstance⟩

end ArtinGaloisProofs.PointRingIrreducibility
