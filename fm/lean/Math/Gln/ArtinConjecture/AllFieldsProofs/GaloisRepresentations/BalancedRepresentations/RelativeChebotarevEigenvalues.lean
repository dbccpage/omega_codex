import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.RelativeCharacterStatements
import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.ChebotarevEigenvalues
set_option autoImplicit false
open Filter NumberField Matrix
open scoped Pointwise
noncomputable section
namespace ArtinAllFieldsLemmas.CharacterChebotarevRelation
open DworkFamily.St ArtinAllFieldsProofs.Top ArtinAllFieldsProofs.P3_11 ArtinAllFieldsLemmas.ChebotarevEigenvalueProducts

lemma map_one_of {G M : Type*} [Monoid G] [Group M] {f : G → M} (h : f (1 * 1) = f 1 * f 1) : f 1 = 1 := by
  rw [mul_one] at h
  exact mul_eq_left.1 h.symm

theorem main (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N) (hr : IsRep K r)
    (a : ℕ) (ψ : AbsGaloisRat → (Ql p)ˣ) (hψ : IsGaloisCharacter K ψ) (h : FrobRel K r ψ a) :
    ∀ g ∈ Gal K, EigProdK r ψ a g := by
  classical
  have hbad := Filter.eventually_cofinite.1 h
  have hq : ∀ v : RamanujanSelberg.Pl K, ∃ q : ℕ, q.Prime ∧ (q : 𝓞 K) ∈ v.asIdeal := fun v => by
    haveI := v.isPrime
    haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
    exact exists_prime_mem _
  choose q hq1 hq2 using hq
  let B : Finset ℕ := insert p (hbad.toFinset.image q)
  have hB : ∀ x ∈ B, x.Prime := by
    simp only [B, Finset.mem_insert, Finset.mem_image]
    rintro x (rfl | ⟨v, -, rfl⟩)
    exacts [Fact.out, hq1 v]
  haveI fd : FiniteDimensional ℚ K := inferInstance
  have hM : Continuous fun g : Gal K => ((r (g : AbsGaloisRat)⁻¹ : GL (Fin N) (Ql p)) : Matrix (Fin N) (Fin N) (Ql p)) :=
    hr.2.comp_continuous (continuous_inv.comp continuous_subtype_val) fun g => inv_mem g.2
  have hf : Continuous fun g : Gal K => ((ψ (g : AbsGaloisRat)⁻¹ : (Ql p)ˣ) : Ql p) :=
    hψ.2.comp_continuous (continuous_inv.comp continuous_subtype_val) fun g => inv_mem g.2
  have hZ := isClosed_eigProd hM hf a
  have key : ∀ g : Gal K, EigProdK r ψ a (g : AbsGaloisRat)⁻¹ := by
    refine dense (k := K) fd B hB hZ ?_
    intro P hP hPB φ hφ
    show EigProdK r ψ a ((φ : AbsGaloisRat)⁻¹)⁻¹
    rw [inv_inv]
    haveI := hP
    have hne : P.under (𝓞 K) ≠ ⊥ := CharactersWithLocalConditions.under_ne_bot K P
    let v : RamanujanSelberg.Pl K := ⟨P.under (𝓞 K), inferInstance, hne⟩
    by_cases hv : v ∈ hbad.toFinset
    · exfalso
      refine hPB (q v) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem q hv)) ?_
      simpa [v, Ideal.under, Ideal.mem_comap] using hq2 v
    · rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hv
      obtain ⟨P', hP', -, e, hE⟩ := hv
      haveI := hP'
      obtain ⟨s, hs, hPs⟩ := CharactersWithLocalConditions.trans_primes K P P' e
      subst hPs
      have h1 : EigProdK r ψ a (s * φ * s⁻¹) := hE _ (WeilDeligneTheory.IsFrob.conj hφ hs)
      have hmat : ((r (s * φ * s⁻¹) : GL (Fin N) (Ql p)) : Matrix (Fin N) (Fin N) (Ql p)).charpoly =
          ((r φ : GL (Fin N) (Ql p)) : Matrix (Fin N) (Fin N) (Ql p)).charpoly := by
        have hsi : r s⁻¹ = (r s)⁻¹ := by
          refine eq_inv_of_mul_eq_one_right ?_
          rw [← hr.1 s hs _ (inv_mem hs), mul_inv_cancel, map_one_of (hr.1 1 (one_mem _) 1 (one_mem _))]
        rw [hr.1 _ (mul_mem hs φ.2) _ (inv_mem hs), hr.1 _ hs _ φ.2, hsi, Units.val_mul, Units.val_mul,
          Matrix.coe_units_inv, Matrix.charpoly_units_conj]
      have hpsi : ψ (s * φ * s⁻¹) = ψ φ := by
        rw [hψ.1 _ (mul_mem hs φ.2) _ (inv_mem hs), hψ.1 _ hs _ φ.2, mul_right_comm,
          ← hψ.1 _ hs _ (inv_mem hs), mul_inv_cancel, map_one_of (hψ.1 1 (one_mem _) 1 (one_mem _)), one_mul]
      unfold EigProdK at h1 ⊢
      rwa [hmat, hpsi] at h1
  intro g hg
  simpa using key ⟨g⁻¹, inv_mem hg⟩

end ArtinAllFieldsLemmas.CharacterChebotarevRelation

theorem ArtinAllFieldsProofs.P3_11.galoisCharChebotarev_holds : ArtinAllFieldsProofs.P3_11.GaloisCharChebotarev := by
  unfold ArtinAllFieldsProofs.P3_11.GaloisCharChebotarev
  intro p _ K _ N r hr a ψ hψ h
  exact ArtinAllFieldsLemmas.CharacterChebotarevRelation.main p K N r hr a ψ hψ h
