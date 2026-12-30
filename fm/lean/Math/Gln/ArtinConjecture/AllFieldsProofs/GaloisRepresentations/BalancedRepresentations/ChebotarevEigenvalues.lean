import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.EigenvalueProductStatements
import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.EigenvalueProductClosed
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
set_option autoImplicit false
open Filter NumberField Matrix
open scoped Pointwise
noncomputable section
namespace ArtinAllFieldsLemmas.ChebotarevEigenvalueProducts
open DworkFamily.St ArtinAllFieldsProofs.Top ArtinAllFieldsProofs.P3_11

lemma exists_prime_mem {R : Type*} [CommRing R] (I : Ideal R) [I.IsPrime] [Finite (R ⧸ I)] :
    ∃ q : ℕ, q.Prime ∧ (q : R) ∈ I := by
  obtain ⟨q, hq⟩ := CharP.exists (R ⧸ I)
  exact ⟨q, CharP.char_is_prime (R ⧸ I) q, Ideal.Quotient.eq_zero_iff_mem.1 (by simp)⟩

lemma dense {k : Fld} (fd : FiniteDimensional ℚ k) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    {Z : Set (Gal k)} (hZ : IsClosed Z)
    (e : ∀ P : Ideal Zb, P.IsMaximal → (∀ p ∈ B, (p : Zb) ∉ P) → ∀ φ : Gal k, IsFrob k P φ → φ⁻¹ ∈ Z) (g : Gal k) :
    g ∈ Z := by
  by_contra ne
  have o : Subtype.val '' Zᶜ ∈ nhds (g : AbsGaloisRat) :=
    ((CharactersWithLocalConditions.isOpen_Gal k).isOpenMap_subtype_val _ hZ.isOpen_compl).mem_nhds ⟨g, ne, rfl⟩
  have c : ContinuousAt (fun x : AbsGaloisRat => x * g) 1 := by fun_prop
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (c.tendsto (by rwa [one_mul]))
  obtain ⟨M, c1, c2, c3, -⟩ := AutomorphyLiftingStatement.exists_normal' (AutomorphyLiftingStatement.fd_sup fd hL)
  obtain ⟨P, p1, p2, -, φ, p3, p4⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ k M c1 (c3.over (le_sup_left.trans c2))
    g⁻¹ (inv_mem g.2) B hB
  obtain ⟨x, hx, ex⟩ := hs (CharactersWithLocalConditions.Gal_anti (le_sup_right.trans c2) p4)
  simp only [inv_mul_cancel_right] at ex
  exact hx (by convert e P p1 p2 ⟨φ, p3.1⟩ p3; exact Subtype.ext ex)

theorem main (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N) (hr : IsRep K r)
    (a : ℕ) (ψ : AbsGaloisRat →* (Ql p)ˣ) (hψ : Continuous (fun g => (ψ g : Ql p)))
    (h : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ v.asIdeal = P.under (𝓞 K) ∧
      ∀ f : AbsGaloisRat, IsFrob K P f → EigProd r ψ a f) :
    ∀ g ∈ Gal K, EigProd r ψ a g := by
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
    hψ.comp (continuous_inv.comp continuous_subtype_val)
  have hZ := isClosed_eigProd hM hf a
  have key : ∀ g : Gal K, EigProd r ψ a (g : AbsGaloisRat)⁻¹ := by
    refine dense (k := K) fd B hB hZ ?_
    intro P hP hPB φ hφ
    show EigProd r ψ a ((φ : AbsGaloisRat)⁻¹)⁻¹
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
      have h1 : EigProd r ψ a (s * φ * s⁻¹) := hE _ (WeilDeligneTheory.IsFrob.conj hφ hs)
      have hmat : ((r (s * φ * s⁻¹) : GL (Fin N) (Ql p)) : Matrix (Fin N) (Fin N) (Ql p)).charpoly =
          ((r φ : GL (Fin N) (Ql p)) : Matrix (Fin N) (Fin N) (Ql p)).charpoly := by
        have hsi : r s⁻¹ = (r s)⁻¹ := by
          have h0 : r 1 = 1 := by
            have := hr.1 1 (one_mem _) 1 (one_mem _); rw [mul_one] at this
            exact mul_eq_left.1 this.symm
          refine eq_inv_of_mul_eq_one_right ?_
          rw [← hr.1 s hs _ (inv_mem hs), mul_inv_cancel, h0]
        rw [hr.1 _ (mul_mem hs φ.2) _ (inv_mem hs), hr.1 _ hs _ φ.2, hsi, Units.val_mul, Units.val_mul,
          Matrix.coe_units_inv, Matrix.charpoly_units_conj]
      have hpsi : ψ (s * φ * s⁻¹) = ψ φ := by
        rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
      unfold EigProd at h1 ⊢
      rwa [hmat, hpsi] at h1
  intro g hg
  simpa using key ⟨g⁻¹, inv_mem hg⟩

end ArtinAllFieldsLemmas.ChebotarevEigenvalueProducts

theorem ArtinAllFieldsProofs.P3_11.eigenvalueProductChebotarev_holds : ArtinAllFieldsProofs.P3_11.EigenvalueProductChebotarev := by
  unfold ArtinAllFieldsProofs.P3_11.EigenvalueProductChebotarev
  intro p _ K _ N r hr _ a ψ hψ h
  exact ArtinAllFieldsLemmas.ChebotarevEigenvalueProducts.main p K N r hr a ψ hψ h
