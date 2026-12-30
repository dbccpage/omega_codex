import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain

noncomputable section
namespace DworkFamily
namespace QuadraticExtensionLemmas
open PolarisedDeformation

theorem finite_places_over_finite_primes (K : Fld) [NumberField K] (S : Finset ℕ) : ∃ U : Finset (AutomorphicTensorProduct.Pl K),
    ∀ (P : Ideal Zb) (hP : P.IsMaximal), ¬ Off S P → (pt K P hP).v ∈ U := by
  set m : ℕ := ∏ p ∈ S.filter Nat.Prime, p with hm
  have m0 : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (Finset.mem_filter.1 hp).2.ne_zero
  have I0 : Ideal.span {(m : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast m0
  refine ⟨(Ideal.finite_factors I0).toFinset, fun P hP o => ?_⟩
  simp only [Off, not_forall, not_not] at o
  obtain ⟨p, hpS, hp, hpP⟩ := o
  refine (Set.Finite.mem_toFinset _).2 ?_
  refine Ideal.dvd_span_singleton.2 ?_
  have hd : p ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hpS, hp⟩)
  obtain ⟨e, he⟩ := hd
  show (m : 𝓞 K) ∈ P.under (𝓞 K)
  refine Ideal.mem_comap.2 ?_
  rw [map_natCast, he, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hpP

theorem conj_gal {A : Fld} (t : IsTotallyReal A) (φ : Qb →+* ℂ) {c : G}
    (hc : ∀ x, φ (c x) = (starRingEnd ℂ) (φ x)) : c ∈ Gal A := by
  refine mem_Gal.2 fun x hx => φ.injective ?_
  rw [hc]
  have := ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap A Qb)))
  exact congrArg (fun f : A →+* ℂ => f ⟨x, hx⟩) this

theorem tr_sup {A B : Fld} (a : TR A) (b : TR B) : TR (A ⊔ B) := by
  haveI := a.1
  haveI := b.1
  refine ⟨inferInstance, ⟨fun v => ?_⟩⟩
  refine InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 ?_)
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb v.embedding
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hg : c ∈ Gal (A ⊔ B : Fld) := mem_Gal_sup.2 ⟨conj_gal a.2 φ hc, conj_gal b.2 φ hc⟩
  ext y
  show (starRingEnd ℂ) (v.embedding y) = v.embedding y
  rw [← hφ, ← hc, mem_Gal.1 hg _ y.2]

theorem maximalRealSubfield_mono {K K' : Fld} (h : K ≤ K') : kp K ≤ kp K' := inf_le_inf_right _ h

end QuadraticExtensionLemmas

open PolarisedDeformation QuadraticExtensionLemmas in
theorem quadR (quad : AutomorphicTensorProduct.Quad) (fl : K.Fl) : QuadraticStepRamification := by
  intro L Lp T fL tLp gLp hT ⟨BT, hBT⟩
  haveI : FiniteDimensional ℚ L := fL.1.fd
  haveI : FiniteDimensional ℚ Lp := tLp.1
  haveI : NumberField L := {}
  obtain ⟨cmL, uL⟩ := fd_cm L fL
  have fl8 := fl.2.2.2.2.2.2.2
  obtain ⟨S, hS⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_ram Lp tLp.1
  obtain ⟨Ub, hUb⟩ := finite_places_over_finite_primes L S
  obtain ⟨Ut, hUt⟩ := finite_places_over_finite_primes L BT
  have gX : GalOver L (Lp ⊔ L : Fld) := ⟨le_sup_right, fun g hg h hh => by
    obtain ⟨h1, h2⟩ := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨gLp.2 g (Gal_anti inf_le_left hg) h h1, mul_mem (mul_mem hg h2) (inv_mem hg)⟩⟩
  obtain ⟨L1, n1, c1, s, σ, ξ, C, ok, -, hB, hU⟩ := quad L (Lp ⊔ L) Ub Ut uL inferInstance gX
  have st : Step 2 L L1 := step_of_cyc C Nat.prime_two ok fL
  have f1 : Fd L1 := st.2.1
  have hk : kp L ≤ kp L1 := maximalRealSubfield_mono C.le
  have k1 : kp L1 ≤ L1 := inf_le_left
  refine ⟨L1, st, fun P hP => ?_, ⟨le_sup_right, fun g hg h hh => ?_⟩, tr_sup tLp f1.1.tr, ?_, fun P hPT => ?_⟩
  · by_cases h : Ine P ⊓ Gal (kp L1) ≤ Gal (Lp ⊔ kp L1 : Fld)
    · exact Or.inr h
    · refine Or.inl ?_
      have o : ¬ Off S P := fun o => h fun g hg => mem_Gal_sup.2 ⟨hS P hP o hg.1, hg.2⟩
      have e := ((fl8 L P hP fL).2 L1 C.le).2
      exact (ke.spl_iff L1 P hP).2 ((hB _ (hUb P hP o)).2 (pt L1 P hP).v e)
  · obtain ⟨h1, h2⟩ := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨gLp.2 g (Gal_anti hk hg) h h1, mul_mem (mul_mem hg h2) (inv_mem hg)⟩
  · rw [sup_assoc, sup_eq_right.2 k1]
  · have hP := hT P hPT
    have := ((fl8 L P hP fL).2 L1 C.le).1.1 (hU _ (hUt P hP (hBT P hPT))) 1 (one_mem _)
    simpa using this

end DworkFamily
