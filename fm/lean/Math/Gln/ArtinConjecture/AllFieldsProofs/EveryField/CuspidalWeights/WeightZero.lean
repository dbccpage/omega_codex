import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.PureCharacterWeight
import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.RelativeChebotarevEigenvalues
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.CharacterWeight
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassicalPointWeights.Zero
open ArtinAllFieldsProofs.Top DworkFamily.St ArtinAllFieldsProofs.P3_11 Filter ArtinAllFieldsLemmas.HeckeAvatarWeights NumberField
variable {p N : ℕ} [Fact p.Prime] {K : Fld} [NumberField K]

def IsProdOfCharpolyRoots (M : AbsGaloisRat → Matrix (Fin N) (Fin N) (Ql p)) (ψ : AbsGaloisRat → Ql p) (a : ℕ) (g : AbsGaloisRat) : Prop :=
  ∃ B ≤ (M g).charpoly.roots, Multiset.card B = a ∧ B.prod = ψ g

theorem eig_all (M : AbsGaloisRat → Matrix (Fin N) (Fin N) (Ql p)) (hM : ContinuousOn M (Gal K))
    (hconj : ∀ a ∈ Gal K, ∀ g ∈ Gal K, (M (a * g * a⁻¹)).charpoly = (M g).charpoly)
    (a : ℕ) (ψ : AbsGaloisRat → Ql p) (hψ : ContinuousOn ψ (Gal K))
    (ψconj : ∀ a ∈ Gal K, ∀ g ∈ Gal K, ψ (a * g * a⁻¹) = ψ g)
    (h : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∃ P : Ideal Zb, P.IsMaximal ∧ v.asIdeal = P.under (𝓞 K) ∧
      ∀ f : AbsGaloisRat, IsFrob K P f → IsProdOfCharpolyRoots M ψ a f⁻¹) :
    ∀ g ∈ Gal K, IsProdOfCharpolyRoots M ψ a g := by
  classical
  have hbad := Filter.eventually_cofinite.1 h
  have hq : ∀ v : RamanujanSelberg.Pl K, ∃ q : ℕ, q.Prime ∧ (q : 𝓞 K) ∈ v.asIdeal := fun v => by
    haveI := v.isPrime
    haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
    exact ArtinAllFieldsLemmas.ChebotarevEigenvalueProducts.exists_prime_mem _
  choose q hq1 hq2 using hq
  let B : Finset ℕ := insert p (hbad.toFinset.image q)
  have hB : ∀ x ∈ B, x.Prime := by
    simp only [B, Finset.mem_insert, Finset.mem_image]
    rintro x (rfl | ⟨v, -, rfl⟩)
    exacts [Fact.out, hq1 v]
  haveI fd : FiniteDimensional ℚ K := inferInstance
  have hM' : Continuous fun g : Gal K => M (g : AbsGaloisRat) := hM.comp_continuous continuous_subtype_val fun g => g.2
  have hf : Continuous fun g : Gal K => ψ (g : AbsGaloisRat) := hψ.comp_continuous continuous_subtype_val fun g => g.2
  have hZ := ArtinAllFieldsLemmas.ChebotarevEigenvalueProducts.isClosed_eigProd hM' hf a
  have key : ∀ g : Gal K, IsProdOfCharpolyRoots M ψ a (g : AbsGaloisRat) := by
    refine ArtinAllFieldsLemmas.ChebotarevEigenvalueProducts.dense (k := K) fd B hB hZ ?_
    intro P hP hPB φ hφ
    show IsProdOfCharpolyRoots M ψ a (φ : AbsGaloisRat)⁻¹
    haveI := hP
    let v : RamanujanSelberg.Pl K := ⟨P.under (𝓞 K), inferInstance, CharactersWithLocalConditions.under_ne_bot K P⟩
    by_cases hv : v ∈ hbad.toFinset
    · exfalso
      refine hPB (q v) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem q hv)) ?_
      simpa [v, Ideal.under, Ideal.mem_comap] using hq2 v
    · rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hv
      obtain ⟨P', hP', e, hE⟩ := hv
      haveI := hP'
      obtain ⟨s, hs, hPs⟩ := CharactersWithLocalConditions.trans_primes K P P' e
      subst hPs
      have h1 : IsProdOfCharpolyRoots M ψ a (s * φ * s⁻¹)⁻¹ := hE _ (WeilDeligneTheory.IsFrob.conj hφ hs)
      have e1 : (s * (φ : AbsGaloisRat) * s⁻¹)⁻¹ = s * (φ : AbsGaloisRat)⁻¹ * s⁻¹ := by group
      unfold IsProdOfCharpolyRoots at h1 ⊢
      rwa [e1, hconj s hs _ (inv_mem φ.2), ψconj s hs _ (inv_mem φ.2)] at h1
  intro g hg
  exact key ⟨g, hg⟩

theorem balanced_weight_zero_of_wts (B : ArtinSoluble.Z.Base p) (ι : Ql p ≃+* ℂ) (hι : ArtinSoluble.Z.PadicHeckeCharacter.Compat B.ι ι)
    (c : RamanujanSelberg.Pl K → ℕ → ℂ)
    (M : AbsGaloisRat → Matrix (Fin N) (Fin N) (Ql p)) (hM : ContinuousOn M (Gal K))
    (hconj : ∀ a ∈ Gal K, ∀ g ∈ Gal K, (M (a * g * a⁻¹)).charpoly = (M g).charpoly)
    (hfrob : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∃ (P : Ideal Zb) (A : Multiset ℂ), P.IsMaximal ∧ (p : Zb) ∉ P ∧
      v.asIdeal = P.under (𝓞 K) ∧ A.card = N ∧ (∀ j ∈ Finset.Icc 1 N, c v j = UnitaryTraceFormula.ev v N j A) ∧
      ∀ f : AbsGaloisRat, IsFrob K P f →
        (M f⁻¹).charpoly.roots = A.map (fun z => ι.symm ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - 0) * z)))
    (hwt : ∀ (a : ℕ) (ν : AbsGaloisRat → Ql p) (k : ArtinSoluble.GQ → ℤ), 0 < a → a ≤ N →
      ArtinSoluble.Z.IsChar (ArtinSoluble.C.Zeta.grp K) .univ ν → (∀ g ∈ Gal K, IsProdOfCharpolyRoots M ν a g) → ArtinSoluble.Z.PadicHeckeCharacter.HasSenWeights B ν k →
      ∀ w : ℤ, (∀ g : ArtinSoluble.GQ, k g + k (ArtinSoluble.Qb.conj * g) = w) → w = 0) :
    IsBalancedOfWeight (0 : ℝ) N c := by
  intro a ω ha h1 hRA hyp
  obtain ⟨χ, rfl⟩ := ModularityOverCMFields.NonintegralJNoCM.rk1 ω h1
  obtain ⟨m, hm⟩ := hRA
  have al := LocalCoefficients.Gal.alg_of_wt hm
  obtain ⟨ν, hν⟩ := LocalCoefficients.Gal.rChar χ _ al ι
  obtain ⟨r, hr⟩ := ((AutomorphicRepresentationsGL.heckeAbs K).2 χ).1
  set ψ : AbsGaloisRat → Ql p := fun g => ((ν g : AutomorphyLiftingStatement.Ol p) : Ql p) with hψ
  have hch : ArtinSoluble.Z.IsChar (ArtinSoluble.C.Zeta.grp K) .univ ψ := ArtinSoluble.Z.PadicHeckeCharacter.char_of_rc hν.rc
  have ψconj : ∀ x ∈ Gal K, ∀ g ∈ Gal K, ψ (x * g * x⁻¹) = ψ g := fun x hx g hg => by
    rw [hch.mul _ (mul_mem hx hg) _ (inv_mem hx), hch.mul x hx g hg, mul_right_comm,
      ← hch.mul x hx _ (inv_mem hx), mul_inv_cancel, hch.one, one_mul]
  have key : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, a ≤ N ∧ ∃ P : Ideal Zb, P.IsMaximal ∧ v.asIdeal = P.under (𝓞 K) ∧
      ∀ f : AbsGaloisRat, IsFrob K P f → IsProdOfCharpolyRoots M ψ a f⁻¹ := by
    filter_upwards [hyp, hfrob] with v hv hcv
    obtain ⟨sph, A, hA, hcA, S, hS, hSc, hsat⟩ := hv
    obtain ⟨P, A0, hP, hpP, hvP, hA0, hcA0, hM0⟩ := hcv
    have hN : a ≤ N := hSc ▸ hA ▸ Multiset.card_le_card hS
    have eqA : A = A0 := esymm_eq hA hA0 hcA hcA0
    have u := unr_of χ v sph
    have pv := pt_v hP hvP
    have hx : (χ.loc v (SymplecticTransfer.unif v) : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ ((a : ℂ) * ((N : ℂ) - 1) / 2) * S.prod :=
      Multiset.singleton_inj.1 ((sat_eq χ v sph).symm.trans hsat)
    refine ⟨hN, P, hP, hvP, fun f hf => ?_⟩
    have e : ι (ψ f⁻¹) = χ.loc v (SymplecticTransfer.unif v) := by
      have e0 := TotallyRealModularity.BaseChangeInfinitesimalCharacter.frob_mu hν.rc hP hpP (pv ▸ u) hf
      rw [hψ, e0]
      subst pv
      rfl
    refine ⟨S.map (fun z => ι.symm ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - 0) * z)), ?_, by simp [hSc], ?_⟩
    · rw [hM0 f hf, ← eqA]; exact Multiset.map_le_map hS
    · rw [show (fun z => ι.symm ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - 0) * z)) =
        ι.symm ∘ (fun z => (Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - 0) * z) from rfl, ← Multiset.map_map,
        ← map_multiset_prod ι.symm, prod_smul, hSc, sq_pow _ (by unfold RamanujanSelberg.q; positivity)]
      exact ι.symm_apply_eq.2 (e.trans hx).symm
  by_cases hN : a ≤ N
  swap
  · exact key.mono fun v hv => absurd hv.1 hN
  have hE := eig_all M hM hconj a ψ hch.cont ψconj (key.mono fun v hv => hv.2)
  have al' : LocalCoefficients.Alg χ (-(fun τ => -m τ 0)) := fun x => by simpa using al x
  have W : ArtinSoluble.Z.PadicHeckeCharacter.HasSenWeights B ψ ((fun τ => -m τ 0) ∘ ArtinSoluble.C.Zeta.emb K) := ArtinSoluble.Z.PadicHeckeCharacter.hasSenWeights_of_reciprocity hι al' hν.rc
  have pur : ∀ τ, (((-m τ 0) + (-m (ComplexEmbedding.conjugate τ) 0) : ℤ) : ℝ) = 2 * r := fun τ => by
    have := LocalCoefficients.Gal.alg_abs χ al hr τ
    push_cast at this ⊢
    linarith
  obtain ⟨w, hw⟩ : ∃ w : ℤ, ∀ g : ArtinSoluble.GQ,
      ((fun τ => -m τ 0) ∘ ArtinSoluble.C.Zeta.emb K) g + ((fun τ => -m τ 0) ∘ ArtinSoluble.C.Zeta.emb K) (ArtinSoluble.Qb.conj * g) = w :=
    ⟨_, fun g => Int.cast_injective (α := ℝ) (by
      simp only [Function.comp_apply, ← ArtinSoluble.Z.PadicHeckeCharacter.emb_conj]
      exact (pur _).trans (pur (ArtinSoluble.C.Zeta.emb K 1)).symm)⟩
  have w0 := hwt a ψ _ ha hN hch hE W w hw
  have r0 : r = 0 := by
    have := pur (ArtinSoluble.C.Zeta.emb K 1)
    rw [ArtinSoluble.Z.PadicHeckeCharacter.emb_conj] at this
    have e := hw 1
    simp only [Function.comp_apply] at e
    rw [e, w0] at this
    push_cast at this
    linarith
  filter_upwards [hyp] with v hv x hx
  rw [sat_eq χ v hv.1, Multiset.mem_singleton] at hx
  subst hx
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply, hr, r0, Real.rpow_zero]
  simp

end ArtinAllFieldsProofs.ClassicalPointWeights.Zero
