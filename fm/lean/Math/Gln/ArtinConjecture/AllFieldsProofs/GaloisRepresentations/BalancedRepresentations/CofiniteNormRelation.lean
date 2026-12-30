import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.HeckeCharacterAvatar
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.HeckeAvatarWeights
open ArtinAllFieldsProofs.Top DworkFamily.St ArtinAllFieldsProofs.P3_11 Filter

theorem esymm_eq {K : Fld} [NumberField K] {N : ℕ} {c : RamanujanSelberg.Pl K → ℕ → ℂ} {v : RamanujanSelberg.Pl K} {A A0 : Multiset ℂ}
    (hA : A.card = N) (hA0 : A0.card = N) (hcA : ∀ j ∈ Finset.Icc 1 N, c v j = UnitaryTraceFormula.ev v N j A)
    (hcA0 : ∀ j ∈ Finset.Icc 1 N, c v j = UnitaryTraceFormula.ev v N j A0) : A = A0 := by
  refine PolarisedDeformation.kc.eq_of_esymm (hA.trans hA0.symm) fun j => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [Multiset.esymm, Multiset.powersetCard_zero_left]
  by_cases hjN : j ≤ N
  · have h := (hcA j (Finset.mem_Icc.2 ⟨hj, hjN⟩)).symm.trans (hcA0 j (Finset.mem_Icc.2 ⟨hj, hjN⟩))
    unfold UnitaryTraceFormula.ev at h
    have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
    exact mul_left_cancel₀ (fun e => q0 ((Complex.cpow_eq_zero_iff _ _).1 e).1) h
  · simp [Multiset.esymm, Multiset.powersetCard_eq_empty j (by omega : A.card < j),
      Multiset.powersetCard_eq_empty j (by omega : A0.card < j)]

theorem rel {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N)
    (hr : IsRep K r)
    (H : ∀ (a : ℕ) (ψ : AbsGaloisRat → (Ql p)ˣ), IsGaloisCharacter K ψ → FrobRel K r ψ a →
      ∃ m : ℕ, 0 < m ∧ ∀ g ∈ Gal K,
        (ψ g : Ql p) ^ (N * m) = (r g : Matrix (Fin N) (Fin N) (Ql p)).det ^ (a * m))
    (c : RamanujanSelberg.Pl K → ℕ → ℂ) (hc : HasRoots ι K r c) (a : ℕ) (χ : AutomorphicRepresentationsGL.Hecke K) (ha : 0 < a) (hRA : χ.cusp.IsRegularAlgebraic)
    (hyp : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, (χ.cusp.loc v).Sph ∧ ∃ A : Multiset ℂ, A.card = N ∧
        (∀ j ∈ Finset.Icc 1 N, c v j = UnitaryTraceFormula.ev v N j A) ∧
        ∃ B ≤ A, B.card = a ∧ AutomorphicTensorProduct.sat (χ.cusp.loc v) = {((SymplecticTransfer.qv v : ℂ)) ^ ((a : ℂ) * ((N : ℂ) - 1) / 2) * B.prod}) :
    ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, 0 < N ∧ ‖(χ.loc v (SymplecticTransfer.unif v) : ℂ)‖ ^ N =
      (‖(Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - 0)‖ ^ N * ‖c v N‖) ^ a := by
  obtain ⟨ψ, hch, hfr⟩ := exists_padicAvatar_of_regular_algebraic ι χ hRA
  have key : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, 0 < N ∧ ∃ (P : Ideal Zb) (A : Multiset ℂ), P.IsMaximal ∧ (p : Zb) ∉ P ∧
      v.asIdeal = P.under (NumberField.RingOfIntegers K) ∧ RegularReciprocity.St.MatchAt ι 0 r P v A ∧ c v N = A.prod ∧
      ∀ f : AbsGaloisRat, IsFrob K P f → EigProdK r ψ a f ∧ ι (ψ f⁻¹ : Ql p) = χ.loc v (SymplecticTransfer.unif v) := by
    filter_upwards [hyp, hc] with v hv hcv
    obtain ⟨sph, A, hA, hcA, B, hB, hBc, hsat⟩ := hv
    obtain ⟨P, A0, hP, hpP, hvP, hM, hcA0⟩ := hcv
    have hN : 0 < N := by
      have := Multiset.card_le_card hB
      omega
    obtain ⟨f0, hf0⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := K) P hP
    have hA0 : A0.card = N := card_at ι hM hf0
    have eqA : A = A0 := esymm_eq hA hA0 hcA hcA0
    have u := unr_of χ v sph
    have pv := pt_v hP hvP
    have hx : (χ.loc v (SymplecticTransfer.unif v) : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ ((a : ℂ) * ((N : ℂ) - 1) / 2) * B.prod :=
      Multiset.singleton_inj.1 ((sat_eq χ v sph).symm.trans hsat)
    refine ⟨hN, P, A0, hP, hpP, hvP, hM, ?_, fun f hf => ?_⟩
    · rw [hcA0 N (Finset.mem_Icc.2 ⟨hN, le_rfl⟩)]
      unfold UnitaryTraceFormula.ev
      rw [Nat.sub_self, mul_zero, Nat.cast_zero, zero_div, Complex.cpow_zero, one_mul, ← hA0, esymm_self]
    · have e : ι (ψ f⁻¹ : Ql p) = χ.loc v (SymplecticTransfer.unif v) := by
        have e0 := hfr P hP hpP (pv ▸ u) f hf
        rw [e0]
        subst pv
        rfl
      exact ⟨eig_at ι hr hch.1 hM hf (eqA ▸ hB) hBc (e.trans hx), e⟩
  have fr : FrobRel K r ψ a := key.mono fun v ⟨_, P, A, hP, hpP, hvP, _, _, hf⟩ =>
    ⟨P, hP, hpP, hvP, fun f h => (hf f h).1⟩
  obtain ⟨m, hm, hrel⟩ := H a ψ hch fr
  filter_upwards [key] with v hv
  obtain ⟨hN, P, A, hP, hpP, hvP, hM, hcN, hf⟩ := hv
  obtain ⟨f0, hf0⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := K) P hP
  have n := norm_at ι hM hf0 hm (hrel _ (inv_mem hf0.1))
  rw [(hf f0 hf0).2, ← hcN] at n
  exact ⟨hN, n⟩

end ArtinAllFieldsLemmas.HeckeAvatarWeights
