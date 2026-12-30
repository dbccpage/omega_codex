import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.OccurrenceFiniteOrderPoints
import Gln.ArtinConjecture.GaloisFields.Families.Occurrence.SatakeTransport
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGaloisProofs.ProductLevelOccurrence
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.occurrenceOfFinOrderPointOperators_holds : ArtinGalois.Fam.OccurrenceOfFinOrderPointOperators := by
  unfold ArtinGalois.Fam.OccurrenceOfFinOrderPointOperators ArtinGalois.Fam.OccursInAlgebraicCohomology
  intro hPM hBr hA hC B D c W0 C hOK hSp n χ f hLev hfin hm hE hO
  obtain ⟨πU, hπ, c1, h1⟩ := hA B D c W0 C hOK.2 hOK.1 hSp n χ f hfin hm hLev hE
  obtain ⟨c2, h2⟩ := hC B D c W0 hOK.2 hOK.1 n χ f hfin hm hLev hE πU hπ
  obtain ⟨c3, h3⟩ := hPM B D c W0 n χ f hfin hE
  let cc := max (max c1 c2) (max c3 1)
  have hc1 : c1 ≤ cc := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc2 : c2 ≤ cc := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc3 : c3 ≤ cc := le_trans (le_max_left _ _) (le_max_right _ _)
  have hcc : 1 ≤ cc := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨o⟩ := ArtinGaloisProofs.CommutingOperatorsNebentypus.exOps W0 f cc πU hπ (h3 cc hc3)
  obtain ⟨g, hker, hrange, hint, -⟩ := h1 cc hc1 o D.β
  have hne : (ArtinGaloisProofs.cmpin.GeneralisedEigenCycles C f D.β).map g ≠ ⊥ := fun h => by
    have h' := ArtinGaloisProofs.IsobaricFromComparison.dimH2_ne_zero_of_occ C n f D.β hO
    rw [ArtinGaloisProofs.cmpin.dimH2_eq_finrank_sub_finrank_boundaries, ArtinGaloisProofs.cmpin.finrank_eq C D.β g hker, h] at h'
    exact h' (finrank_bot _ _)
  rw [ArtinGaloisProofs.cmpin.map_g_eq C o D.β g hker hrange hint, ArtinGaloisProofs.cmpin.fixedPart_eq_inf_maxGenEigenspace] at hne
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hyT : ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N), ∃ k, ((cohomologyEndomorphism D.β (cochainMapOfHom D (o.T w j)) -
      f (T D c n w (j.val + 1)) • (1 : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β))) ^ k) y = 0 := by
    intro w j
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hy).2 w) j
    rw [Module.End.mem_maxGenEigenspace] at this
    exact this
  let inst : AddCommGroup (WeylModuleTensorSpan (WFb W0)) := inferInstance
  let : @Module ℂ (WeylModuleTensorSpan (WFb W0)) _ inst.toAddCommMonoid := @Module.compHom _ ℂ _ _ inst.toAddCommMonoid inferInstance _ B.iC.symm.toRingHom
  have hst : ∀ γ, ∀ v ∈ WeylModuleTensorSpan (WFb W0), weylModuleRationalRepresentation D (WFb W0) γ v ∈ WeylModuleTensorSpan (WFb W0) := fun γ v hv =>
    ArtinGalois.Fam.vSStab_holds B D (basic D) (WFb W0) γ v hv
  let σ : @Representation ℂ (GL (Fin D.N) D.K) (WeylModuleTensorSpan (WFb W0)) _ _ inst.toAddCommMonoid this :=
    { toFun := fun γ =>
        { toFun := fun v => ⟨weylModuleRationalRepresentation D (WFb W0) γ v.1, hst γ v.1 v.2⟩
          map_add' := fun v v' => Subtype.ext (map_add _ _ _)
          map_smul' := fun z v => Subtype.ext (map_smul (weylModuleRationalRepresentation D (WFb W0) γ) (B.iC.symm z) v.1) }
      map_one' := LinearMap.ext fun v => Subtype.ext (by
        show weylModuleRationalRepresentation D (WFb W0) 1 v.1 = v.1
        rw [map_one]; rfl)
      map_mul' := fun γ γ' => LinearMap.ext fun v => Subtype.ext (by
        show weylModuleRationalRepresentation D (WFb W0) (γ * γ') v.1 = weylModuleRationalRepresentation D (WFb W0) γ (weylModuleRationalRepresentation D (WFb W0) γ' v.1)
        rw [map_mul]; rfl) }
  have hσ : ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ := by
    refine ⟨WFb W0, AddEquiv.refl _, ?_, ?_⟩
    · intro z v; rfl
    · intro γ v; rfl
  obtain ⟨wt, hwt⟩ := hBr D (basic D) σ hσ
  obtain ⟨U', Uw, hP, hUw, he'⟩ := h2 cc hc2 o (WeylModuleTensorSpan (WFb W0)) σ hσ
  obtain ⟨e, hinj, hsm, -, hT, -⟩ := he' D.β
  have hL := lev_of hOK.2 hfin hE hcc hP hUw
  let q : RamanujanSelberg.Pl D.K → ℕ → ℂ := fun w j => (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (D.N - j))
  have hq : ∀ w j, q w j ≠ 0 := fun w j => pow_ne_zero _ (Complex.ofReal_ne_zero.2
    (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)))))
  have hA' : ∀ w : RamanujanSelberg.Pl D.K, ∃ A : Multiset ℂ, A.card = D.N ∧
      ∀ (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (j : ℕ), 0 < j → j ≤ D.N →
        ArtinGalois.CohomologicalHeckeSystems.ev D w j A = B.iC (f (T D c n ⟨w, hw⟩ j)) := by
    intro w
    by_cases hw : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w
    · exact ⟨Multiset.replicate D.N 1, Multiset.card_replicate _ _, fun h => absurd hw h⟩
    · obtain ⟨A, h, he⟩ := exists_multiset D.N
        (fun j => if j = 0 then 1 else B.iC (f (T D c n ⟨w, hw⟩ j)) / q w j) (if_pos rfl)
      refine ⟨A, h, fun _ j hj hjN => ?_⟩
      unfold ArtinGalois.CohomologicalHeckeSystems.ev
      rw [he j hjN, if_neg hj.ne']
      exact mul_div_cancel₀ _ (hq w j)
  choose A hcard hev using hA'
  have hx : e y ≠ 0 := fun h => hy0 (hinj (h.trans (map_zero e).symm))
  have hgen : ∀ (w : RamanujanSelberg.Pl D.K), ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → ∀ (j : ℕ), 0 < j → j ≤ D.N →
      ∀ (ϖ : (w.adicCompletion D.K)ˣ) (t : FiniteAdelicGL₁₁ D) ψ, RamanujanSelberg.Unif w ϖ → ArtinGalois.CohomologicalHeckeSystems.IsLoc D w j ϖ t →
      ArtinGalois.CohomologicalHeckeSystems.IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
      ∃ k, ((ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂ D U' σ ψ D.β - ArtinGalois.CohomologicalHeckeSystems.ev D w j (A w) • (1 : Module.End ℂ (HcV D U' σ D.β))) ^ k) (e y) = 0 := by
    intro w hw j hj hjN ϖ t ψ hu ht hψ
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    obtain ⟨k, hk⟩ := hyT ⟨w, hw⟩ ⟨i, hjN⟩
    refine ⟨k, ?_⟩
    rw [hev w hw _ hj hjN, pow_transport e hsm _ _ (hT ⟨w, hw⟩ ⟨i, hjN⟩ ϖ t ψ hu ht hψ), hk, map_zero]
  refine ⟨wt, ↥(WeylModuleTensorSpan (WFb W0)), inferInstance, inferInstance, σ, U', Uw, {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}, A,
    hwt, hL, fun w => Iff.rfl, fun w hw => ⟨hcard w, ?_⟩, ?_, fun w j hj hjN => ?_⟩
  · obtain ⟨π, hπ1⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif (D := D) w
    let ϖ : (w.adicCompletion D.K)ˣ := Units.mk0 π (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ1)
    obtain ⟨t, ht, htc⟩ := exists_t w ϖ
    obtain ⟨ψ, hψ, -⟩ := existsUnique_hecke_operator_central (U' := U') σ htc
    have hN : 0 < D.N := by have := B.hp; show 0 < B.p; omega
    obtain ⟨k, hk⟩ := hgen w hw D.N hN le_rfl ϖ t ψ hπ1 ht hψ
    obtain ⟨z, hz0, hz⟩ := exists_eigvec _ _ hx hk
    have hv : Valued.v ((ϖ : (w.adicCompletion D.K)ˣ) : w.adicCompletion D.K) = WithZero.exp (-1 : ℤ) := hπ1
    obtain ⟨m, hm0, hm1⟩ := central_root (w := w) (ϖ := ϖ) (t := t) hL hσ hv ht hψ hz0 hz
    have hp : ArtinGalois.CohomologicalHeckeSystems.ev D w D.N (A w) = (A w).prod := by
      unfold ArtinGalois.CohomologicalHeckeSystems.ev
      rw [Nat.sub_self, mul_zero, pow_zero, one_mul, ← hcard w]
      exact esymm_card _
    rw [← hp]
    exact Complex.norm_eq_one_of_pow_eq_one hm1 hm0.ne'
  · refine (Submodule.ne_bot_iff _).2 ⟨e y, ?_, hx⟩
    simp only [ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂, Submodule.mem_iInf]
    intro w hw j ϖ hu t ht ψ hψ
    rcases Nat.eq_zero_or_pos j.val with h0 | hj
    · rw [h0] at ht ⊢
      rw [loc_zero ht] at hψ
      refine Submodule.mem_iSup_of_mem 1 ?_
      rw [LinearMap.mem_ker, pow_one, hecke_endomorphism_one_eq_one hψ]
      simp [ArtinGalois.CohomologicalHeckeSystems.ev, Multiset.esymm]
    · obtain ⟨k, hk⟩ := hgen w hw j.val hj (Nat.lt_succ_iff.1 j.isLt) ϖ t ψ hu ht hψ
      exact Submodule.mem_iSup_of_mem k hk
  · rw [hev w.1 w.2 j hj hjN, RingEquiv.symm_apply_apply]
