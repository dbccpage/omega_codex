import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.VirtualRestriction.RankOneConjugates
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InvariantMultiplierVirtual
open ArtinGalois.Pair ArtinGalois.Aut ArtinGalois.LocalGlobalCompatibilityInputs

theorem step {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra K M] [IsGalois ℚ M] (hT : ArtinGalois.InducedDatumApproximation.Tw) (hN : NormChar) (hD : WeakTransferIffDataEq) (hA : Adj)
    (hS : ArtinGalois.BaseChangeIntermediate.VirtualStrongMultiplicityOne) (hde : Dens) {σ : RamanujanSelberg.Form L} (hs : Sph σ.φ)
    (hσ : ∀ g, ArtinGalois.E.IsTw σ g → ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd g S)
    (hM : ∀ π : RamanujanSelberg.Form ℚ, Sph π.φ → ∃ S : RamanujanSelberg.RealIsobaricSum M, WeakBC π S) :
    ∃ (k : ℕ) (c : Fin k → ℤ) (ξ : Fin k → RamanujanSelberg.Form M) (Δ : Dat M), (∀ i, (ξ i).n = 1 ∧ Sph (ξ i).φ) ∧
      (Δ = fun w m => ∑ i, (c i : ℂ) * cuspFormDatum (ξ i) w m) ∧ Inv ℚ Δ ∧ (∀ b, IsVirtualSum b → EqAtAlmostAllPlaces (Δ * b) 0 → EqAtAlmostAllPlaces b 0) ∧
      IsVirtualSum (Δ * res M (ind K (cuspFormDatum σ))) := by
  obtain ⟨f, hfn, hfs, had⟩ := adapted (K := K) (M := M) hde
  set r := res M (cuspFormDatum f) with hr
  set φ := ind K (cuspFormDatum σ) with hφ
  set x := res M φ with hx
  set z : (M ≃ₐ[ℚ] M) → Dat M := fun g => cj g r with hz
  choose ξ hξ eξ using fun g : M ≃ₐ[ℚ] M => exists_rank_one_form_conjugate_restriction hN hD (K := K) ⟨hfn, hfs⟩ g
  set H : Finset (M ≃ₐ[ℚ] M) := Finset.univ.filter fun g => ∀ y : K, g (algebraMap K M y) = algebraMap K M y with hH
  have memH : ∀ {g}, g ∈ H ↔ ∀ y : K, g (algebraMap K M y) = algebraMap K M y := by simp [hH]
  have fixH : ∀ g ∈ H, ∀ a : Dat K, cj g (res M a) = res M a := fun g hg a =>
    conjDatum_res (AlgEquiv.ofRingEquiv (f := (g : M ≃+* M)) (memH.1 hg)) a
  have invH : ∀ {g}, g⁻¹ ∈ H → g ∈ H := fun {g} h => memH.2 fun y => by
    conv_lhs => rw [← memH.1 h y]
    exact AlgEquiv.apply_symm_apply g _
  have zVC : ∀ g, IsIntegerCombinationOfData R1 (z g) := fun g => IsIntegerCombinationOfData.gen (hξ g) (ae_symm (eξ g))
  have mulS : ∀ {a b : Dat M}, IsIntegerCombinationOfData R1 a → IsVirtualSum b → IsVirtualSum (a * b) := fun h h' =>
    IsIntegerCombinationOfData.mul (fun u v hu hv => (sph_mul hT hv hu).congr (ae_of_eq (mul_comm _ _))) h h'
  have base : ∀ j : ℕ, ∃ V, IsVirtualSum V ∧
      EqAtAlmostAllPlaces ((Module.finrank K M : Dat M) * V) (∑ g, z g ^ j * cj g x) := by
    intro j
    obtain ⟨a, ha, ea⟩ := pow_form hT ⟨hfn, hfs⟩ j
    refine ⟨res M (ind ℚ (φ * cuspFormDatum f ^ j)),
      IsIntegerCombinationOfData.congr (P := fun f : RamanujanSelberg.Form M => Sph f.φ) (induced hT hN hD hA hs hσ hM ha) (res_congr (ind_congr (ae_mul (ae_refl _) (ae_symm ea)))),
      ae_trans (ae_symm (group_sum _)) (ae_of_eq (Finset.sum_congr rfl fun g _ => ?_))⟩
    funext w m
    simp [cj, res, hz, hr, hx, mul_comm]
  have ind' : ∀ s : Finset (M ≃ₐ[ℚ] M), ∀ j : ℕ, ∃ V, IsVirtualSum V ∧
      EqAtAlmostAllPlaces ((Module.finrank K M : Dat M) * V) (∑ g, (∏ h ∈ s, (z g - z h)) * z g ^ j * cj g x) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using base
    | insert a s ha ih =>
      intro j
      obtain ⟨V1, h1, e1⟩ := ih (j + 1)
      obtain ⟨V0, h0, e0⟩ := ih j
      refine ⟨V1 - z a * V0, IsIntegerCombinationOfData.sub (P := fun f : RamanujanSelberg.Form M => Sph f.φ) h1 (mulS (zVC a) h0), ?_⟩
      refine ae_trans (ae_of_eq (by ring)) (ae_trans (ae_sub e1 (ae_mul (ae_refl (z a)) e0)) (ae_of_eq ?_))
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.prod_insert ha, pow_succ]
      ring
  obtain ⟨V, hV, eV⟩ := ind' Hᶜ 0
  set P := ∏ h ∈ Hᶜ, (r - z h) with hP
  have zH : ∀ g ∈ H, z g = r := fun g hg => fixH g hg _
  have cardH : H.card = Module.finrank K M := by
    have : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
    rw [← IsGalois.card_aut_eq_finrank K M, ← Fintype.card_eq_nat_card, ← Finset.card_univ]
    refine Finset.card_bij' (fun g hg => AlgEquiv.ofRingEquiv (f := (g : M ≃+* M)) (memH.1 hg))
      (fun g _ => g.restrictScalars ℚ) ?_ ?_ ?_ ?_
    · intro g _; exact Finset.mem_univ _
    · intro g _; exact memH.2 g.commutes
    · intro g _; exact AlgEquiv.ext fun _ => rfl
    · intro g _; exact AlgEquiv.ext fun _ => rfl
  have ePx : EqAtAlmostAllPlaces (P * x) V := by
    have e : (∑ g, (∏ h ∈ Hᶜ, (z g - z h)) * z g ^ 0 * cj g x) = (Module.finrank K M : Dat M) * (P * x) := by
      rw [← Finset.sum_subset (Finset.subset_univ H), Finset.sum_congr rfl (g := fun _ => P * x) fun g hg => ?_,
        Finset.sum_const, cardH, nsmul_eq_mul]
      · rw [pow_zero, mul_one, zH g hg, hx, fixH g hg]
      · intro g _ hg
        rw [Finset.prod_eq_zero (Finset.mem_compl.2 hg) (sub_self _), zero_mul, zero_mul]
    rw [e] at eV
    filter_upwards [eV] with w h m hm
    have := h m hm
    simp only [Pi.mul_apply, Pi.natCast_apply] at this ⊢
    exact (mul_left_cancel₀ (by exact_mod_cast (Module.finrank_pos (R := K) (M := M)).ne') this).symm
  set T : Finset ((M ≃ₐ[ℚ] M) × (M ≃ₐ[ℚ] M)) := Finset.univ.filter fun p => p.1 * p.2⁻¹ ∉ H with hT'
  set D : Dat M := ∏ p ∈ T, (z p.1 - z p.2) with hD'
  have zc : ∀ s g : M ≃ₐ[ℚ] M, cj s (z g) = z (g * s) := fun s g => conjDatum_conjDatum s g r
  have Dinv : ∀ s : M ≃ₐ[ℚ] M, cj s D = D := by
    intro s
    have : cj s D = ∏ p ∈ T, (cj s (z p.1) - cj s (z p.2)) := by
      funext w m
      simp [hD', cj, Finset.prod_apply]
    rw [this, hD']
    refine Finset.prod_equiv ((Equiv.mulRight s).prodCongr (Equiv.mulRight s)) (fun p => ?_) fun p _ => ?_
    · simp [hT', mul_assoc]
    · simp [zc]
  have Dx : IsVirtualSum (D * x) := by
    rw [hD', ← Finset.prod_filter_mul_prod_filter_not T (fun p => p.1 = 1)]
    have e1 : ∏ p ∈ T.filter (fun p => p.1 = 1), (z p.1 - z p.2) = P := by
      refine Finset.prod_bij' (fun p _ => p.2) (fun h _ => (1, h)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, hT', Finset.mem_univ, true_and] at hp
        rw [hp.2, one_mul] at hp
        refine Finset.mem_compl.2 fun h => hp.1 (invH ?_)
        rwa [inv_inv]
      · intro h hh
        simp only [Finset.mem_filter, hT', Finset.mem_univ, true_and, one_mul, and_true]
        exact fun h' => Finset.mem_compl.1 hh (invH h')
      · intro p hp; exact Prod.ext (Finset.mem_filter.1 hp).2.symm rfl
      · intro h _; rfl
      · intro p hp
        rw [(Finset.mem_filter.1 hp).2]
        exact congrArg (· - z p.2) (conjDatum_one r)
    rw [e1, mul_comm P, mul_assoc]
    exact mulS (vc_prod hT _ fun p _ => (zVC _).sub (zVC _)) (IsIntegerCombinationOfData.congr (P := fun f : RamanujanSelberg.Form M => Sph f.φ) hV ePx)
  obtain ⟨k, F, c, hF, eF⟩ := vc_prod hT T fun p _ => (zVC p.1).sub (zVC p.2)
  refine ⟨k, c, F, fun w m => ∑ i, (c i : ℂ) * cuspFormDatum (F i) w m, hF, rfl, fun s => ?_, fun b hb h => ?_,
    IsIntegerCombinationOfData.congr (P := fun f : RamanujanSelberg.Form M => Sph f.φ) Dx (ae_mul (ae_symm eF) (ae_refl _))⟩
  · have e := ae_trans (conjDatum_congr_ae s (ae_symm eF)) (ae_trans (ae_of_eq (Dinv s)) eF)
    filter_upwards [e] with w h w' hw' m hm
    rw [show w' = gp s w from HeightOneSpectrum.ext hw']
    exact h m hm
  · refine cancel_prod hT hS T (fun p => ξ p.1) (fun p => ξ p.2) (fun p => hξ _) (fun p => hξ _)
      (fun p hp N hN' h' => ?_) b hb ?_
    · have hg : ∃ y : K, (p.1 * p.2⁻¹) (algebraMap K M y) ≠ algebraMap K M y := by
        by_contra hne
        push Not at hne
        exact (Finset.mem_filter.1 hp).2 (memH.2 hne)
      refine had _ hg N hN' ?_
      have e := conjDatum_congr_ae p.2⁻¹ (ae_trans (ae_pow (ae_symm (eξ p.1)) N) (ae_trans h' (ae_pow (eξ p.2) N)))
      refine ae_trans (ae_of_eq ?_) (ae_trans e (ae_of_eq ?_))
      · show (cj (p.1 * p.2⁻¹) r) ^ N = cj p.2⁻¹ ((cj p.1 r) ^ N)
        rw [← conjDatum_conjDatum]; rfl
      · show cj p.2⁻¹ ((cj p.2 r) ^ N) = r ^ N
        rw [show cj p.2⁻¹ ((cj p.2 r) ^ N) = (cj p.2⁻¹ (cj p.2 r)) ^ N from rfl, conjDatum_conjDatum, mul_inv_cancel, conjDatum_one]
    · refine ae_trans (ae_mul (ae_trans ?_ eF) (ae_refl b)) h
      have e : ∀ p ∈ T, EqAtAlmostAllPlaces (cuspFormDatum (ξ p.1) - cuspFormDatum (ξ p.2)) (z p.1 - z p.2) := fun p _ => ae_sub (eξ _) (eξ _)
      filter_upwards [(Finset.eventually_all T).2 e] with w hw m hm
      rw [Finset.prod_apply, Finset.prod_apply, Finset.prod_apply, Finset.prod_apply]
      exact Finset.prod_congr rfl fun p hp => hw p hp m hm

end ArtinGaloisProofs.InvariantMultiplierVirtual

theorem ArtinGalois.EN.characterTwistVirtualSumReduction_holds : ArtinGalois.EN.CharacterTwistVirtualSumReduction := by
  intro hm hb K K' M _ _ _ h h' hK hG hM bK bM gd σ hs hσ
  let _ := Top.alg h
  let _ := Top.alg h'
  have nM : M.fixingSubgroup.Normal := ⟨fun n hn g => hG.2 g (fun x => by
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 x.2
    show g (x : _) = x
    rw [← hq]
    exact g.commutes q) n hn⟩
  have : IsGalois ℚ M := (InfiniteGalois.normal_iff_isGalois M).1 nM
  exact ArtinGaloisProofs.InvariantMultiplierVirtual.step ArtinGalois.InducedDatumApproximation.tw_holds hm.norm hb.dict hb.adj hb.smo hm.dens hs hσ.2 bM
