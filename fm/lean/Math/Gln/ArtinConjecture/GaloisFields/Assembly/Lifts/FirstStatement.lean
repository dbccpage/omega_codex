import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.Main
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.AxisData
set_option autoImplicit false
set_option maxHeartbeats 800000
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
open scoped Pointwise NumberField Classical Topology
noncomputable section
namespace ArtinGaloisProofs.B3pre2

theorem substepA_of_connMove_approx (hCl : Claims2) (hPi : PiLoc) (hBel : UnramifiedSatakeCompatibility) (hCM : ConnMove) (hAF : ApproxFacts) (hA1 : LiftsConnectedAboveP) :
    ExistsTowerUnramifiedOffP := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 E r₀ r₁ hc9 hL
  have hD := hCl.2.2.2.2
  unfold AllData at hD
  obtain ⟨-, h6c, -, h8c, -, -⟩ := hD p d1 d2 d3 d4 d5 d6 d7 d8
  have hB21 := hCl.2.1
  obtain ⟨hFr, hFfd⟩ := ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9
  have hbaseFieldFinDim : FiniteDimensional ℚ (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F) := finiteDimensional_quadraticExtension hFfd
  obtain ⟨V₀, hV₀, hV₀E⟩ := auxiliaryPlacesStatement_holds p d1 d2 d3 d4 d5 d6 d7 d8 d9 h6c hc9
  have norms_le_uniformBound : ∀ P ∈ V₀, ∃ k₁ : Fld, kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F ≤ k₁ ∧ FiniteDimensional ℚ k₁ ∧
      ∀ k' : Fld, FiniteDimensional ℚ k' → AutomorphyLiftingStatement.loc k' P ≤ AutomorphyLiftingStatement.loc k₁ P →
        Connect k' P (LocalLiftingRing.push (ArtinGalois.Lift.toPadicIntegralClosure E) r₀) (LocalLiftingRing.push (ArtinGalois.Lift.toPadicIntegralClosure E) r₁) := by
    intro P hP
    obtain ⟨hPm, hpP⟩ := hV₀.max P hP
    obtain ⟨hap, hr0, hr1⟩ := hA1 p d1 d2 d3 d4 d5 d6 d7 d8 d9 E r₀ r₁ h6c h8c hc9 hL P hPm hpP (hV₀E P hP)
    exact hAF.big p p _ P _ _ _ _ ⟨hbaseFieldFinDim, hPm, hpP⟩ hap hr0 hr1 (lat_push _ _ _) (lat_push _ _ _)
  let k₁ : Ideal Zb → Fld := fun P => if h : P ∈ V₀ then Classical.choose (norms_le_uniformBound P h) else ⊥
  have hk₁ : ∀ P (h : P ∈ V₀), FiniteDimensional ℚ (k₁ P) ∧
      ∀ k' : Fld, FiniteDimensional ℚ k' → AutomorphyLiftingStatement.loc k' P ≤ AutomorphyLiftingStatement.loc (k₁ P) P →
        Connect k' P (LocalLiftingRing.push (ArtinGalois.Lift.toPadicIntegralClosure E) r₀) (LocalLiftingRing.push (ArtinGalois.Lift.toPadicIntegralClosure E) r₁) := fun P h => by
    have e : k₁ P = Classical.choose (norms_le_uniformBound P h) := dif_pos h
    rw [e]; exact (Classical.choose_spec (norms_le_uniformBound P h)).2
  obtain ⟨Lr, hLr, hunr⟩ := r1_ram hPi hBel d9 hL
  let Pl : ℕ → Ideal Zb := fun l => if h : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P then Classical.choose h else ⊤
  have hPl : ∀ l ∈ Lr, (Pl l).IsMaximal ∧ (l : Zb) ∈ Pl l := fun l hl => by
    have h := (hLr l hl).2.2.2
    have e : Pl l = Classical.choose h := dif_pos h
    rw [e]; exact Classical.choose_spec h
  have hrepsl : ∀ l ∈ Lr, ∃ W : Finset (Ideal Zb), (∀ P ∈ W, P.IsMaximal ∧ ∃ τ : AbsGaloisRat, P = τ • Pl l) ∧
      (∀ P ∈ W, ∀ P' ∈ W, LieOverSamePlace d9.F P P' → P = P') ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P1 ∈ W, AutomorphyLiftingStatement.Same d9.F P1 P := fun l hl => by
    have := (hPl l hl).1
    exact reps d9.F hFfd (Pl l) (hLr l hl).1 (hPl l hl).2
  let W : ℕ → Finset (Ideal Zb) := fun l => if h : l ∈ Lr then Classical.choose (hrepsl l h) else ∅
  have hW : ∀ l (h : l ∈ Lr), (∀ P ∈ W l, P.IsMaximal ∧ ∃ τ : AbsGaloisRat, P = τ • Pl l) ∧
      (∀ P ∈ W l, ∀ P' ∈ W l, LieOverSamePlace d9.F P P' → P = P') ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P1 ∈ W l, AutomorphyLiftingStatement.Same d9.F P1 P := fun l h => by
    have e : W l = Classical.choose (hrepsl l h) := dif_pos h
    rw [e]; exact Classical.choose_spec (hrepsl l h)
  let Zr : Finset (Ideal Zb) := Lr.biUnion W
  have hZr : ∀ P ∈ Zr, ∃ l ∈ Lr, P ∈ W l ∧ P.IsMaximal ∧ (l : Zb) ∈ P ∧ (p : Zb) ∉ P := by
    intro P hP
    obtain ⟨l, hl, hPW⟩ := Finset.mem_biUnion.1 hP
    obtain ⟨hm, τ, rfl⟩ := (hW l hl).1 P hPW
    have hlP : (l : Zb) ∈ τ • Pl l := nat_smul_mem τ _ l (hPl l hl).2
    refine ⟨l, hl, hPW, hm, hlP, fun hpP => ?_⟩
    exact two_primes (Fact.out : p.Prime) (hLr l hl).1 (hLr l hl).2.1.symm hm.ne_top hpP hlP
  have hdisj : ∀ P ∈ Zr, P ∉ V₀ := by
    intro P hP hPV
    obtain ⟨-, -, -, -, -, hpP⟩ := hZr P hP
    exact hpP (hV₀.max P hPV).2
  have hkill : ∀ P ∈ Zr, ∃ K : Fld, FiniteDimensional ℚ K ∧ Normal ℚ K ∧
      ∀ g ∈ Ine P, g ∈ Gal d9.F → g ∈ Gal K → r₁ g = 1 := by
    intro P hP
    obtain ⟨-, -, -, hm, -, hpP⟩ := hZr P hP
    exact kill hL.fd hL.l1.cont (r1_fin hPi hL hm hpP)
  let K : Ideal Zb → Fld := fun P =>
    if P ∈ V₀ then IntermediateField.normalClosure ℚ (k₁ P) Qb
    else if h : P ∈ Zr then Classical.choose (hkill P h) else ⊥
  have hKV : ∀ P ∈ V₀, FiniteDimensional ℚ (K P) ∧ Normal ℚ (K P) ∧ k₁ P ≤ K P := fun P h => by
    have e : K P = IntermediateField.normalClosure ℚ (k₁ P) Qb := if_pos h
    have := (hk₁ P h).1
    rw [e]
    exact ⟨normalClosure.is_finiteDimensional ℚ (k₁ P) Qb, normalClosure.normal ℚ (k₁ P) Qb,
      IntermediateField.le_normalClosure _⟩
  have hKr : ∀ P ∈ Zr, FiniteDimensional ℚ (K P) ∧ Normal ℚ (K P) ∧
      ∀ g ∈ Ine P, g ∈ Gal d9.F → g ∈ Gal (K P) → r₁ g = 1 := fun P h => by
    have e : K P = Classical.choose (hkill P h) := by
      show (if P ∈ V₀ then _ else _) = _
      rw [if_neg (hdisj P h), dif_pos h]
    rw [e]; exact Classical.choose_spec (hkill P h)
  let Z : Finset (Ideal Zb) := V₀ ∪ Zr
  have hKZ : ∀ P ∈ Z, FiniteDimensional ℚ (K P) ∧ Normal ℚ (K P) := fun P h => by
    rcases Finset.mem_union.1 h with h | h
    · exact ⟨(hKV P h).1, (hKV P h).2.1⟩
    · exact ⟨(hKr P h).1, (hKr P h).2.1⟩
  let H : Ideal Zb → Subgroup AbsGaloisRat := fun P => DecompositionGroupAt P ⊓ Gal d9.F ⊓ Gal (K P)
  have hTp : ∀ l ∈ d5.T, l.Prime := fun l hl => d5.prime l (Finset.mem_union_left _ hl)
  have hfdMt : FiniteDimensional ℚ d6.Mt := h6c.1.1.2.1
  have hfds2 : FiniteDimensional ℚ d7.s2 := d7.st2.1.2.1
  have hfds3 : FiniteDimensional ℚ d7.s3 := d7.st3.1.2.1
  have hfdL := d1.fdL
  have hfdkk : FiniteDimensional ℚ d7.kk := by
    show FiniteDimensional ℚ (d2.k ⊔ (d7.s2 ⊔ d7.s3) : Fld); infer_instance
  have hfdFs : FiniteDimensional ℚ (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9.F : Fld) := by infer_instance
  have hZ1 : ∀ P ∈ Z, P.IsMaximal ∧ ∀ l ∈ d5.T, (l : Zb) ∉ P := by
    intro P hP
    rcases Finset.mem_union.1 hP with h | h
    · obtain ⟨hm, hpP⟩ := hV₀.max P h
      refine ⟨hm, fun l hl hlP => ?_⟩
      have hne : l ≠ p := fun e => d5.pT (e ▸ hl)
      exact two_primes (hTp l hl) (Fact.out : p.Prime) hne hm.ne_top hlP hpP
    · obtain ⟨l, hl, -, hm, hlP, -⟩ := hZr P h
      refine ⟨hm, fun l' hl' hl'P => ?_⟩
      have hne : l' ≠ l := fun e => (hLr l hl).2.2.1 (e ▸ hl')
      exact two_primes (hTp l' hl') (hLr l hl).1 hne hm.ne_top hl'P hlP
  have hZ2 : ∀ P ∈ Z, ∀ P' ∈ Z, LieOverSamePlace d9.F P P' → P = P' := by
    intro P hP P' hP' hs
    have hnat : ∀ m : ℕ, (m : Zb) ∈ P → (m : Zb) ∈ P' := fun m hm => by
      rw [← nat_under (A := d9.F)] at hm ⊢; unfold LieOverSamePlace at hs; rwa [← hs]
    have hmax := (hZ1 P hP).1
    have hmax' := (hZ1 P' hP').1
    rcases Finset.mem_union.1 hP with h | h <;> rcases Finset.mem_union.1 hP' with h' | h'
    · exact hV₀.inj P h P' h' (same_of_samePl hs)
    · obtain ⟨l, hl, -, hm, hlP, -⟩ := hZr P' h'
      exact absurd (hnat p (hV₀.max P h).2) (hZr P' h').choose_spec.2.2.2.2
    · obtain ⟨l, hl, -, hm, hlP, hpP⟩ := hZr P h
      exfalso
      exact two_primes (Fact.out : p.Prime) (hLr l hl).1 (hLr l hl).2.1.symm hmax'.ne_top (hV₀.max P' h').2 (hnat l hlP)
    · obtain ⟨l, hl, hPW, hm, hlP, -⟩ := hZr P h
      obtain ⟨l', hl', hPW', hm', hlP', -⟩ := hZr P' h'
      have hll : l = l' := by
        by_contra hne
        exact two_primes (hLr l hl).1 (hLr l' hl').1 hne hm'.ne_top (hnat l hlP) hlP'
      subst hll
      exact (hW l hl).2.1 P hPW P' hPW' hs
  obtain ⟨m, t, htow, hctrl⟩ := ((hB21 p d5.T d5.T' (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9.F) hTp) hfdFs d9.F hFfd hFr Z
    hZ1 hZ2).2 H (fun P hP => by
      obtain ⟨hKf, hKn⟩ := hKZ P hP
      refine ⟨inf_le_left, ⟨d9.F ⊔ K P, inferInstance, fun g hg => ⟨⟨hg.1, gal_anti le_sup_left hg.2⟩,
        gal_anti le_sup_right hg.2⟩⟩, fun g hg h hh => ⟨⟨?_, ?_⟩, normal_conj g hh.2⟩⟩
      · exact (DecompositionGroupAt P).mul_mem ((DecompositionGroupAt P).mul_mem hg.1 hh.1.1) ((DecompositionGroupAt P).inv_mem hg.1)
      · exact (Gal d9.F).mul_mem ((Gal d9.F).mul_mem hg.2 hh.1.2) ((Gal d9.F).inv_mem hg.2))
  have hFt : d9.F ≤ t m := tower_mono htow m le_rfl
  refine ⟨m, t, htow, fun P hP hpP g hg => ?_, fun P hP hpP hPE => ?_⟩
  ·
    have hgF : g ∈ Ine P ⊓ Gal d9.F := ⟨hg.1, gal_anti hFt hg.2⟩
    refine ⟨?_, (inertia_fixes_cmField_and_sqrt d9 hP hgF).2.2⟩
    by_cases hl : ∀ l ∈ Lr, (l : Zb) ∉ P
    · exact hunr P hP hpP hl g hgF
    · push Not at hl
      obtain ⟨l, hl, hlP⟩ := hl
      obtain ⟨P1, hP1, σ, hσ, rfl⟩ := (hW l hl).2.2 P hP hlP
      have hPOneMem : P1 ∈ Zr := Finset.mem_biUnion.2 ⟨l, hl, hP1⟩
      have hP1Z : P1 ∈ Z := Finset.mem_union_right _ hPOneMem
      have hc := hctrl P1 hP1Z σ hσ g ⟨mem_decomposition_of_mem_inertia₇ hg.1, hg.2⟩
      have hi := conj_mem_inertia_of_mem_smul₃ hg.1
      have hm1 := (hZr P1 hPOneMem).choose_spec.2.2.1
      have h1 : r₁ (σ⁻¹ * g * σ) = 1 := (hKr P1 hPOneMem).2.2 _ hi hc.1.2 hc.2
      have hδh := (inertia_fixes_cmField_and_sqrt d9 hm1 ⟨hi, hc.1.2⟩).2.2
      have e : g = σ * (σ⁻¹ * g * σ) * σ⁻¹ := by group
      rw [e]
      exact ghom_conj_eq_one hL.l1.hom (chi_one _) hσ hc.1.2 h1 (chi_fix hδh)
  ·
    obtain ⟨P₀, hP₀, σ, hσ, rfl⟩ := hV₀.cov P hP hpP
    have hP₀m := (hV₀.max P₀ hP₀).1
    have hσδ : σ (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = ArtinGalois.Data.sq (-(d2.q1 : ℚ)) := by
      have hs : LieOverSamePlace d2.E P₀ (σ • P₀) := by
        have a := hV₀E P₀ hP₀; unfold LieOverSamePlace at a hPE ⊢; rw [a, hPE]
      obtain ⟨g, hg, e⟩ := same_of_samePl hs
      have hdec : g⁻¹ * σ ∈ DecompositionGroupAt P₀ := by
        show (g⁻¹ * σ) • P₀ = P₀
        rw [mul_smul, e, inv_smul_smul]
      have hδE : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ d2.E ⊔ sqrtF (-(d2.q2 : ℚ)) :=
        le_sup_left (a := d2.E) (IntermediateField.mem_adjoin_simple_self ℚ _)
      have h1 := d3.split P₀ hP₀m (hV₀.max P₀ hP₀).2 (g⁻¹ * σ) hdec 1 _ hδE
      simp only [AlgEquiv.one_apply, AlgEquiv.mul_apply] at h1
      have h2 : g (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = ArtinGalois.Data.sq (-(d2.q1 : ℚ)) :=
        mem_gal.1 hg _ (IntermediateField.mem_adjoin_simple_self ℚ _)
      have h3 := congrArg g h1
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, h2] at h3
      exact h3
    obtain ⟨hyp435, hk1c⟩ := hk₁ P₀ hP₀
    have hcon : Connect (k₁ P₀) P₀ (LocalLiftingRing.push (ArtinGalois.Lift.toPadicIntegralClosure E) r₀) (LocalLiftingRing.push (ArtinGalois.Lift.toPadicIntegralClosure E) r₁) :=
      hk1c _ hyp435 le_rfl
    have htfd : FiniteDimensional ℚ (t m) := tower_fd htow hFfd m le_rfl
    have hloc : ∀ g ∈ AutomorphyLiftingStatement.loc (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (t m)) (σ • P₀),
        σ⁻¹ * g * σ ∈ AutomorphyLiftingStatement.loc (k₁ P₀) P₀ ∧ σ⁻¹ * g * σ ∈ Gal d9.F ∧
          (σ⁻¹ * g * σ) (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∧ g ∈ Gal d9.F ∧
          g (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = ArtinGalois.Data.sq (-(d2.q1 : ℚ)) := by
      intro g hg
      obtain ⟨hgt, hgδ⟩ := ArtinGaloisProofs.ImageUnderFieldExtension.mem_gal_and_fixes_of_mem_gal_adjoin hg.2
      have hc := hctrl P₀ (Finset.mem_union_left _ hP₀) σ hσ g ⟨hg.1, hgt⟩
      have hK := (hKV P₀ hP₀).2.2
      refine ⟨⟨hc.1.1, gal_anti hK hc.2⟩, hc.1.2, ?_, gal_anti hFt hgt, hgδ⟩
      have hσ' : σ⁻¹ (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = ArtinGalois.Data.sq (-(d2.q1 : ℚ)) := by
        conv_lhs => rw [← hσδ]
        exact σ.symm_apply_apply _
      simp only [AlgEquiv.mul_apply, hσδ, hgδ]
      exact hσ'
    refine hCM p p (k₁ P₀) _ P₀ σ _ _ _ _ (LocalLiftingRing.push (ArtinGalois.Lift.toPadicIntegralClosure E) r₀ σ) (LocalLiftingRing.push (ArtinGalois.Lift.toPadicIntegralClosure E) r₁ σ)
      ⟨hyp435, hP₀m, (hV₀.max P₀ hP₀).2⟩ (finiteDimensional_quadraticExtension htfd) (fun g hg => (hloc g hg).1) (fun g hg => ?_)
      (fun g hg => ?_) hcon
    · obtain ⟨-, hhF, hhδ, hgF, hgδ⟩ := hloc g hg
      have e : g = σ * (σ⁻¹ * g * σ) * σ⁻¹ := by group
      have := twistedHom_map_conj hL.l0.hom (chi_one _) hσ hhF (chi_fix hσδ) (chi_fix hhδ)
      rw [← e] at this
      exact push_conj _ this
    · obtain ⟨-, hhF, hhδ, hgF, hgδ⟩ := hloc g hg
      have e : g = σ * (σ⁻¹ * g * σ) * σ⁻¹ := by group
      have := twistedHom_map_conj hL.l1.hom (chi_one _) hσ hhF (chi_fix hσδ) (chi_fix hhδ)
      rw [← e] at this
      exact push_conj _ this

end ArtinGaloisProofs.B3pre2
