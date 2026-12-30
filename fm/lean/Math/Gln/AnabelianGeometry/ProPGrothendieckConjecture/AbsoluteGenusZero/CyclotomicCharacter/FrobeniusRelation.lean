import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.DeterminantCharacter

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels Pf Matrix Classical
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis)
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {Λ : Lw b a ε k} {M : GaussModel b F}
theorem isGoodChart_of_curveAtLevel (c : Lc τ T Λ M) : IsGoodChart τ a M := by
  obtain ⟨-, -, -, hw, hg⟩ := c.X.pl
  refine ⟨fun w o => ?_, k, fun k' hk => ?_⟩
  · obtain ⟨i, rfl⟩ := (hw w).1 o
    exact (hg i).1
  · obtain ⟨n, u, u', N0, hb⟩ := c.ok.2.2.2
    exact ⟨Sr_mono₂ c.ok.2.2.1 hk, n, u, u', N0, Bl_mono₃ hb hk⟩
theorem curveAtLevel_subspace_mono {k2 : FinitePadicSubfield l} {Λ2 : Lw b a ε k2} {M2 : GaussModel b F} (c : Lc τ T Λ M) (c2 : Lc τ T Λ2 M2) (h : M.SameDiscClasses ≤ M2.SameDiscClasses) : c.U ≤ c2.U :=
  fun v o => (c2.ok.1 v).2 fun n => h ((c.ok.1 v).1 o n)
theorem frobenius_relation_on_image (q2 : Q2) (q4 : Q4) (c : Lc τ T Λ M) {k₀ : FinitePadicSubfield l} (nl : FieldPairCondition k₀ k) {V : Type} [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V]
    (g : Au l → Module.End ℚ_[l] V) (d : ℕ) (hd : Module.finrank ℚ_[l] V = 2 * d) (ψ : V →ₗ[ℚ_[l]] c.U)
    (hg : ∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (LinearMap.det (g σ)) = chi σ ^ d ∧ ∀ v, (ψ (g σ v)).1 = mq T (Pic.push (τ σ)) (ψ v))
    (j : Fin (4 * d) → V →ₗ[ℚ_[l]] Λ.E.toSv.Z) (li : LinearIndependent ℚ_[l] j) (eq : ∀ q σ, IsIsometryFixingField k σ → j q ∘ₗ g σ = Λ.E.V.g σ ∘ₗ j q) (x : V) :
    c.S.V.π (c.ι (ψ x)) = ((ε : ℤ) * l) ^ Λ.f • c.ι (ψ x) := by
  obtain ⟨C, hC⟩ := q2 l Ω κ F b a ε k τ T Λ.E.ok.1 Λ.E.ok.2.1 c.X.pl.1.1 k₀ k Λ nl
  refine (q4 l Ω κ F b a ε k τ T Λ.E.ok.1 Λ.E.ok.2.1 c.X.pl.1.1 k₀ k Λ C M c hC).2 V g (c.ι ∘ₗ ψ) ⟨fun σ o => ?_, ?_⟩ (fun σ o => ?_) x
  · refine (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun h => ?_))
    have := (hg σ ((hC.2.2 σ).1.1 o)).1
    rw [h, map_zero] at this
    exact pow_ne_zero _ (PadicSections.G.LtL_Bd_A.chi_ne σ) this.symm
  · have e : 2 * Module.finrank ℚ_[l] V = 4 * d := by omega
    refine ⟨j ∘ Fin.cast e, fun i σ o => ?_, li.comp _ (Fin.cast_injective e)⟩
    rw [(hC.2.2 σ).2.2.1 o]
    exact eq _ σ ((hC.2.2 σ).1.1 o)
  · have s := (hC.2.2 σ).1.1 o
    exact LinearMap.ext fun v => (galois_apply_inclusion_eq Λ.E Λ.Y c.X T c.ι c.ok.2.1 c.ok.2.2.1 s (ψ v) _ ((hg σ s).2 v)).symm
end
set_option maxHeartbeats 1600000 in
theorem q6_of (q1 : Q1) (q2 : Q2) (q4 : Q4) : Q6 := by
  intro l _ Ω κ F _ _ _ _ b e ε _ τ T hl hSs _ F' _ _ τ' T' k L M M' c c' z hDk V h g d ps hVp hd hg ⟨j, hj⟩ hps
  have ac := c.X.pl.1.1
  have ac' := c'.X.pl.1.1
  have hCh : IsAdaptedChart M k τ e z := ⟨fun σ o => (c.X.pl.1.2 σ o).1, hDk.2.2.1, isGoodChart_of_curveAtLevel c⟩
  obtain ⟨n, u, u', N0, hBl1⟩ := c'.ok.2.2.2
  have hSa : ∀ jj ∈ InducedHomLattice c'.X L.E, PadicSections.G.LocalCurveModels.IsInSaturation (MapSubgroupAlongEmbedding c.X L.E (c.ι ∘ₗ Submodule.inclusion h)) (jj ∘ₗ c'.ι ∘ₗ ps) := fun jj o => by
    obtain ⟨j0, m, r⟩ := hps (jj ∘ₗ c'.ι) (Submodule.subset_span (AddSubgroup.subset_closure ⟨jj, o, rfl⟩))
    rw [← LinearMap.comp_assoc, r]
    exact exists_multiple_restrict_mem c.X L.E c.ι _ m
  choose v Ns hNs hRel using fun s : (Σ i, Fin (n i)) =>
    LtL_existsEquivariantCorrespondence_rel_pick hG3 hY0 hU0 hE2 c.X c'.X L.E (c.ι ∘ₗ Submodule.inclusion h) c'.ι ps s.1 (u' s.1 s.2) hSa
  obtain ⟨w, hInd⟩ := exists_points_linearIndependent_sum_comp c.X L.E (c.ι ∘ₗ Submodule.inclusion h) _ (fun q => exists_multiple_restrict_mem c.X L.E c.ι _ (j q).2) hj
  obtain ⟨Xs, hXs, hvaluesAtInfinity⟩ := exists_finite_valuesAtInfinityMem c'.X u
  obtain ⟨t2, h2, hCh2, hdisc, hOv, Nv, cv, hNv, hMp⟩ := hHL_H3 l Ω κ F b e ε k τ z M hl hSs ac hDk.1 hCh _ (Sum.elim v w) Xs hXs
  obtain ⟨k5, hk5⟩ := q6_h5 e ε {M with t := t2, ff := h2} M' k τ τ' T T' z d u u' N0 ps g v Ns w Xs
    (Nv ∘ Sum.inl) (cv ∘ Sum.inl) (Nv ∘ Sum.inr) (cv ∘ Sum.inr) hNs (fun s => hNv _) (fun q => hNv _)
    (fun s => hMp (Sum.inl s)) (fun q => hMp (Sum.inr q)) hXs ac hvaluesAtInfinity ⟨hDk.1, hDk.2.1, hCh2.2.1, hDk.2.2.2⟩ hd
    (fun σ o => ⟨(hg σ o).1, fun v => ((hg σ o).2 v).1⟩) hVp
  obtain ⟨lv, ex⟩ := q1 l Ω κ F b e ε k τ T hl hSs ac
  obtain ⟨ka, hka⟩ := ex _ hCh2.2.2
  obtain ⟨kb, hkb⟩ := (q1 l Ω κ F' b e ε k τ' T' hl hSs ac').2 M' (isGoodChart_of_curveAtLevel c')
  obtain ⟨ks, -, hks⟩ := exists_common_extension_field k ![k5, ka, kb]
  obtain ⟨k2, nl, hk2, ⟨L2⟩⟩ := lv k ks
  obtain ⟨c2⟩ := hka k2 ((hks 1).trans hk2) L2
  obtain ⟨c2'⟩ := hkb k2 ((hks 2).trans hk2) L2
  have hds : ∀ s, ∃ s', M.V (c.X.w s).1 = GaussModel.V {M with t := t2, ff := h2} (c2.X.w s').1 ∧
      ∀ Q, M.PlaceReducesTo₂ Q (c.X.w s) ↔ GaussModel.PlaceReducesTo₂ {M with t := t2, ff := h2} Q (c2.X.w s') := by
    intro s
    obtain ⟨s', hs'⟩ := (c2.X.pl.2.2.2.1 (c.X.w s)).mp (hdisc _ ((c.X.pl.2.2.2.1 (c.X.w s)).mpr ⟨s, rfl⟩))
    exact ⟨s', by rw [hs'], fun Q => by rw [hs']; exact (hOv _ Q).symm⟩
  have hdt : ∀ s, ∃ s', M'.V (c'.X.w s).1 = M'.V (c2'.X.w s').1 ∧ ∀ Q, M'.PlaceReducesTo₂ Q (c'.X.w s) ↔ M'.PlaceReducesTo₂ Q (c2'.X.w s') := by
    intro s
    obtain ⟨s', hs'⟩ := (c2'.X.pl.2.2.2.1 (c'.X.w s)).mp ((c'.X.pl.2.2.2.1 (c'.X.w s)).mpr ⟨s, rfl⟩)
    exact ⟨s', by rw [hs'], fun Q => by rw [hs']⟩
  obtain ⟨pf, η1, hη1t, hη1⟩ := hCH l L.f c.r k L.ρ L.R Ω κ F L.B L.P b e ε L.E L2.f c2.r k2 L2.ρ L2.R
    L2.P L2.E M {M with t := t2, ff := h2} τ c.S c2.S c.X c2.X hds
  obtain ⟨-, η2, hη2t, hη2⟩ := hCH l L.f c'.r k L.ρ L.R Ω κ F' L.B L.P b e ε L.E L2.f c2'.r k2 L2.ρ L2.R
    L2.P L2.E M' M' τ' c'.S c2'.S c'.X c2'.X hdt
  have heq : ∀ z, η2 z = η1 z := fun z => eq_of_tc_gamma_at_eq hG1 hN1 L2.E (fun n => by rw [hη1t, hη2t])
  have tsrc := Uc_compatible_of_chart_change hG3 hY0 hU0 c.X L.E L2.E t2 h2 c2.X η1 hη1
  have ttgt := Uc_compatible_of_two_levels hG3 hY0 hU0 c'.X L.E L2.E c2'.X η2 hη2
  have i2 : V ≤ c2.U := h.trans (curveAtLevel_subspace_mono c c2 pf)
  have i2' : c'.U ≤ c2'.U := curveAtLevel_subspace_mono c' c2' le_rfl
  have Ic1 := compatible_comp_inclusion c.X T h c.ι c.ok.2.1
  have Ic1' := c'.ok.2.1
  have Ic2 := compatible_comp_inclusion c2.X T i2 c2.ι c2.ok.2.1
  have Ic2' := compatible_comp_inclusion c2'.X T' i2' c2'.ι c2'.ok.2.1
  have ttgt' : ∀ i u j j2, IsInducedByPoint c'.X L.E i u j → IsInducedByPoint c2'.X L2.E i u j2 → ∀ v z z', c'.X.PicardSequenceMapsTo v z →
      c2'.X.PicardSequenceMapsTo v z' → η1 (j z) = j2 z' := fun i u j j2 hj hj2 v z z' hz hz' =>
    (heq (j z)).symm.trans (ttgt i u j j2 hj hj2 v z z' hz hz')
  have hR2 := fun s : (Σ i, Fin (n i)) => LtL_existsEquivariantCorrespondence_H4_rel hG3 hY0 hU0 c.X c'.X L.E L2.E c2.X c2'.X η1 _ _ _ _ ps _ _ Ic1 Ic2 Ic1' Ic2' tsrc ttgt'
    s.1 (u' s.1 s.2) (v s) (Ns s) (hRel s)
  have hI2 := LtL_existsEquivariantCorrespondence_H4_ind hG3 hY0 hU0 c.X L.E L2.E c2.X η1 _ _ _ Ic1 Ic2 tsrc w hInd
  have hk1 : ∀ σ, IsIsometryFixingField k2 σ → IsIsometryFixingField k σ := fun σ hσ => ⟨hσ.1, fun c hc => hσ.2 c (nl.1 hc)⟩
  exact hk5 k2 L2 _ _ c2.S c2'.S c2.X c2'.X _ _ ((hks 0).trans hk2) nl.1 c2.ok.2.2.1 c2.ok.2.2.2 Ic2 Ic2' (Bl_mono₃ hBl1 nl.1) hR2 hI2
    (frobenius_relation_on_image q2 q4 c2' nl g d hd (Submodule.inclusion i2' ∘ₗ ps) fun σ o => ⟨(hg σ (hk1 σ o)).1, fun v => ((hg σ (hk1 σ o)).2 v).2⟩)
end ProPGrothendieck.AbsoluteGenusZero.N
