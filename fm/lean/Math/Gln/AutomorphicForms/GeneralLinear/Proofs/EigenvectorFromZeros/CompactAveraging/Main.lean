import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.CompactAveraging.NonvanishingAtIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompactAveragingTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed continuous_adelicBlockEmbed)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (archComponent_eq_one_of_near_zero₃ near_on near_mono near_one comm_on co_lev)
open GeneralLinearForms.Proofs₂.ClosurePreservation (comm act_cont co_cont)
open GeneralLinearForms.Proofs₂.OneRowCutoff (near_mul near_inv)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}
variable {C : AdelicGLComponentProperties k m} {S T : Finset (Pl k)} {u₀ : Pl k} {J : Subgroup (GL (Fin m) (u₀.adicCompletion k))}
  {M₁ : (Ad k)ˣ} [Fintype (MixedLevelQuotient C S T u₀ J M₁)] {χ : GL (Fin m) (u₀.adicCompletion k) → ℂ}
variable [AdeleTopologyProperties k] {c : k} {M₀ M : (Ad k)ˣ} {a : Sys k} {Θ Θβ : G k (m + 1) → ℂ} {ai : GL (Fin m) (EE k) → ℂ}
  {U : Set (G k (m + 1))} {ε : ℝ}

theorem spl (K : AdelicBasicFactsHold) (hm : 0 < m) (V : PrescribedWeightVector c S M₀ M a Θ Θβ ai U ε) {h : G k m}
    (hne : CharacterAveragedSum C S T u₀ J M₁ χ c U ai h ≠ 0) : ∃ (q : MixedLevelQuotient C S T u₀ J M₁) (u σ : GL (Fin m) (EE k)) (n b : G k m),
      Uni u ∧ ‖σ.val - 1‖ ≤ ε ∧ glInfiniteComponent h = u * σ ∧ Uni n ∧ glInfiniteComponent n = 1 ∧ (jE (glInfiniteComponent h))⁻¹ * h * rp q = n * b ∧
      Near S 0 M₀ b := by
  obtain ⟨q, h1, h2⟩ := nz hne
  obtain ⟨u, σ, hu, hσ, e⟩ := V.archWeightSupport _ h1
  obtain ⟨n, b, hn, e2, hb⟩ := dat K hm V.us h2
  refine ⟨q, u, σ, n, b, hu, hσ, e, hn, ?_, e2, hb⟩
  have g1 : glInfiniteComponent (n * b) = 1 := by
    rw [← e2, map_mul, map_mul, map_inv, (C.jE _).1, inv_mul_cancel, one_mul, (representative_mem_mixedLevelSubgroup q).1]
  rwa [map_mul, archComponent_eq_one_of_near_zero₃ hb, mul_one] at g1

theorem cpt (K : AdelicBasicFactsHold) (hm : 0 < m) (V : PrescribedWeightVector c S M₀ M a Θ Θβ ai U ε) (hε : ε ≤ 1 / 2) :
    ∃ D : Set (G k m), IsCompact D ∧ ∀ h, CharacterAveragedSum C S T u₀ J M₁ χ c U ai h ≠ 0 → ∃ n, ∃ x ∈ D, Uni n ∧ h = n * x := by
  refine ⟨⋃ q : MixedLevelQuotient C S T u₀ J M₁, (fun y => y * (rp q)⁻¹) '' (BoundedEntriesSet₂ (C0 k m) : Set (G k m)),
    isCompact_iUnion fun q => (GeneralLinearForms.Proofs₂.IwasawaCompactSets.cpt (K.bas k) K.box (C0 k m)).image
      (continuous_id.mul continuous_const), fun h hne => ?_⟩
  obtain ⟨q, u, σ, n, b, hu, hσ, e, hn, gn, e2, hb⟩ := spl K hm V hne
  have A := K.mat (Ad k) m
  refine ⟨jE u * n, jE σ * b * (rp q)⁻¹, Set.mem_iUnion.2 ⟨q, jE σ * b, mem_boundedIntegralSet_of_near_one K.cmp ?_ fun v => ?_, rfl⟩, ?_, ?_⟩
  · rw [map_mul, (C.jE _).1, archComponent_eq_one_of_near_zero₃ hb, mul_one]; exact hσ.trans hε
  · rw [map_mul, (C.jE _).2 v, one_mul]; exact (hb.2.2 v).1
  · exact (A.z0 _).2.1.2 ((A.zs 0).2.1 _ _ ((A.z0 _).2.1.1 (GeneralLinearForms.Proofs₂.NearIdentityTestVectors.unipotent_archimedean_inclusion hu)) ((A.z0 _).2.1.1 hn))
  · have e3 : h = jE (glInfiniteComponent h) * (n * b) * (rp q)⁻¹ := by rw [← e2]; group
    have e4 : jE σ * n = n * jE σ := (GeneralLinearForms.Proofs₂.NearIdentityTestVectors.comm C gn σ).symm
    rw [e3, e, map_mul]
    calc jE u * jE σ * (n * b) * (rp q)⁻¹ = jE u * (jE σ * n) * b * (rp q)⁻¹ := by group
      _ = _ := by rw [e4]; group

theorem aT (K : AdelicBasicFactsHold) (hm : 0 < m) (V : PrescribedWeightVector c S M₀ M a Θ Θβ ai U ε) {u : Pl k} (hu : u ∈ T) {h : G k m}
    (hne : CharacterAveragedSum C S T u₀ J M₁ χ c U ai h ≠ 0) : ∃ n, ∃ κ ∈ KO u m, Uni n ∧ gv u h = n * κ := by
  obtain ⟨q, _, _, n, b, _, _, _, hn, _, e2, hb⟩ := spl K hm V hne
  refine ⟨gv u n, gv u b * (gv u (rp q))⁻¹, mul_mem (hb.2.2 u).1 (inv_mem ((representative_mem_mixedLevelSubgroup q).2.2.1 u hu)),
    unipotent_localComponent₃ K.mat u hn, ?_⟩
  have := congrArg (gv u) e2
  rw [map_mul, map_mul, map_inv, (C.jE _).2 u, inv_one, one_mul, map_mul] at this
  rw [← mul_assoc, ← this, mul_inv_cancel_right]

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → ConverseTheoremPreliminaries.SimpleSupercuspidalTypeExists → TranslateSumsKeepGrowth → TranslateSumOnSetLevel → PrescribedWeightVectorConstruction := by
  intro K _ hL hTy hclo hlev k _ _ _ _ m c S T u₀ δ ϖ₀ a M₀ M Θ Θβ ai U ε hm hT h0 h0' hLv hUf hU hc hD V hε
  obtain ⟨J, χ, g₀, Ty⟩ := hTy k m u₀ δ ϖ₀ hm hLv hUf
  have hm0 : 0 < m := by omega
  have C := K.cmp k m
  have le0 : ∀ u, ‖pv u (M * M₀).val‖ ≤ ‖pv u M₀.val‖ := fun u => by
    rw [Units.val_mul, map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (V.md.2.1 u)
  have le1 : ∀ u, ‖pv u (M * M₀).val‖ ≤ ‖pv u M.val‖ := fun u => by
    rw [Units.val_mul, map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hD.1.2.1 u)
  haveI := finite_mixedLevelSubgroup_quotient K Ty.top.1 hT h0 h0' (M * M₀)
  letI : Fintype (MixedLevelQuotient (K.cmp k m) S T u₀ J (M * M₀)) := Fintype.ofFinite _
  obtain ⟨r, hmg, hsm⟩ := V.mg
  have hs : IsSupportedOnEmbeddedSubgroup S (mu (K.cmp k m) S T u₀ J (M * M₀) χ) := mu_sup hT h0
  obtain ⟨c1, c2, c3, c4, _, c6, _⟩ := hclo k m S S (mu (K.cmp k m) S T u₀ J (M * M₀) χ) c Θ subset_rfl hs hmg.1
  obtain ⟨M₃, m1, m2, m3⟩ := hlev k (m + 1) S M (mu (K.cmp k m) S T u₀ J (M * M₀) χ) V.md fun y hy => by
    obtain ⟨h, hh, rfl⟩ := hs y hy
    exact supportedOn_adelicBlockEmbed₂ hh
  have eq : ∀ x ∈ MixedLevelSubgroup T u₀ J, ∀ g, act (mu (K.cmp k m) S T u₀ J (M * M₀) χ) Θ (g * uh x) =
      χ (gv u₀ x) * act (mu (K.cmp k m) S T u₀ J (M * M₀) χ) Θ g := fun x hx g => by
    rw [act_mu, act_mu]
    exact twisted_level_sum_equivariant Ty hD le0 _ Θ (fun n hn g => V.lev _ g (near_mono (near_adelicBlockEmbed K.mat K.cmp hn) (Set.subset_univ _) le1)) hx g
  have fm : ∀ h, OnI S h → co c 0 (act (mu (K.cmp k m) S T u₀ J (M * M₀) χ) Θ) (uh h) / co c 0 Θβ 1 =
      CharacterAveragedSum (K.cmp k m) S T u₀ J (M * M₀) χ c U ai h := fun h hh => by
    have := form (C := K.cmp k m) (J := J) (M₁ := M * M₀) (χ := χ) K hL V hT h0 hh (y := 1) (fun u _ => map_one _) (map_one _)
    rw [mul_one] at this
    rw [this, mul_div_cancel_right₀ _ V.ne]
  refine ⟨M₃, act (mu (K.cmp k m) S T u₀ J (M * M₀) χ) Θ,
    fun h => co c 0 (act (mu (K.cmp k m) S T u₀ J (M * M₀) χ) Θ) (uh h) / co c 0 Θβ 1, ?_⟩
  exact
    { un := hU
      md := m1
      deep := m2
      mg := ⟨r, c1 r hmg hsm⟩
      inv := c2 V.inv
      cen := c3 V.cen
      lev := m3 Θ V.lev
      sat := fun u hu => ⟨c4 u hu _ (V.sat u hu).1, (V.sat u hu).2⟩
      mgβ := V.mgβ
      sub := hT
      kH := fun u hu κ hκ g => by
        have hne : u ≠ u₀ := fun e => h0' (e ▸ hu)
        rw [eq (finitePlaceEmbedding u κ) ⟨(C.jF u κ).1, by rw [(C.jF u κ).2.2 u₀ hne.symm]; exact one_mem _, fun w _ => by
          by_cases e : w = u
          · subst e; rw [(C.jF w κ).2.1]; exact hκ
          · rw [(C.jF u κ).2.2 w e]; exact one_mem _, fun w _ hw => (C.jF u κ).2.2 w fun e => hw (e ▸ hu)⟩ g,
          (C.jF u κ).2.2 u₀ hne.symm, chi_one Ty, one_mul]
      u0 := ⟨h0, h0', hLv, hUf⟩
      typ := fun u x g hx => by
        rw [eq (finitePlaceEmbedding u₀ x) ⟨(C.jF u₀ x).1, by rw [(C.jF u₀ x).2.1]; exact (Ty.mem x).2 ⟨u, hx⟩, fun w hw => by
          rw [(C.jF u₀ x).2.2 w fun e => h0' (e ▸ hw)]; exact one_mem _, fun w hw _ => (C.jF u₀ x).2.2 w hw⟩ g,
          (C.jF u₀ x).2.1, Ty.val u x hx]
      z00 := c6 V.z00
      w := fun h y hh hy hy1 => by
        show _ = _ / _ * _
        rw [fm h hh]
        exact form K hL V hT h0 hh hy hy1
      ne := V.ne
      a1 := by
        show _ / _ ≠ 0
        rw [fm 1 fun u _ => map_one _]
        exact a1 K hL V Ty hD hT h0 hU hc hLv hm0 le1
      awc := ((co_cont K.psi K.avg c 0 (act_cont _ hmg.1)).comp continuous_adelicBlockEmbed).div_const _
      cpt := by
        obtain ⟨D, hD1, hD2⟩ := cpt (C := K.cmp k m) (T := T) (J := J) (M₁ := M * M₀) (χ := χ) K hm0 V hε
        exact ⟨D, hD1, fun h hh hne => hD2 h (by rw [← fm h hh]; exact hne)⟩
      aT := fun u hu h hh hne => aT (C := K.cmp k m) (J := J) (M₁ := M * M₀) (χ := χ) K hm0 V hu
        (by rw [← fm h hh]; exact hne) }

end GeneralLinearForms.Proofs₂.CompactAveragingTheorem
