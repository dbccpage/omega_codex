import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.CrossedMapNaturality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.LocallyConstant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.MagnusExpansion.Density

namespace AbsoluteGrothendieck.W72.Th
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

theorem proP_of_isOpen_subgroup (hF : ProP p F) {V : Subgroup F} (hV : IsOpen (V : Set F)) : ProP p V := by
  intro N hN _
  have h1 : IsOpen ((N.map V.subtype : Subgroup F) : Set F) := hV.isOpenMap_subtype_val _ hN
  have : (N.map V.subtype).FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen _ h1
    exact Subgroup.finiteIndex_of_finite_quotient
  have h2 : IsOpen (((N.map V.subtype).normalCore : Subgroup F) : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ h1))
  obtain ⟨n, hn⟩ := hF _ h2 inferInstance
  have h3 : N.index ∣ p ^ n := by
    rw [← hn]
    refine Dvd.dvd.trans ?_ (Subgroup.index_dvd_of_le (Subgroup.normalCore_le _))
    rw [Subgroup.index_map_subtype]
    exact Dvd.intro _ rfl
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp h3
  exact ⟨k, hk⟩

omit [IsTopologicalGroup F] [CompactSpace F] in
theorem th_free {V : Subgroup F} {R : ℕ} {b : Fin R → V} (hb : IsFreeProPBasis p V R b) :
    IsFreeProPBasis p (⊤ : Subgroup V) R fun r => ⟨b r, Subgroup.mem_top _⟩ := by
  intro P _ _ hP a
  obtain ⟨f, ⟨h1, h2⟩, h3⟩ := hb P hP a
  refine ⟨f.comp (⊤ : Subgroup V).subtype, ⟨h1.comp_continuous continuous_subtype_val, h2⟩, ?_⟩
  rintro g ⟨g1, g2⟩
  have := h3 (g.comp (Subgroup.topEquiv.symm : V ≃* (⊤ : Subgroup V)).toMonoidHom)
    ⟨g1.comp_continuous (continuous_id.subtype_mk fun _ => Subgroup.mem_top _), g2⟩
  rw [← this]
  rfl

theorem th_gen [TotallyDisconnectedSpace F] (hF : ProP p F) {V : Subgroup F} (hV : IsOpen (V : Set F)) {R : ℕ}
    {b : Fin R → V} (hb : IsFreeProPBasis p V R b) (K : Set V) (hK : IsClosed K) (h1 : 1 ∈ K)
    (h2 : ∀ v ∈ K, ∀ r, v * b r ∈ K) : K = Set.univ := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hV).isCompact
  exact AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates.eq_univ_of_isClosed_of_mul_right_mem p (proP_of_isOpen_subgroup hF hV) (th_free hb) K hK h1 h2

theorem th_bas {V W : Subgroup F} (hV : IsOpen (V : Set F)) (hVW : V ≤ W) {R : ℕ} {b : Fin R → V}
    (hb : IsFreeProPBasis p V R b) : ∃ (m : ℕ) (q : Fin m → F), Bas p V W b q := by
  have := Subgroup.quotient_finite_of_isOpen _ hV
  let S : Set (F ⧸ V) := {c | c.out ∈ W ∧ c.out ∉ V}
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  refine ⟨m, fun k => ((e.symm k).1.out)⁻¹, hVW, hb, fun k => ⟨W.inv_mem (e.symm k).2.1,
    fun h => (e.symm k).2.2 (V.inv_mem_iff.mp h)⟩, fun y hy hy' => ?_⟩
  have h1 : (y⁻¹)⁻¹ * (QuotientGroup.mk y⁻¹ : F ⧸ V).out ∈ V :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm
  rw [inv_inv] at h1
  have h2 : (QuotientGroup.mk y⁻¹ : F ⧸ V) ∈ S :=
    ⟨(W.mul_mem_cancel_left hy).mp (hVW h1), fun h => hy' ((V.mul_mem_cancel_right h).mp h1)⟩
  refine ⟨e ⟨_, h2⟩, by simpa using h1, fun k hk => ?_⟩
  rw [← e.symm_apply_eq]
  refine Subtype.ext ?_
  rw [← QuotientGroup.out_eq' (e.symm k).1]
  exact (QuotientGroup.eq.mpr (by simpa using hk)).symm

theorem th_jac (h : ℕ) : padicSeriesMaximalIdeal p h ≤ Ideal.jacobson ⊥ := by
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, padicSeriesMaximalIdeal, Ideal.span_le]
  rintro f (rfl | ⟨i, rfl⟩)
  · refine (IsLocalRing.mem_maximalIdeal _).mpr fun hu => ?_
    have := MvPowerSeries.isUnit_constantCoeff _ hu
    rw [MvPowerSeries.constantCoeff_C] at this
    exact PadicInt.irreducible_p.not_isUnit this
  · refine (IsLocalRing.mem_maximalIdeal _).mpr fun hu => ?_
    have := MvPowerSeries.isUnit_constantCoeff _ hu
    simp at this

theorem th_onto [TotallyDisconnectedSpace F] (hF : ProP p F) {V W : Subgroup F} (hV : IsOpen (V : Set F))
    (hW : IsOpen (W : Set F)) {R R0 m h : ℕ} {b : Fin R → V} {b0 : Fin R0 → W} {q : Fin m → F}
    {ab : F → Fin h → ℤ_[p]} (hB : Bas p V W b q) (hb0 : IsFreeProPBasis p W R0 b0)
    (hab : ∀ i, IsHom p V fun y => ab y i) :
    Submodule.span (padicIntMvPowerSeries p h) (Set.range fun u : Fin (m + 1) × Fin R0 =>
      foxDerivation hB.2.1 ab W q (Fin.cons (α := fun _ => F) 1 q u.1 * b0 u.2) -
        foxDerivation hB.2.1 ab W q (Fin.cons (α := fun _ => F) 1 q u.1)) = ⊤ := by
  classical
  set S := Submodule.span (padicIntMvPowerSeries p h) (Set.range fun u : Fin (m + 1) × Fin R0 =>
      foxDerivation hB.2.1 ab W q (Fin.cons (α := fun _ => F) 1 q u.1 * b0 u.2) -
        foxDerivation hB.2.1 ab W q (Fin.cons (α := fun _ => F) 1 q u.1)) with hS
  set S' := S ⊔ padicSeriesMaximalIdeal p h • (⊤ : Submodule (padicIntMvPowerSeries p h) (Fin (R + m) → padicIntMvPowerSeries p h)) with hS'
  have hK : {y : W | foxDerivation hB.2.1 ab W q y ∈ S'} = Set.univ := by
    refine th_gen hF hW hb0 _ ?_ ?_ ?_
    · have hl := isLocallyConstant_pi_fin fun i => isLocallyConstant_foxDerivation (ab := ab) hB.2.1 hB hab hV 1 i
      refine ⟨isOpen_iff_mem_nhds.mpr fun y hy => ?_⟩
      filter_upwards [hl.eventually_eq y] with y' hy' h'
      refine hy ?_
      have : foxDerivation hB.2.1 ab W q y - foxDerivation hB.2.1 ab W q y' ∈ S' := by
        refine Submodule.mem_sup_right ?_
        rw [← Finset.univ_sum_single (foxDerivation hB.2.1 ab W q y - foxDerivation hB.2.1 ab W q y')]
        refine Submodule.sum_mem _ fun i _ => ?_
        have h3 := Ideal.Quotient.eq.mp (congrFun hy' i).symm
        rw [pow_one] at h3
        rw [← mul_one ((foxDerivation hB.2.1 ab W q y - foxDerivation hB.2.1 ab W q y') i), ← smul_eq_mul, Pi.single_smul]
        exact Submodule.smul_mem_smul h3 Submodule.mem_top
      simpa using S'.add_mem this h'
    · show foxDerivation hB.2.1 ab W q 1 ∈ S'
      rw [D_V _ V.one_mem, paddedFoxDerivation_one]
      exact S'.zero_mem
    · intro y hy r
      obtain ⟨v, hv, i, e⟩ : ∃ v ∈ V, ∃ i : Fin (m + 1), (y : F) = v * Fin.cons (α := fun _ => F) 1 q i := by
        by_cases h : (y : F) ∈ V
        · exact ⟨y, h, 0, by simp⟩
        · obtain ⟨k, hk, -⟩ := hB.2.2.2 y y.2 h
          exact ⟨_, hk, k.succ, by simp⟩
      have hg : Fin.cons (α := fun _ => F) 1 q i ∈ W := by
        refine Fin.cases ?_ (fun k => ?_) i
        · exact W.one_mem
        · exact (hB.2.2.1 k).1
      have h4 : foxDerivation hB.2.1 ab W q (y * b0 r) = foxDerivation hB.2.1 ab W q y + th p (ab v) •
          (foxDerivation hB.2.1 ab W q (Fin.cons (α := fun _ => F) 1 q i * b0 r) -
            foxDerivation hB.2.1 ab W q (Fin.cons (α := fun _ => F) 1 q i)) := by
        rw [e, mul_assoc, D_crossed _ hB hab hv (W.mul_mem hg (b0 r).2), D_crossed _ hB hab hv hg, smul_sub]
        abel
      show foxDerivation hB.2.1 ab W q (y * b0 r) ∈ S'
      rw [h4]
      exact S'.add_mem hy (Submodule.mem_sup_left (S.smul_mem _ (Submodule.subset_span ⟨(i, r), rfl⟩)))
  have hy : ∀ y ∈ W, foxDerivation hB.2.1 ab W q y ∈ S' := fun y hy => (Set.eq_univ_iff_forall.mp hK ⟨y, hy⟩ :)
  refine top_le_iff.mp (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (th_jac h) ?_)
  intro v _
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← mul_one (v i), ← smul_eq_mul, Pi.single_smul]
  refine Submodule.smul_mem _ _ (Fin.addCases (fun r => ?_) (fun k => ?_) i)
  · exact foxDerivation_basis (ab := ab) (W := W) (q := q) hB.2.1 r ▸ hy _ (hB.1 (b r).2)
  · exact foxCrossedHom_q_eq_single_natAdd hB.2.1 hB hab k ▸ hy _ (hB.2.2.1 k).1
end
end AbsoluteGrothendieck.W72.Th
