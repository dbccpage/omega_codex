import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.ChangeOfCentres

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem shiftedConnection_add_be_ua_smul (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (hua : Y.ua a ∈ tateAlgebraEqualRadius Cp S.g r) (c : Cp)
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e r) r) :
    shiftedConnection N.B (c + S.be a) (Y.ua a • w) = Y.ua a • shiftedConnection N.B c w := by
  unfold shiftedConnection
  rw [N.B.nabla_leibniz r hrad _ hua w hw, Y.leafDeriv_unit a ha, map_add, smul_sub, smul_smul, smul_smul,
    add_mul, add_smul, mul_comm (Y.ua a) (MvPowerSeries.C c)]
  abel

theorem shiftedConnection_iterate_add_be_ua_smul (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (hua : Y.ua a ∈ tateAlgebraEqualRadius Cp S.g r) (c : Cp)
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e r) r) (k : ℕ) :
    (shiftedConnection N.B (c + S.be a))^[k] (Y.ua a • w) = Y.ua a • (shiftedConnection N.B c)^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      shiftedConnection_add_be_ua_smul N hrad ha hua c (shiftedConnection_iterate_mem_sections N hrad c hw k)]

theorem sectionGrowthLe_add_be_ua_smul (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (hua : Y.ua a ∈ tateAlgebraEqualRadius Cp S.g r) {c : Cp} {μ : ℝ}
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e r) r)
    (hs : sectionGrowthLe N r c μ w) :
    Y.ua a • w ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r (c + S.be a) μ (Y.ua a • w) := by
  have hr := pos_of_mem_admissibleNormRadii (Fact.out : p.Prime).pos hrad
  refine ⟨sec_smul_mem hua hw, fun s hst => ?_⟩
  obtain ⟨K, hK⟩ := hs s hst
  refine ⟨polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.ua a) * K, fun k => ?_⟩
  have hm := shiftedConnection_iterate_mem_sections N hrad c hw k
  show vectorGaussNorm r ((shiftedConnection N.B (c + S.be a))^[k] (Y.ua a • w)) ≤ _
  rw [shiftedConnection_iterate_add_be_ua_smul N hrad ha hua c hw k, mul_assoc]
  exact (vnorm_fsmul_le hr hua hm.1).trans
    (mul_le_mul_of_nonneg_left (hK k) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _))

theorem sum_filter_congrModDisc_eq_ua_smul (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    {μ : ℝ} (hμ : 0 ≤ μ) (Cs : Finset Cp) (hsep : ∀ c ∈ Cs, ∀ c' ∈ Cs, c ≠ c' → μ < ‖c - c'‖)
    {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (hua : Y.ua a ∈ tateAlgebraEqualRadius Cp S.g r)
    (P Q : Cp → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hP : ∀ c ∈ Cs, P c ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r c μ (P c))
    (hQ : ∀ c ∈ Cs, Q c ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r c μ (Q c))
    (hsum : ∑ c ∈ Cs, P c = Y.ua a • ∑ c ∈ Cs, Q c) (x0 : Cp) [DecidablePred (congrModDisc S μ · x0)] :
    ∑ c ∈ Cs.filter (congrModDisc S μ · x0), P c =
      Y.ua a • ∑ c ∈ Cs.filter (congrModDisc S μ · x0), Q c := by
  rw [Finset.smul_sum]
  refine class_transport N hrad hμ Cs hsep P hP (fun c => c + S.be a) (fun c hc c' hc' hne => ?_)
    (fun c => Y.ua a • Q c) (fun c hc => sectionGrowthLe_add_be_ua_smul N hrad ha hua (hQ c hc).1 (hQ c hc).2)
    (by rw [hsum, Finset.smul_sum]) _ _ (fun c _ c' _ hcl => ?_)
  · simpa [add_sub_add_right_eq_sub] using hsep c hc c' hc' hne
  · have hbe : S.be a ∈ leafClassLattice S := ⟨a, ha, rfl⟩
    have hcc : congrModDisc S μ c' c := ⟨S.be a, hbe, by
      rw [show c' - c - S.be a = -(c + S.be a - c') by ring, norm_neg]; exact hcl⟩
    exact ⟨fun h => congrModDisc_trans_of (congrModDisc_comm_of hcc) h,
      fun h => congrModDisc_trans_of hcc h⟩

theorem class_rho (N : leafBundle S L Y) (σ : N.H) {r : ℝ}
    (hrad : r ∈ admissibleNormRadii Cp p) {μ : ℝ} (hμ : 0 ≤ μ) (Cs : Finset Cp)
    (hsep : ∀ c ∈ Cs, ∀ c' ∈ Cs, c ≠ c' → μ < ‖c - c'‖)
    (P Q : Cp → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hP : ∀ c ∈ Cs, P c ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r c μ (P c))
    (hQ : ∀ c ∈ Cs, Q c ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r c μ (Q c))
    (hsum : ∑ c ∈ Cs, P c = N.B.ρ σ (∑ c ∈ Cs, Q c)) {x x' : Cp}
    (hxx : congrModDisc S μ (chiTwistedAction S σ x) x') [DecidablePred (congrModDisc S μ · x')]
    [DecidablePred (congrModDisc S μ · x)] :
    ∑ c ∈ Cs.filter (congrModDisc S μ · x'), P c =
      N.B.ρ σ (∑ c ∈ Cs.filter (congrModDisc S μ · x), Q c) := by
  rw [map_sum]
  refine class_transport N hrad hμ Cs hsep P hP (chiTwistedAction S σ) (fun c hc c' hc' hne => ?_)
    (fun c => N.B.ρ σ (Q c)) (fun c hc => vectorGrowthLe_rho N σ hrad (hQ c hc).1 (hQ c hc).2)
    (by rw [hsum, map_sum]) _ _ (fun c _ c' _ hcl => ?_)
  · rw [chiTwistedAction_sub_chiTwistedAction, norm_chiTwistedAction]; exact hsep c hc c' hc' hne
  · have hcc : congrModDisc S μ c' (chiTwistedAction S σ c) := ⟨0, zero_mem_leafClassLattice S, by
      rw [sub_zero, norm_sub_rev]; exact hcl⟩
    constructor
    · intro h
      rw [← near_dot_iff (σ : G)]
      exact congrModDisc_trans_of (congrModDisc_comm_of hcc) (congrModDisc_trans_of h (congrModDisc_comm_of hxx))
    · intro h
      exact congrModDisc_trans_of hcc (congrModDisc_trans_of (near_dot (σ : G) h) hxx)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
