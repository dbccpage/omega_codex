import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageAction.LevelFamilies

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem sec_cols (N : leafBundle S L Y) (j : ℕ) {r : ℝ} {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hw : w ∈ directImageSections N j r) : ∑ l, w l • (fun y => directImageIdempotent Y N j r y l) = w :=
  (mulVec_eq_sum_smul_columns (directImageIdempotent Y N j r) w).symm.trans hw.2

theorem recomposesToSection_directImageIdempotent_column (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (l : Fin N.B.n × (Fin S.h → Fin (p ^ j))) :
    recomposesToSection N j (directImageLevel Y j r) (fun y => directImageIdempotent Y N j r y l) := by
  obtain ⟨h1, -, -, h4⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  exact recomposesToSection_col N hW j _ h1 h4 l

theorem directImageConnection_sum_smul (N : leafBundle S L Y) (j : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin S.g) Cp) (c : ι → Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp)
    (hc : ∀ l, (directImageBaseIdempotent Y N j).mulVec (c l) = c l) :
    directImageConnection Y N j (∑ l ∈ s, f l • c l) =
      ∑ l ∈ s, (vectorFieldDerivation Y.gc (f l) • c l + f l • directImageConnection Y N j (c l)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [directImageConnection_smul, hc l]

theorem rho_sec_eq (N : leafBundle S L Y) (j : ℕ) (σ : N.H) {r : ℝ} {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hw : w ∈ directImageSections N j r) :
    directImageAction N j σ w = ∑ l, Y.act σ (w l) • directImageAction N j σ (fun y => directImageIdempotent Y N j r y l) := by
  conv_lhs => rw [← sec_cols N j hw]
  exact rho_cols N j σ _ _ _

theorem phi_rho_sec (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (σ : N.H) {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ directImageSections N j r) :
    sectionFromDirectImage Y j (directImageAction N j σ w) = N.B.ρ σ (sectionFromDirectImage Y j w) :=
  directImageSection_directImageAction N hW j σ hr w hw.1 (directImageBaseIdempotent_fix N hW j hr hw.2)

theorem directImageAction_sec (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (σ : N.H) {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ directImageSections N j r) : directImageAction N j σ w ∈ directImageSections N j r := by
  obtain ⟨h1, h2, -, h4⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  have hr0 := radii_pos' hr
  rw [rho_sec_eq N j σ hw]
  refine ⟨fun x => ?_, ?_⟩
  · rw [Finset.sum_apply]
    refine Subring.sum_mem _ fun l _ => ?_
    exact Subring.mul_mem _ (act_tate_le Y σ hr0.1 hr0.2 (hw.1 l)).1
      (mem_tateAlgebraEqualRadius_of_radius_le hr0.1 h2 ((rho_col N hW j hr σ l).2 x))
  · rw [mulVec_finset_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mulVec_smul]
    congr 1
    exact recomposesToSection_fix N hW j _ _ h1 h4 (recomposesToSection_rho N hW j _ σ (recomposesToSection_directImageIdempotent_column N hW j hr l)).1

theorem directImageAction_one (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ directImageSections N j r) : directImageAction N j 1 w = w := by
  rw [rho_sec_eq N j 1 hw]
  conv_rhs => rw [← sec_cols N j hw]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [recomposesToSection_one N hW j _ (recomposesToSection_directImageIdempotent_column N hW j hr l)]
  congr 1
  exact powerSeries_act_one Y (w l)

theorem directImageAction_mul (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (σ τ : N.H) {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ directImageSections N j r) :
    directImageAction N j (σ * τ) w = directImageAction N j σ (directImageAction N j τ w) := by
  rw [rho_sec_eq N j (σ * τ) hw, rho_sec_eq N j τ hw, rho_cols]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [recomposesToSection_mul N hW j _ σ τ (recomposesToSection_directImageIdempotent_column N hW j hr l)]
  congr 1
  exact (powerSeries_act_act Y σ τ (w l)).symm

theorem directImageAction_directImageConnection (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (σ : N.H) {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ directImageSections N j r) :
    directImageAction N j σ (directImageConnection Y N j w) =
      (MvPowerSeries.C (connectionTwistFactor S Y.cs σ) : MvPowerSeries (Fin S.g) Cp) • directImageConnection Y N j (directImageAction N j σ w) := by
  have hg := recomposesToSection_directImageIdempotent_column N hW j hr
  have hE0 : ∀ l, (directImageBaseIdempotent Y N j).mulVec (fun y => directImageIdempotent Y N j r y l) = fun y => directImageIdempotent Y N j r y l :=
    fun l => recomposesToSection_E0 N hW j _ (hg l)
  have hE0' : ∀ l, (directImageBaseIdempotent Y N j).mulVec (directImageAction N j σ (fun y => directImageIdempotent Y N j r y l)) =
      directImageAction N j σ (fun y => directImageIdempotent Y N j r y l) :=
    fun l => recomposesToSection_E0 N hW j _ (recomposesToSection_rho N hW j _ σ (hg l)).1
  conv_lhs => rw [← sec_cols N j hw, directImageConnection_sum_smul N j _ _ _ hE0, map_sum]
  rw [rho_sec_eq N j σ hw, directImageConnection_sum_smul N j _ _ _ hE0', Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_add, directImageAction_semi, directImageAction_semi, directImageAction_connection_of_levelFamily N hW j _ σ (hg l), act_dprime,
    smul_add, mul_smul, smul_comm (MvPowerSeries.C (connectionTwistFactor S Y.cs σ) : MvPowerSeries (Fin S.g) Cp)
      (Y.act σ (w l))]

theorem rhoAlg_thm (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) : directImageActionAlgebraic N j :=
  fun _ hr => ⟨fun σ _ hw => phi_rho_sec N hW j hr σ hw, fun σ _ hw => directImageAction_sec N hW j hr σ hw,
    fun _ hw => directImageAction_one N hW j hr hw, fun σ τ _ hw => directImageAction_mul N hW j hr σ τ hw,
    fun σ f _ w _ => directImageAction_semi N j σ f w, fun σ _ hw => directImageAction_directImageConnection N hW j hr σ hw⟩

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
