import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageAction.Basic

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def recomposesToSection (N : leafBundle S L Y) (j n : ℕ) (v : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) : Prop :=
  (∀ x, v x ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) ∧ sectionFromDirectImage Y j v ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n)

theorem recomposesToSection_col (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) (l : Fin N.B.n × (Fin S.h → Fin (p ^ j))) :
    recomposesToSection N j n (fun y => regularRepMatrix Y j (N.B.e (Y.rho n)) y l) :=
  ⟨fun y => regMat_mem0 N hW j n hjn hr y l, phi_col_sec N hW j n hjn hr l (Y.rho_mem n) le_rfl⟩

theorem recomposesToSection_fix (N : leafBundle S L Y) (hW : W4Norm S) (j n n' : ℕ) (hjn : L.n0 + j ≤ n')
    (hr : Y.rho L.n0 ≤ Y.rk (n' - j)) {v : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp} (hv : recomposesToSection N j n v) :
    (regularRepMatrix Y j (N.B.e (Y.rho n'))).mulVec v = v := by
  refine directImageSection_injective hW j (fun x => ?_) hv.1 ?_
  · show ∑ z, regularRepMatrix Y j (N.B.e (Y.rho n')) x z * v z ∈ _
    exact Subring.sum_mem _ fun z _ => Subring.mul_mem _ (regMat_mem0 N hW j n' hjn hr x z) (hv.1 z)
  · rw [phi_regMat hW j _ (e_dec N hW j n' hjn hr), ← hv.2.2, Matrix.mulVec_mulVec,
      leafBundle_idempotent_mul_idempotent N (Y.rho_mem n') (Y.rho_mem n)]

theorem recomposesToSection_E0 (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) {v : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hv : recomposesToSection N j n v) : (directImageBaseIdempotent Y N j).mulVec v = v :=
  recomposesToSection_fix N hW j n _ (directImageBaseLevel_spec (Y := Y) j).1 (directImageBaseLevel_spec (Y := Y) j).2 hv

theorem recomposesToSection_mem (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) {v : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp} (hv : recomposesToSection N j n v) (x : Fin N.B.n × (Fin S.h → Fin (p ^ j))) :
    v x ∈ tateAlgebraEqualRadius Cp S.g (Y.rk (n - j)) := by
  obtain ⟨C, hC⟩ := isogenyComponents_exists hW j n hjn hr
  have h := congrFun (vectorComponents_phi hW j hv.1) x
  rw [← h]
  exact (hC _ (hv.2.1 x.1)).1 x.2

theorem actionRecompose_column_mem_decomposableSubring (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) (σ : N.H)
    (l : Fin N.B.n × (Fin S.h → Fin (p ^ j))) (i : Fin N.B.n) :
    actionRecompose N j σ (fun y => directImageBaseIdempotent Y N j y l) i ∈ decomposableSubring Y j := by
  obtain ⟨hm1, hm2⟩ := directImageBaseLevel_spec (Y := Y) j
  exact tate_mem hW j _ hm1 hm2 ((N.B.ρ_mem _ (Y.rho_mem _) σ _
    (phi_col_sec N hW j _ hm1 hm2 l (Y.rho_mem _) le_rfl)).1 i)

theorem directImageActionMatrix_mem_tateAlgebra (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) (σ : N.H)
    (x l : Fin N.B.n × (Fin S.h → Fin (p ^ j))) : directImageActionMatrix N j σ x l ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0) :=
  vectorComponents_mem hW j (actionRecompose_column_mem_decomposableSubring N hW j σ l) x

theorem directImageSection_directImageAction (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) (σ : N.H) {r : ℝ}
    (hr : r ∈ admissibleNormRadii Cp p) (w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) (hw : ∀ x, w x ∈ tateAlgebraEqualRadius Cp S.g r)
    (hE : (directImageBaseIdempotent Y N j).mulVec w = w) :
    sectionFromDirectImage Y j (directImageAction N j σ w) = N.B.ρ σ (sectionFromDirectImage Y j w) := by
  obtain ⟨hm1, hm2⟩ := directImageBaseLevel_spec (Y := Y) j
  have hR : min r (Y.rho (directImageBaseLevel Y j)) ∈ admissibleNormRadii Cp p := radii_min hr (Y.rho_mem _)
  have hL : sectionFromDirectImage Y j (directImageAction N j σ w) =
      ∑ l, subst (S.powerSeriesFamilyIterate L.pp j) (Y.act σ (w l)) • actionRecompose N j σ (fun y => directImageBaseIdempotent Y N j y l) := by
    rw [directImageAction_apply, mulVec_eq_sum_smul_columns, directImageSection_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [directImageSection_smul, show (fun x => directImageActionMatrix N j σ x l) =
      vectorComponents Y j (actionRecompose N j σ (fun y => directImageBaseIdempotent Y N j y l)) from rfl,
      directImageSection_vectorComponents hW j (actionRecompose_column_mem_decomposableSubring N hW j σ l)]
  have hRs : N.B.ρ σ (sectionFromDirectImage Y j w) =
      ∑ l, subst (S.powerSeriesFamilyIterate L.pp j) (Y.act σ (w l)) • actionRecompose N j σ (fun y => directImageBaseIdempotent Y N j y l) := by
    conv_lhs => rw [← hE, mulVec_eq_sum_smul_columns, directImageSection_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [directImageSection_smul]
    have hf : subst (S.powerSeriesFamilyIterate L.pp j) (w l) ∈ tateAlgebraEqualRadius Cp S.g (min r (Y.rho (directImageBaseLevel Y j))) :=
      mem_tateAlgebraEqualRadius_of_radius_le (radii_pos' hR).1 (min_le_left _ _) (subst_iterate_mem_tateAlgebraEqualRadius j hr (hw l))
    have hs : sectionFromDirectImage Y j (fun y => directImageBaseIdempotent Y N j y l) ∈
        idempotentBundleSections (N.B.e (min r (Y.rho (directImageBaseLevel Y j)))) (min r (Y.rho (directImageBaseLevel Y j))) :=
      phi_col_sec N hW j _ hm1 hm2 l hR (min_le_right _ _)
    rw [N.B.ρ_semi _ hR σ _ hf _ hs]
    show Y.act σ (subst (S.powerSeriesFamilyIterate L.pp j) (w l)) • N.B.ρ σ (sectionFromDirectImage Y j (fun y => directImageBaseIdempotent Y N j y l)) = _
    rw [act_subst_isogenyIterate]
    rfl
  rw [hL, hRs]

theorem recomposesToSection_rho (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (σ : N.H) {v : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hv : recomposesToSection N j n v) :
    recomposesToSection N j n (directImageAction N j σ v) ∧ sectionFromDirectImage Y j (directImageAction N j σ v) = N.B.ρ σ (sectionFromDirectImage Y j v) := by
  have h0 := radii_pos' (Y.rho_mem L.n0)
  have hphi := directImageSection_directImageAction N hW j σ (Y.rho_mem L.n0) v hv.1 (recomposesToSection_E0 N hW j n hv)
  refine ⟨⟨fun x => ?_, ?_⟩, hphi⟩
  · show ∑ z, directImageActionMatrix N j σ x z * Y.act σ (v z) ∈ _
    exact Subring.sum_mem _ fun z _ => Subring.mul_mem _ (directImageActionMatrix_mem_tateAlgebra N hW j σ x z)
      (act_tate_le Y σ h0.1 h0.2 (hv.1 z)).1
  · rw [hphi]
    exact N.B.ρ_mem _ (Y.rho_mem n) σ _ hv.2

theorem rho_col_lev (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) (σ : N.H) (l : Fin N.B.n × (Fin S.h → Fin (p ^ j))) :
    directImageAction N j σ (fun y => regularRepMatrix Y j (N.B.e (Y.rho n)) y l) =
        vectorComponents Y j (actionRecompose N j σ (fun y => regularRepMatrix Y j (N.B.e (Y.rho n)) y l)) ∧
      ∀ x, directImageAction N j σ (fun y => regularRepMatrix Y j (N.B.e (Y.rho n)) y l) x ∈
        tateAlgebraEqualRadius Cp S.g (Y.rk (n - j)) := by
  obtain ⟨hg, hphi⟩ := recomposesToSection_rho N hW j n σ (recomposesToSection_col N hW j n hjn hr l)
  refine ⟨?_, recomposesToSection_mem N hW j n hjn hr hg⟩
  rw [← vectorComponents_phi hW j hg.1, hphi]
  rfl

theorem rho_col (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (σ : N.H) (l : Fin N.B.n × (Fin S.h → Fin (p ^ j))) :
    directImageAction N j σ (fun y => directImageIdempotent Y N j r y l) =
        vectorComponents Y j (actionRecompose N j σ (fun y => directImageIdempotent Y N j r y l)) ∧
      ∀ x, directImageAction N j σ (fun y => directImageIdempotent Y N j r y l) x ∈
        tateAlgebraEqualRadius Cp S.g (Y.rk (directImageLevel Y j r - j)) := by
  obtain ⟨h1, -, -, h4⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  exact rho_col_lev N hW j _ h1 h4 σ l

theorem directImageConnection_levelFamily (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) {v : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hv : recomposesToSection N j n v) :
    recomposesToSection N j n (directImageConnection Y N j v) ∧
      sectionFromDirectImage Y j (directImageConnection Y N j v) =
        (MvPowerSeries.C (invScaledConstant Y j) : MvPowerSeries (Fin S.g) Cp) • N.B.na (sectionFromDirectImage Y j v) := by
  obtain ⟨hm1, hm2⟩ := directImageBaseLevel_spec (Y := Y) j
  have hphi : sectionFromDirectImage Y j (directImageConnection Y N j v) =
      (MvPowerSeries.C (invScaledConstant Y j) : MvPowerSeries (Fin S.g) Cp) • N.B.na (sectionFromDirectImage Y j v) :=
    directImageSection_connection_eq_recompose N hW j (Y.rho_mem L.n0) v hv.1 (recomposesToSection_E0 N hW j n hv)
  refine ⟨⟨fun x => ?_, ?_⟩, hphi⟩
  · rw [directImageConnection_apply]
    refine add_mem ?_ ?_
    · show ∑ z, directImageBaseIdempotent Y N j x z * vectorFieldDerivation Y.gc (v z) ∈ _
      exact Subring.sum_mem _ fun z _ => Subring.mul_mem _ (regMat_mem0 N hW j _ hm1 hm2 x z)
        (dprime_tate (Y.rho_mem L.n0) (hv.1 z))
    · show ∑ z, directImageConnectionMatrix Y N j x z * v z ∈ _
      exact Subring.sum_mem _ fun z _ => Subring.mul_mem _
        (vectorComponents_mem hW j (scaledConnectionRecompose_col_dec N hW j _ hm1 hm2 z) x) (hv.1 z)
  · rw [hphi]
    have h := N.B.connectionMem _ (Y.rho_mem n) _ hv.2
    refine ⟨fun i => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (h.1 i), ?_⟩
    rw [Matrix.mulVec_smul, h.2]

theorem recomposesToSection_one (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) {v : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hv : recomposesToSection N j n v) : directImageAction N j 1 v = v := by
  obtain ⟨hg, hphi⟩ := recomposesToSection_rho N hW j n 1 hv
  refine directImageSection_injective hW j hg.1 hv.1 ?_
  rw [hphi, N.B.ρ_one _ (Y.rho_mem n) _ hv.2]

theorem recomposesToSection_mul (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (σ τ : N.H) {v : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hv : recomposesToSection N j n v) :
    directImageAction N j (σ * τ) v = directImageAction N j σ (directImageAction N j τ v) := by
  obtain ⟨hg, hphi⟩ := recomposesToSection_rho N hW j n (σ * τ) hv
  obtain ⟨hgτ, hphiτ⟩ := recomposesToSection_rho N hW j n τ hv
  obtain ⟨hgστ, hphiστ⟩ := recomposesToSection_rho N hW j n σ hgτ
  refine directImageSection_injective hW j hg.1 hgστ.1 ?_
  rw [hphi, hphiστ, hphiτ, N.B.ρ_mul _ (Y.rho_mem n) σ τ _ hv.2]

theorem directImageAction_connection_of_levelFamily (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (σ : N.H) {v : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hv : recomposesToSection N j n v) :
    directImageAction N j σ (directImageConnection Y N j v) =
      (MvPowerSeries.C (connectionTwistFactor S Y.cs σ) : MvPowerSeries (Fin S.g) Cp) • directImageConnection Y N j (directImageAction N j σ v) := by
  obtain ⟨hna, hphina⟩ := directImageConnection_levelFamily N hW j n hv
  obtain ⟨hrna, hphirna⟩ := recomposesToSection_rho N hW j n σ hna
  obtain ⟨hr, hphir⟩ := recomposesToSection_rho N hW j n σ hv
  obtain ⟨hnar, hphinar⟩ := directImageConnection_levelFamily N hW j n hr
  refine directImageSection_injective hW j hrna.1 (fun x => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (hnar.1 x)) ?_
  have hsec := N.B.connectionMem _ (Y.rho_mem n) _ hv.2
  rw [hphirna, hphina, N.B.ρ_semi _ (Y.rho_mem n) σ _ (MvPowerSeries.isRestricted_C _ _) _ hsec,
    N.B.rho_nabla _ (Y.rho_mem n) σ _ hv.2, N.v_eq σ, directImageSection_smul, subst_isogenyIterate_C, hphinar, hphir]
  show Y.act σ (MvPowerSeries.C (invScaledConstant Y j)) • _ = _
  rw [powerSeries_act_C, smul_smul, smul_smul, ← map_mul, ← map_mul, cst_act]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
