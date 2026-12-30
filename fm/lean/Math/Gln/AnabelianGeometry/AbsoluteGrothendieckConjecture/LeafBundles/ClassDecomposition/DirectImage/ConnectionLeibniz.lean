import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImage.Connection

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem directImageBaseIdempotent_mul_E (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) :
    directImageBaseIdempotent Y N j * directImageIdempotent Y N j r = directImageIdempotent Y N j r := by
  obtain ⟨hm1, hm2⟩ := directImageBaseLevel_spec (Y := Y) j
  obtain ⟨h1, -, -, h4⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  exact regMat_e_mul N hW j _ _ hm1 hm2 h1 h4

theorem directImageBaseIdempotent_fix (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hw : (directImageIdempotent Y N j r).mulVec w = w) : (directImageBaseIdempotent Y N j).mulVec w = w := by
  rw [← hw, Matrix.mulVec_mulVec, directImageBaseIdempotent_mul_E N hW j hr]

theorem mulVec_column_eq_of_mul_eq {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] {A B : Matrix ι ι R} (h : A * B = B)
    (l : ι) : A.mulVec (fun y => B y l) = fun y => B y l := by
  funext x
  have := congrFun (congrFun h x) l
  rw [Matrix.mul_apply] at this
  exact this

theorem mulVec_finset_sum {ι κ : Type*} [Fintype ι] {R : Type*} [CommRing R] (A : Matrix ι ι R)
    (s : Finset κ) (v : κ → ι → R) : A.mulVec (∑ l ∈ s, v l) = ∑ l ∈ s, A.mulVec (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]

theorem regMat_mem0 (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) (x y : Fin N.B.n × (Fin S.h → Fin (p ^ j))) :
    regularRepMatrix Y j (N.B.e (Y.rho n)) x y ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0) :=
  mem_tateAlgebraEqualRadius_of_radius_le (radii_pos' (Y.rho_mem _)).1 hr (regMat_e_mem N hW j n hjn hr x y)

theorem vectorComponents_g_col_mem (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) (l x : Fin N.B.n × (Fin S.h → Fin (p ^ j))) :
    vectorComponents Y j (scaledConnectionRecompose Y N j (fun y => regularRepMatrix Y j (N.B.e (Y.rho n)) y l)) x ∈
      tateAlgebraEqualRadius Cp S.g (Y.rk (n - j)) := by
  obtain ⟨C, hC⟩ := isogenyComponents_exists hW j n hjn hr
  exact (hC _ ((scaledConnectionRecompose_col_sec N hW j n hjn hr l).1 x.1)).1 x.2

theorem directImageConnection_col (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (l : Fin N.B.n × (Fin S.h → Fin (p ^ j))) :
    directImageConnection Y N j (fun y => directImageIdempotent Y N j r y l) =
      vectorComponents Y j (scaledConnectionRecompose Y N j (fun y => directImageIdempotent Y N j r y l)) := by
  obtain ⟨hm1, hm2⟩ := directImageBaseLevel_spec (Y := Y) j
  obtain ⟨h1, -, -, h4⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  set n := directImageLevel Y j r
  have ht := Y.rk_mem (n - j)
  have hc : ∀ y, directImageIdempotent Y N j r y l ∈ tateAlgebraEqualRadius Cp S.g (Y.rk (n - j)) := fun y =>
    regMat_e_mem N hW j n h1 h4 y l
  have h0 : 0 < Y.rho L.n0 := (radii_pos' (Y.rho_mem _)).1
  have hphi := directImageSection_connection_eq_recompose N hW j ht _ hc (mulVec_column_eq_of_mul_eq (directImageBaseIdempotent_mul_E N hW j hr) l)
  refine directImageSection_injective hW j (fun x => ?_) (vectorComponents_mem hW j (scaledConnectionRecompose_col_dec N hW j n h1 h4 l) ) ?_
  · rw [directImageConnection_apply]
    refine add_mem (Subring.sum_mem _ fun y _ => Subring.mul_mem _ ?_ ?_)
      (Subring.sum_mem _ fun y _ => Subring.mul_mem _ ?_ ?_)
    · exact regMat_mem0 N hW j _ hm1 hm2 x y
    · exact mem_tateAlgebraEqualRadius_of_radius_le h0 h4 (dprime_tate ht (hc y))
    · exact vectorComponents_mem hW j (scaledConnectionRecompose_col_dec N hW j _ hm1 hm2 y) x
    · exact mem_tateAlgebraEqualRadius_of_radius_le h0 h4 (hc y)
  · rw [hphi]
    exact (directImageSection_vectorComponents hW j (scaledConnectionRecompose_col_dec N hW j n h1 h4 l)).symm

theorem directImageConnection_sec_eq (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hw : (directImageIdempotent Y N j r).mulVec w = w) :
    directImageConnection Y N j w = ∑ l, (vectorFieldDerivation Y.gc (w l) • (fun y => directImageIdempotent Y N j r y l) +
      w l • vectorComponents Y j (scaledConnectionRecompose Y N j (fun y => directImageIdempotent Y N j r y l))) := by
  conv_lhs => rw [← hw, mulVec_eq_sum_smul_columns, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [directImageConnection_smul, mulVec_column_eq_of_mul_eq (directImageBaseIdempotent_mul_E N hW j hr) l, directImageConnection_col N hW j hr l]

theorem directImageConnection_mem (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hwm : ∀ x, w x ∈ tateAlgebraEqualRadius Cp S.g r) (hw : (directImageIdempotent Y N j r).mulVec w = w) :
    (∀ x, directImageConnection Y N j w x ∈ tateAlgebraEqualRadius Cp S.g r) ∧
      (directImageIdempotent Y N j r).mulVec (directImageConnection Y N j w) = directImageConnection Y N j w := by
  obtain ⟨h1, h2, -, h4⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  set n := directImageLevel Y j r
  have hr0 : 0 < r := (radii_pos' hr).1
  have h0 : 0 < Y.rho L.n0 := (radii_pos' (Y.rho_mem _)).1
  have hgsec := fun l => scaledConnectionRecompose_col_sec N hW j n h1 h4 l
  rw [directImageConnection_sec_eq N hW j hr hw]
  refine ⟨fun x => ?_, ?_⟩
  · rw [Finset.sum_apply]
    refine Subring.sum_mem _ fun l _ => add_mem (Subring.mul_mem _ (dprime_tate hr (hwm l)) ?_)
      (Subring.mul_mem _ (hwm l) ?_)
    · exact mem_tateAlgebraEqualRadius_of_radius_le hr0 h2 (regMat_e_mem N hW j n h1 h4 x l)
    · exact mem_tateAlgebraEqualRadius_of_radius_le hr0 h2 (vectorComponents_g_col_mem N hW j n h1 h4 l x)
  · rw [mulVec_finset_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      mulVec_column_eq_of_mul_eq (directImageIdempotent_mul N hW j hr hr) l]
    congr 2
    refine directImageSection_injective hW j (fun x => ?_) (vectorComponents_mem hW j (scaledConnectionRecompose_col_dec N hW j n h1 h4 l)) ?_
    · exact Subring.sum_mem _ fun y _ => Subring.mul_mem _ (regMat_mem0 N hW j n h1 h4 x y)
        (vectorComponents_mem hW j (scaledConnectionRecompose_col_dec N hW j n h1 h4 l) y)
    · show sectionFromDirectImage Y j ((regularRepMatrix Y j (N.B.e (Y.rho n))).mulVec _) = _
      rw [phi_regMat hW j _ (e_dec N hW j n h1 h4)]
      have hpp : sectionFromDirectImage Y j (vectorComponents Y j (scaledConnectionRecompose Y N j fun y => directImageIdempotent Y N j r y l)) =
          scaledConnectionRecompose Y N j (fun y => regularRepMatrix Y j (N.B.e (Y.rho n)) y l) :=
        directImageSection_vectorComponents hW j (scaledConnectionRecompose_col_dec N hW j n h1 h4 l)
      rw [hpp]
      exact (hgsec l).2

theorem directImageConnection_leib (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (f : MvPowerSeries (Fin S.g) Cp)
    {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hw : (directImageIdempotent Y N j r).mulVec w = w) :
    directImageConnection Y N j (f • w) = vectorFieldDerivation Y.gc f • w + f • directImageConnection Y N j w := by
  rw [directImageConnection_smul, directImageBaseIdempotent_fix N hW j hr hw]

theorem directImageSection_directImageConnection (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hwm : ∀ x, w x ∈ tateAlgebraEqualRadius Cp S.g r) (hw : (directImageIdempotent Y N j r).mulVec w = w) :
    sectionFromDirectImage Y j (directImageConnection Y N j w) =
      (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) • N.B.na (sectionFromDirectImage Y j w) :=
  directImageSection_connection_eq_recompose N hW j hr w hwm (directImageBaseIdempotent_fix N hW j hr hw)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
