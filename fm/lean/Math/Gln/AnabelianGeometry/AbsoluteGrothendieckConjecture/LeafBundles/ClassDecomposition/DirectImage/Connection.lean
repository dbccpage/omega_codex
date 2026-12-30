import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImage.ConnectionAlgebra

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem radii_min {a b : ℝ} (ha : a ∈ admissibleNormRadii Cp p) (hb : b ∈ admissibleNormRadii Cp p) :
    min a b ∈ admissibleNormRadii Cp p := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact ha
  · rw [min_eq_right h]; exact hb

theorem dprime_tate {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) {f : MvPowerSeries (Fin S.g) Cp}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) : vectorFieldDerivation Y.gc f ∈ tateAlgebraEqualRadius Cp S.g r :=
  ((star_thm (S := S) (L := L) (Y := Y) (seriesActionHom Y) (fun _ _ => rfl)).2.2.2.2.2.2 r hr f hf).1

theorem phi_col (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) (l : Fin N.B.n × (Fin S.h → Fin (p ^ j))) :
    sectionFromDirectImage Y j (fun y => regularRepMatrix Y j (N.B.e (Y.rho n)) y l) =
      fun i => N.B.e (Y.rho n) i l.1 * Y.ua (latticeModPowRep S.h j l.2) := by
  funext i
  rw [directImageSection_apply]
  exact ((isogenyComponents_spec hW j (Subring.mul_mem _ (e_dec N hW j n hjn hr i l.1)
    (ua_mem_decomposableSubring (Y := Y) j l.2))).2).symm

theorem phi_col_sec (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) (l : Fin N.B.n × (Fin S.h → Fin (p ^ j))) {R : ℝ}
    (hR : R ∈ admissibleNormRadii Cp p) (hRn : R ≤ Y.rho n) :
    sectionFromDirectImage Y j (fun y => regularRepMatrix Y j (N.B.e (Y.rho n)) y l) ∈ idempotentBundleSections (N.B.e R) R := by
  rw [phi_col N hW j n hjn hr l]
  refine ⟨fun i => Subring.mul_mem _ (mem_tateAlgebraEqualRadius_of_radius_le (radii_pos' hR).1 hRn (N.B.e_mem _ (Y.rho_mem n) i l.1))
    (ua_mem_tateAlgebraEqualRadius hR (natCast_vector_mem_lat_zero (S := S) _)), ?_⟩
  funext i
  have h := congrFun (congrFun (leafBundle_idempotent_mul_idempotent N hR (Y.rho_mem n)) i) l.1
  rw [Matrix.mul_apply] at h
  simp only [Matrix.mulVec, dotProduct]
  rw [← h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem scaledConnectionRecompose_col_sec (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) (l : Fin N.B.n × (Fin S.h → Fin (p ^ j))) :
    scaledConnectionRecompose Y N j (fun y => regularRepMatrix Y j (N.B.e (Y.rho n)) y l) ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) := by
  have h := N.B.connectionMem _ (Y.rho_mem n) _ (phi_col_sec N hW j n hjn hr l (Y.rho_mem n) le_rfl)
  refine ⟨fun i => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (h.1 i), ?_⟩
  show (N.B.e (Y.rho n)).mulVec ((MvPowerSeries.C (invScaledConstant Y j) : MvPowerSeries (Fin S.g) Cp) • _) = _
  rw [Matrix.mulVec_smul, h.2]
  rfl

theorem scaledConnectionRecompose_col_dec (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) (l : Fin N.B.n × (Fin S.h → Fin (p ^ j))) (i : Fin N.B.n) :
    scaledConnectionRecompose Y N j (fun y => regularRepMatrix Y j (N.B.e (Y.rho n)) y l) i ∈ decomposableSubring Y j :=
  tate_mem hW j n hjn hr ((scaledConnectionRecompose_col_sec N hW j n hjn hr l).1 i)

variable (Y) in
def directImageBaseIdempotent (N : leafBundle S L Y) (j : ℕ) :
    Matrix (Fin N.B.n × (Fin S.h → Fin (p ^ j))) (Fin N.B.n × (Fin S.h → Fin (p ^ j))) (MvPowerSeries (Fin S.g) Cp) :=
  regularRepMatrix Y j (N.B.e (Y.rho (directImageBaseLevel Y j)))

variable (Y) in
def directImageConnectionMatrix (N : leafBundle S L Y) (j : ℕ) :
    Matrix (Fin N.B.n × (Fin S.h → Fin (p ^ j))) (Fin N.B.n × (Fin S.h → Fin (p ^ j))) (MvPowerSeries (Fin S.g) Cp) :=
  fun x l => vectorComponents Y j (scaledConnectionRecompose Y N j (fun y => directImageBaseIdempotent Y N j y l)) x

variable (Y) in
def directImageConnection (N : leafBundle S L Y) (j : ℕ) :
    (Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) →+
      (Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) where
  toFun w := (directImageBaseIdempotent Y N j).mulVec (fun x => vectorFieldDerivation Y.gc (w x)) + (directImageConnectionMatrix Y N j).mulVec w
  map_zero' := by
    have : (fun x : Fin N.B.n × (Fin S.h → Fin (p ^ j)) =>
        vectorFieldDerivation Y.gc ((0 : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) x)) = 0 := by
      funext x; simp
    rw [this, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  map_add' v w := by
    have : (fun x => vectorFieldDerivation Y.gc ((v + w) x)) =
        (fun x => vectorFieldDerivation Y.gc (v x)) + (fun x => vectorFieldDerivation Y.gc (w x)) := by
      funext x; simp
    rw [this, Matrix.mulVec_add, Matrix.mulVec_add]
    abel

theorem directImageConnection_apply (N : leafBundle S L Y) (j : ℕ)
    (w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    directImageConnection Y N j w = (directImageBaseIdempotent Y N j).mulVec (fun x => vectorFieldDerivation Y.gc (w x)) + (directImageConnectionMatrix Y N j).mulVec w :=
  rfl

theorem directImageConnection_smul (N : leafBundle S L Y) (j : ℕ) (f : MvPowerSeries (Fin S.g) Cp)
    (v : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    directImageConnection Y N j (f • v) = vectorFieldDerivation Y.gc f • (directImageBaseIdempotent Y N j).mulVec v + f • directImageConnection Y N j v := by
  rw [directImageConnection_apply, directImageConnection_apply]
  have : (fun x => vectorFieldDerivation Y.gc ((f • v) x)) = vectorFieldDerivation Y.gc f • v + f • fun x => vectorFieldDerivation Y.gc (v x) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Derivation.leibniz]
    ring
  rw [this, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add]
  abel

theorem directImageSection_connection_eq_recompose (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (v : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) (hv : ∀ x, v x ∈ tateAlgebraEqualRadius Cp S.g r)
    (hE : (directImageBaseIdempotent Y N j).mulVec v = v) :
    sectionFromDirectImage Y j (directImageConnection Y N j v) = scaledConnectionRecompose Y N j v := by
  obtain ⟨hm1, hm2⟩ := directImageBaseLevel_spec (Y := Y) j
  set m0 := directImageBaseLevel Y j
  set R := min r (Y.rho m0) with hRdef
  have hR : R ∈ admissibleNormRadii Cp p := radii_min hr (Y.rho_mem _)
  have hgdec : ∀ l i, scaledConnectionRecompose Y N j (fun y => directImageBaseIdempotent Y N j y l) i ∈ decomposableSubring Y j :=
    fun l i => scaledConnectionRecompose_col_dec N hW j m0 hm1 hm2 l i
  have hL : sectionFromDirectImage Y j (directImageConnection Y N j v) =
      ∑ l, (subst (S.powerSeriesFamilyIterate L.pp j) (vectorFieldDerivation Y.gc (v l)) • sectionFromDirectImage Y j (fun y => directImageBaseIdempotent Y N j y l) +
        subst (S.powerSeriesFamilyIterate L.pp j) (v l) • scaledConnectionRecompose Y N j (fun y => directImageBaseIdempotent Y N j y l)) := by
    rw [directImageConnection_apply, mulVec_eq_sum_smul_columns, mulVec_eq_sum_smul_columns, directImageSection_add₂, directImageSection_sum,
      directImageSection_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [directImageSection_smul, directImageSection_smul]
    congr 2
    exact directImageSection_vectorComponents hW j (hgdec l)
  have hRs : scaledConnectionRecompose Y N j v =
      ∑ l, (subst (S.powerSeriesFamilyIterate L.pp j) (vectorFieldDerivation Y.gc (v l)) • sectionFromDirectImage Y j (fun y => directImageBaseIdempotent Y N j y l) +
        subst (S.powerSeriesFamilyIterate L.pp j) (v l) • scaledConnectionRecompose Y N j (fun y => directImageBaseIdempotent Y N j y l)) := by
    conv_lhs => rw [← hE, mulVec_eq_sum_smul_columns, scaledConnectionRecompose_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine scaledConnectionRecompose_leib N j hR (v l) ?_ _ ?_
    · exact mem_tateAlgebraEqualRadius_of_radius_le (radii_pos' hR).1 (min_le_left _ _) (subst_iterate_mem_tateAlgebraEqualRadius j hr (hv l))
    · exact phi_col_sec N hW j m0 hm1 hm2 l hR (min_le_right _ _)
  rw [hL, hRs]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
