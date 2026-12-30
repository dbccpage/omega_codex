import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.ConnectionBound.RestrictedConnection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LocalNormalForm.Idempotent

namespace AbsoluteGrothendieck.SenModuleBundle.Bd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenModuleBundle.IdempotentImage AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
  MvPowerSeries Finset

noncomputable section

open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

section Vnorm

variable {g : ℕ} {r : ℝ} (hr0 : 0 < r)
include hr0

theorem vectorGaussNorm_nonneg₅ {n : ℕ} (w : Fin n → MvPowerSeries (Fin g) Cp) : 0 ≤ vectorGaussNorm r w :=
  Real.iSup_nonneg fun _ => polyradiusGaussNorm_nonneg _ _

theorem polyradiusGaussNorm_le_vectorGaussNorm₄ {n : ℕ} (w : Fin n → MvPowerSeries (Fin g) Cp) (i : Fin n) :
    polyradiusGaussNorm (fun _ : Fin g => r) (w i) ≤ vectorGaussNorm r w :=
  le_ciSup (f := fun i => polyradiusGaussNorm (fun _ : Fin g => r) (w i)) (Set.finite_range _).bddAbove i

theorem vnorm_add {n : ℕ} {a b : Fin n → MvPowerSeries (Fin g) Cp}
    (ha : ∀ i, a i ∈ tateAlgebraEqualRadius Cp g r) (hb : ∀ i, b i ∈ tateAlgebraEqualRadius Cp g r) :
    vectorGaussNorm r (a + b) ≤ max (vectorGaussNorm r a) (vectorGaussNorm r b) := by
  refine Real.iSup_le (fun i => ?_) (le_max_of_le_left (vectorGaussNorm_nonneg₅ hr0 a))
  show polyradiusGaussNorm (fun _ : Fin g => r) (a i + b i) ≤ _
  exact ((tateGaussNormBasic_thm (C' := Cp) (g := g) (fun _ => r) (fun _ => hr0)).2.1 _ (ha i) _ (hb i)).trans
    (max_le_max (polyradiusGaussNorm_le_vectorGaussNorm₄ hr0 a i) (polyradiusGaussNorm_le_vectorGaussNorm₄ hr0 b i))

theorem vectorGaussNorm_smul_le {n : ℕ} {f : MvPowerSeries (Fin g) Cp} (hf : f ∈ tateAlgebraEqualRadius Cp g r)
    {w : Fin n → MvPowerSeries (Fin g) Cp} (hw : ∀ i, w i ∈ tateAlgebraEqualRadius Cp g r) :
    vectorGaussNorm r (f • w) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f * vectorGaussNorm r w := by
  refine Real.iSup_le (fun i => ?_) (mul_nonneg (polyradiusGaussNorm_nonneg _ _) (vectorGaussNorm_nonneg₅ hr0 w))
  show polyradiusGaussNorm (fun _ : Fin g => r) (f * w i) ≤ _
  rw [tateGaussNormMul_thm (C' := Cp) (g := g) (fun _ => r) (fun _ => hr0) f hf (w i) (hw i)]
  exact mul_le_mul_of_nonneg_left (polyradiusGaussNorm_le_vectorGaussNorm₄ hr0 w i) (polyradiusGaussNorm_nonneg _ _)

end Vnorm

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L} (D : senModuleData S L Y)

def connectionBoundLambdaZero : ℝ := max (connectionBoundLambdaOne D) (‖Y.cs‖ * (p : ℝ) ^ ((1 : ℝ) / 2))

theorem connectionBoundLambdaZero_pos : 0 < connectionBoundLambdaZero D := lt_of_lt_of_le (connectionBoundLambdaOne_pos D) (le_max_left _ _)

section Fix

variable (C C' : Matrix (Fin D.R) (Fin D.R) S.PS)

theorem senMatrices_mem_tate
    (hC : ∀ r ∈ admissibleNormRadii Cp p, ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r ∧ C' i j ∈ tateAlgebraEqualRadius Cp S.g r) :
    ∀ r ∈ admissibleNormRadii Cp p, ∀ i j, D.T i j ∈ tateAlgebraEqualRadius Cp S.g r ∧ C i j ∈ tateAlgebraEqualRadius Cp S.g r ∧
      C' i j ∈ tateAlgebraEqualRadius Cp S.g r :=
  fun r hr i j => ⟨D.T_mem r hr i j, (hC r hr i j).1, (hC r hr i j).2⟩

theorem iter_sec
    (hC : ∀ r ∈ admissibleNormRadii Cp p, ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r ∧ C' i j ∈ tateAlgebraEqualRadius Cp S.g r)
    (hI : senQuadraticRelation Y.sF D.T C) (hII : senDerivativeRelation Y.sF (⇑Y.ds) D.T C C') {r : ℝ}
    (hr : r ∈ admissibleNormRadii Cp p) {w : Fin (D.R + D.R) → S.PS} (hw : w ∈ idempotentBundleSections (senBlockIdempotent Y.sF D.T C) r)
    (k : ℕ) : (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[k] w ∈ idempotentBundleSections (senBlockIdempotent Y.sF D.T C) r := by
  induction k with
  | zero => exact hw
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact connectionPreservesSections_holds Y D.R D.T C C' (senMatrices_mem_tate D C C' hC) hI hII r hr _ ih

theorem vectorGaussNorm_senBlockConnection_iterate_le (hW : W4Norm S)
    (hC : ∀ r ∈ admissibleNormRadii Cp p, ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r ∧ C' i j ∈ tateAlgebraEqualRadius Cp S.g r)
    (hI : senQuadraticRelation Y.sF D.T C) (hII : senDerivativeRelation Y.sF (⇑Y.ds) D.T C C')
    {v : Fin (D.R + D.R) → S.PS} (hv : ∀ r ∈ admissibleNormRadii Cp p, v ∈ idempotentBundleSections (senBlockIdempotent Y.sF D.T C) r)
    {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ,
      vectorGaussNorm r ((senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[m] v) ≤ K * connectionBoundLambdaOne D ^ m := by
  obtain ⟨n, hrk, hn1⟩ :=
    ((Y.rk_tend.eventually (lt_mem_nhds hr.2.1)).and (Filter.eventually_ge_atTop D.n1)).exists
  have hn : L.n0 ≤ n := D.n1_le.trans hn1
  set u : ℕ → Fin (D.R + D.R) → S.PS := fun m => (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[m] v with hu
  have hus : ∀ m, ∀ r' ∈ admissibleNormRadii Cp p, u m ∈ idempotentBundleSections (senBlockIdempotent Y.sF D.T C) r' :=
    fun m r' hr' => iter_sec D C C' hC hI hII hr' (hv r' hr') m
  have hsF := sF_ne_zero Y
  have hurho : ∀ m i, u m i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := fun m => (hus m _ (Y.rho_mem n)).1
  have hs : ∀ m, Y.sF • lastHalfCoords (u m) = (1 - D.T) *ᵥ firstHalfCoords (u m) :=
    fun m => (senBlockIdempotent_mulVec_eq_self_iff (u m) hsF hI).1 (hus m _ (Y.rho_mem n)).2
  have htop : ∀ m i, firstHalfCoords (u (m + 1)) i = Y.ds (firstHalfCoords (u m) i) - lastHalfCoords (u m) i := by
    intro m i
    have h := (senBlockConnection_fixed_and_firstHalf Y.ds hsF Y.leafDeriv_leafCoord hI hII (hus m _ (Y.rho_mem n)).2).2
    have h2 : u (m + 1) = senBlockConnection (⇑Y.ds) Y.sF D.T C C' (u m) := by
      simp only [hu]; exact Function.iterate_succ_apply' _ _ _
    rw [h2, h]
    rfl
  set M0 := firstHalfSupNorm D n (u 0) with hyp209
  have hM0 : 0 ≤ M0 := firstHalfSupNorm_nonneg D n (u 0)
  have hla1 := (connectionBoundLambdaOne_pos D).le
  have hM : ∀ m, firstHalfSupNorm D n (u m) ≤ connectionBoundLambdaOne D ^ m * M0 := by
    intro m
    induction m with
    | zero => simp [hyp209]
    | succ m ih =>
      refine (Real.iSup_le (fun i => ?_) (mul_nonneg hla1 (firstHalfSupNorm_nonneg D n (u m)))).trans
        (le_of_le_of_eq (mul_le_mul_of_nonneg_left ih hla1) (by ring))
      rw [htop m i]
      exact snorm_ds_firstHalfCoords_sub_lastHalfCoords_le D hW hn1 (hurho m) (hs m) i
  set K := max 1 (connectionBoundBeta D) * M0 with hKdef
  have hK : 0 ≤ K := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hM0
  have hent : ∀ m i, S.snorm (Y.jt n (u m i)) ≤ K * connectionBoundLambdaOne D ^ m := by
    intro m i
    have hpm := pow_nonneg hla1 m
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · calc S.snorm (Y.jt n (u m (Fin.castAdd D.R i)))
          ≤ firstHalfSupNorm D n (u m) := snorm_le_firstHalfSupNorm D n (u m) i
        _ ≤ connectionBoundLambdaOne D ^ m * M0 := hM m
        _ = 1 * (connectionBoundLambdaOne D ^ m * M0) := (one_mul _).symm
        _ ≤ max 1 (connectionBoundBeta D) * (connectionBoundLambdaOne D ^ m * M0) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hpm hM0)
        _ = K * connectionBoundLambdaOne D ^ m := by rw [hKdef]; ring
    · calc S.snorm (Y.jt n (u m (Fin.natAdd D.R i)))
          ≤ connectionBoundBeta D * firstHalfSupNorm D n (u m) := snorm_lastHalfCoords_le D hW hn1 (hurho m) (hs m) i
        _ ≤ connectionBoundBeta D * (connectionBoundLambdaOne D ^ m * M0) :=
            mul_le_mul_of_nonneg_left (hM m) (connectionBoundBeta_pos D).le
        _ ≤ max 1 (connectionBoundBeta D) * (connectionBoundLambdaOne D ^ m * M0) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hpm hM0)
        _ = K * connectionBoundLambdaOne D ^ m := by rw [hKdef]; ring
  refine ⟨K, hK, fun m => Real.iSup_le (fun i => ?_) (mul_nonneg hK (pow_nonneg hla1 m))⟩
  exact (gauss_le_snorm Y hn hr hrk.le (hurho m i) ((hus m _ (Y.rk_mem n)).1 i)).trans
    (hent m i)

theorem leibniz_vectorGaussNorm_senBlockConnection_iterate_smul_le
    (hC : ∀ r ∈ admissibleNormRadii Cp p, ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r ∧ C' i j ∈ tateAlgebraEqualRadius Cp S.g r)
    (hI : senQuadraticRelation Y.sF D.T C) (hII : senDerivativeRelation Y.sF (⇑Y.ds) D.T C C')
    {v : Fin (D.R + D.R) → S.PS} {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (hv : v ∈ idempotentBundleSections (senBlockIdempotent Y.sF D.T C) r) {K : ℝ} (hK : 0 ≤ K)
    (hKb : ∀ m : ℕ, vectorGaussNorm r ((senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[m] v) ≤ K * connectionBoundLambdaOne D ^ m) :
    ∀ k m : ℕ, ∀ f ∈ tateAlgebraEqualRadius Cp S.g r,
      (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[k] (f • (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[m] v) ∈
          idempotentBundleSections (senBlockIdempotent Y.sF D.T C) r ∧
        vectorGaussNorm r ((senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[k]
          (f • (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[m] v)) ≤
          K * polyradiusGaussNorm (fun _ : Fin S.g => r) f * connectionBoundLambdaZero D ^ k * connectionBoundLambdaOne D ^ m := by
  have hr0 := pos_of_mem_admissibleNormRadii₃ hr
  have hla1 := (connectionBoundLambdaOne_pos D).le
  have hla0 := (connectionBoundLambdaZero_pos D).le
  have hus : ∀ m, (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[m] v ∈ idempotentBundleSections (senBlockIdempotent Y.sF D.T C) r :=
    fun m => iter_sec D C C' hC hI hII hr hv m
  have hsmul : ∀ m, ∀ f ∈ tateAlgebraEqualRadius Cp S.g r,
      f • (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[m] v ∈ idempotentBundleSections (senBlockIdempotent Y.sF D.T C) r := by
    intro m f hf
    refine ⟨fun i => mul_mem hf ((hus m).1 i), ?_⟩
    rw [Matrix.mulVec_smul, (hus m).2]
  intro k
  induction k with
  | zero =>
    intro m f hf
    refine ⟨hsmul m f hf, ?_⟩
    simp only [Function.iterate_zero, id, pow_zero, mul_one]
    refine (vectorGaussNorm_smul_le hr0 hf (hus m).1).trans ?_
    calc polyradiusGaussNorm (fun _ : Fin S.g => r) f *
          vectorGaussNorm r ((senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[m] v)
        ≤ polyradiusGaussNorm (fun _ : Fin S.g => r) f * (K * connectionBoundLambdaOne D ^ m) :=
          mul_le_mul_of_nonneg_left (hKb m) (polyradiusGaussNorm_nonneg _ _)
      _ = _ := by ring
  | succ k ih =>
    intro m f hf
    have hdf := gaussNorm_ds_le Y hr hf
    have hleib : (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[k + 1]
          (f • (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[m] v) =
        (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[k] (Y.ds f • (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[m] v) +
        (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[k] (f • (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[m + 1] v) := by
      rw [Function.iterate_succ_apply, senBlockConnection_leibniz Y D.T C C' f (hus m).2, senBlockConnection_iterate_add,
        ← Function.iterate_succ_apply' (senBlockConnection (⇑Y.ds) Y.sF D.T C C') m v]
    obtain ⟨h1s, h1b⟩ := ih m (Y.ds f) hdf.1
    obtain ⟨h2s, h2b⟩ := ih (m + 1) f hf
    rw [hleib]
    refine ⟨⟨fun i => add_mem (h1s.1 i) (h2s.1 i), by rw [Matrix.mulVec_add, h1s.2, h2s.2]⟩, ?_⟩
    refine (vnorm_add hr0 h1s.1 h2s.1).trans (max_le ?_ ?_)
    · have hc0 : ‖Y.cs‖ * (p : ℝ) ^ ((1 : ℝ) / 2) ≤ connectionBoundLambdaZero D := le_max_right _ _
      have hX : 0 ≤ K * polyradiusGaussNorm (fun _ : Fin S.g => r) f * connectionBoundLambdaZero D ^ k * connectionBoundLambdaOne D ^ m :=
        mul_nonneg (mul_nonneg (mul_nonneg hK (polyradiusGaussNorm_nonneg _ _)) (pow_nonneg hla0 k))
          (pow_nonneg hla1 m)
      calc vectorGaussNorm r _
          ≤ K * polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.ds f) * connectionBoundLambdaZero D ^ k * connectionBoundLambdaOne D ^ m := h1b
        _ ≤ K * (‖Y.cs‖ * (p : ℝ) ^ ((1 : ℝ) / 2) * polyradiusGaussNorm (fun _ : Fin S.g => r) f) *
              connectionBoundLambdaZero D ^ k * connectionBoundLambdaOne D ^ m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdf.2 hK) (pow_nonneg hla0 k)) (pow_nonneg hla1 m)
        _ = (K * polyradiusGaussNorm (fun _ : Fin S.g => r) f * connectionBoundLambdaZero D ^ k * connectionBoundLambdaOne D ^ m) *
              (‖Y.cs‖ * (p : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ (K * polyradiusGaussNorm (fun _ : Fin S.g => r) f * connectionBoundLambdaZero D ^ k * connectionBoundLambdaOne D ^ m) *
              connectionBoundLambdaZero D := mul_le_mul_of_nonneg_left hc0 hX
        _ = _ := by ring
    · have hl : connectionBoundLambdaOne D ≤ connectionBoundLambdaZero D := le_max_left _ _
      have hX : 0 ≤ K * polyradiusGaussNorm (fun _ : Fin S.g => r) f * connectionBoundLambdaZero D ^ k * connectionBoundLambdaOne D ^ m :=
        mul_nonneg (mul_nonneg (mul_nonneg hK (polyradiusGaussNorm_nonneg _ _)) (pow_nonneg hla0 k))
          (pow_nonneg hla1 m)
      calc vectorGaussNorm r _
          ≤ K * polyradiusGaussNorm (fun _ : Fin S.g => r) f * connectionBoundLambdaZero D ^ k * connectionBoundLambdaOne D ^ (m + 1) := h2b
        _ = (K * polyradiusGaussNorm (fun _ : Fin S.g => r) f * connectionBoundLambdaZero D ^ k * connectionBoundLambdaOne D ^ m) *
              connectionBoundLambdaOne D := by ring
        _ ≤ (K * polyradiusGaussNorm (fun _ : Fin S.g => r) f * connectionBoundLambdaZero D ^ k * connectionBoundLambdaOne D ^ m) *
              connectionBoundLambdaZero D := mul_le_mul_of_nonneg_left hl hX
        _ = _ := by ring

end Fix

theorem connectionIterateBound_holds : connectionIterateBound D := by
  intro hW C C' hC hI hII
  refine ⟨connectionBoundLambdaZero D, fun la hla r hr w hw => ?_⟩
  have hr0 := pos_of_mem_admissibleNormRadii₃ hr
  have hla0 := (connectionBoundLambdaZero_pos D).le
  set e := senBlockIdempotent Y.sF D.T C with he
  have he2 : e * e = e := (AbsoluteGrothendieck.SenModuleBundle.Loc.idempotentTraceIdentities_holds S.PS D.R Y.sF D.T C (sF_ne_zero Y) hI).2.1
  set col : Fin (D.R + D.R) → Fin (D.R + D.R) → S.PS := fun j i => e i j with hcol
  have hcolv : ∀ j, ∀ r' ∈ admissibleNormRadii Cp p, col j ∈ idempotentBundleSections e r' := by
    intro j r' hr'
    refine ⟨fun i => senBlockIdempotent_entry_mem_tateAlgebra Y D.T C hr' (fun a b => D.T_mem r' hr' a b)
      (fun a b => (hC r' hr' a b).1) i j, ?_⟩
    funext i
    show ∑ l, e i l * e l j = e i j
    rw [← Matrix.mul_apply, he2]
  have hK : ∀ j, ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ,
      vectorGaussNorm r ((senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[m] (col j)) ≤ K * connectionBoundLambdaOne D ^ m :=
    fun j => vectorGaussNorm_senBlockConnection_iterate_le D C C' hW hC hI hII (hcolv j) hr
  choose K hK0 hKb using hK
  have hwsum : w = ∑ j, w j • col j := by
    funext i
    have h := congrFun hw.2 i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hcol]
    rw [← h]
    simp only [Matrix.mulVec, dotProduct]
    exact sum_congr rfl fun j _ => mul_comm _ _
  set Kw := ∑ j, K j * polyradiusGaussNorm (fun _ : Fin S.g => r) (w j) with hKw
  have hterm : ∀ j, K j * polyradiusGaussNorm (fun _ : Fin S.g => r) (w j) ≤ Kw := fun j =>
    single_le_sum (f := fun j => K j * polyradiusGaussNorm (fun _ : Fin S.g => r) (w j))
      (fun j _ => mul_nonneg (hK0 j) (polyradiusGaussNorm_nonneg _ _)) (mem_univ j)
  have hKw0 : 0 ≤ Kw := sum_nonneg fun j _ => mul_nonneg (hK0 j) (polyradiusGaussNorm_nonneg _ _)
  refine ⟨Kw, fun k => ?_⟩
  have hpart : ∀ j, (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[k] (w j • col j) ∈ idempotentBundleSections e r ∧
      vectorGaussNorm r ((senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[k] (w j • col j)) ≤
        Kw * connectionBoundLambdaZero D ^ k := by
    intro j
    have h := leibniz_vectorGaussNorm_senBlockConnection_iterate_smul_le D C C' hC hI hII hr (hcolv j r hr) (hK0 j) (hKb j) k 0 (w j) (hw.1 j)
    simp only [Function.iterate_zero, id, pow_zero, mul_one] at h
    refine ⟨h.1, h.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (hterm j) (pow_nonneg hla0 k)
  have hsum : ∀ s : Finset (Fin (D.R + D.R)),
      (∑ j ∈ s, (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[k] (w j • col j)) ∈ idempotentBundleSections e r ∧
      vectorGaussNorm r (∑ j ∈ s, (senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[k] (w j • col j)) ≤
        Kw * connectionBoundLambdaZero D ^ k := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      refine ⟨⟨fun _ => zero_mem _, Matrix.mulVec_zero _⟩, ?_⟩
      refine Real.iSup_le (fun i => ?_) (mul_nonneg hKw0 (pow_nonneg hla0 k))
      show polyradiusGaussNorm (fun _ : Fin S.g => r) 0 ≤ _
      rw [polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero _ _ norm_zero]
      exact mul_nonneg hKw0 (pow_nonneg hla0 k)
    | insert a s ha ih =>
      rw [sum_insert ha]
      refine ⟨⟨fun i => add_mem ((hpart a).1.1 i) (ih.1.1 i),
        by rw [Matrix.mulVec_add, (hpart a).1.2, ih.1.2]⟩, ?_⟩
      exact (vnorm_add hr0 (hpart a).1.1 ih.1.1).trans (max_le (hpart a).2 ih.2)
  rw [hwsum, senBlockConnection_iterate_sum]
  refine (hsum univ).2.trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hla0 hla.le k) hKw0

theorem connection_bound_of_preserves_sections : boundOfPreservesSections D := fun _ => connectionIterateBound_holds D

end

end AbsoluteGrothendieck.SenModuleBundle.Bd
