import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DecompositionTower.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.ProjectorRefinement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.GrowthRestriction

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem levelDiscRadius_eq (Y : leafFunctionData S L) (j : ℕ) :
    levelDiscRadius Y j = (p : ℝ) * (((p : ℝ)⁻¹) ^ j * ‖Y.cs‖) := by
  unfold levelDiscRadius
  rw [norm_mul, norm_pow, S.norm_p]

theorem levelDiscRadius_pos (Y : leafFunctionData S L) (j : ℕ) : 0 < levelDiscRadius Y j := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [levelDiscRadius_eq]
  exact mul_pos hp (mul_pos (pow_pos (inv_pos.2 hp) _) (norm_pos_iff.2 Y.cs_ne))

theorem levelDiscRadius_succ_le (Y : leafFunctionData S L) (j : ℕ) : levelDiscRadius Y (j + 1) ≤ levelDiscRadius Y j := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  rw [levelDiscRadius_eq, levelDiscRadius_eq]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (by linarith)
  exact pow_le_pow_of_le_one (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hp) (Nat.le_succ j)

theorem levelDiscRadius_tendsto (Y : leafFunctionData S L) :
    Filter.Tendsto (levelDiscRadius Y) Filter.atTop (nhds 0) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h : Filter.Tendsto (fun j : ℕ => ((p : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ hp)
  have h2 := (h.mul_const ‖Y.cs‖).const_mul (p : ℝ)
  rw [zero_mul, mul_zero] at h2
  refine h2.congr fun j => ?_
  rw [levelDiscRadius_eq]

theorem common_n (Y : leafFunctionData S L) (j : ℕ) {r : ℝ} (hr : r < 1) :
    ∃ n : ℕ, L.n0 + (j + 1) ≤ n ∧ Y.rho L.n0 ≤ Y.rk (n - j) ∧ Y.rho L.n0 ≤ Y.rk (n - (j + 1)) ∧
      r ≤ Y.rk (n - j) ∧ r ≤ Y.rk (n - (j + 1)) ∧ r ≤ Y.rho n := by
  have h1 : max r (Y.rho L.n0) < 1 := max_lt hr (Y.rho_mem L.n0).2.1
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (Y.rk_tend.eventually (lt_mem_nhds h1))
  refine ⟨m + L.n0 + j + 1, by omega, ?_⟩
  have ha := (hm (m + L.n0 + j + 1 - j) (by omega)).le
  have hb := (hm (m + L.n0 + j + 1 - (j + 1)) (by omega)).le
  have hc := (hm (m + L.n0 + j + 1) (by omega)).le
  refine ⟨(le_max_right _ _).trans ha, (le_max_right _ _).trans hb, (le_max_left _ _).trans ha,
    (le_max_left _ _).trans hb, ((le_max_left _ _).trans hc).trans (rk_le_rho Y _ (by omega))⟩

theorem hasWeakLevelTower_of_levelClassSumsLinear (N : leafBundle S L Y) (hS : classSplittingTheorem) (hI : almostInvariantTheoremMonomial)
    (hP : directImagesExist N) (hW : W4Norm S) (hT : S.taAreMonomialVariables) (hTT : openSubgroupLatticeActionStatement S)
    (hLvl : linearLevelIsDecomposition N) (hK : levelClassSumsLinear N) : hasWeakLevelTower N := by
  classical
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨H', hH, hO, hFixedPointSumPushforward⟩ := hP hW
  have hd : ∀ j, directImageSplitting N j H' hH :=
    fun j => split_push N hS hI hW hT hTT j H' hH hO (hFixedPointSumPushforward j)
  choose act' hact P eqv hm hSB hb hsec hna hrho hsplit using hd
  choose XP EP hB using fun j => splitFor_body (hsplit j)
  have hDat : ∀ j, levelSplittingDatum N j H' hH (act' j) (P j) (eqv j) (XP j) (EP j) :=
    fun j => ⟨hO, hact j, hm j, hSB j, hb j, hsec j, hna j, hrho j, hB j⟩
  refine ⟨levelDiscRadius Y, fun j => levelClasses Y j (XP j),
    fun j => levelClassProjector N j (eqv j) (XP j) (EP j) (levelDiscRadius Y j), levelDiscRadius_pos Y,
    antitone_nat_of_succ_le (levelDiscRadius_succ_le Y), levelDiscRadius_tendsto Y,
    fun j => hLvl hW j H' hH (act' j) (P j) (eqv j) (XP j) (EP j) (hDat j)
      (hK hW j H' hH (act' j) (P j) (eqv j) (XP j) (EP j) (hDat j)), ?_⟩
  intro j r hr x _
  obtain ⟨n, hjn1, hr0, hr0', hrj, hrj', hrn⟩ := common_n Y j hr.2.1
  have hjn : L.n0 + j ≤ n := by omega
  have hrpos : 0 < r := AbsoluteGrothendieck.PadicPeriodAnalysis.Split.pos_of_mem_admissibleNormRadii hp0 hr
  have hpieces : ∀ (i : ℕ) (hin : L.n0 + i ≤ n) (hri : Y.rho L.n0 ≤ Y.rk (n - i)) (hrr : r ≤ Y.rk (n - i)),
      ∀ v ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n),
        v = ∑ y ∈ XP i, projectedPiece N i (eqv i) (EP i) (Y.rk (n - i)) y v ∧
        ∀ y ∈ XP i, projectedPiece N i (eqv i) (EP i) (Y.rk (n - i)) y v ∈
          AbsoluteGrothendieck.PadicPeriodAnalysis.Split.sectionsOfGrowthLe N.B ((p : Cp) ^ i * Y.cs * y) (levelDiscRadius Y i) r := by
    intro i hin hri hrr v hv
    have hR := Y.rk_mem (n - i)
    have hpc := section_eq_sum_directImageSection_pieces N (P i) (eqv i) hW (hsec i) (hna i) n hin hri (XP i) (EP i)
      (fun y hy => ((hB i).2.1 _ hR y hy).1) (fun y hy => ((hB i).2.1 _ hR y hy).2.1)
      (fun y hy => ((hB i).2.1 _ hR y hy).2.2.1)
      (fun y hy w hw => (((hB i).2.1 _ hR y hy).2.2.2.2.2.1 w).1 hw) ((hB i).2.2.2.1 _ hR) hv
    refine ⟨hpc.1, fun y hy => ?_⟩
    have h2 := hpc.2 y hy
    exact sectionsOfGrowthLe_of_radius_le N.B (AbsoluteGrothendieck.PadicPeriodAnalysis.Split.pos_of_mem_admissibleNormRadii hp0 hR) hrpos hR hr hrr ⟨h2.1, h2.2⟩
  have hsep : ∀ (i : ℕ), ∀ y ∈ XP i, ∀ z ∈ XP i, y ≠ z →
      levelDiscRadius Y i < ‖(p : Cp) ^ i * Y.cs * y - (p : Cp) ^ i * Y.cs * z‖ := by
    intro i y hy z hz hyz
    have h1 := (hB i).1 y hy z hz hyz
    have ha : 0 < ‖(p : Cp) ^ i * Y.cs‖ :=
      norm_pos_iff.2 (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hp0.ne')) Y.cs_ne)
    rw [show (p : Cp) ^ i * Y.cs * y - (p : Cp) ^ i * Y.cs * z = (p : Cp) ^ i * Y.cs * (y - z) by ring,
      norm_mul]
    unfold levelDiscRadius
    rw [mul_comm ((p : ℝ))]
    exact mul_lt_mul_of_pos_left h1 ha
  have hFe : ∀ (i : ℕ) (c : Cp),
      levelClassProjector N i (eqv i) (XP i) (EP i) (levelDiscRadius Y i) c r * N.B.e r =
        levelClassProjector N i (eqv i) (XP i) (EP i) (levelDiscRadius Y i) c r := by
    intro i c
    unfold levelClassProjector
    rw [Matrix.mul_assoc, N.B.e_idem r hr]
  exact refine_abstract N (zero_mem_leafClassLattice S) (sub_mem_leafClassLattice S) hr (Y.rho_mem n) hrn
    (levelDiscRadius_nonneg Y (j + 1)) (levelDiscRadius_succ_le Y j) (XP j) (XP (j + 1))
    (fun y => (p : Cp) ^ j * Y.cs * y) (fun y => (p : Cp) ^ (j + 1) * Y.cs * y) (hsep j) (hsep (j + 1))
    (fun y v => projectedPiece N j (eqv j) (EP j) (Y.rk (n - j)) y v)
    (fun y v => projectedPiece N (j + 1) (eqv (j + 1)) (EP (j + 1)) (Y.rk (n - (j + 1))) y v)
    (hpieces j hjn hr0 hrj) (hpieces (j + 1) hjn1 hr0' hrj') (levelClasses Y (j + 1) (XP (j + 1)))
    (fun y hy => latticeDiscClassReps_cover S (levelDiscRadius_nonneg Y (j + 1)) _ _ (Finset.mem_image_of_mem _ hy))
    (fun c => levelClassProjector N j (eqv j) (XP j) (EP j) (levelDiscRadius Y j) c r)
    (fun c => levelClassProjector N (j + 1) (eqv (j + 1)) (XP (j + 1)) (EP (j + 1)) (levelDiscRadius Y (j + 1)) c r)
    (fun c v hv => classProjector_mulVec_eq_classSum N (P j) (eqv j) hW (hsec j) (hB j)
      (hK hW j H' hH (act' j) (P j) (eqv j) (XP j) (EP j) (hDat j)) hr n hjn hr0 hrn hv c)
    (fun c v hv => classProjector_mulVec_eq_classSum N (P (j + 1)) (eqv (j + 1)) hW (hsec (j + 1)) (hB (j + 1))
      (hK hW (j + 1) H' hH (act' (j + 1)) (P (j + 1)) (eqv (j + 1)) (XP (j + 1)) (EP (j + 1)) (hDat (j + 1)))
      hr n hjn1 hr0' hrn hv c)
    (hFe j) (hFe (j + 1)) x

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
