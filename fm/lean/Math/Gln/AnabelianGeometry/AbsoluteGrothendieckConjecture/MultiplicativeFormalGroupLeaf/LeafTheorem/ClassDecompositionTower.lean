import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.DirectImageSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DecompositionTower.Main

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.LeafBundles.ClassDecomposition MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S}

theorem invariantsBoundAllOpenSubgroups_comp_subtype (Y : leafFunctionData S L)
    (hINV : ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation L H)
    (act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)) (hact : ∀ σ f, act' σ f = Y.act σ f)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) : invariantsBoundAllOpenSubgroups (act'.comp H.subtype) := by
  intro H' hH' ε hε
  have hopen : IsOpen ((H'.map H.subtype : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    exact hH.isOpenMap_subtype_val _ hH'
  obtain ⟨ε', hε'1, hε'⟩ := hINV (H'.map H.subtype) hopen ε hε
  refine ⟨ε', hε'1, fun κ hκ f hf hfσ I hI => ?_⟩
  obtain ⟨π, hπK, hπ0, hπ1, -⟩ := S.K'_discrete
  have hκ0 : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖π‖ ^ n < ‖κ‖⁻¹ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hπ1).eventually
      (gt_mem_nhds (inv_pos.mpr hκ0))).exists
  set la : Cp := π ^ n with hla
  have hlaK : la ∈ S.K' := pow_mem hπK n
  have hla_norm : ‖la‖ = ‖π‖ ^ n := norm_pow π n
  have hla0 : 0 < ‖la‖ := by rw [hla_norm]; exact pow_pos hπ0 n
  have hla_ne : la ≠ 0 := norm_pos_iff.mp hla0
  have hlaκ : ‖la‖ * ‖κ‖ ≤ 1 := by
    rw [hla_norm]
    have := mul_lt_mul_of_pos_right hn hκ0
    rw [inv_mul_cancel₀ hκ0.ne'] at this
    exact this.le
  have hf1 : C la * f ∈ S.integralPowerSeries := by
    intro J
    rw [coeff_C_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hf J) hla0.le).trans hlaκ
  have hg : C κ⁻¹ * f ∈ S.integralPowerSeries := by
    intro J
    rw [coeff_C_mul, norm_mul, norm_inv]
    calc ‖κ‖⁻¹ * ‖coeff J f‖ ≤ ‖κ‖⁻¹ * ‖κ‖ := mul_le_mul_of_nonneg_left (hf J) (by positivity)
      _ = 1 := inv_mul_cancel₀ hκ0.ne'
  have key := hε' (la * κ) (mul_ne_zero hla_ne hκ)
    (by rw [norm_mul]; exact hlaκ) ⟨C la * f, hf1⟩
    ⟨⟨C κ⁻¹ * f, hg⟩, by
      show C la * f = C (la * κ) * (C κ⁻¹ * f)
      rw [← mul_assoc, ← map_mul, mul_inv_cancel_right₀ hκ]⟩
    (by
      intro σ hσ J
      obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.mp hσ
      rw [← Y.act_int, powerSeries_act_mul, powerSeries_act_C, S.K'_fix _ la hlaK, ← mul_sub, coeff_C_mul,
        norm_mul, norm_mul]
      have h1 := hfσ τ hτ J
      rw [MonoidHom.comp_apply, hact] at h1
      calc ‖la‖ * ‖coeff J (Y.act (H.subtype τ) f - f)‖ ≤ ‖la‖ * (ε * ‖κ‖) :=
            mul_le_mul_of_nonneg_left h1 hla0.le
        _ = ε * (‖la‖ * ‖κ‖) := by ring)
    I hI
  change ‖coeff I (C la * f)‖ ≤ ε' * ‖la * κ‖ at key
  rw [coeff_C_mul, norm_mul, norm_mul] at key
  have : ‖la‖ * ‖coeff I f‖ ≤ ‖la‖ * (ε' * ‖κ‖) := by linarith
  exact le_of_mul_le_mul_left this hla0

variable {Y : leafFunctionData S L}

theorem directImageSplitting_of_directImageBundle (N : leafBundle S L Y) (hS : classSplittingTheorem)
    (hINV : ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation L H)
    (j : ℕ) (H' : Subgroup G) (hH : H' ≤ N.H)
    (hO : IsOpen (H' : Set G)) (hP : directImageBundle N j H' hH) : directImageSplitting N j H' hH := by
  obtain ⟨act', hact, P, eqv, hm, hSB, ⟨la0, hb⟩, h1, h2, h3⟩ := hP
  have hbase : baseFieldGroupSetting p Cp H' :=
    ⟨Fact.out, inferInstance, inferInstance, inferInstance, S.norm_p, inferInstance⟩
  have hstar := classProjector_star_restrict _ _ _ (star_thm Y act' hact) H'
  have hinv : invariantsBoundAllOpenSubgroups (act'.comp H'.subtype) := invariantsBoundAllOpenSubgroups_comp_subtype Y hINV act' hact H' hO
  exact ⟨act', hact, P, eqv, hm, hSB, ⟨la0, hb⟩, h1, h2, h3,
    hS p Cp S.g H' _ (act'.comp H'.subtype) _ hbase hstar hinv P la0 hSB hb⟩

theorem hasWeakLevelTower_of_levelClassSumsLinear₂ (N : leafBundle S L Y) (hS : classSplittingTheorem)
    (hINV : ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation L H)
    (hP : directImagesExist N) (hW : W4Norm S)
    (hLvl : linearLevelIsDecomposition N) (hK : levelClassSumsLinear N) : hasWeakLevelTower N := by
  classical
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨H', hH, hO, hFixedPointSumPushforward⟩ := hP hW
  have hd : ∀ j, directImageSplitting N j H' hH :=
    fun j => directImageSplitting_of_directImageBundle N hS hINV j H' hH hO (hFixedPointSumPushforward j)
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

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem
