import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImage.ConnectionLeibniz
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageBound.IterateGrowth

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem naN_C (N : leafBundle S L Y) {R : ℝ} (hR : R ∈ admissibleNormRadii Cp p) (c : Cp)
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e R) R) :
    N.B.na ((MvPowerSeries.C c : MvPowerSeries (Fin S.g) Cp) • w) =
      (MvPowerSeries.C c : MvPowerSeries (Fin S.g) Cp) • N.B.na w := by
  have h0 : Y.ds (MvPowerSeries.C c : MvPowerSeries (Fin S.g) Cp) = 0 := by
    rw [MvPowerSeries.c_eq_algebraMap]
    exact Y.ds.map_algebraMap c
  have hc : (MvPowerSeries.C c : MvPowerSeries (Fin S.g) Cp) ∈ tateAlgebraEqualRadius Cp S.g R :=
    MvPowerSeries.isRestricted_C _ _
  rw [N.B.nabla_leibniz R hR _ hc w hw, h0, zero_smul, zero_add]

theorem C_smul_mem_idempotentBundleSections (N : leafBundle S L Y) {R : ℝ} (c : Cp)
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e R) R) :
    (MvPowerSeries.C c : MvPowerSeries (Fin S.g) Cp) • w ∈ idempotentBundleSections (N.B.e R) R := by
  refine ⟨fun i => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (hw.1 i), ?_⟩
  show (N.B.e R).mulVec ((MvPowerSeries.C c : MvPowerSeries (Fin S.g) Cp) • w) = _
  rw [Matrix.mulVec_smul, hw.2]

theorem naN_iter_sec (N : leafBundle S L Y) {R : ℝ} (hR : R ∈ admissibleNormRadii Cp p)
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e R) R) (b : ℕ) :
    (⇑N.B.na)^[b] w ∈ idempotentBundleSections (N.B.e R) R := by
  induction b with
  | zero => exact hw
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    exact N.B.connectionMem R hR _ ih

theorem directImageConnection_vectorComponents (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    {Gv : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hG : Gv ∈ idempotentBundleSections (N.B.e (Y.rho (directImageLevel Y j r))) (Y.rho (directImageLevel Y j r))) :
    ((∀ x, vectorComponents Y j Gv x ∈ tateAlgebraEqualRadius Cp S.g r) ∧
      (directImageIdempotent Y N j r).mulVec (vectorComponents Y j Gv) = vectorComponents Y j Gv) ∧
    directImageConnection Y N j (vectorComponents Y j Gv) =
      vectorComponents Y j ((MvPowerSeries.C (invScaledConstant Y j) : MvPowerSeries (Fin S.g) Cp) • N.B.na Gv) := by
  obtain ⟨h1, h2, -, h4⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  obtain ⟨hm1, hm2⟩ := directImageBaseLevel_spec (Y := Y) j
  have hr0 : 0 < r := (radii_pos' hr).1
  have h0 : 0 < Y.rho L.n0 := (radii_pos' (Y.rho_mem _)).1
  obtain ⟨Cc, hC⟩ := isogenyComponents_exists hW j (directImageLevel Y j r) h1 h4
  have hGdec : ∀ i, Gv i ∈ decomposableSubring Y j := fun i => tate_mem hW j _ h1 h4 (hG.1 i)
  have hpsiR : ∀ x, vectorComponents Y j Gv x ∈ tateAlgebraEqualRadius Cp S.g (Y.rk (directImageLevel Y j r - j)) :=
    fun x => (hC _ (hG.1 x.1)).1 x.2
  have hpsi0 : ∀ x, vectorComponents Y j Gv x ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0) :=
    fun x => mem_tateAlgebraEqualRadius_of_radius_le h0 h4 (hpsiR x)
  have hpsir : ∀ x, vectorComponents Y j Gv x ∈ tateAlgebraEqualRadius Cp S.g r :=
    fun x => mem_tateAlgebraEqualRadius_of_radius_le hr0 h2 (hpsiR x)
  have hfix : (directImageIdempotent Y N j r).mulVec (vectorComponents Y j Gv) = vectorComponents Y j Gv := by
    refine directImageSection_injective hW j (fun x => ?_) hpsi0 ?_
    · exact Subring.sum_mem _ fun y _ => Subring.mul_mem _ (regMat_mem0 N hW j _ h1 h4 x y) (hpsi0 y)
    · show sectionFromDirectImage Y j ((regularRepMatrix Y j (N.B.e (Y.rho (directImageLevel Y j r)))).mulVec _) = _
      rw [phi_regMat hW j _ (e_dec N hW j _ h1 h4), directImageSection_vectorComponents hW j hGdec]
      exact hG.2
  have hG' : (MvPowerSeries.C (invScaledConstant Y j) : MvPowerSeries (Fin S.g) Cp) • N.B.na Gv ∈
      idempotentBundleSections (N.B.e (Y.rho (directImageLevel Y j r))) (Y.rho (directImageLevel Y j r)) :=
    C_smul_mem_idempotentBundleSections N _ (N.B.connectionMem _ (Y.rho_mem _) _ hG)
  have hG'dec : ∀ i, ((MvPowerSeries.C (invScaledConstant Y j) : MvPowerSeries (Fin S.g) Cp) • N.B.na Gv) i ∈
      decomposableSubring Y j := fun i => tate_mem hW j _ h1 h4 (hG'.1 i)
  refine ⟨⟨hpsir, hfix⟩, ?_⟩
  refine directImageSection_injective hW j (fun x => ?_) (vectorComponents_mem hW j hG'dec) ?_
  · rw [directImageConnection_apply]
    refine add_mem (Subring.sum_mem _ fun y _ => Subring.mul_mem _ ?_ ?_)
      (Subring.sum_mem _ fun y _ => Subring.mul_mem _ ?_ ?_)
    · exact regMat_mem0 N hW j _ hm1 hm2 x y
    · exact dprime_tate (Y.rho_mem L.n0) (hpsi0 y)
    · exact vectorComponents_mem hW j (scaledConnectionRecompose_col_dec N hW j _ hm1 hm2 y) x
    · exact hpsi0 y
  · rw [directImageSection_directImageConnection N hW j hr hpsir hfix, directImageSection_vectorComponents hW j hGdec, directImageSection_vectorComponents hW j hG'dec]
    try rfl

theorem col_iter (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (l : Fin N.B.n × (Fin S.h → Fin (p ^ j))) (b : ℕ) :
    (⇑N.B.na)^[b] (sectionFromDirectImage Y j (fun y => directImageIdempotent Y N j r y l)) ∈
        idempotentBundleSections (N.B.e (Y.rho (directImageLevel Y j r))) (Y.rho (directImageLevel Y j r)) ∧
      (⇑(directImageConnection Y N j))^[b] (fun y => directImageIdempotent Y N j r y l) =
        vectorComponents Y j ((MvPowerSeries.C (invScaledConstant Y j ^ b) : MvPowerSeries (Fin S.g) Cp) •
          (⇑N.B.na)^[b] (sectionFromDirectImage Y j (fun y => directImageIdempotent Y N j r y l))) := by
  obtain ⟨h1, -, -, h4⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  have hP : sectionFromDirectImage Y j (fun y => directImageIdempotent Y N j r y l) ∈
      idempotentBundleSections (N.B.e (Y.rho (directImageLevel Y j r))) (Y.rho (directImageLevel Y j r)) :=
    phi_col_sec N hW j _ h1 h4 l (Y.rho_mem _) le_rfl
  have hsec := naN_iter_sec N (Y.rho_mem _) hP
  induction b with
  | zero =>
    refine ⟨hP, ?_⟩
    simp only [Function.iterate_zero_apply, pow_zero, map_one, one_smul]
    exact (vectorComponents_phi hW j (v := fun y => directImageIdempotent Y N j r y l)
      (fun x => regMat_mem0 N hW j _ h1 h4 x l)).symm
  | succ b ih =>
    refine ⟨hsec (b + 1), ?_⟩
    rw [Function.iterate_succ_apply', ih.2, (directImageConnection_vectorComponents N hW j hr (C_smul_mem_idempotentBundleSections N _ (hsec b))).2,
      naN_C N (Y.rho_mem _) _ (hsec b), smul_smul, ← map_mul, ← pow_succ',
      Function.iterate_succ_apply' (⇑N.B.na)]

theorem directImageConnection_iterate_column_bound (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ}
    (hr : r ∈ admissibleNormRadii Cp p) (l : Fin N.B.n × (Fin S.h → Fin (p ^ j))) {la : ℝ} (hla : 0 < la)
    (hla0 : N.la0 * ‖invScaledConstant Y j‖ < la) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b x, polyradiusGaussNorm (fun _ : Fin S.g => r)
      (((⇑(directImageConnection Y N j))^[b] (fun y => directImageIdempotent Y N j r y l)) x) ≤ K * la ^ b := by
  obtain ⟨h1, h2, -, h4⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  have hr0 : 0 < r := (radii_pos' hr).1
  have hrn : 0 < Y.rho (directImageLevel Y j r) := (radii_pos' (Y.rho_mem _)).1
  have hcst : 0 < ‖invScaledConstant Y j‖ := by
    rw [norm_pos_iff, invScaledConstant]
    exact inv_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) Y.cs_ne)
  have hla' : N.la0 < la / ‖invScaledConstant Y j‖ := by rw [lt_div_iff₀ hcst]; exact hla0
  have hP : sectionFromDirectImage Y j (fun y => directImageIdempotent Y N j r y l) ∈
      idempotentBundleSections (N.B.e (Y.rho (directImageLevel Y j r))) (Y.rho (directImageLevel Y j r)) :=
    phi_col_sec N hW j _ h1 h4 l (Y.rho_mem _) le_rfl
  obtain ⟨K', hK'⟩ := N.bound (la / ‖invScaledConstant Y j‖) hla' _ (Y.rho_mem _) _ hP
  unfold vectorGaussNorm connectionIterate at hK'
  obtain ⟨Cc, hC⟩ := isogenyComponents_exists hW j _ h1 h4
  refine ⟨max Cc 0 * max K' 0, mul_nonneg (le_max_right _ _) (le_max_right _ _), fun b x => ?_⟩
  obtain ⟨hsec, heq⟩ := col_iter N hW j hr l b
  rw [heq]
  have hGx := (C_smul_mem_idempotentBundleSections N (invScaledConstant Y j ^ b) hsec).1 x.1
  have hQb : polyradiusGaussNorm (fun _ : Fin S.g => Y.rho (directImageLevel Y j r))
      (((⇑N.B.na)^[b] (sectionFromDirectImage Y j (fun y => directImageIdempotent Y N j r y l))) x.1) ≤
        max K' 0 * (la / ‖invScaledConstant Y j‖) ^ b := by
    refine le_trans ?_ ((hK' b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (div_nonneg hla.le hcst.le) b)))
    exact le_ciSup (f := fun i => polyradiusGaussNorm (fun _ : Fin S.g => Y.rho (directImageLevel Y j r))
      (((⇑N.B.na)^[b] (sectionFromDirectImage Y j (fun y => directImageIdempotent Y N j r y l))) i)) (Finite.bddAbove_range _) x.1
  have hGb : polyradiusGaussNorm (fun _ : Fin S.g => Y.rho (directImageLevel Y j r))
      (((MvPowerSeries.C (invScaledConstant Y j ^ b) : MvPowerSeries (Fin S.g) Cp) •
        (⇑N.B.na)^[b] (sectionFromDirectImage Y j (fun y => directImageIdempotent Y N j r y l))) x.1) ≤ max K' 0 * la ^ b := by
    rw [Pi.smul_apply, smul_eq_mul, polyradiusGaussNorm_mul (fun _ => hrn) (MvPowerSeries.isRestricted_C _ _)
      (hsec.1 x.1), polyradiusGaussNorm_C, norm_pow]
    calc ‖invScaledConstant Y j‖ ^ b * polyradiusGaussNorm (fun _ : Fin S.g => Y.rho (directImageLevel Y j r))
          (((⇑N.B.na)^[b] (sectionFromDirectImage Y j (fun y => directImageIdempotent Y N j r y l))) x.1)
        ≤ ‖invScaledConstant Y j‖ ^ b * (max K' 0 * (la / ‖invScaledConstant Y j‖) ^ b) :=
          mul_le_mul_of_nonneg_left hQb (pow_nonneg hcst.le b)
      _ = max K' 0 * la ^ b := by
          rw [div_pow, mul_comm, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero b hcst.ne')]
  have hcomp := hC _ hGx
  change polyradiusGaussNorm (fun _ : Fin S.g => r) (isogenyComponents Y j
    (((MvPowerSeries.C (invScaledConstant Y j ^ b) : MvPowerSeries (Fin S.g) Cp) •
        (⇑N.B.na)^[b] (sectionFromDirectImage Y j (fun y => directImageIdempotent Y N j r y l))) x.1) x.2) ≤ _
  refine ((tateRestrictionBound_thm (C' := Cp) (g := S.g) (fun _ => Y.rk (directImageLevel Y j r - j)) (fun _ => r)
    (fun _ => hr0) (fun _ => h2)).2 _ (hcomp.1 x.2)).trans ((hcomp.2.1 x.2).trans ?_)
  calc Cc * polyradiusGaussNorm (fun _ : Fin S.g => Y.rho (directImageLevel Y j r))
        (((MvPowerSeries.C (invScaledConstant Y j ^ b) : MvPowerSeries (Fin S.g) Cp) •
          (⇑N.B.na)^[b] (sectionFromDirectImage Y j (fun y => directImageIdempotent Y N j r y l))) x.1)
      ≤ max Cc 0 * polyradiusGaussNorm (fun _ : Fin S.g => Y.rho (directImageLevel Y j r))
        (((MvPowerSeries.C (invScaledConstant Y j ^ b) : MvPowerSeries (Fin S.g) Cp) •
          (⇑N.B.na)^[b] (sectionFromDirectImage Y j (fun y => directImageIdempotent Y N j r y l))) x.1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (polyradiusGaussNorm_nonneg _ _)
    _ ≤ max Cc 0 * (max K' 0 * la ^ b) := mul_le_mul_of_nonneg_left hGb (le_max_right _ _)
    _ = max Cc 0 * max K' 0 * la ^ b := by ring

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
