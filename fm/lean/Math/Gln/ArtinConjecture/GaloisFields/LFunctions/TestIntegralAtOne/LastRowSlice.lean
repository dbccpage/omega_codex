import Gln.ArtinConjecture.GaloisFields.LFunctions.TestIntegralAtOne.MirabolicElements
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.IndicatorIntegral
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter Metric SymplecticTransfer
open scoped Classical Topology ENNReal
noncomputable section
namespace ArtinGaloisProofs.a5x_one
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula
variable {x : LocalCorrespondence.LF} {m : ℕ}
local instance instBorelSpaceK_artinConjecture_2 : BorelSpace x.K := ⟨rfl⟩
local instance instBorelSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩

theorem compactSpace_maximalCompact₂ (x : LocalCorrespondence.LF) (m : ℕ) : CompactSpace (RamanujanSelberg.KO x.v m) := (LocalCorrespondence.LocalFunctionalEquation.integralGLContinuousMulEquiv x m).symm.toHomeomorph.compactSpace

theorem secondCountableTopology_maximalCompact (x : LocalCorrespondence.LF) (m : ℕ) : SecondCountableTopology (RamanujanSelberg.KO x.v m) := by
  have := LocalCorrespondence.LocalFunctionalEquation.sc2 x.v m
  exact (LocalCorrespondence.LocalFunctionalEquation.integralGLContinuousMulEquiv x m).toHomeomorph.isInducing.secondCountableTopology

theorem integral_and_inv_integral_of_maximalCompact (k : RamanujanSelberg.KO x.v m) : IsIntegralMatrix₃ x.v k.1.val ∧ IsIntegralMatrix₃ x.v (k.1⁻¹).val :=
  mem_integralGLSubgroup.1 (LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL x m ▸ k.2)

theorem norm_det_eq_one_of_integral (k : RamanujanSelberg.KO x.v m) : ‖k.1.val.det‖ = 1 := (mem_integralGL_iff_val_mem_image.1 k.2).2

variable (D : LocalCorrespondence.Ms x) (s : x.K)

def LastRowNearUnitVectorSet (m : ℕ) : Set (RamanujanSelberg.KO x.v (m + 1)) :=
  {k | ∀ j, k.1.val (Fin.last m) j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (Fin.last m) j ∈ Ann D.ψ s}

theorem Ann_open : IsOpen (Ann D.ψ s) := by
  obtain ⟨δ, δ0, hδ⟩ := Ann_ball D.cont s
  refine Metric.isOpen_iff.2 fun a ha => ⟨δ, δ0, fun b hb => ?_⟩
  have := Ann_add ha (hδ (show b - a ∈ closedBall (0 : x.K) δ from by
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact (mem_ball.1 hb).le))
  rwa [add_sub_cancel] at this

theorem Hs_clopen : IsClopen (LastRowNearUnitVectorSet D s m) := by
  have hc : ∀ j, Continuous fun k : RamanujanSelberg.KO x.v (m + 1) =>
      k.1.val (Fin.last m) j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (Fin.last m) j := fun j =>
    ((continuous_apply j).comp ((continuous_apply (Fin.last m)).comp vf_cont)).sub continuous_const
  simp only [LastRowNearUnitVectorSet, Set.setOf_forall]
  exact ⟨isClosed_iInter fun j => (Ann_closed D.cont s).preimage (hc j),
    isOpen_iInter_of_finite fun j => (Ann_open D s).preimage (hc j)⟩

def topA (k : RamanujanSelberg.KO x.v (m + 1)) : Matrix (Fin m) (Fin m) x.K := k.1.val.submatrix Fin.castSucc Fin.castSucc

def upperRightColumn (k : RamanujanSelberg.KO x.v (m + 1)) : Fin m → x.K := fun i => k.1.val i.castSucc (Fin.last m)

variable {D s} (hs : ∀ a, a ∈ Ann D.ψ s → ‖a‖ < 1)

theorem norm_blockMatrix_sub_apply_le {ε : ℝ} (h0 : 0 ≤ ε) {k : RamanujanSelberg.KO x.v (m + 1)}
    (hε : ∀ j, ‖k.1.val (Fin.last m) j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (Fin.last m) j‖ ≤ ε) (i j) :
    ‖B4 (topA k) (upperRightColumn k) 0 1 i j - k.1.val i j‖ ≤ ε := by
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · rw [norm_sub_rev]
    refine le_of_eq_of_le ?_ (hε j)
    congr 2
    refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [one_apply, (Fin.castSucc_lt_last _).ne']
  · refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [topA, upperRightColumn, h0]

include hs in
theorem upperLeftBlock_mem_integral_image {k : RamanujanSelberg.KO x.v (m + 1)} (hk : k ∈ LastRowNearUnitVectorSet D s m) : (topA k : Mx x m) ∈ Kim x m := by
  refine ⟨fun i j => (integral_and_inv_integral_of_maximalCompact k).1 _ _, ?_⟩
  have h := det_near (x := x) (f := k.1.val) (g := B4 (topA k) (upperRightColumn k) 0 1) (fun i j => (integral_and_inv_integral_of_maximalCompact k).1 i j)
    (fun i j => norm_blockMatrix_sub_apply_le (inv_nonneg.2 (residueCard_pos₃ x.v).le) (fun j => (norm_lt_iff _).1 (hs _ (hk j))) i j) (norm_det_eq_one_of_integral k)
  rwa [show (of (B4 (topA k) (upperRightColumn k) 0 1 : Mx x (m + 1))).det = (topA k).det from det_mirabolicBlock _ _] at h

def upperLeftBlockOrOne (D : LocalCorrespondence.Ms x) (s : x.K) (k : RamanujanSelberg.KO x.v (m + 1)) : Matrix (Fin m) (Fin m) x.K :=
  if k ∈ LastRowNearUnitVectorSet D s m then topA k else 1

include hs in
theorem upperLeftBlockOrOne_mem_integral_image (k : RamanujanSelberg.KO x.v (m + 1)) : (upperLeftBlockOrOne D s k : Mx x m) ∈ Kim x m := by
  unfold upperLeftBlockOrOne; split_ifs with h
  · exact upperLeftBlock_mem_integral_image hs h
  · refine ⟨fun i j => IsIntegralMatrix₃.one (v := x.v) i j, ?_⟩
    show ‖(1 : Matrix (Fin m) (Fin m) x.K).det‖ = 1
    simp

def pr (hs : ∀ a, a ∈ Ann D.ψ s → ‖a‖ < 1) (k : RamanujanSelberg.KO x.v (m + 1)) : RamanujanSelberg.KO x.v m :=
  ⟨GeneralLinearGroup.mkOfDetNeZero (upperLeftBlockOrOne D s k) (norm_pos_iff.1 (by
    rw [show ‖(upperLeftBlockOrOne D s k).det‖ = 1 from (upperLeftBlockOrOne_mem_integral_image hs k).2]; exact one_pos)), mem_integralGL_iff_val_mem_image.2 (upperLeftBlockOrOne_mem_integral_image hs k)⟩

theorem projection_val_eq_upperLeftBlock {k : RamanujanSelberg.KO x.v (m + 1)} (hk : k ∈ LastRowNearUnitVectorSet D s m) : (pr hs k).1.val = topA k := if_pos hk

theorem continuous_upperLeftBlock_projection : Continuous (pr (m := m) hs) := by
  refine Continuous.subtype_mk ((a5_avg.emb).continuous_iff.2 ?_) _
  show Continuous (upperLeftBlockOrOne D s)
  refine Continuous.if (fun a ha => absurd ha ?_) ?_ continuous_const
  · rw [show {a | a ∈ LastRowNearUnitVectorSet D s m} = LastRowNearUnitVectorSet D s m from rfl, (Hs_clopen D s).frontier_eq]; exact Set.notMem_empty a
  · exact (show Continuous fun k : RamanujanSelberg.KO x.v (m + 1) => k.1.val from vf_cont).matrix_submatrix _ _

include hs in
theorem near_split {ε : ℝ} (h0 : 0 ≤ ε) (hε : ∀ a, a ∈ Ann D.ψ s → ‖a‖ ≤ ε) {k : RamanujanSelberg.KO x.v (m + 1)}
    (hk : k ∈ LastRowNearUnitVectorSet D s m) : ∃ M : x.G (m + 1), a5_avg.Near M ε ∧ k.1 = MirabolicElement₂ (pr hs k).1 (upperRightColumn k) * M := by
  refine ⟨(MirabolicElement₂ (pr hs k).1 (upperRightColumn k))⁻¹ * k.1, ?_, (mul_inv_cancel_left _ _).symm⟩
  have hf : MirabolicElement₂ (pr hs k).1 (upperRightColumn k) ∈ RamanujanSelberg.KO x.v (m + 1) := mem_integralGL_iff_val_mem_image.2 ⟨fun i j => by
    rw [Mb_val_eq_B4]
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
      simp only [borderedMatrix_last_last, borderedMatrix_last_castSucc, borderedMatrix_castSucc_last, borderedMatrix_castSucc_castSucc, Pi.zero_apply, norm_zero, norm_one, zero_le_one, le_refl]
    · exact (integral_and_inv_integral_of_maximalCompact k).1 _ _
    · exact (integral_and_inv_integral_of_maximalCompact (pr hs k)).1 _ _, by
    show ‖(B4 (pr hs k).1.val (upperRightColumn k) 0 1).det‖ = 1
    rw [det_mirabolicBlock]; exact norm_det_eq_one_of_integral _⟩
  set f := MirabolicElement₂ (pr hs k).1 (upperRightColumn k) with hfd
  have hd : ((k.1.val - f.val : Matrix _ _ x.K) : Mx x (m + 1)) ∈ Lat x (m + 1) ε := fun i j => by
    show ‖k.1.val i j - f.val i j‖ ≤ ε
    rw [norm_sub_rev, hfd, Mb_val_eq_B4, projection_val_eq_upperLeftBlock hs hk]
    exact norm_blockMatrix_sub_apply_le h0 (fun j => hε _ (hk j)) i j
  have := Lat_mul (integral_and_inv_integral_of_maximalCompact ⟨f, hf⟩).2 hd h0
  intro i j
  rw [show (f⁻¹ * k.1).val - 1 = (f⁻¹).val * (k.1.val - f.val) from by
    rw [Matrix.mul_sub, Units.inv_mul, Units.val_mul]]
  exact this i j

def dK (h : RamanujanSelberg.KO x.v m) : RamanujanSelberg.KO x.v (m + 1) :=
  ⟨MirabolicElement₂ h.1 0, mem_integralGL_iff_val_mem_image.2 ⟨fun i j => by
    rw [Mb_val_eq_B4]
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
      simp only [borderedMatrix_last_last, borderedMatrix_last_castSucc, borderedMatrix_castSucc_last, borderedMatrix_castSucc_castSucc, Pi.zero_apply, norm_zero, norm_one, zero_le_one, le_refl]
    exact (integral_and_inv_integral_of_maximalCompact h).1 _ _, by
    show ‖(B4 h.1.val 0 0 1).det‖ = 1
    rw [det_mirabolicBlock]; exact norm_det_eq_one_of_integral _⟩⟩

theorem dK_mul_last_row (h : RamanujanSelberg.KO x.v m) (k : RamanujanSelberg.KO x.v (m + 1)) (j) :
    (dK h * k).1.val (Fin.last m) j = k.1.val (Fin.last m) j := by
  show ((MirabolicElement₂ h.1 0).val * k.1.val) (Fin.last m) j = _
  simp [Mb_val_eq_B4, Matrix.mul_apply, Fin.sum_univ_castSucc]

theorem topA_dK_mul (h : RamanujanSelberg.KO x.v m) (k : RamanujanSelberg.KO x.v (m + 1)) : topA (dK h * k) = h.1.val * topA k := by
  refine Matrix.ext fun i j => ?_
  show ((MirabolicElement₂ h.1 0).val * k.1.val) i.castSucc j.castSucc = _
  simp [Mb_val_eq_B4, Matrix.mul_apply, Fin.sum_univ_castSucc, topA]

theorem preimage_dK_mul_Hs (h : RamanujanSelberg.KO x.v m) : (fun k => dK h * k) ⁻¹' LastRowNearUnitVectorSet D s m = LastRowNearUnitVectorSet D s m := by
  ext k; simp only [Set.mem_preimage, LastRowNearUnitVectorSet, Set.mem_setOf_eq, dK_mul_last_row]

include hs in
theorem slice (hN : IsCompactMeasureNormalized D) (Ψ : RamanujanSelberg.KO x.v m → ℂ) (hΨ : Continuous Ψ) :
    ∫ k in LastRowNearUnitVectorSet D s m, Ψ (pr hs k) ∂D.dk (m + 1) =
      ((D.dx.real (Ann D.ψ s) : ℂ)) ^ (m + 1) * ∫ k, Ψ k ∂D.dk m := by
  have := D.haar
  have := D.haarK m
  have := D.haarK (m + 1)
  have := compactSpace_maximalCompact₂ x m
  have := compactSpace_maximalCompact₂ x (m + 1)
  have := secondCountableTopology_maximalCompact x m
  have := secondCountableTopology_maximalCompact x (m + 1)
  have hp := (continuous_upperLeftBlock_projection (m := m) hs).measurable
  set ν : Measure (RamanujanSelberg.KO x.v m) := ((D.dk (m + 1)).restrict (LastRowNearUnitVectorSet D s m)).map (pr hs) with hν
  have hinv : ν.IsMulLeftInvariant := ⟨fun h => by
    have hl : Measurable fun k : RamanujanSelberg.KO x.v (m + 1) => dK h * k := (continuous_const_mul _).measurable
    have e2 : ((D.dk (m + 1)).restrict (LastRowNearUnitVectorSet D s m)).map (fun k => dK h * k) = (D.dk (m + 1)).restrict (LastRowNearUnitVectorSet D s m) := by
      conv_lhs => rw [← preimage_dK_mul_Hs (D := D) (s := s) h]
      rw [← Measure.restrict_map hl (Hs_clopen D s).isOpen.measurableSet, map_mul_left_eq_self]
    have e1 : ((fun a => h * a) ∘ pr hs) =ᵐ[(D.dk (m + 1)).restrict (LastRowNearUnitVectorSet D s m)] (pr hs ∘ fun k => dK h * k) := by
      filter_upwards [ae_restrict_mem (Hs_clopen D s).isOpen.measurableSet] with k hk
      have hk' : dK h * k ∈ LastRowNearUnitVectorSet D s m := (Set.ext_iff.1 (preimage_dK_mul_Hs (D := D) (s := s) h) k).2 hk
      refine Subtype.ext (Units.ext ?_)
      show h.1.val * (pr hs k).1.val = (pr hs (dK h * k)).1.val
      rw [projection_val_eq_upperLeftBlock hs hk, projection_val_eq_upperLeftBlock hs hk', topA_dK_mul]
    rw [hν, Measure.map_map (continuous_const_mul h).measurable hp, Measure.map_congr e1,
      ← Measure.map_map hp hl, e2]⟩
  obtain ⟨c, hc⟩ : ∃ c : NNReal, ν = c • D.dk m :=
    ⟨_, Measure.isMulInvariant_eq_smul_of_compactSpace ν (D.dk m)⟩
  set t : ℕ → x.K := fun _ => s
  have hst : ∀ (j : ℕ) a, a ∈ Ann D.ψ (t j) → ‖a‖ < 1 := fun _ a ha => hs a ha
  have hN' : ∀ k, D.dk k Set.univ = ENNReal.ofReal ((D.dx {a : x.K | ‖a‖ ≤ 1}).toReal ^ (k * (k + 1) / 2) *
      ∏ i : Fin k, (1 - (qv x.v)⁻¹ ^ (i.val + 1))) := fun k => by
    rw [hN k, ← Fin.prod_univ_eq_prod_range (fun i => 1 - ((x.q : ℕ) : ℝ) ^ (-((i : ℤ) + 1)))]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg]
    rfl
  have hmo : Monotone fun j : ℕ => ‖t j‖ := fun _ _ _ => le_rfl
  have v1 := vol_P0 (m := m) D D.cont hst hmo (hN' m)
  have v2 := vol_P0 (m := m + 1) D D.cont hst hmo (hN' (m + 1))
  set A := D.dx.real (Ann D.ψ s)
  have hA : 0 < A := by
    obtain ⟨δ, δ0, hδ⟩ := Ann_ball D.cont s
    have hsub : Ann D.ψ s ⊆ closedBall 0 1 := fun a ha => mem_closedBall_zero_iff.2 (hs a ha).le
    refine ENNReal.toReal_pos ?_ ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
    exact ((measure_closedBall_pos _ _ δ0).trans_le (measure_mono hδ)).ne'
  set B : Set (RamanujanSelberg.KO x.v m) := vf ⁻¹' {h | P0 D.ψ t (of h)}
  have hB : IsClosed B := by
    have hc2 : IsClosed {h : Mx x m | P0 D.ψ t (of h)} := by
      simp only [P0, Set.setOf_forall, Set.setOf_and]
      refine isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.inter ?_ ?_
      · exact isClosed_le ((continuous_apply j).comp (continuous_apply i)).norm continuous_const
      · exact isClosed_iInter fun _ => IsClosed.preimage
          (f := fun h : Mx x m => h i j - (1 : Matrix (Fin m) (Fin m) x.K) i j)
          (Continuous.sub (f := fun h : Mx x m => h i j) (Continuous.comp (g := fun p : Fin m → x.K => p j)
            (f := fun h : Mx x m => h i) (continuous_apply j) (continuous_apply i)) continuous_const)
          (Ann_closed D.cont _)
    exact hc2.preimage vf_cont
  have hpre : pr hs ⁻¹' B ∩ LastRowNearUnitVectorSet D s m = vf ⁻¹' {h | P0 D.ψ t (of h)} := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_preimage, B, Set.mem_setOf_eq, P0, vf, of_apply]
    constructor
    · rintro ⟨hb, hk⟩ i j
      refine ⟨(integral_and_inv_integral_of_maximalCompact k).1 i j, fun hij => ?_⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · obtain ⟨j', rfl⟩ : ∃ j', j = Fin.castSucc j' := (Fin.eq_castSucc_or_eq_last j).resolve_right fun e => by
          rw [e] at hij; exact absurd hij (not_le.2 (Fin.castSucc_lt_last i'))
        have := (hb i' j').2 (Fin.castSucc_le_castSucc_iff.1 hij)
        rw [projection_val_eq_upperLeftBlock hs hk] at this
        simpa [topA, one_apply, t] using this
      · exact hk j
    · intro hb
      have hk : k ∈ LastRowNearUnitVectorSet D s m := fun j => (hb _ j).2 (Fin.le_last j)
      refine ⟨fun i j => ⟨(integral_and_inv_integral_of_maximalCompact (pr hs k)).1 i j, fun hij => ?_⟩, hk⟩
      rw [projection_val_eq_upperLeftBlock hs hk]
      simpa [topA, one_apply, t] using (hb _ _).2 (Fin.castSucc_le_castSucc_iff.2 hij)
  have hcA : (c : ℝ) = A ^ (m + 1) := by
    have e : ν.real B = (D.dk (m + 1)).real (vf ⁻¹' {h | P0 D.ψ t (of h)}) := by
      rw [measureReal_def, measureReal_def, hν, Measure.map_apply hp hB.measurableSet,
        Measure.restrict_apply (hp hB.measurableSet), hpre]
    rw [hc, v2, Fin.prod_univ_castSucc, measureReal_nnreal_smul_apply] at e
    simp only [Fin.val_castSucc, Fin.val_last, t, v1, B] at e
    rw [mul_comm] at e
    exact mul_left_cancel₀ (Finset.prod_pos fun i _ => pow_pos hA _).ne' e
  calc ∫ k in LastRowNearUnitVectorSet D s m, Ψ (pr hs k) ∂D.dk (m + 1) = ∫ k, Ψ k ∂ν :=
        (integral_map hp.aemeasurable hΨ.aestronglyMeasurable).symm
    _ = _ := by
      rw [hc, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, hcA, Complex.ofReal_pow]

end ArtinGaloisProofs.a5x_one
