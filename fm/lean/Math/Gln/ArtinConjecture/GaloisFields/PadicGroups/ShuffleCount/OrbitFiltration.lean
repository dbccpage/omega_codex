import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShuffleCount.TestFunctions
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetEigenspace.JointEigenspace
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter MeasureTheory
open scoped Classical Pointwise Matrix ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShuffleOrbitFiltration
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet Equiv ArtinGaloisProofs.f43
open ArtinGalois.ParahoricJacquetModule (ParahoricCongruenceSubgroup)

variable {x : LocalCorrespondence.LF} {n i c : ℕ} {C : Fin n → (x.Kˣ →* ℂˣ)} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}

theorem blk_tri_inv {b : GL (Fin n) x.K} (hb : b.val.BlockTriangular id) : (b⁻¹).val.BlockTriangular id := by
  have : Invertible b.val := b.invertible
  rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hb

theorem testFunction_borel_mul (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {w : Shuffle₂ n i} (hadm : Adm C χ w) {b : GL (Fin n) x.K}
    (hb : b.val.BlockTriangular id) (g : GL (Fin n) x.K) : fw C c ϖ χ w (b * g) = dlt C b * fw C c ϖ χ w g := by
  by_cases h : ∃ p : GL (Fin n) x.K × GL (Fin n) x.K, p.1.val.BlockTriangular id ∧ p.2 ∈ ParahoricCongruenceSubgroup i c ϖ ∧ g = p.1 * P0 w.1 * p.2
  · obtain ⟨⟨b', j⟩, hb', hj, rfl⟩ := h
    rw [show b * (b' * P0 w.1 * j) = (b * b') * P0 w.1 * j by group,
      testFunction_apply hχ hc hadm (by rw [Units.val_mul]; exact hb.mul hb') hj, testFunction_apply hχ hc hadm hb' hj, borelCharacter_mul₂ hb hb', mul_assoc]
  · rw [show fw C c ϖ χ w g = 0 from dif_neg h, mul_zero]
    refine dif_neg fun ⟨⟨b', j⟩, hb', hj, e⟩ => h ⟨(b⁻¹ * b', j), by rw [Units.val_mul]; exact (blk_tri_inv hb).mul hb', hj, ?_⟩
    show g = b⁻¹ * b' * P0 w.1 * j
    rw [show g = b⁻¹ * (b * g) by group, e]; group

theorem testFunction_mul_right_of_mem_Jc (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {w : Shuffle₂ n i} (hadm : Adm C χ w) {k : GL (Fin n) x.K}
    (hk : k ∈ ParahoricCongruenceSubgroup i c ϖ) (g : GL (Fin n) x.K) : fw C c ϖ χ w (g * k) = χ (secondBlockDet i k) * fw C c ϖ χ w g := by
  by_cases h : ∃ p : GL (Fin n) x.K × GL (Fin n) x.K, p.1.val.BlockTriangular id ∧ p.2 ∈ ParahoricCongruenceSubgroup i c ϖ ∧ g = p.1 * P0 w.1 * p.2
  · obtain ⟨⟨b', j⟩, hb', hj, rfl⟩ := h
    rw [mul_assoc, testFunction_apply hχ hc hadm hb' (mul_mem hj hk), testFunction_apply hχ hc hadm hb' hj,
      chi_cong hχ (a := secondBlockDet i j * secondBlockDet i k) (by rw [map_mul, valuation_secondBlockDet_parahoricCongruence hχ.1 hc hj, valuation_secondBlockDet_parahoricCongruence hχ.1 hc hk, one_mul])
        (secondBlockDet_mul_congr hχ.1 hj hk), map_mul]
    ring
  · rw [show fw C c ϖ χ w g = 0 from dif_neg h, mul_zero]
    refine dif_neg fun ⟨⟨b', j⟩, hb', hj, e⟩ => h ⟨(b', j * k⁻¹), hb', mul_mem hj (inv_mem hk), ?_⟩
    show g = b' * P0 w.1 * (j * k⁻¹)
    rw [show g = g * k * k⁻¹ by group, e]; group

theorem testFunction_mem_principalSeries (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {w : Shuffle₂ n i} (hadm : Adm C χ w) : fw C c ϖ χ w ∈ PS C := by
  refine Submodule.subset_span ⟨?_, fun b g hb => testFunction_borel_mul hχ hc hadm hb g⟩
  let ε : ℝ := ‖(ϖ : x.K) ^ c‖
  have hε : 0 < ε := norm_pos_iff.2 (pow_ne_zero _ ϖ.ne_zero)
  have hco : ∀ a b : Fin n, Continuous fun k : GL (Fin n) x.K => k.val a b := fun a b =>
    Units.continuous_val.matrix_elem a b
  have hd : Continuous fun k : GL (Fin n) x.K => secondBlockDet i k :=
    (Units.continuous_val.matrix_submatrix _ _).matrix_det
  let U : Set (GL (Fin n) x.K) := {k | k ∈ RamanujanSelberg.KO x.v n ∧ (∀ a b : Fin n, i ≤ a.val → b.val < i → ‖k.val a b‖ < ε) ∧
    ‖secondBlockDet i k - 1‖ < ε}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_and, Set.ofPred_forall]
    refine IsOpen.inter ?_ (IsOpen.inter ?_ (isOpen_lt ((hd.sub continuous_const).norm) continuous_const))
    · rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open
    · exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ =>
        isOpen_iInter_of_finite fun _ => isOpen_lt (hco a b).norm continuous_const
  let S : Subgroup (GL (Fin n) x.K) := ArtinGaloisProofs.JacquetEigenFiniteDim.vectorStabilizer₈ (rr (x := x) (n := n)) (fw C c ϖ χ w)
  have hUS : U ⊆ S := fun k ⟨h1, h2, h3⟩ => funext fun g => by
    show fw C c ϖ χ w (g * k) = _
    rw [testFunction_mul_right_of_mem_Jc hχ hc hadm (mem_parahoricCongruence_iff.2 ⟨h1, fun a b ha hb => Valued.toNormedField.norm_le_iff.1 (h2 a b ha hb).le⟩),
      hχ.2.2 _ (Valued.toNormedField.norm_le_iff.1 h3.le), one_mul]
  have h1 : (1 : GL (Fin n) x.K) ∈ U := ⟨one_mem _, fun a b ha hb => by
    rw [Units.val_one, Matrix.one_apply_ne (fun e => by subst e; omega), norm_zero]; exact hε,
    by rw [secondBlockDet_one, sub_self, norm_zero]; exact hε⟩
  have hS : IsOpen (S : Set (GL (Fin n) x.K)) :=
    S.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (hU.mem_nhds h1) hUS)
  convert hS using 1
  ext k
  exact ⟨fun h => funext h, fun h g => congrFun h g⟩

theorem testFunction_mem_integralLeviEigenspace (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {w : Shuffle₂ n i} (hadm : Adm C χ w) :
    (⟨fw C c ϖ χ w, testFunction_mem_principalSeries hχ hc hadm⟩ : PS C) ∈ IntegralLeviEigenspace C i χ := fun l hl g => testFunction_mul_right_of_mem_Jc hχ hc hadm (mem_parahoricCongruence_of_integralLevi hl) g

theorem testFunction_eq_zero_of_wt_le_of_ne (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {w w' : Shuffle₂ n i} (h : wt w' ≤ wt w) (hne : w' ≠ w)
    {l : GL (Fin n) x.K} (hl : IsLev i l) (u : RamanujanSelberg.Blk n i → x.K) : fw C c ϖ χ w (P0 w'.1 * l * RamanujanSelberg.uni u) = 0 := by
  refine dif_neg fun ⟨⟨b, j⟩, hb, hj, e⟩ => ?_
  have e' : b⁻¹ * P0 w'.1 * l * RamanujanSelberg.uni u = P0 w.1 * j := by
    calc b⁻¹ * P0 w'.1 * l * RamanujanSelberg.uni u = b⁻¹ * (P0 w'.1 * l * RamanujanSelberg.uni u) := by group
      _ = _ := by rw [e]; group
  have hm : mu w (b⁻¹ * P0 w'.1 * l * RamanujanSelberg.uni u) ≠ 0 := by
    rw [e']
    have e2 : mu w (P0 w.1 * j) = (j.val.submatrix (fun a : {a : Fin n // a.val < i} => a.1)
        (fun a : {a : Fin n // a.val < i} => a.1)).det := by
      unfold mu; congr 1
      exact Matrix.ext fun a d => by
        rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
        conv_rhs => rw [show j = (P0 w.1)⁻¹ * (P0 w.1 * j) by group, P0_inv]
    rw [e2]
    intro h0
    have := valuation_firstBlockDet_eq_one hχ.1 hc hj
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨h1, h2⟩ := mu_ne (blk_tri_inv hb) hl u hm
  exact hne (h2 (le_antisymm h1 h)).symm

theorem testFunction_vanishes_below_weight (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) (w : Shuffle₂ n i) : Van i (wt w) (fw C c ϖ χ w) :=
  fun w' hw l u hl => testFunction_eq_zero_of_wt_le_of_ne hχ hc hw.le (fun e => lt_irrefl _ (e ▸ hw)) hl u

theorem transversalIntegral_testFunction (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {w : Shuffle₂ n i} (hadm : Adm C χ w) : TransversalIntegral w (fw C c ϖ χ w) = 1 := by
  have e : (fun z : TransversalCoordinates w → x.K => fw C c ϖ χ w (P0 w.1 * RamanujanSelberg.uni (ext w z))) =
      (Ball 0).indicator fun _ => (1 : ℂ) := funext fun z => by
    by_cases hz : z ∈ Ball 0
    · rw [Set.indicator_of_mem hz]
      have hu : ∀ p, Valued.v (ext w z p) ≤ 1 := fun p => by
        rw [ext]; split_ifs with hp
        · exact Valued.toNormedField.norm_le_one_iff.1 (by simpa using hz ⟨p, hp⟩)
        · simp
      have := testFunction_apply (C := C) hχ hc hadm (b := 1) (j := RamanujanSelberg.uni (ext w z)) Matrix.blockTriangular_one (blockUnipotent_mem_parahoricCongruence hu)
      have d2 : secondBlockDet i (RamanujanSelberg.uni (ext w z)) = 1 := by
        have := secondBlockDet_blockUnipotent_mul (ext w z) (1 : GL (Fin n) x.K)
        rwa [mul_one, secondBlockDet_one] at this
      rw [one_mul, d2, map_one, mul_one] at this
      rw [this, dlt]
      exact Finset.prod_eq_one fun k _ => by rw [Units.val_one, Matrix.one_apply_eq, fac_one]
    · rw [Set.indicator_of_notMem hz]
      refine dif_neg fun ⟨⟨b, j⟩, hb, hj, e⟩ => hz fun p => ?_
      have hK := mem_parahoricCongruence_iff.1 hj
      have := bound (u := ext w z) (k := j) (ε := 1) ((isShuffleUpperTriangular_conj_iff (b := b⁻¹)).2 (blk_tri_inv hb))
        (fun a d => Valued.toNormedField.norm_le_one_iff.2 ((mem_integralGL_iff_hasIntegralEntries.1 hK.1).1 a d))
        (show (P0 w.1)⁻¹ * b⁻¹ * P0 w.1 * RamanujanSelberg.uni (ext w z) = j by
          calc _ = (P0 w.1)⁻¹ * b⁻¹ * (P0 w.1 * RamanujanSelberg.uni (ext w z)) := by group
            _ = _ := by rw [e]; group) one_pos
        (le_of_eq (ArtinGaloisProofs.f43.norm_one_iff.2 (valuation_firstBlockDet_eq_one hχ.1 hc hj)).symm) p.1 p.2
      simpa [ext, p.2] using this
  rw [TransversalIntegral, e, integral_indicator (ball_measurable _ 0), setIntegral_const, ball_meas]
  simp

theorem transversalIntegral_add {f g : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) (hg : g ∈ PS C) (w : Shuffle₂ n i)
    (h1 : Van i (wt w) f) (h2 : Van i (wt w) g) : TransversalIntegral w (f + g) = TransversalIntegral w f + TransversalIntegral w g := by
  have h3 : Van i (wt w) (f + g) := fun w' hw l u hl => by
    show f _ + g _ = 0
    rw [h1 w' hw l u hl, h2 w' hw l u hl, add_zero]
  obtain ⟨m, ⟨e1, e2⟩, e3⟩ := (((ballIntegral_eq_volume_mul_transversalIntegral hf w h1).and (ballIntegral_eq_volume_mul_transversalIntegral hg w h2)).and (ballIntegral_eq_volume_mul_transversalIntegral (add_mem hf hg) w h3)).exists
  simp only [Pi.add_apply] at e3
  rw [integral_add (integ hf _ m) (integ hg _ m), e1, e2, ← mul_add] at e3
  exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (ball_pos _ m).ne') e3).symm

def VanishingBelowSubmodule (C : Fin n → (x.Kˣ →* ℂˣ)) (i r : ℕ) : Submodule ℂ (PS C) where
  carrier := {f | Van i r f.1}
  add_mem' := fun {a b} ha hb w hw l u hl => by
    show a.1 _ + b.1 _ = 0
    rw [ha w hw l u hl, hb w hw l u hl, add_zero]
  zero_mem' := fun w _ l u _ => rfl
  smul_mem' := fun a f hf w hw l u hl => by
    show a * f.1 _ = 0
    rw [hf w hw l u hl, mul_zero]

def TransversalIntegralLinearMap (C : Fin n → (x.Kˣ →* ℂˣ)) (w : Shuffle₂ n i) : VanishingBelowSubmodule C i (wt w) →ₗ[ℂ] ℂ where
  toFun f := TransversalIntegral w f.1.1
  map_add' f g := transversalIntegral_add f.1.2 g.1.2 w f.2 g.2
  map_smul' a f := transversalIntegral_smul w a f.1.1

theorem transversalIntegral_eq_of_mk_eq (h : Stab (PS C)) {z z' : PS C} (w : Shuffle₂ n i) (h1 : Van i (wt w) z.1) (h2 : Van i (wt w) z'.1)
    (e : (Submodule.Quotient.mk z : JacquetModuleOfRep (restrictedRightTranslation (PS C) h) i) = Submodule.Quotient.mk z') : TransversalIntegral w z.1 = TransversalIntegral w z'.1 := by
  have := transversalIntegral_eq_zero_of_mem_NKerG h ((Submodule.Quotient.eq _).1 e) w ((VanishingBelowSubmodule C i (wt w)).sub_mem (x := z) (y := z') h1 h2)
  have e2 := map_sub (TransversalIntegralLinearMap C w) ⟨z, h1⟩ ⟨z', h2⟩
  exact sub_eq_zero.1 (e2.symm.trans this)

end ArtinGaloisProofs.ShuffleOrbitFiltration
