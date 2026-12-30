import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.LevelStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.LevelOne
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers
variable {k : Fld} [NumberField k] [IsCMField k]

theorem colMix_apply_top {N r : ℕ} (h : 2 * r < N) (u : RamanujanSelberg.G k r) (f : QL.OffBlockIndex N r → RamanujanSelberg.Ad k) (p : QL.OffBlockIndex N r)
    (hp : p.1.1.val < r) : colMix h u f p = ∑ m : Fin r, u.val ⟨p.1.1.val, hp⟩ m * f ⟨(Fin.castLE (by omega) m, p.1.2), by
      obtain ⟨q1, q2, q3, q4⟩ := p.2
      refine ⟨?_, q2, ?_, ?_⟩
      · rw [Fin.lt_def]; simp only [Fin.val_castLE]; omega
      · simp only [Fin.val_castLE]; omega
      · simp only [Fin.val_castLE]; omega⟩ := by
  simp only [colMix, dif_pos hp]

theorem colMix_apply_low {N r : ℕ} (h : 2 * r < N) (u : RamanujanSelberg.G k r) (f : QL.OffBlockIndex N r → RamanujanSelberg.Ad k) (p : QL.OffBlockIndex N r)
    (hp : ¬ p.1.1.val < r) : colMix h u f p = f p := by
  simp only [colMix, dif_neg hp]

theorem colMix_add {N r : ℕ} (h : 2 * r < N) (u : RamanujanSelberg.G k r) (f g : QL.OffBlockIndex N r → RamanujanSelberg.Ad k) :
    colMix h u (f + g) = colMix h u f + colMix h u g := by
  funext p
  by_cases hp : p.1.1.val < r
  · simp only [Pi.add_apply, colMix_apply_top h u _ p hp, mul_add, Finset.sum_add_distrib]
  · simp only [Pi.add_apply, colMix_apply_low h u _ p hp]

theorem colMix_mul {N r : ℕ} (h : 2 * r < N) (u v : RamanujanSelberg.G k r) (f : QL.OffBlockIndex N r → RamanujanSelberg.Ad k) :
    colMix h v (colMix h u f) = colMix h (v * u) f := by
  funext p
  by_cases hp : p.1.1.val < r
  · rw [colMix_apply_top h v _ p hp, colMix_apply_top h (v * u) _ p hp]
    have e : ∀ m : Fin r, colMix h u f ⟨(Fin.castLE (by omega) m, p.1.2), by
        obtain ⟨q1, q2, q3, q4⟩ := p.2
        refine ⟨?_, q2, ?_, ?_⟩
        · rw [Fin.lt_def]; simp only [Fin.val_castLE]; omega
        · simp only [Fin.val_castLE]; omega
        · simp only [Fin.val_castLE]; omega⟩ = ∑ l : Fin r, u.val m l * f ⟨(Fin.castLE (by omega) l, p.1.2), by
        obtain ⟨q1, q2, q3, q4⟩ := p.2
        refine ⟨?_, q2, ?_, ?_⟩
        · rw [Fin.lt_def]; simp only [Fin.val_castLE]; omega
        · simp only [Fin.val_castLE]; omega
        · simp only [Fin.val_castLE]; omega⟩ := fun m => by
      rw [colMix_apply_top h u _ _ (by simp)]
      rfl
    simp only [e, Units.val_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · rw [colMix_apply_low h v _ p hp, colMix_apply_low h u _ p hp, colMix_apply_low h (v * u) _ p hp]

theorem colMix_one {N r : ℕ} (h : 2 * r < N) (f : QL.OffBlockIndex N r → RamanujanSelberg.Ad k) : colMix h (1 : RamanujanSelberg.G k r) f = f := by
  funext p
  by_cases hp : p.1.1.val < r
  · rw [colMix_apply_top h 1 _ p hp, Finset.sum_eq_single (⟨p.1.1.val, hp⟩ : Fin r)]
    · rw [Units.val_one, Matrix.one_apply_eq, one_mul]
      congr 1
    · intro m _ hm
      rw [Units.val_one, Matrix.one_apply_ne (fun e => hm e.symm), zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [colMix_apply_low h 1 _ p hp]

theorem colMix_cont {N r : ℕ} (h : 2 * r < N) (u : RamanujanSelberg.G k r) : Continuous (colMix (k := k) h u) := by
  refine continuous_pi fun p => ?_
  by_cases hp : p.1.1.val < r
  · simp only [colMix, dif_pos hp]
    exact continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_apply _)
  · simp only [colMix, dif_neg hp]
    exact continuous_apply p

def colMixE {N r : ℕ} (h : 2 * r < N) (u : RamanujanSelberg.G k r) : (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) ≃ₜ+ (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) where
  toFun := colMix h u
  invFun := colMix h u⁻¹
  left_inv f := by rw [colMix_mul, inv_mul_cancel, colMix_one]
  right_inv f := by rw [colMix_mul, mul_inv_cancel, colMix_one]
  map_add' f g := colMix_add h u f g
  continuous_toFun := colMix_cont h u
  continuous_invFun := colMix_cont h u⁻¹

def sndW (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+* w.adicCompletion k := (AutomorphicRepresentationsGL.ev w).comp (RingHom.snd _ _)

def W1 (K₀ : Set (InfiniteAdeleRing k)) : Set (RamanujanSelberg.Ad k) := {y | y.1 ∈ K₀ ∧ y.2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k}

theorem colMix_W {N r : ℕ} (h : 2 * r < N) (u : RamanujanSelberg.G k r) (hu1 : ∀ i j, (u.val i j).1 = if i = j then 1 else 0)
    (hKO : ∀ v, cpt v u ∈ RamanujanSelberg.KO v r) (K₀ : Set (InfiniteAdeleRing k)) (f : QL.OffBlockIndex N r → RamanujanSelberg.Ad k)
    (hf : ∀ p, f p ∈ W1 K₀) (p : QL.OffBlockIndex N r) : colMix h u f p ∈ W1 K₀ := by
  by_cases hp : p.1.1.val < r
  · rw [colMix_apply_top h u f p hp]
    constructor
    · have e : adeleInfinitePartRingHom (∑ m : Fin r, u.val ⟨p.1.1.val, hp⟩ m * f ⟨(Fin.castLE (by omega) m, p.1.2), by
          obtain ⟨q1, q2, q3, q4⟩ := p.2
          refine ⟨?_, q2, ?_, ?_⟩
          · rw [Fin.lt_def]; simp only [Fin.val_castLE]; omega
          · simp only [Fin.val_castLE]; omega
          · simp only [Fin.val_castLE]; omega⟩) = adeleInfinitePartRingHom (f p) := by
        rw [map_sum, Finset.sum_eq_single (⟨p.1.1.val, hp⟩ : Fin r)]
        · rw [map_mul]
          show (u.val _ _).1 * _ = _
          rw [hu1, if_pos rfl, one_mul]
          rfl
        · intro m _ hm
          rw [map_mul]
          show (u.val _ _).1 * _ = _
          rw [hu1, if_neg (fun e => hm e.symm), zero_mul]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      show adeleInfinitePartRingHom _ ∈ K₀
      rw [e]
      exact (hf p).1
    · refine AutomorphicRepresentationsGL.mem_integralFiniteAdeles.mpr fun w => ?_
      show ‖sndW w _‖ ≤ 1
      refine (Valued.toNormedField.norm_le_one_iff).mpr ?_
      rw [map_sum]
      refine Valuation.map_sum_le _ fun m _ => ?_
      rw [map_mul, map_mul]
      have h1 : Valued.v (sndW w (u.val ⟨p.1.1.val, hp⟩ m)) ≤ 1 := valued_entry_le_one_of_mem_integralGL₂ (hKO w) _ _
      have h2 := (Valued.toNormedField.norm_le_one_iff).mp (AutomorphicRepresentationsGL.mem_integralFiniteAdeles.mp (hf ⟨(Fin.castLE (by omega) m, p.1.2), by
          obtain ⟨q1, q2, q3, q4⟩ := p.2
          refine ⟨?_, q2, ?_, ?_⟩
          · rw [Fin.lt_def]; simp only [Fin.val_castLE]; omega
          · simp only [Fin.val_castLE]; omega
          · simp only [Fin.val_castLE]; omega⟩).2 w)
      calc _ ≤ (1 : WithZero (Multiplicative ℤ)) * 1 := mul_le_mul' h1 h2
        _ = 1 := one_mul 1
  · rw [colMix_apply_low h u f p hp]
    exact hf p

theorem invM : ArtinGalois.AutomorphicHeckeAnalysis.SliceLevelInvariance.InvM := by
  intro k _ _ μ hμ N r h u hu1 hKO
  haveI := hμ
  obtain ⟨K₀, hK₀c, hK₀n⟩ := exists_compact_mem_nhds (0 : InfiniteAdeleRing k)
  have hW1n : W1 K₀ ∈ 𝓝 (0 : RamanujanSelberg.Ad k) := by
    have e : W1 K₀ = Prod.fst ⁻¹' K₀ ∩ Prod.snd ⁻¹' (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) := rfl
    rw [e]
    exact Filter.inter_mem (continuous_fst.continuousAt.preimage_mem_nhds hK₀n)
      (continuous_snd.continuousAt.preimage_mem_nhds (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.mem_nhds (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k).zero_mem))
  have hW1c : IsCompact (W1 K₀) := hK₀c.prod AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄
  have hW1m : MeasurableSet (W1 K₀) := hW1c.isClosed.measurableSet
  let W : Set (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) := Set.univ.pi fun _ => W1 K₀
  have hWm : MeasurableSet W := MeasurableSet.univ_pi fun _ => hW1m
  have hνW : (Measure.pi fun _ : QL.OffBlockIndex N r => μ) W = ∏ _p : QL.OffBlockIndex N r, μ (W1 K₀) := Measure.pi_pi _ _
  have h0 : (Measure.pi fun _ : QL.OffBlockIndex N r => μ) W ≠ 0 := by
    rw [hνW]; exact Finset.prod_ne_zero_iff.mpr fun _ _ => (Measure.measure_pos_of_mem_nhds μ hW1n).ne'
  have htop : (Measure.pi fun _ : QL.OffBlockIndex N r => μ) W ≠ ⊤ := by
    rw [hνW]; exact ENNReal.prod_ne_top fun _ _ => hW1c.measure_lt_top.ne
  have hpre : (colMixE h u) ⁻¹' W = W := by
    ext f
    simp only [Set.mem_preimage, W, Set.mem_univ_pi]
    constructor
    · intro hf p
      have := colMix_W h u⁻¹ (inv_fst u hu1) (fun v => by rw [map_inv]; exact inv_mem (hKO v)) K₀ _ hf p
      have e : colMix h u⁻¹ (colMixE h u f) = f := by
        show colMix h u⁻¹ (colMix h u f) = f
        rw [colMix_mul, inv_mul_cancel, colMix_one]
      rwa [e] at this
    · intro hf p
      exact colMix_W h u hu1 hKO K₀ f hf p
  haveI : (Measure.map (colMixE h u) (Measure.pi fun _ : QL.OffBlockIndex N r => μ)).IsAddHaarMeasure :=
    (colMixE h u).isAddHaarMeasure_map _
  have hsm := Measure.isAddLeftInvariant_eq_smul (Measure.map (colMixE h u) (Measure.pi fun _ : QL.OffBlockIndex N r => μ))
    (Measure.pi fun _ : QL.OffBlockIndex N r => μ)
  have hmW : Measure.map (colMixE h u) (Measure.pi fun _ : QL.OffBlockIndex N r => μ) W = (Measure.pi fun _ : QL.OffBlockIndex N r => μ) W := by
    rw [Measure.map_apply (show Measurable (colMixE h u) from (colMix_cont h u).measurable) hWm, hpre]
  have hc : (Measure.map (colMixE h u) (Measure.pi fun _ : QL.OffBlockIndex N r => μ)).addHaarScalarFactor
      (Measure.pi fun _ : QL.OffBlockIndex N r => μ) = 1 := by
    have := congrArg (fun m : Measure (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) => m W) hsm
    simp only [Measure.coe_nnreal_smul_apply] at this
    rw [hmW] at this
    have h1 : (1 : ENNReal) * (Measure.pi fun _ : QL.OffBlockIndex N r => μ) W =
        ((Measure.map (colMixE h u) (Measure.pi fun _ : QL.OffBlockIndex N r => μ)).addHaarScalarFactor
          (Measure.pi fun _ : QL.OffBlockIndex N r => μ) : ENNReal) * (Measure.pi fun _ : QL.OffBlockIndex N r => μ) W := by
      rw [one_mul]; exact this
    have := ((ENNReal.mul_left_inj h0 htop).mp h1).symm
    exact_mod_cast this
  refine ⟨(colMixE h u).toHomeomorph.toMeasurableEquiv, rfl, (colMixE h u).continuous.measurable, ?_⟩
  show Measure.map (colMixE h u) (Measure.pi fun _ : QL.OffBlockIndex N r => μ) = _
  rw [hsm, hc, one_smul]

end ArtinGaloisProofs.SliceMinorEstimates
