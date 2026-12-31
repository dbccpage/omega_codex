import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.UltrametricProducts
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.rks_nu

section core
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

theorem exists_small (v : HeightOneSpectrum (𝓞 F)) : ∃ t : v.adicCompletion F, t ≠ 0 ∧ ‖t‖ < 1 := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine ⟨FinitePlace.embedding v (algebraMap (𝓞 F) F z), ?_, (FinitePlace.norm_lt_one_iff_mem F v z).2 hz⟩
  exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).2 hz0)

theorem valued_le_one_iff_norm_le_one (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) : Valued.v x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [FinitePlace.norm_def, ← NNReal.coe_one, NNReal.coe_le_coe,
    ← (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le, map_one]

@[instance_reducible]
def nontriviallyNormedFieldStructure (v : HeightOneSpectrum (𝓞 F)) : NontriviallyNormedField (v.adicCompletion F) :=
  NontriviallyNormedField.ofNormNeOne (by
    obtain ⟨t, h0, h1⟩ := exists_small v
    exact ⟨t, h0, h1.ne⟩)

variable {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K}

theorem localNorm_eq_algebraNorm (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) :
    e.nm = fun a => @Algebra.norm (v.adicCompletion F) (w.adicCompletion K) _ _ e.f.toAlgebra a := rfl

theorem continuous_localNorm₃ (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) : Continuous e.nm := by
  rw [localNorm_eq_algebraNorm]
  letI := e.f.toAlgebra
  letI : NontriviallyNormedField (v.adicCompletion F) := nontriviallyNormedFieldStructure v
  by_cases hfin : Module.Finite (v.adicCompletion F) (w.adicCompletion K)
  · let b := Module.finBasis (v.adicCompletion F) (w.adicCompletion K)
    have : ContinuousSMul (v.adicCompletion F) (w.adicCompletion K) := ⟨by
      show Continuous fun p : v.adicCompletion F × w.adicCompletion K => e.f p.1 * p.2
      exact (e.cont.comp continuous_fst).mul continuous_snd⟩
    have hc : ∀ i, Continuous (b.coord i) := fun i => LinearMap.continuous_of_finiteDimensional _
    have : (fun a => Algebra.norm (v.adicCompletion F) a) = fun a => (Algebra.leftMulMatrix b a).det :=
      funext fun a => Algebra.norm_eq_matrix_det b a
    rw [this]
    refine Continuous.matrix_det ?_
    refine continuous_matrix fun i j => ?_
    simp only [Algebra.leftMulMatrix_eq_repr_mul, ← Module.Basis.coord_apply]
    exact (hc i).comp (continuous_id.mul continuous_const)
  · simp only [Algebra.norm_eq_one_of_not_module_finite hfin]
    exact continuous_const

theorem localNorm_mul (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) (a b : w.adicCompletion K) : e.nm (a * b) = e.nm a * e.nm b := by
  rw [localNorm_eq_algebraNorm]; letI := e.f.toAlgebra; exact map_mul _ a b

theorem localNorm_one (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) : e.nm 1 = 1 := by
  rw [localNorm_eq_algebraNorm]; letI := e.f.toAlgebra; exact map_one _

end core

section bound
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K}

theorem norm_localNorm_le_one₂ (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) (y : w.adicCompletion K) (hy : ‖y‖ ≤ 1) : ‖e.nm y‖ ≤ 1 := by
  have hc := continuous_localNorm₃ e
  rw [localNorm_eq_algebraNorm] at hc ⊢
  letI := e.f.toAlgebra
  by_cases hfin : Module.Finite (v.adicCompletion F) (w.adicCompletion K)
  · set N := Algebra.norm (v.adicCompletion F) (S := w.adicCompletion K) with hN
    have h0 : N 0 = 0 := Algebra.norm_zero
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hc 0 1 one_pos
    obtain ⟨s, hs0, hs1⟩ := exists_small w
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hs1
    have ht0 : s ^ n ≠ 0 := pow_ne_zero _ hs0
    have hNt : N (s ^ n) ≠ 0 := by
      intro h
      have := map_mul N (s ^ n) (s ^ n)⁻¹
      rw [mul_inv_cancel₀ ht0, map_one, h, zero_mul] at this
      exact one_ne_zero this
    have hpos : 0 < ‖N (s ^ n)‖ := norm_pos_iff.2 hNt
    by_contra hgt
    rw [not_le] at hgt
    have key : ∀ m : ℕ, ‖N (s ^ n)‖ * ‖N y‖ ^ m < 1 := by
      intro m
      have hm : dist (s ^ n * y ^ m) 0 < δ := by
        rw [dist_zero_right, norm_mul, norm_pow, norm_pow]
        calc ‖s‖ ^ n * ‖y‖ ^ m ≤ ‖s‖ ^ n * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hy
          _ < δ := by rw [mul_one]; exact hn
      have := hball _ hm
      rw [h0, dist_zero_right, map_mul, norm_mul, map_pow N y m, norm_pow] at this
      exact this
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / ‖N (s ^ n)‖) hgt
    have := key m
    rw [div_lt_iff₀ hpos] at hm
    linarith
  · simp [Algebra.norm_eq_one_of_not_module_finite hfin]

theorem norm_nm_eq_one₂ (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) (y : w.adicCompletion K) (hy : ‖y‖ = 1) : ‖e.nm y‖ = 1 := by
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have h1 := norm_localNorm_le_one₂ e y hy.le
  have h2 := norm_localNorm_le_one₂ e y⁻¹ (by rw [norm_inv, hy, inv_one])
  have h3 : e.nm y * e.nm y⁻¹ = 1 := by rw [← localNorm_mul, mul_inv_cancel₀ hy0, localNorm_one]
  have h4 : ‖e.nm y‖ * ‖e.nm y⁻¹‖ = 1 := by rw [← norm_mul, h3, norm_one]
  have h5 : 0 ≤ ‖e.nm y⁻¹‖ := norm_nonneg _
  have h6 : 0 ≤ ‖e.nm y‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 h6]

theorem mem_int_iff (v : RamanujanSelberg.Pl F) (x : v.adicCompletion F) : x ∈ v.adicCompletionIntegers F ↔ ‖x‖ ≤ 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, valued_le_one_iff_norm_le_one]

def nmI (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) : w.adicCompletionIntegers K →* v.adicCompletionIntegers F where
  toFun y := ⟨e.nm y, (mem_int_iff v _).2 (norm_localNorm_le_one₂ e _ ((mem_int_iff w _).1 y.2))⟩
  map_one' := Subtype.ext (localNorm_one e)
  map_mul' a b := Subtype.ext (localNorm_mul e a b)

theorem coe_localIntegerNorm (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) (y : w.adicCompletionIntegers K) :
    ((nmI e y : v.adicCompletionIntegers F) : v.adicCompletion F) = e.nm y := rfl

theorem continuous_localIntegerNorm (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) : Continuous (nmI e) :=
  Continuous.subtype_mk ((continuous_localNorm₃ e).comp continuous_subtype_val) _

theorem continuous_unitsMap_localIntegerNorm (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) : Continuous (Units.map (nmI e)) :=
  Continuous.units_map _ (continuous_localIntegerNorm e)

end bound
end ArtinGaloisProofs.rks_nu
