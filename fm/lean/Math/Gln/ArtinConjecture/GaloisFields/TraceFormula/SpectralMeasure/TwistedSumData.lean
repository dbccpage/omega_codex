import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.SphericalParameters
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeRangeMeasurable
variable {k : Type} [Field k] [NumberField k]

def D {m : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (p : Fin m → CuspidalTwistClassIndex k) (t y : Fin m → ℝ) : ArtinGalois.Pair.Dat k := fun v =>
  if v ∈ Sg then 0 else ArtinGalois.Pair.ps (∑ j, (tw (p j) v (t j)).map fun z : ℂ => z * ((RamanujanSelberg.q v ^ (-y j) : ℝ) : ℂ))

theorem ps_add (a b : Multiset ℂ) (n : ℕ) : ArtinGalois.Pair.ps (a + b) n = ArtinGalois.Pair.ps a n + ArtinGalois.Pair.ps b n := by
  simp [ArtinGalois.Pair.ps]

theorem ps_sum {m : ℕ} (a : Fin m → Multiset ℂ) (n : ℕ) :
    ArtinGalois.Pair.ps (∑ j, a j) n = ∑ j, ArtinGalois.Pair.ps (a j) n := by
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [ArtinGalois.Pair.ps]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ps_add, ih]

theorem ps_map (a : Multiset ℂ) (c : ℂ) (n : ℕ) :
    ArtinGalois.Pair.ps (a.map fun z => z * c) n = c ^ n * ArtinGalois.Pair.ps a n := by
  simp only [ArtinGalois.Pair.ps, Multiset.map_map, Function.comp_def, mul_pow]
  rw [Multiset.sum_map_mul_right, mul_comm]

theorem q_ne (v : RamanujanSelberg.Pl k) : (RamanujanSelberg.q v : ℝ) ≠ 0 := by
  show ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≠ 0
  exact Nat.cast_ne_zero.2 (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

theorem D_apply {m : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (p : Fin m → CuspidalTwistClassIndex k) (t y : Fin m → ℝ) (v : RamanujanSelberg.Pl k) (hv : v ∉ Sg)
    (n : ℕ) : D Sg p t y v n = ∑ j, (((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((t j : ℂ) * Complex.I) *
      ((RamanujanSelberg.q v ^ (-y j) : ℝ) : ℂ)) ^ n * ArtinGalois.Pair.ps (RamanujanSelberg.satR (p j).c v) n := by
  simp only [D, if_neg hv, ps_sum, tw, ps_map, Multiset.map_map, Function.comp_def, mul_assoc]

theorem D_cont {m : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (p : Fin m → CuspidalTwistClassIndex k) :
    Continuous fun ty : (Fin m → ℝ) × (Fin m → ℝ) => D Sg p ty.1 ty.2 := by
  refine continuous_pi fun v => continuous_pi fun n => ?_
  by_cases hv : v ∈ Sg
  · simp only [D, if_pos hv]
    exact continuous_const
  · simp only [D_apply Sg p _ _ v hv n]
    refine continuous_finsetSum _ fun j _ => ((Continuous.mul ?_ ?_).pow n).mul continuous_const
    · refine Continuous.const_cpow ?_ (Or.inl (by exact_mod_cast q_ne v))
      exact ((Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)).mul continuous_const)
    · refine Complex.continuous_ofReal.comp ?_
      exact Continuous.rpow continuous_const ((continuous_apply j).comp continuous_snd).neg
        fun _ => Or.inl (q_ne v)

theorem measurableSet_range_of_sigmaCompact {X : Type} [TopologicalSpace X] [SigmaCompactSpace X] {g : X → ArtinGalois.Pair.Dat k}
    (hg : Continuous g) : MeasurableSet (Set.range g) := by
  rw [← Set.image_univ, ← iUnion_compactCovering, Set.image_iUnion]
  exact MeasurableSet.iUnion fun n => ((isCompact_compactCovering X n).image hg).measurableSet

end ArtinGaloisProofs.SatakeRangeMeasurable
