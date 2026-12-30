import Gln.GaussianModel.AllRanks.TestFunctions.Fourier
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.BasicFunctions

noncomputable section

namespace Grand

open MeasureTheory Filter Topology Set Automorphic
open GaussianFoundations.Ideles (Adele arch withArch)
open scoped SchwartzMap Matrix

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

namespace 𝔸

def toHomeo : 𝔸 ≃ₜ+ Adele ℚ := ⟨toAdele.toAddEquiv, continuous_toAdele, continuous_toAdele_symm⟩

theorem measurePreserving_toAdele : MeasurePreserving toAdele := by
  have m := continuous_toAdele.measurable
  have e : volume.map toAdele = _ := Measure.isAddLeftInvariant_eq_smul (volume.map toHomeo) volume
  have := volume_eq_one (ι := Unit) (.univ_pi fun _ => GaussianFoundations.Ideles.measurableSet_domain.preimage m) fun x => by
    simpa only [mem_univ_pi, mem_preimage, Pi.add_apply, map_add, rat_apply, toAdele_algebraMap, Tate.rat_apply] using Tate.existsUnique_rat (toAdele <| x ·)
  rw [volume_pi_pi, Fintype.prod_unique, ← Measure.map_apply m GaussianFoundations.Ideles.measurableSet_domain, e, Measure.coe_nnreal_smul_apply,
    GaussianFoundations.Ideles.volume_domain, mul_one, ENNReal.coe_eq_one] at this
  exact ⟨m, by rw [e, this, one_smul]⟩

theorem measurePreserving_toAdele_pi : MeasurePreserving fun (x : ι → 𝔸) i => toAdele (x i) := volume_preserving_pi fun _ => measurePreserving_toAdele

theorem integral_toAdele (f : (ι → Adele ℚ) → E) : ∫ x : ι → 𝔸, f (fun i => toAdele (x i)) = ∫ z, f z :=
  measurePreserving_toAdele_pi.integral_comp (MeasurableEquiv.piCongrRight fun _ : ι => toHomeo.toHomeomorph.toMeasurableEquiv).measurableEmbedding f

@[simp] theorem psi_toAdele (x : 𝔸) : Tate.psi (toAdele x) = psi x := by
  obtain ⟨q, m⟩ := exists_sub_mem_Zhat x.2
  have a := Tate.psi_integral ((toAdele_mem_integral (x := x - algebraMap ℚ 𝔸 q)).2 m)
  have b : Tate.tr (F := ℚ) 1 = 1 := by
    rw [← map_one (NumberField.mixedEmbedding ℚ), Tate.tr_embedding]; exact (congrArg Rat.cast (Algebra.trace_self_apply (1 : ℚ))).trans Rat.cast_one
  rw [arch_toAdele, map_sub, AddChar.map_sub_eq_div, toAdele_algebraMap, Tate.psi_algebraMap, div_one, Algebra.algebraMap_eq_smul_one (R := ℝ), map_smul, b,
    smul_eq_mul, mul_one] at a
  exact a.trans (psi_eq m).symm

theorem withArch_toAdele (u : ℝ) (x : 𝔸) : withArch (algebraMap ℝ _ u) (toAdele x) = toAdele (u, x.2) := rfl

variable [DecidableEq ι]

def toGL : GL ι 𝔸 ≃ₜ* GL ι (Adele ℚ) := ⟨Units.mapEquiv (toAdele.mapMatrix (m := ι)).toMulEquiv,
  Units.continuous_map (continuous_id.matrix_map continuous_toAdele), Units.continuous_map (continuous_id.matrix_map continuous_toAdele_symm)⟩

theorem val_toGL (g : GL ι 𝔸) : (toGL g).1 = g.1.map toAdele := rfl
theorem val_toGL_symm (g : GL ι (Adele ℚ)) : (toGL.symm g).1 = g.1.map toAdele.symm := rfl

@[simp] theorem inorm_det_toGL (g : GL ι 𝔸) : GaussianFoundations.Ideles.inorm (toGL g).det = absDet g :=
  congrArg GaussianFoundations.Ideles.inorm (Units.ext (toAdele.map_det g.1).symm)

theorem toGL_rationalGL (γ : GL ι ℚ) : toGL (ratGL γ) = γ.map (algebraMap ℚ (Adele ℚ)) := Units.ext (Matrix.ext fun _ _ => toAdele_algebraMap _)

end 𝔸

namespace Test

open 𝔸

def old (φ : Test ι E) (z : ι → Adele ℚ) : E := φ fun i => toAdele.symm (z i)

@[simp] theorem adelicTest_toAdele (φ : Test ι E) (x : ι → 𝔸) : φ.old (fun i => toAdele (x i)) = φ x := by simp [old]
@[fun_prop] theorem continuous_adelicFunction (φ : Test ι E) : Continuous φ.old := by unfold old; fun_prop

theorem mul_mem_integral_of_adelicTest_ne_zero {φ : Test ι E} (h : φ.level ∣ N) (z) (m : φ.old z ≠ 0) (i) : N * z i ∈ GaussianFoundations.Ideles.integral ℚ := by
  have := (toAdele_mem_integral (x := φ.level * toAdele.symm (z i))).2 ((mem_multiples_inv φ.level_ne_zero).1 (mem_lattice.1 (φ.hasLevel.support m) i))
  exact Tate.integral_of_dvd (by rwa [map_mul, map_natCast, toAdele.apply_symm_apply] at this) h

theorem adelicTest_add_of_mem_small {φ : Test ι E} (h : φ.level ∣ N) (z u : ι → Adele ℚ) (m : ∀ i, u i ∈ GaussianFoundations.Ideles.small ℚ N 0) : φ.old (z + u) = φ.old z := by
  refine φ.hasLevel.periodic (PiLp.ext fun i => ?_) (mem_lattice.2 fun i => ?_)
  · have := (m i).1
    rw [← toAdele.apply_symm_apply (u i), norm_arch_toAdele] at this
    simpa using this
  · simpa [← toAdele_mem_multiples φ.level_ne_zero] using GaussianFoundations.Ideles.multiples_le h (m i).2

open Classical in
theorem pow_mul_norm_adelicTest_le_seminorm (φ : Test ι E) (k z) : (1 + ‖fun i => arch (z i)‖) ^ k * ‖φ.old z‖ ≤ φ.seminorm k := by
  refine le_trans ?_ (φ.le_seminorm k fun i => toAdele.symm (z i))
  unfold old; gcongr
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => le_trans ?_ (PiLp.norm_apply_le _ i)
  rw [← toAdele.apply_symm_apply (z i), norm_arch_toAdele]; rfl

theorem rapid_adelicTest (φ : Test ι ℂ) : Tate.Rapid φ.old := ⟨φ.continuous_adelicFunction, ⟨_, φ.level_ne_zero, mul_mem_integral_of_adelicTest_ne_zero dvd_rfl⟩, fun k => ⟨_, φ.pow_mul_norm_adelicTest_le_seminorm k⟩⟩

theorem adelicTest_transform_eq_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (φ : Test ι E) (ξ) :
    (transform φ).old ξ = ∫ z, (Tate.psi (-(ξ ⬝ᵥ z)) : ℂ) • φ.old z := by
  rw [← integral_toAdele, old, transform_apply]
  simp only [← psi_toAdele, adelicTest_toAdele, dotProduct, map_neg, map_sum, map_mul, toAdele.apply_symm_apply]

theorem transform_adelicTest (φ : Test ι ℂ) : Tate.transform φ.old = (transform φ).old := by
  ext; simp only [adelicTest_transform_eq_integral, Tate.transform, smul_eq_mul, mul_comm]

theorem bruhat_adelicTest (φ : Test ι ℂ) : Tate.Bruhat φ.old := ⟨φ.rapid_adelicTest, φ.transform_adelicTest ▸ rapid_adelicTest _⟩

open Classical in
theorem exists_adelicFunction_eq {Φ : (ι → Adele ℚ) → E} (n : N ≠ 0) (s : ∀ z, Φ z ≠ 0 → ∀ i, N * z i ∈ GaussianFoundations.Ideles.integral ℚ)
    (p : ∀ z u, (∀ i, u i ∈ GaussianFoundations.Ideles.small ℚ N 0) → Φ (z + u) = Φ z)
    (h : ∀ z : ι → Adele ℚ, ∃ f : 𝓢(Euc ι, E), ∀ u : Euc ι, Φ (fun i => withArch (algebraMap ℝ _ (u i)) (z i)) = f u) : ∃ φ : Test ι E, φ.level ∣ N ∧ φ.old = Φ := by
  have l : HasLevel (fun x : ι → 𝔸 => Φ fun i => toAdele (x i)) N := by
    refine ⟨n, fun {x} z => mem_lattice.2 fun i => (mem_multiples_inv n).2 ((toAdele_mem_integral (x := N * x i)).1 ?_), fun {x y} a b => ?_⟩
    · rw [map_mul, map_natCast]; exact s _ z i
    · simpa [Pi.add_def] using p (toAdele <| y ·) (fun i => toAdele (x i - y i)) fun i =>
        ⟨(norm_arch_toAdele _).trans_le (by simpa [sub_eq_zero] using congr($a i)), (toAdele_mem_multiples n).2 (mem_lattice.1 b i)⟩
  exact ⟨⟨_, ⟨N, l⟩, fun y => h fun i => toAdele (0, y i)⟩, HasLevel.dvd l, by ext; simp [old]⟩

end Test

end Grand
