import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas
import Gln.GaussianModel.Corollaries.SatoTate.WeylCriterion

open NumberField Filter Matrix MeasureTheory TopologicalSpace
open ModelCorollaries.Statement (HasMean)

noncomputable section
namespace GeneralLinearForms.Link.ST

namespace IsHaarEquidistributed
variable {J : Type} [Fintype J] {n : J → ℕ}

theorem continuous_roots {Φ : (J → Multiset ℂ) → ℂ} (c : Test n Φ) :
    Continuous fun A : UnitaryGroupProduct₂ n => Φ fun i => (A i).1.charpoly.roots := continuous_iff_isClosed.2 fun F closed => by
  have (i : J) := ModelCorollaries.Statement.compactSpace_unitary (n i)
  let d (p : UnitaryGroupProduct₂ n × UnitaryGroupProduct₂ n) (i) := (star (p.2 i).1 * (p.1 i).1 * (p.2 i).1).diag
  have cont' (i) : Continuous fun p => d p i := .matrix_diag (by fun_prop)
  have cont : Continuous d := continuous_pi cont'
  have : IsClosed {p : UnitaryGroupProduct₂ n × UnitaryGroupProduct₂ n | (∀ i, (p.1 i).1 = (p.2 i).1 * diagonal (d p i) * star (p.2 i).1) ∧
      Φ (fun i => Finset.univ.val.map (d p i)) ∈ F} := by
    refine IsClosed.and ?_ (closed.preimage (c.comp cont))
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by have := cont' i; fun_prop)
  convert (this.isCompact.image continuous_fst).isClosed
  refine Set.Subset.antisymm (fun A (m : _ ∈ F) => ?_) (Set.image_subset_iff.2 fun p h => ?_)
  · choose V x e using fun i => LanglandsGroupTheory.Forms.exists_diagonal (A i).2
    have k i : d (A, V) i = x i := by simp only [d, e, ← mul_assoc, (V i).2.1, one_mul]; rw [mul_assoc, (V i).2.1, mul_one, diag_diagonal]
    refine ⟨(A, V), ⟨fun i => by rw [k]; exact e i, ?_⟩, rfl⟩
    convert m using 3 with i
    rw [k, ← LanglandsGroupTheory.Forms.roots_conj (V i).2.1, ← e]
  · change Φ (fun i => (p.1 i).1.charpoly.roots) ∈ F
    convert h.2 using 3 with i
    rw [h.1, LanglandsGroupTheory.Forms.roots_conj (p.2 i).2.1]

def inc (s : SpecialUnitaryProduct n) : UnitaryGroupProduct₂ n := fun i => ⟨(s i).1, (s i).2.1⟩

theorem continuous_inc : Continuous (inc (n := n)) :=
  continuous_pi fun i => (continuous_subtype_val.comp (continuous_apply i)).subtype_mk _

theorem norm_root {d : ℕ} (hd : 0 < d) (g : unitaryGroup (Fin d) ℂ) {z : ℂ} (h : z ^ d = g.1.det) : ‖z‖ = 1 := by
  have k : ‖g.1.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary g.2)
  rw [← h, norm_pow] at k
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne').1 k

theorem exists_special {d : ℕ} (hd : 0 < d) (g : unitaryGroup (Fin d) ℂ) {z : ℂ} (h : z ^ d = g.1.det) :
    ∃ s : specialUnitaryGroup (Fin d) ℂ, g.1 = z • s.1 := by
  have one := norm_root hd g h
  have ne : z ≠ 0 := by rintro rfl; simp at one
  have k : star z⁻¹ * z⁻¹ = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', norm_inv, one]; simp
  refine ⟨⟨z⁻¹ • g.1, mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩⟩, by simp [smul_smul, ne]⟩
  · rw [star_smul, smul_mul_smul_comm, k, g.2.1, one_smul]
  · rw [det_smul, ← h]; simp [ne]

variable [MeasurableSpace (SpecialUnitaryProduct n)] [BorelSpace (SpecialUnitaryProduct n)] (ν : Measure (SpecialUnitaryProduct n)) [ν.IsMulLeftInvariant]

theorem integral_eq (pos : ∀ i, 0 < n i) (Φ : (J → Multiset ℂ) → ℂ) (g : UnitaryGroupProduct₂ n) {z : J → ℂ} (h : ∀ i, z i ^ n i = (g i).1.det) :
    ∫ s, Φ (fun i => ((g * inc s) i).1.charpoly.roots) ∂ν = ∫ s, Φ (fun i => (s i).1.charpoly.roots.map (z i * ·)) ∂ν := by
  choose s₀ e using fun i => exists_special (pos i) (g i) (h i)
  rw [← integral_mul_left_eq_self (fun s : SpecialUnitaryProduct n => Φ (fun i => (s i).1.charpoly.roots.map (z i * ·))) s₀]
  congr! 4 with s i
  have := roots_smul (inc (s₀ * s) i) (z i)
  refine Eq.trans ?_ this
  change ((g i).1 * (s i).1).charpoly.roots = (z i • ((s₀ i).1 * (s i).1)).charpoly.roots
  rw [e, Matrix.smul_mul]
end IsHaarEquidistributed

open IsHaarEquidistributed in
theorem st_haar {J : Type} [Fintype J] (n : J → ℕ) (K : Type) [Field K] [NumberField K] : St_haar n K := by
  rintro α G pos ⟨_, g, eg, law⟩ full _ _ ν _ _ Φ c z ez
  borelize ↥G
  obtain ⟨μ, _, _⟩ := exists_haar G
  let F (A : UnitaryGroupProduct₂ n) : ℂ := Φ fun i => (A i).1.charpoly.roots
  have cF : Continuous F := continuous_roots c
  have comm A B : F (A * B) = F (B * A) := congrArg Φ (funext fun i => congrArg _ (charpoly_mul_comm ..))
  have c2 : Continuous fun p : G × SpecialUnitaryProduct n => F (p.1.1 * inc p.2) := cF.comp (by have := continuous_inc (n := n); fun_prop)
  let Ψ (A : G) : ℂ := ∫ s, F (A.1 * inc s) ∂ν
  have cΨ : Continuous Ψ := by
    simpa using continuous_parametric_integral_of_continuous (μ := ν) (f := fun (A : G) s => F (A.1 * inc s)) c2 isCompact_univ
  have central x y : Ψ (x * y * x⁻¹) = Ψ y := by
    choose w hw using fun i => IsAlgClosed.exists_pow_nat_eq (y.1 i).1.det (pos i)
    refine (integral_eq ν pos Φ _ (z := w) fun i => ?_).trans (integral_eq ν pos Φ _ hw).symm
    rw [hw, det_eq_prod_roots_charpoly, det_eq_prod_roots_charpoly]
    exact congrArg (fun p : Polynomial ℂ => p.roots.prod) (roots_conj' (y.1 i) (x.1 i)).symm
  have cG : Continuous fun A : G => F A.1 := cF.comp continuous_subtype_val
  have same : ∫ A, Ψ A ∂μ = ∫ A, F A.1 ∂μ := by
    rw [integral_integral_swap_of_hasCompactSupport (f := fun (A : G) s => F (A.1 * inc s)) c2 (.of_compactSpace _)]
    have k (s : SpecialUnitaryProduct n) : ∫ A : G, F (A.1 * inc s) ∂μ = ∫ A, F A.1 ∂μ := by
      simp only [fun A : G => comm A.1 (inc s)]
      exact integral_mul_left_eq_self (fun A : G => F A.1) ⟨inc s, full _ fun i => (s i).2.2⟩
    simp [k]
  have m := law.law μ (fun A => F A.1 - Ψ A) (cG.sub cΨ) fun x y => by
    rw [central]
    congr 1
    exact congrArg Φ (funext fun i => congrArg _ (roots_conj' (y.1 i) (x.1 i)))
  rw [integral_sub (cG.integrable_of_hasCompactSupport (.of_compactSpace _)) (cΨ.integrable_of_hasCompactSupport (.of_compactSpace _)), same, sub_self] at m
  refine ModelCorollaries.Statement.SatoTateLaw₂.mean_congr m ?_
  filter_upwards [eg, ez] with v eg ez
  congr 1
  · exact congrArg Φ (funext eg)
  · exact integral_eq ν pos Φ _ fun i => by rw [ez, det_eq_prod_roots_charpoly, eg]

end GeneralLinearForms.Link.ST
