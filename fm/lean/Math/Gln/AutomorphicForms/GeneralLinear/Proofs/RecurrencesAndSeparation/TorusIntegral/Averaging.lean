import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.TorusIntegral.RaySeriesSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.GodementJacquet.TateLocalIntegral (Ctx ScaleCoordinate int_D norm_eq_of_norm_sub_lt₅)
open GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds (IsUniformlyLocallyConstantBounded uniformlyLocallyConstant_of_aux isLocallyConstant_and_hasCompactSupport_of_ul)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc

theorem fin_sum2 [ProperSpace (v.adicCompletion k)] {μ : Measure (v.adicCompletion k)} [μ.IsAddHaarMeasure] {ϖ : v.adicCompletion k} (hc : Ctx μ ϖ (q v)⁻¹) (hq : 1 < q v) (C : AdelicGLComponentProperties k n)
    {t : v.adicCompletion k} (ht : t ≠ 0) {ϑ : (Fin n → v.adicCompletion k) → ℂ} (hϑ : IsUniformlyLocallyConstantBounded ϑ) {r : ℝ} (r0 : 0 < r) (hr : ∀ d, ϑ d ≠ 0 → ∀ i, r ≤ ‖d i‖) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (m : Fin N → ℤ) (w : Fin N → Fin n → (v.adicCompletion k)ˣ), ∀ L, HasLevelAlong v (MonoidHom.id _) t L → ∀ s : ℂ,
      ∫ d, dL L d * ϑ d * fac s d ∂(Measure.pi fun _ => μ) = ∑ j, c j * qs v s ^ m j * L (dg (w j)) := by
  obtain ⟨N, c, x, h⟩ := fin_sum hc C ht hϑ r0 hr
  have key : ∀ j, ∃ (c' : ℂ) (m : ℤ) (w : Fin n → (v.adicCompletion k)ˣ), ∀ (L : GL (Fin n) (v.adicCompletion k) → ℂ) (s : ℂ),
      c j * (dL L (x j) * ϑ (x j) * fac s (x j)) = c' * qs v s ^ m * L (dg w) := fun j => by
    by_cases z : ∀ i, x j i ≠ 0
    · obtain ⟨m, c', hf⟩ := fac_eq hc hq z
      refine ⟨c j * ϑ (x j) * c', m, fun i => Units.mk0 _ (z i), fun L s => ?_⟩
      unfold dL
      rw [dif_pos z, hf]; ring
    · refine ⟨0, 0, 1, fun L s => ?_⟩
      unfold dL
      rw [dif_neg z]; simp
  choose c' m w hk using key
  exact ⟨N, c', m, w, fun L hL s => by rw [h L hL s]; exact Finset.sum_congr rfl fun j _ => hk j L s⟩

theorem part1 [ProperSpace (v.adicCompletion k)] {μ : Measure (v.adicCompletion k)} [μ.IsAddHaarMeasure] (hA : RaySeriesSumClosure) {ϖ : (v.adicCompletion k)ˣ} (hc : Ctx μ ϖ.val (q v)⁻¹) (hq : 1 < q v) (C : AdelicGLComponentProperties k n)
    {t : v.adicCompletion k} (ht : t ≠ 0) {ϑ : (Fin n → v.adicCompletion k) → ℂ} (hϑ : IsUniformlyLocallyConstantBounded ϑ) {r : ℝ} (r0 : 0 < r) (hr : ∀ d, ϑ d ≠ 0 → ∀ i, r ≤ ‖d i‖) :
    IsFiniteSumOfRaySeries v ϖ t fun Λ s => ∫ d, dL Λ d * ϑ d * fac s d ∂(Measure.pi fun _ => μ) := by
  obtain ⟨N, c, m, w, h⟩ := fin_sum2 hc hq C ht hϑ r0 hr
  refine (hA k v n ϖ t).2.2.2.2 _ _ 0 (fun Λ _ hΛ s _ => h Λ hΛ s) ?_
  exact raySeries_sum hA ϖ t Finset.univ (fun j Λ s => c j * qs v s ^ m j * Λ (dg (w j))) fun j _ => (hA k v n ϖ t).2.2.1 _ (c j) (m j) (raySeries_evaluation ϖ t (dg (w j)))

theorem blockScalar_one₂ : (blockScalarDiagonal 1 (1 : (v.adicCompletion k)ˣ) : GL (Fin n) (v.adicCompletion k)) = 1 := by
  refine Units.ext ?_
  show Matrix.diagonal _ = 1
  rw [← Matrix.diagonal_one]; congr 1; funext a; simp

def UnitDiagonalSubgroup (v : Pl k) (n : ℕ) : Subgroup (GL (Fin n) (v.adicCompletion k)) where
  carrier := {x | ∃ u : (v.adicCompletion k)ˣ, Valued.v u.val = 1 ∧ x = blockScalarDiagonal 1 u}
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩
    exact ⟨u * u', by rw [Units.val_mul, map_mul, hu, hu', one_mul], (blockScalar_mul u u').symm⟩
  one_mem' := ⟨1, by simp, blockScalar_one₂.symm⟩
  inv_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u⁻¹, by rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one], inv_eq_of_mul_eq_one_right (by rw [← blockScalar_mul, mul_inv_cancel, blockScalar_one₂])⟩

theorem blockScalar_mul_diagonal_comm (u : (v.adicCompletion k)ˣ) (w : Fin n → (v.adicCompletion k)ˣ) : blockScalarDiagonal 1 u * dg w = dg w * blockScalarDiagonal 1 u := by
  refine Units.ext ?_
  show Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; exact mul_comm _ _

theorem partialScalar_one_mul_comm (u u' : (v.adicCompletion k)ˣ) : (blockScalarDiagonal 1 u * blockScalarDiagonal 1 u' : GL (Fin n) (v.adicCompletion k)) = blockScalarDiagonal 1 u' * blockScalarDiagonal 1 u := by
  rw [← blockScalar_mul, ← blockScalar_mul, mul_comm]

theorem act_map {H : Type} [Group H] (ε : H →₀ ℂ) (φ : H → H) (Λ : H → ℂ) (g : H) : act (ε.mapDomain φ) Λ g = ε.sum fun y c => c * Λ (g * φ y) := by
  unfold act
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]

theorem act_lin {H ι : Type} [Group H] (ε : H →₀ ℂ) (S : Finset ι) (c : ι → ℂ) (F : ι → H → ℂ) (g : H) : act ε (fun y => ∑ i ∈ S, c i * F i y) g = ∑ i ∈ S, c i * act ε (F i) g := by
  unfold act Finsupp.sum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring

theorem act_le {H : Type} [Group H] (ν : H →₀ ℂ) {Λ : H → ℂ} {B : ℝ} (hB : ∀ g, ‖Λ g‖ ≤ B) (g : H) : ‖act ν Λ g‖ ≤ (∑ y ∈ ν.support, ‖ν y‖) * B := by
  unfold act Finsupp.sum
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))

theorem avg_ex (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} (ht : t ≠ 0) (hK : IsCompact (KO v n : Set (GL (Fin n) (v.adicCompletion k)))) :
    ∃ ε : GL (Fin n) (v.adicCompletion k) →₀ ℂ, (∀ (F : GL (Fin n) (v.adicCompletion k) → ℂ) g, (∀ u : (v.adicCompletion k)ˣ, Valued.v u.val = 1 → F (g * blockScalarDiagonal 1 u) = F g) → act ε F g = F g) ∧
      ∀ (a : (v.adicCompletion k)ˣ) (w : Fin n → (v.adicCompletion k)ˣ), AveragesToDiagonalUnitFixed v t (ε.mapDomain fun y => blockScalarDiagonal 1 a * y * dg w) := by
  have hle : UnitDiagonalSubgroup v n ≤ KO v n := by rintro _ ⟨u, hu, rfl⟩; exact blockScalar_mem_integralGL Bs C hu
  obtain ⟨ε, -, h2, h3⟩ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_avg.exists_mean_of_relIndex_ne_zero (UnitDiagonalSubgroup v n) (KlS Bs C v t) fun h => congruenceSubgroup_relIndex_ne_zero Bs C v ht hK (Subgroup.relIndex_eq_zero_of_le_right hle h)
  refine ⟨ε, fun F g hF => h2 F g (by rintro _ ⟨u, hu, rfl⟩; exact hF u hu), fun a w Λ hΛ u hu g => ?_⟩
  have e : ∀ g, act (ε.mapDomain fun y => blockScalarDiagonal 1 a * y * dg w) Λ g = act ε (fun y => Λ (y * dg w)) (g * blockScalarDiagonal 1 a) := fun g => by
    rw [act_map]; unfold act
    refine Finsupp.sum_congr fun y _ => ?_
    simp only [mul_assoc]
  rw [e, e, mul_assoc, partialScalar_one_mul_comm, ← mul_assoc]
  refine h3 _ (fun z hz hz' g => ?_) _ ⟨u, hu, rfl⟩ _
  obtain ⟨u', -, rfl⟩ := hz'
  rw [mul_assoc, blockScalar_mul_diagonal_comm, ← mul_assoc]
  exact hΛ (blockScalarDiagonal 1 u') ((mem_congruenceSubgroup_iff₂ Bs C v t _).1 hz) (g * dg w)

end GeneralLinearForms.Proofs₂.LocalTorusIntegral
