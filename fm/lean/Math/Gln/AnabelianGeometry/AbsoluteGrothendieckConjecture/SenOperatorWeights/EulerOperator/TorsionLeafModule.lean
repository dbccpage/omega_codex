import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionTranslations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafCocycles

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m : ℕ} (M : Dat p)
  {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC} {w : Fin (m + 1) → ℤ}

theorem leafModule_eq_lfF_shift_one (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC) (w : Fin (m + 1) → ℤ) :
    M.lf io β w = M.lfF (shift p 1) io β w := by
  rw [shift_one_eq_id, Dat.lf]

variable (hT : M.Tan io β w)
include hT

theorem tangentForm_zero (i : Fin (m + 1)) : β i 0 = 0 := by
  rw [(hT.2.2 i).2.1]
  simp
theorem tangentForm_add (i : Fin (m + 1)) (a b : Fin M.h → ℤ_[p]) : β i (a + b) = β i a + β i b := by
  rw [(hT.2.2 i).2.1 (a + b), (hT.2.2 i).2.1 a, (hT.2.2 i).2.1 b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [add_mul]
theorem tan_smul (i : Fin (m + 1)) (t : ℤ_[p]) (a : Fin M.h → ℤ_[p]) :
    β i (t • a) = io (GaussFieldAbelConverse.zc p t) * β i a := by
  rw [(hT.2.2 i).2.1 (t • a), (hT.2.2 i).2.1 a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [mul_assoc]
theorem tangentForm_neg (i : Fin (m + 1)) (a : Fin M.h → ℤ_[p]) : β i (-a) = -β i a := by
  simpa using tan_smul M hT i (-1) a
theorem tangentForm_sub (i : Fin (m + 1)) (a b : Fin M.h → ℤ_[p]) : β i (a - b) = β i a - β i b := by
  rw [sub_eq_add_neg, tangentForm_add M hT, tangentForm_neg M hT, sub_eq_add_neg]
theorem tan_sum (i : Fin (m + 1)) {ι : Type} (s : Finset ι) (a : ι → Fin M.h → ℤ_[p]) :
    β i (∑ j ∈ s, a j) = ∑ j ∈ s, β i (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tangentForm_zero M hT i
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tangentForm_add M hT, ih]

theorem exists_tangentForm_ne_zero (i : Fin (m + 1)) : ∃ r, β i (M.δ r) ≠ 0 := by
  by_contra hc
  refine (hT.2.2 i).1 (funext fun a => ?_)
  obtain ⟨c, rfl⟩ := M.δ_span a
  rw [tan_sum M hT]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [tan_smul M hT, not_not.1 (not_exists.1 hc r), mul_zero]

theorem leafModule_d_eq_exp_sub_one (r : Fin M.R) : (M.lf io β w).d r = (ex fun i => β i (M.δ r)) - 1 := by
  change onL io β (zA p (th p (M.δ r) - 1)) = _
  rw [map_sub, map_one, onL_sub, onL_one, tan_th M hT]

variable {ζ : Fin M.h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1)
include hζ

theorem lfF_d : ∃ (k : ℕ) (c : Fin M.R → CC), ∀ r, c r ^ p ^ k = 1 ∧
    (M.lfF (shift p ζ) io β w).d r = C (c r) * (ex fun i => β i (M.δ r)) - 1 := by
  obtain ⟨k, c, hc⟩ := exists_rootOfUnity_shift_groupElement hζ
  refine ⟨k, fun r => io (c (M.δ r)), fun r => ⟨by rw [← map_pow, (hc _).1, map_one], ?_⟩⟩
  change onL io β (shift p ζ (zA p (th p (M.δ r) - 1))) = _
  rw [(hc _).2.2, onL_sub, onL_one, onL_mul, onL_C, tan_th M hT]

theorem leafRestriction_shift_discEuler {g : padicComplexPowerSeries p M.h} (hg : g ∈ openDiscConvergentSubring p M.h) :
    onL io β (shift p ζ (LogarithmicVectorField p M.N g)) = WeightedEulerOperator w (onL io β (shift p ζ g)) := by
  rw [shift_discEuler_comm _ hζ hg, leafRestriction_discEuler_of_tangent M hT]

theorem leafCompatibility_lfF_shift : leafCompatibility (M.lfF (shift p ζ) io β w) where
  w0 := hT.2.1
  d_th r := by
    have hH : ∀ i j, M.T i j ∈ openDiscConvergentSubring p M.h := fun i j s hs => M.T_hol s hs i j
    have := congrArg (fun g => onL io β (shift p ζ g)) (M.d_th r)
    simp only [leafRestriction_shift_discEuler M hT hζ (zA_mem_H _)] at this
    rw [shift_sum_of_mem_openDisc hζ _ fun l => mul_mem (hH l r) (zA_mem_H _), onL_sum] at this
    simp only [shift_mul_of_mem_openDisc hζ (hH _ _) (zA_mem_H _), onL_mul] at this
    exact this
  d_ρ k := by
    have := congrArg (fun g => onL io β (iwasawaShiftRingHom hζ g)) (M.d_ρ k)
    simp only [dZ, map_sum, map_mul, map_zero, onL_sum, onL_mul, onL_zero] at this
    exact this
  ρ_th k := by
    have hH : ∀ i j, M.T i j ∈ openDiscConvergentSubring p M.h := fun i j s hs => M.T_hol s hs i j
    obtain ⟨a, ha⟩ := M.ρ_th k
    refine ⟨fun i => ∑ j, io (a j) * β i (Pi.single j 1), fun r => ?_⟩
    have := congrArg (fun g => onL io β (shift p ζ g)) (ha r)
    simp only [Matrix.mulVec, dotProduct] at this
    have hs : ∀ l, M.T r l * zA p (M.ρ k l) ∈ openDiscConvergentSubring p M.h := fun l => mul_mem (hH r l) (zA_mem_H _)
    rw [shift_add_of_mem_openDisc hζ (discEuler_mem_H _ (zA_mem_H _)) (sum_mem fun l _ => hs l), shift_sum_of_mem_openDisc hζ _ hs,
      shift_mul_of_mem_openDisc hζ (add_mem (one_mem _) (sum_log_mem_H a)) (zA_mem_H _), shift_add_of_mem_openDisc hζ (one_mem _) (sum_log_mem_H a),
      shift_sum_log hζ, show shift p ζ 1 = 1 from (openDiscShiftRingHom hζ).map_one, onL_add, leafRestriction_shift_discEuler M hT hζ (zA_mem_H _),
      onL_sum, onL_mul, onL_add, onL_one, leafRestriction_sum_log] at this
    simp only [shift_mul_of_mem_openDisc hζ (hH _ _) (zA_mem_H _), onL_mul] at this
    exact this
  d_ne := by
    have := charZero_leafField io
    obtain ⟨r, hr⟩ := exists_tangentForm_ne_zero M hT 0
    obtain ⟨k, c, hc⟩ := lfF_d M hT hζ
    refine ⟨r, fun h0 => hr ?_⟩
    rw [(hc r).2, sub_eq_zero] at h0
    have h1 := congrArg constantCoeff h0
    rw [map_mul, constantCoeff_expSeries₃, constantCoeff_C, mul_one, map_one] at h1
    rw [h1, map_one, one_mul] at h0
    exact congrFun (eq_zero_of_expSeries_eq_one h0) 0
  uni r k := by
    obtain ⟨u, hu⟩ := M.ρ_uni r k
    refine ⟨fun i => onL io β (iwasawaShiftRingHom hζ (u i)), fun l => ?_⟩
    have := congrArg (fun g => onL io β (iwasawaShiftRingHom hζ g)) (hu l)
    simp only [map_sum, map_mul, onL_sum, onL_mul, apply_ite (iwasawaShiftRingHom hζ), apply_ite (onL io β), map_zero,
      onL_zero] at this
    exact this

theorem lfF_finrank : Module.finrank (LeafSeriesFractionField m CC) (M.lfF (shift p ζ) io β w).W1 = M.n + 1 := by
  have h1 := finrank_W1 (leafCompatibility_lfF_shift M hT hζ)
  have h2 := M.rk
  omega

omit hζ
theorem leafCompatibility_leafModule : leafCompatibility (M.lf io β w) := leafModule_eq_lfF_shift_one M io β w ▸ leafCompatibility_lfF_shift M hT torsion_exists_one_pow_prime_pow_eq_one
theorem finrank_leafModule_W1 : Module.finrank (LeafSeriesFractionField m CC) (M.lf io β w).W1 = M.n + 1 :=
  leafModule_eq_lfF_shift_one M io β w ▸ lfF_finrank M hT torsion_exists_one_pow_prime_pow_eq_one

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
