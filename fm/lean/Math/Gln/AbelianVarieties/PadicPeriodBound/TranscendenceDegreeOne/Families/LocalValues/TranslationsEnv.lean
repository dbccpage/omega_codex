import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ClassesModuloPowersEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open MvPowerSeries (coeff constantCoeff)
open Function (update)
variable {n : ℕ} {R ι σ B V : Type} [CommRing R] [Fintype ι] [Fintype σ] [Fintype B] [Fintype V] [DecidableEq ι] [DecidableEq σ] [DecidableEq B] [DecidableEq V]
  {o : Fin n → ℕ} {i : Fin n}
theorem mul_le_pi {M : FiniteLengthSystem.{0} R} (Y : M.Sub σ) {Θ : B → Matrix (ι × ExponentBox₅ o) (σ × ExponentBox₅ o) R} (H : B → Matrix ι σ (PS n R)) (h : ∀ q y x, Θ q y x = jm o (H q y.1 x.1) y.2 x.2)
    {s : Matrix ((ι × ExponentBox₅ o) × B) ((ι × ExponentBox₅ o) × B) R} {a : ℕ} (d : ∀ y x, s y x = if y.1.1 = x.1.1 ∧ y.2 = x.2 ∧ mon y.1.2 = mon x.1.2 + .single i a then 1 else 0) :
    (Sub.pi fun q => ((cpS _ Y).map (Θ q) : M.Sub _)).map s ≤ Sub.pi fun q => ((cpS _ Y).map (Θ q) : M.Sub _) := pi_map_pi fun q' q => by
  by_cases u : q' = q
  · subst u
    let F : PS n R := .monomial (.single i a) 1
    have e : (Matrix.of fun y x => s (y, q') (x, q')) = via (jH o) (F • (1 : Matrix ι ι _)) := by
      rw [via_smul]; ext y x
      simp only [of_apply, d, kroneckerMap_apply, one_apply, jH, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, jm, F, MvPowerSeries.monomial_mul_monomial,
        MvPowerSeries.coeff_monomial, add_comm (mon x.2), true_and, ite_and, ite_mul, one_mul, zero_mul]
    rw [e, show Θ q' = via (jH o) (H q') from Matrix.ext (h q'), Sub.map_map, ← via_mul, Matrix.smul_mul, Matrix.one_mul,
      ((Matrix.mul_smul (H q') F 1).trans (congrArg _ (Matrix.mul_one _))).symm,
      via_mul, via_smul, ← Sub.map_map]
    exact Sub.map_mono _ (copy_map_oneKronecker_le _)
  · exact (congrArg (Sub.map · _) (show _ = 0 by ext; simp [u, d])).le.trans ((Sub.map_zero_matrix _).trans_le bot_le)
abbrev trP (x : Fin n → R) (a : Fin n → ℕ) : PS n R := ∏ i, (.C (x i) + .X i) ^ a i
def cut0 (i : Fin n) (F : PS n R) : PS n R := fun β => if β i = 0 then coeff β F else 0
theorem tri_cut (F : PS n R) (x : Fin n → R) (a : Fin n → ℕ) (β : Fin n →₀ ℕ) : (β i < a i → coeff β (F * trP (update x i 0) a) = 0) ∧
    coeff β (cut0 i F * trP (update x i 0) a) = if β i = a i then coeff β (F * trP (update x i 0) a) else 0 := by
  have z : ∀ γ : Fin n →₀ ℕ, γ i ≠ a i → coeff γ (trP (update x i 0) a) = 0 := fun γ h => by
    rw [coeff_tr]
    refine Finset.prod_eq_zero (Finset.mem_univ i) (h.lt_or_gt.elim (fun l => ?_) fun l => by rw [Nat.choose_eq_zero_of_lt l]; simp)
    rw [Function.update_self, zero_pow (by omega), mul_zero]
  have s : ∀ y ∈ Finset.HasAntidiagonal.antidiagonal β, y.1 i + y.2 i = β i := fun y m => DFunLike.congr_fun (Finset.HasAntidiagonal.mem_antidiagonal.1 m) i
  simp only [MvPowerSeries.coeff_mul]
  refine ⟨fun l => Finset.sum_eq_zero fun y m => by rw [z _ (by have := s y m; omega), mul_zero], ?_⟩
  rw [← Finset.sum_const_zero (s := Finset.HasAntidiagonal.antidiagonal β), ← Finset.sum_ite_irrel]
  refine Finset.sum_congr rfl fun y m => ?_
  have := s y m
  by_cases u : y.2 i = a i
  · change (if y.1 i = 0 then _ else 0) * _ = _
    rw [ite_mul, zero_mul]; exact if_congr (by omega) rfl rfl
  · simp [z _ u]
theorem translatedMonomial_eq_sum_choose (x : Fin n → R) (a : Fin n → ℕ) {N : ℕ} (l : a i < N) :
    trP x a = ∑ k : Fin N, ((a i).choose k * x i ^ (a i - k) : R) • trP (update x i 0) (update a i k) := by
  ext β
  simp only [map_sum, map_smul, coeff_tr, smul_eq_mul]
  simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  rw [Finset.sum_congr rfl fun (k : Fin N) _ => show _ = if (k : ℕ) = β i then ((a i).choose (β i) * x i ^ (a i - β i) : R) *
      ∏ v ∈ Finset.univ.erase i, ((a v).choose (β v) * x v ^ (a v - β v) : R) else 0 by
    split_ifs with h
    · rw [h, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, one_mul]
      exact congrArg _ (Finset.prod_congr rfl fun v m => by rw [Function.update_of_ne (Finset.ne_of_mem_erase m), Function.update_of_ne (Finset.ne_of_mem_erase m)])
    · rcases lt_or_gt_of_ne h with h | h
      · simp [Nat.choose_eq_zero_of_lt h]
      · rw [zero_pow (by omega)]; simp]
  by_cases h : β i < N
  · rw [Finset.sum_eq_single ⟨_, h⟩ (fun k _ u => if_neg fun e => u (Fin.ext e)) (by simp), if_pos rfl]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
theorem mul_translationMatrix_apply {b : Base} {R : ℕ → Type} [∀ j, CommRing (R j)] {ι : ExponentialSizeIndexSets b} {e : BoxSides b V} (v : V) (x : ∀ j, R j) (j) {κ : Type} (t : Matrix κ ((ι.mul e.ix).ι j) (R j)) (y s) :
    (t * trI ι e v x j) y s = ∑ k : Fin (e.e j v), ((s.2 v : ℕ).choose k * x j ^ (s.2 v - k : ℕ) : R j) * t y (s.1, update s.2 v k) := by
  simp only [Matrix.mul_apply, trI, mul_ite, mul_zero, ← Finset.sum_filter]
  have u : ∀ z : (ι.mul e.ix).ι j, (z.1 = s.1 ∧ ∀ w ≠ v, z.2 w = s.2 w) → (s.1, update s.2 v (z.2 v)) = z := fun z h =>
    Prod.ext h.1.symm (Function.update_eq_iff.2 ⟨rfl, fun w n => (h.2 w n).symm⟩)
  refine Finset.sum_nbij' (fun z => z.2 v) (fun k => (s.1, update s.2 v k)) (by simp) (fun k _ => ?_) (fun z m => u z (by simpa using m)) (fun k _ => by simp) fun z m => ?_
  · simpa using fun w n => Function.update_of_ne n _ _
  · rw [u z (by simpa using m), mul_comm]

end TranscendenceDegreeOne.E
