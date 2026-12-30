import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.InvariantSpace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.DescentByCuspPairing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

variable {n i l : ℕ}

theorem adelicHeight_nonneg (ht : St_ht) (g : G k n) : 0 ≤ hh g := zero_le_one.trans ((ht k n).one g).1

theorem hasModerateGrowthOfOrder_mono (ht : St_ht) {r r' : ℕ} (h : r ≤ r') {Φ : G k n → ℂ} (H : HasModerateGrowthOfOrder r Φ) : HasModerateGrowthOfOrder r' Φ := by
  obtain ⟨hc, C, hC⟩ := H
  refine ⟨hc, |C|, fun g => (hC g).trans ?_⟩
  exact mul_le_mul (le_abs_self C) (pow_le_pow_right₀ ((ht k n).one g).1 h) (pow_nonneg (adelicHeight_nonneg ht g) r) (abs_nonneg C)

theorem MG_smul_add {r : ℕ} {Φ Φ' : G k n → ℂ} (c : ℂ) (H : HasModerateGrowthOfOrder r Φ) (H' : HasModerateGrowthOfOrder r Φ') : HasModerateGrowthOfOrder r (c • Φ + Φ') := by
  obtain ⟨hc, C, hC⟩ := H
  obtain ⟨hc', C', hC'⟩ := H'
  refine ⟨(hc.const_smul c).add hc', ‖c‖ * C + C', fun g => ?_⟩
  have : ‖(c • Φ + Φ') g‖ ≤ ‖c‖ * ‖Φ g‖ + ‖Φ' g‖ := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (norm_add_le _ _).trans (by rw [norm_mul])
  refine this.trans ?_
  have h1 := mul_le_mul_of_nonneg_left (hC g) (norm_nonneg c)
  have h2 := hC' g
  nlinarith

def MGs (Φ : G k n → ℂ) : Prop := ∃ r, HasModerateGrowthOfOrder r Φ

theorem moderateGrowth_smul_add (ht : St_ht) {Φ Φ' : G k n → ℂ} (c : ℂ) (H : MGs Φ) (H' : MGs Φ') : MGs (c • Φ + Φ') := by
  obtain ⟨r, h⟩ := H
  obtain ⟨r', h'⟩ := H'
  exact ⟨max r r', MG_smul_add c (hasModerateGrowthOfOrder_mono ht (le_max_left _ _) h) (hasModerateGrowthOfOrder_mono ht (le_max_right _ _) h')⟩

theorem moderateGrowth_zero : MGs (0 : G k n → ℂ) := ⟨0, continuous_const, 0, fun g => by simp⟩

theorem hecke_lin (hc : SymmetricFunctions.St_cos) (v : Pl k) (j : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hj : j ≤ n)
    (c : ℂ) (φ φ' : G k n → ℂ) (g : G k n) :
    hecke v (blockScalarDiagonal j ϖ) (c • φ + φ') g = c * hecke v (blockScalarDiagonal j ϖ) φ g + hecke v (blockScalarDiagonal j ϖ) φ' g := by
  have hf := GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace.orb_fin hc v j ϖ hϖ hj
  simp only [hecke]
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf,
    finsum_mem_eq_finite_toFinset_sum _ hf, Finset.mul_sum, ← Finset.sum_add_distrib]
  rfl

theorem sat_lin (hc : SymmetricFunctions.St_cos) {v : Pl k} {φ φ' : G k n → ℂ} {a : Multiset ℂ} (c : ℂ) (h : Sat v φ a) (h' : Sat v φ' a) :
    Sat v (c • φ + φ') a := by
  refine ⟨h.1, fun x hx g => ?_, fun ϖ hϖ j hj g => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, h.2.1 x hx g, h'.2.1 x hx g]
  · rw [hecke_lin hc v j ϖ hϖ hj, h.2.2 ϖ hϖ j hj g, h'.2.2 ϖ hϖ j hj g]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem sat_zero {v : Pl k} {a : Multiset ℂ} (h : a.card = n) : Sat v (0 : G k n → ℂ) a :=
  ⟨h, fun _ _ _ => rfl, fun ϖ _ j _ g => by simp [hecke]⟩

theorem linearity_property {z : (Ad k)ˣ} {c₀ : ℂ} {Θ Θ' : G k (i + l) → ℂ} (c : ℂ) (h : PP z c₀ Θ) (h' : PP z c₀ Θ') :
    PP z c₀ (c • Θ + Θ') := by
  refine ⟨fun x g => ?_, fun γ γ' g => ?_, fun g => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, h.1 x g, h'.1 x g]
  · simp only [Pi.add_apply, Pi.smul_apply, h.2.1 γ γ' g, h'.2.1 γ γ' g]
  · simp only [Pi.add_apply, Pi.smul_apply, h.2.2 g, h'.2.2 g, smul_eq_mul]; ring

theorem pairingCondition_zero {z : (Ad k)ˣ} {c₀ : ℂ} : PP z c₀ (0 : G k (i + l) → ℂ) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => by simp⟩

theorem invQ_smul_add {p : ℕ} {Φ Φ' : G k n → ℂ} (c : ℂ) (h : IsInvariantRationalUnipotentFromRow p Φ) (h' : IsInvariantRationalUnipotentFromRow p Φ') : IsInvariantRationalUnipotentFromRow p (c • Φ + Φ') :=
  fun γ g hγ => by simp only [Pi.add_apply, Pi.smul_apply, h γ g hγ, h' γ g hγ]

theorem moderateHeckeVector_mono [AdeleTopologyProperties k] {S S' : Finset (Pl k)} (hS : S ⊆ S') {b : Sys k} {ω : (Ad k)ˣ →* ℂ} {e : G k n → ℂ} (H : ModerateHeckeVector S b ω e) :
    ModerateHeckeVector S' b ω e :=
  ⟨H.mg, ⟨H.sp.1, H.sp.2.1, fun v hv => H.sp.2.2 v fun h => hv (Finset.mem_coe.2 (hS (Finset.mem_coe.1 h)))⟩, H.lev, H.fin, H.rd⟩

theorem continuous_blockDiag_left (d : G k l) : Continuous fun x : G k i => bl x d := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun x : G k i => reindex finSumFinEquiv finSumFinEquiv (fromBlocks x.val 0 0 d.val)
    exact (Continuous.matrix_fromBlocks Units.continuous_val continuous_const continuous_const continuous_const).matrix_reindex _ _
  · show Continuous fun x : G k i => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (x⁻¹).val 0 0 d.inv)
    exact (Continuous.matrix_fromBlocks (Units.continuous_val.comp continuous_inv) continuous_const continuous_const
      continuous_const).matrix_reindex _ _

end GeneralLinearForms.GodementJacquet.DescentByCuspPairing
