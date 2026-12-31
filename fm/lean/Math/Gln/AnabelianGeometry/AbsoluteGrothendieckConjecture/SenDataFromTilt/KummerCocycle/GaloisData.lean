import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Cocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NonCyclotomicExample.MovingRootOfP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

variable (p) in
def twistedCocycleCoboundaryOpen : Prop :=
  ∀ c : padicInertiaSubgroup p → ℤ_[p], (∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ) →
    (∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), (p : ℤ_[p]) ^ k ∣ c σ) →
    ∃ (x : ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      ∀ σ ∈ H, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * (σ • x) + (rankOneBaseCp p).ι (c σ) = x

theorem padicSeriesEval_C (x : ℂ_[p]) (a : ℤ_[p]) :
    padicSeriesEval p x (MvPowerSeries.C a) = (rankOneBaseCp p).ι a := by
  unfold padicSeriesEval
  rw [tsum_eq_single 0]
  · rw [Finsupp.single_zero, MvPowerSeries.coeff_zero_C, pow_zero, mul_one]
  · intro k hk
    rw [MvPowerSeries.coeff_C, if_neg (by simpa using hk), map_zero, zero_mul]

theorem padicSeriesEval_zero (x : ℂ_[p]) : padicSeriesEval p x 0 = 0 := by
  unfold padicSeriesEval
  simp

theorem inertiaCyclotomicCharVal_mul (σ τ : padicInertiaSubgroup p) : inertiaCyclotomicCharVal p (σ * τ) = inertiaCyclotomicCharVal p σ * inertiaCyclotomicCharVal p τ := by
  simp [inertiaCyclotomicCharVal, map_mul]

theorem inertiaCyclotomicCharVal_one : inertiaCyclotomicCharVal p 1 = 1 := by simp [inertiaCyclotomicCharVal]

theorem binomialSubstPadicInt_C (a b : ℤ_[p]) : binomialSubstPadicInt p a (MvPowerSeries.C b) = MvPowerSeries.C b := by
  have h := AbsoluteGrothendieck.SenOperatorRankOne.Inst.hasSubst_binomialSeries_sub_one (p := p) a
  have e : (MvPowerSeries.C b : padicIntSeries p) = algebraMap ℤ_[p] (padicIntSeries p) b := by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  unfold binomialSubstPadicInt
  rw [e, ← MvPowerSeries.substAlgHom_apply h, AlgHom.commutes]

theorem C_mem_padicSeriesMaxIdeal_pow (k : ℕ) (a : ℤ_[p]) (ha : (p : ℤ_[p]) ^ k ∣ a) :
    (MvPowerSeries.C a : padicIntSeries p) ∈ padicSeriesMaxIdeal p ^ k := by
  obtain ⟨b, rfl⟩ := ha
  rw [map_mul, map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow AbsoluteGrothendieck.SenOperatorRankOne.Inst.C_prime_mem_padicSeriesMaxIdeal k)

variable {c : padicInertiaSubgroup p → ℤ_[p]}

theorem kummerCocycleOfP_one (hc : ∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ) : c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one, inertiaCyclotomicCharVal_one, one_mul] at h
  have h2 : c 1 + c 1 - c 1 = c 1 - c 1 := by rw [← h]
  simpa using h2

theorem kummerMatrix_one (hc : ∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ) : kummerCocycleMatrix p c 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kummerCocycleMatrix, inertiaCyclotomicCharVal_one, kummerCocycleOfP_one hc]

theorem kummerCocycleMatrix_mul (hc : ∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ) (σ τ : padicInertiaSubgroup p) :
    kummerCocycleMatrix p c (σ * τ) = kummerCocycleMatrix p c σ * (kummerCocycleMatrix p c τ).map (binomialSubstPadicInt p (inertiaCyclotomicCharVal p σ)) := by
  have hm : (kummerCocycleMatrix p c τ).map (binomialSubstPadicInt p (inertiaCyclotomicCharVal p σ)) = kummerCocycleMatrix p c τ := by
    ext i j
    simp only [Matrix.map_apply, kummerCocycleMatrix]
    rw [binomialSubstPadicInt_C]
  rw [hm, kummerCocycleMatrix, kummerCocycleMatrix, kummerCocycleMatrix, ← Matrix.map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, inertiaCyclotomicCharVal_mul, hc] <;> ring

theorem kummerMatrix_eval_eq (ζ : ℂ_[p]) (σ : padicInertiaSubgroup p) :
    senCocycleFibre p (kummerCocycleMatrix p c) ζ σ = !![(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ), (rankOneBaseCp p).ι (c σ); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [senCocycleFibre, cocycleFibre, kummerCocycleMatrix, padicSeriesEval_C,]
  · rw [← map_zero MvPowerSeries.C, padicSeriesEval_C, map_zero]
  · rw [← map_one MvPowerSeries.C, padicSeriesEval_C, map_one]

theorem cocycleDerivFibre_kummerCocycleMatrix (ζ : ℂ_[p]) (σ : padicInertiaSubgroup p) :
    cocycleDerivFibre p (fun _ => kummerCocycleMatrix p c σ) ζ (inertiaCyclotomicCharVal p σ) = 0 := by
  ext i j
  simp only [cocycleDerivFibre, Matrix.map_apply, kummerCocycleMatrix, Matrix.zero_apply]
  rw [MvPowerSeries.pderiv_C, padicSeriesEval_zero]

theorem padicInertiaSubgroup_smul_zero (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 :=
  map_zero (galoisExtendCompletion (σ : padicAbsGaloisGroup p))

theorem padicInertiaSubgroup_smul_one (σ : padicInertiaSubgroup p) : σ • (1 : ℂ_[p]) = 1 :=
  map_one (galoisExtendCompletion (σ : padicAbsGaloisGroup p))

def unipotentUpperMatrix (x : ℂ_[p]) : Matrix (Fin 2) (Fin 2) ℂ_[p] := !![1, x; 0, 1]

theorem unipotentUpperMatrix_unit (x : ℂ_[p]) : IsUnit (unipotentUpperMatrix x) := by
  rw [Matrix.isUnit_iff_isUnit_det, unipotentUpperMatrix, Matrix.det_fin_two_of]
  simp

theorem unipotentUpperMatrix_map (σ : padicInertiaSubgroup p) (x : ℂ_[p]) :
    (unipotentUpperMatrix x).map (fun y => σ • y) = unipotentUpperMatrix (σ • x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentUpperMatrix, padicInertiaSubgroup_smul_zero, padicInertiaSubgroup_smul_one]

def kummerHodgeTateWeights : Fin 2 → ℕ := ![1, 0]

theorem kummerCocycleMatrix_fibre_hodgeTate (ζ x : ℂ_[p]) (σ : padicInertiaSubgroup p)
    (hx : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * (σ • x) + (rankOneBaseCp p).ι (c σ) = x) :
    senCocycleFibre p (kummerCocycleMatrix p c) ζ σ * (unipotentUpperMatrix x).map (fun y => σ • y) =
      unipotentUpperMatrix x * Matrix.diagonal (fun i => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ kummerHodgeTateWeights i) := by
  rw [kummerMatrix_eval_eq, unipotentUpperMatrix_map]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipotentUpperMatrix, kummerHodgeTateWeights, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, hx]

def unipotentBlockDiag (x : ℂ_[p]) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ_[p] :=
  Matrix.fromBlocks (unipotentUpperMatrix x) 0 0 (unipotentUpperMatrix x)

theorem unipotentBlockDiag_unit (x : ℂ_[p]) : IsUnit (unipotentBlockDiag x) := by
  rw [Matrix.isUnit_iff_isUnit_det, unipotentBlockDiag, Matrix.det_fromBlocks_zero₂₁]
  have h := (Matrix.isUnit_iff_isUnit_det _).1 (unipotentUpperMatrix_unit x)
  exact h.mul h

theorem kummerCocycleMatrix_jet_hodgeTate (ζ x : ℂ_[p]) (σ : padicInertiaSubgroup p)
    (hx : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * (σ • x) + (rankOneBaseCp p).ι (c σ) = x) :
    senCocycleJetMatrix p (kummerCocycleMatrix p c) ζ σ * (unipotentBlockDiag x).map (fun y => σ • y) =
      unipotentBlockDiag x * Matrix.diagonal (fun i => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^
        Sum.elim kummerHodgeTateWeights (fun i => kummerHodgeTateWeights i + 1) i) := by
  have hV := kummerCocycleMatrix_fibre_hodgeTate ζ x σ hx
  rw [kummerMatrix_eval_eq, unipotentUpperMatrix_map] at hV
  have hmap : (unipotentBlockDiag x).map (fun y => σ • y) =
      Matrix.fromBlocks (unipotentUpperMatrix (σ • x)) 0 0 (unipotentUpperMatrix (σ • x)) := by
    rw [unipotentBlockDiag, Matrix.fromBlocks_map, unipotentUpperMatrix_map]
    congr 1 <;> ext i j <;> simp [padicInertiaSubgroup_smul_zero]
  rw [senCocycleJetMatrix, cocycleFirstJetAction, cocycleDerivFibre_kummerCocycleMatrix ζ σ, hmap]
  have hV0 : cocycleFibre p (fun _ => kummerCocycleMatrix p c σ) ζ (inertiaCyclotomicCharVal p σ) =
      !![(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ), (rankOneBaseCp p).ι (c σ); 0, 1] := kummerMatrix_eval_eq ζ σ
  rw [hV0, unipotentBlockDiag]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [unipotentUpperMatrix, kummerHodgeTateWeights, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Fintype.sum_sum_type] <;>
    first | ring1 | linear_combination hx | linear_combination (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * hx

theorem isSenGaloisData_kummerCocycleMatrix (hc : ∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ)
    (hs : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), (p : ℤ_[p]) ^ k ∣ c σ)
    (x : ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hx : ∀ σ ∈ H, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * (σ • x) + (rankOneBaseCp p).ι (c σ) = x) :
    isSenGaloisData p 2 ⊤ (kummerCocycleMatrix p c) := by
  refine ⟨by simp, kummerMatrix_one hc, fun σ _ τ _ => kummerCocycleMatrix_mul hc σ τ, ?_, ?_⟩
  · intro k
    have h1 : (1 : padicInertiaSubgroup p) ∈ {σ : padicInertiaSubgroup p | isOneModPow p k (cyclotomicCharPadicInt p σ)} := by
      simp [isOneModPow, cyclotomicCharPadicInt]
    filter_upwards [hs k, (AbsoluteGrothendieck.SenOperatorRankOne.A.gam_open p k).mem_nhds h1] with σ hcσ hg _ i j
    have hg' : (p : ℤ_[p]) ^ k ∣ inertiaCyclotomicCharVal p σ - 1 := hg
    fin_cases i <;> fin_cases j
    · convert C_mem_padicSeriesMaxIdeal_pow k _ hg' using 1
      simp [kummerCocycleMatrix, map_sub]
    · convert C_mem_padicSeriesMaxIdeal_pow k _ hcσ using 1
      simp [kummerCocycleMatrix]
    · simp [kummerCocycleMatrix]
    · simp [kummerCocycleMatrix]
  · intro n ζ _
    refine ⟨H ⊓ AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroup p n, ?_, le_top, fun σ hσ => hσ.2,
      ⟨unipotentUpperMatrix x, kummerHodgeTateWeights, unipotentUpperMatrix_unit x, ?_, fun σ hσ => kummerCocycleMatrix_fibre_hodgeTate ζ x σ (hx σ hσ.1)⟩,
      unipotentBlockDiag x, Sum.elim kummerHodgeTateWeights (fun i => kummerHodgeTateWeights i + 1), unipotentBlockDiag_unit x,
      fun σ hσ => kummerCocycleMatrix_jet_hodgeTate ζ x σ (hx σ hσ.1)⟩
    · rw [Subgroup.coe_inf]
      exact hH.inter (AbsoluteGrothendieck.SenOperatorRankOne.A.gam_open p n)
    · intro i; fin_cases i <;> simp [kummerHodgeTateWeights]

theorem kummerCocycleMatrix_not_factor_through_cyclotomic (hp3 : 3 ≤ p) :
    ∃ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ = 1 ∧ kummerCocycleMatrix p (kummerCocycleOfP p) σ ≠ 1 := by
  have hπ : pPowerRootOfP p 1 ^ p = p := by rw [pPowerRootOfP_succ, pPowerRootOfP_zero]
  obtain ⟨σ, hχ, hmv⟩ := AbsoluteGrothendieck.SenDataFromTilt.Inst.exists_cyclotomicChar_eq_one_and_smul_root_ne hp3 (pPowerRootOfP p 1) hπ
  refine ⟨σ, by rw [inertiaCyclotomicCharVal, hχ, Units.val_one], ?_⟩
  intro hU
  have h01 := congrFun (congrFun hU 0) 1
  simp only [kummerCocycleMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h01
  have hc0 : kummerCocycleOfP p σ = 0 := by
    have := congrArg (MvPowerSeries.constantCoeff) h01
    simpa using this
  apply hmv
  have hk : (kummerExponent σ 1 : ZMod (p ^ 1)) = (0 : ℕ) := by
    rw [← kummerCocycleOfP_toZModPow, hc0, map_zero, Nat.cast_zero]
  rw [kummerExponent_spec, compatRootOfUnity_pow_eq 1 _ _ hk, pow_zero, one_mul]

theorem exists_kummerCocycleMatrix_ne_one_on_ker (hp3 : 3 ≤ p) (hX : twistedCocycleCoboundaryOpen p) :
    ∃ (π ζ : ℕ → ℂ_[p]) (c : padicInertiaSubgroup p → ℤ_[p]),
      IsKummerCocycleOfPrime p π ζ c ∧ isSenGaloisData p 2 ⊤ (kummerCocycleMatrix p c) ∧
      ∃ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ = 1 ∧ kummerCocycleMatrix p c σ ≠ 1 := by
  obtain ⟨x, H, hH, hx⟩ := hX (kummerCocycleOfP p) kummerCocycleOfP_mul kummerCocycleOfP_small
  refine ⟨pPowerRootOfP p, compatRootOfUnity p, kummerCocycleOfP p, ⟨pPowerRootOfP_zero, pPowerRootOfP_succ, rfl, ?_,
    compatRootOfUnity_succ, kummerCocycleOfP_spec⟩, isSenGaloisData_kummerCocycleMatrix kummerCocycleOfP_mul kummerCocycleOfP_small x H hH hx,
    kummerCocycleMatrix_not_factor_through_cyclotomic hp3⟩
  have h := (compatRootOfUnity_one (p := p)).ne_one (by rw [pow_one]; exact hp.out.one_lt)
  exact h

theorem kummerGaloisDataExample_of_coboundary (hX : ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → twistedCocycleCoboundaryOpen p) : KummerGaloisDataExample := by
  intro p _ hp3
  exact exists_kummerCocycleMatrix_ne_one_on_ker hp3 (hX p hp3)

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
