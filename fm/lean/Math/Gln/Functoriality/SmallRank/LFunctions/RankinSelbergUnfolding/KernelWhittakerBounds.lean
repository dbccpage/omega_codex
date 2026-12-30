import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.ArchimedeanInequality
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGeneric.GaugeEstimates
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EntireIntegral
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EqualRankDuality
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGeneric.Statements
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem consecutiveRatio_eq_simpleRoot {i : ℕ} (l : i + 1 < n) (τ : Fin n → IdeleGroup₃ F) : rt l τ = be τ ⟨i, by omega⟩ := by
  simp only [rt, be]; rw [dif_pos l]
theorem last_bd (hn : 0 < n) : ∃ (c : ℝ) (M₃ : ℕ), 1 ≤ c ∧ 0 < M₃ ∧ ∀ (τ : Fin n → IdeleGroup₃ F) (c' : G F n), c' ∈ CompactRightFactors F n → ∀ i : Fin n, ¬ i.val + 1 < n →
    ‖(ideleToAdele (τ i)).1‖ ≤ c * ‖inf (lr (dA τ * c'))‖ ∧ ∀ N, Lev N (lr (dA τ * c')) → ((N * M₃ : ℕ) : FiniteAdeles₄ F) * (ideleToAdele (τ i)).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := by
  obtain ⟨c, M, c1, M0, h⟩ := act_bd (isCompact_Sn (F := F) (n := n)).inv
  refine ⟨c, M, c1, M0, fun τ c' hc i hi => ?_⟩
  obtain ⟨b1, b2⟩ := h c'⁻¹ (inv_mem_inv.2 hc) (lr (dA τ * c'))
  have e : act (lr (dA τ * c')) c'⁻¹ = lr (dA τ) := by rw [lr, ← act_mul, mul_inv_cancel_right]; rfl
  have e2 : lr (dA τ) i = ideleToAdele (τ i) := by
    have hi' : i.val + 1 = n := by have := i.2; omega
    rw [lr, act, vG_dA_eq_diagonal, rationalVector_lastBasisVector, vecMul_diagonal, SymplecticTransfer.eA, if_pos hi', one_mul]
  rw [e] at b1 b2
  refine ⟨?_, fun N hN => ?_⟩
  · refine le_trans ?_ b1
    rw [← e2]; exact norm_le_pi_norm (inf (lr (dA τ))) i
  · have := b2 N hN i
    rwa [e2] at this
theorem partialWhittakerCoefficient_kernel_decay (hn : 0 < n) {U : Subgroup (GF F n)} {φy a z} (k : Ker U φy a z) (β : Bool) (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (τ : Fin n → IdeleGroup₃ F) c, c ∈ CompactRightFactors F n → ∀ i, ‖PartialWhittakerCoefficient (χb F β) 1 (AK' φy a) (dA τ * c)‖ * (1 + ‖(ideleToAdele (be τ i)).1‖) ^ j ≤ C := by
  set r : ℕ := Module.finrank ℝ (ArchimedeanRowVector F (Fin n)) + 1 with hr
  have hrl : Module.finrank ℝ (ArchimedeanRowVector F (Fin n)) < r := by omega
  set I : ℝ := ∫ y : ArchimedeanRowVector F (Fin n), (1 + ‖y‖) ^ (-(r : ℝ)) ∂μI F (Fin n) with hI
  have I0 : 0 ≤ I := integral_nonneg fun y => by have := rp y; positivity
  have ps := ps_b (F := F) β
  set CI : Set (ArchimedeanGL₃ F n) := (fun c : G F n => c.1) '' CompactRightFactors F n
  have cCI : IsCompact CI := (isCompact_Sn (F := F) (n := n)).image continuous_fst
  have ex1 : ∀ i : Fin n, ∃ κ ≥ (0 : ℝ), ∀ (l : i.val + 1 < n), ∀ φ : G F n → ℂ, IsSmoothBoundedCuspidal φ →
      ∀ (j : ℕ) (B : ℝ), RightDerivativesBounded₂ j B φ → ∀ (τ : Fin n → IdeleGroup₃ F) (c : G F n), c.1 ∈ CI →
      ‖PartialWhittakerCoefficient (χb F β) 1 φ (dA τ * c)‖ * ‖(ideleToAdele (rt l τ)).1‖ ^ j ≤ B * κ ^ j := fun i => by
    by_cases l : i.val + 1 < n
    · obtain ⟨κ, k0, hk⟩ := root_W cCI l β
      exact ⟨κ, k0, fun _ => hk⟩
    · exact ⟨0, le_rfl, fun l' => absurd l' l⟩
  choose κ k0 hκ using ex1
  obtain ⟨c₃, M₃, c31, -, hlast⟩ := last_bd (F := F) hn
  obtain ⟨α₀, N₀, hα₀⟩ := k.ab 0
  obtain ⟨αj, Nj, hαj⟩ := k.ab j
  obtain ⟨β₁, hβ₁⟩ := k.sem j (N₀ + r)
  obtain ⟨β₂, hβ₂⟩ := k.sem 0 (Nj + r)
  have β10 : 0 ≤ β₁ * 1 := by simpa using HeightIntegrability.nonneg_of_rightDerivativesBounded (hβ₁ 0) |>.trans_eq (by simp)
  have β20 : 0 ≤ β₂ := by simpa using HeightIntegrability.nonneg_of_rightDerivativesBounded (hβ₂ 0)
  have α00 : 0 ≤ α₀ := by simpa using (norm_nonneg _).trans (by simpa using hα₀ 0 0)
  have αj0 : 0 ≤ αj := by simpa using (mul_nonneg (norm_nonneg _) (by have := rp (0 : ArchimedeanRowVector F (Fin n)); positivity)).trans (hαj 0 0)
  set Cr : Fin n → ℝ := fun i => 2 ^ j * β₁ * (1 + κ i ^ j) * α₀ * I
  have Cr0 : ∀ i, 0 ≤ Cr i := fun i => by
    have := k0 i
    have b : 0 ≤ β₁ := by simpa using β10
    positivity
  set Cl : ℝ := c₃ ^ j * β₂ * αj * I
  have Cl0 : 0 ≤ Cl := by have : 0 ≤ c₃ := by linarith
                          positivity
  refine ⟨(∑ i, Cr i) + Cl, add_nonneg (Finset.sum_nonneg fun i _ => Cr0 i) Cl0, fun τ c hc i => ?_⟩
  rw [RankinSelbergTheory.GenericDualIntegral.partialWhittakerCoefficient_kernel_eq_integral k hn]
  set x' := inf (lr (dA τ * c)) with hx'
  by_cases l : i.val + 1 < n
  · refine le_trans (HeightIntegrability.int_T r hrl (by positivity) (c := 2 ^ j * β₁ * (1 + κ i ^ j) * α₀) fun y => ?_) ?_
    · set By := β₁ * (1 + ‖y‖) ^ (-((N₀ + r : ℕ) : ℝ)) with hBy
      have B0 : 0 ≤ By := HeightIntegrability.nonneg_of_rightDerivativesBounded (hβ₁ y)
      have e1 : ‖PartialWhittakerCoefficient (χb F β) 1 (φy y) (dA τ * c)‖ ≤ By := norm_partialWhittakerCoefficient_le ps fun u => A1.RightDerivativesBounded.norm (hβ₁ y) _
      have e2 := hκ i l (φy y) (k.sc y) j By (hβ₁ y) τ c ⟨c, hc, rfl⟩
      rw [show rt l τ = be τ i from consecutiveRatio_eq_simpleRoot l τ] at e2
      have e3 := hα₀ y x'
      simp only [CharP.cast_eq_zero, Real.rpow_zero, mul_one] at e3
      have ey : (1 + ‖y‖) ^ (-((N₀ + r : ℕ) : ℝ)) * (1 + ‖y‖) ^ (N₀ : ℝ) = (1 + ‖y‖) ^ (-(r : ℝ)) := by
        rw [← Real.rpow_add (rp y)]; congr 1; push_cast; ring
      set X := ‖(ideleToAdele (be τ i)).1‖
      have X0 : 0 ≤ X := norm_nonneg _
      set w := ‖PartialWhittakerCoefficient (χb F β) 1 (φy y) (dA τ * c)‖
      have w0 : 0 ≤ w := norm_nonneg _
      have q : w * (1 + X) ^ j ≤ 2 ^ j * (By * (1 + κ i ^ j)) := by
        calc w * (1 + X) ^ j ≤ w * (2 ^ j * (1 + X ^ j)) := by gcongr; exact pow_two_bd X X0 j
          _ = 2 ^ j * (w + w * X ^ j) := by ring
          _ ≤ 2 ^ j * (By + By * κ i ^ j) := by gcongr
          _ = _ := by ring
      have a0 : 0 ≤ α₀ * (1 + ‖y‖) ^ (N₀ : ℝ) := (norm_nonneg _).trans e3
      rw [norm_mul]
      calc w * ‖a y x'‖ * (1 + X) ^ j = (w * (1 + X) ^ j) * ‖a y x'‖ := by ring
        _ ≤ (2 ^ j * (By * (1 + κ i ^ j))) * (α₀ * (1 + ‖y‖) ^ (N₀ : ℝ)) :=
            mul_le_mul q e3 (norm_nonneg _) (by have := k0 i; positivity)
        _ = _ := by rw [← ey, hBy]; ring
    · refine le_trans (le_of_eq rfl) ?_
      have := Finset.single_le_sum (f := Cr) (fun i _ => Cr0 i) (Finset.mem_univ i)
      simp only [Cr] at this ⊢
      linarith
  · have hb : be τ i = τ i := by rw [be, dif_neg l]
    rw [hb]
    obtain ⟨t1, -⟩ := hlast τ c hc i l
    set X := ‖(ideleToAdele (τ i)).1‖
    have X0 : 0 ≤ X := norm_nonneg _
    have x0 : 0 ≤ ‖x'‖ := norm_nonneg _
    have t2 : 1 + X ≤ c₃ * (1 + ‖x'‖) := by nlinarith
    have t3 : (1 + X) ^ j ≤ c₃ ^ j * (1 + ‖x'‖) ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) t2 j
    refine le_trans (HeightIntegrability.int_T r hrl (by positivity) (c := c₃ ^ j * β₂ * αj) fun y => ?_) ?_
    · set By := β₂ * (1 + ‖y‖) ^ (-((Nj + r : ℕ) : ℝ)) with hBy
      have B0 : 0 ≤ By := HeightIntegrability.nonneg_of_rightDerivativesBounded (hβ₂ y)
      have e1 : ‖PartialWhittakerCoefficient (χb F β) 1 (φy y) (dA τ * c)‖ ≤ By := norm_partialWhittakerCoefficient_le ps fun u => norm_le_of_rightDerivativesBounded_zero (hβ₂ y) _
      have e3 := hαj y x'
      rw [Real.rpow_natCast] at e3
      have ey : (1 + ‖y‖) ^ (-((Nj + r : ℕ) : ℝ)) * (1 + ‖y‖) ^ (Nj : ℝ) = (1 + ‖y‖) ^ (-(r : ℝ)) := by
        rw [← Real.rpow_add (rp y)]; congr 1; push_cast; ring
      have c30 : 0 ≤ c₃ := by linarith
      have p0 : 0 ≤ (1 + ‖x'‖) ^ j := by positivity
      rw [norm_mul]
      calc ‖PartialWhittakerCoefficient (χb F β) 1 (φy y) (dA τ * c)‖ * ‖a y x'‖ * (1 + X) ^ j
          ≤ ‖PartialWhittakerCoefficient (χb F β) 1 (φy y) (dA τ * c)‖ * ‖a y x'‖ * (c₃ ^ j * (1 + ‖x'‖) ^ j) := by gcongr
        _ = c₃ ^ j * (‖PartialWhittakerCoefficient (χb F β) 1 (φy y) (dA τ * c)‖ * (‖a y x'‖ * (1 + ‖x'‖) ^ j)) := by ring
        _ ≤ c₃ ^ j * (By * (αj * (1 + ‖y‖) ^ (Nj : ℝ))) := by
            gcongr
        _ = _ := by rw [← ey, hBy]; ring
    · have := Finset.sum_nonneg (s := Finset.univ) fun i _ => Cr0 i
      simp only [Cl] at *
      linarith
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem ker_ne {U : Subgroup (GF F n)} {φy a z} (k : Ker U φy a z) (hn : 0 < n) {β : Bool} {g : G F n}
    (h : PartialWhittakerCoefficient (χb F β) 1 (AK' φy a) g ≠ 0) : ∃ y, PartialWhittakerCoefficient (χb F β) 1 (φy y) g ≠ 0 := by
  by_contra c
  push_neg at c
  exact h (by rw [RankinSelbergTheory.GenericDualIntegral.partialWhittakerCoefficient_kernel_eq_integral k hn]; simp [c])
theorem Wt_lev (hn : 0 < n) {U : Subgroup (GF F n)} (hU : IsOpen (U : Set (GF F n))) {φy a z} (k : Ker U φy a z) (β : Bool)
    {b : (Fin n → FiniteAdeles₄ F) → ℂ} {L : ℕ} {Mb : ℝ} (hb : IsBoundedLatticeSupported b L Mb) (hL : 0 < L) :
    ∃ L' : ℕ, 0 < L' ∧ ∀ (τ : Fin n → IdeleGroup₃ F) c, c ∈ CompactRightFactors F n → PartialWhittakerCoefficient (χb F β) 1 (AK' φy a) (dA τ * c) * b (fin (lr (dA τ * c))) ≠ 0 →
      ∀ i, (L' : FiniteAdeles₄ F) * (ideleToAdele (be τ i)).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := by
  obtain ⟨c₃, M₃, -, M0, hlast⟩ := last_bd (F := F) hn
  set C' : Set (GF F n) := (fun c : G F n => c.2) '' CompactRightFactors F n
  have cC : IsCompact C' := (isCompact_Sn (F := F) (n := n)).image continuous_snd
  have ex1 : ∀ i : Fin n, ∃ Li : ℕ, 0 < Li ∧ ∀ (τ : Fin n → IdeleGroup₃ F) c, c ∈ CompactRightFactors F n → PartialWhittakerCoefficient (χb F β) 1 (AK' φy a) (dA τ * c) * b (fin (lr (dA τ * c))) ≠ 0 →
      (Li : FiniteAdeles₄ F) * (ideleToAdele (be τ i)).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := fun i => by
    by_cases l : i.val + 1 < n
    · obtain ⟨L₁, L₁0, H⟩ := root_L cC l β hU
      refine ⟨L₁, L₁0, fun τ c hc h => ?_⟩
      obtain ⟨y, hy⟩ := ker_ne k hn (left_ne_zero_of_mul h)
      have := H (φy y) (k.sc y).toAu (k.fix y) τ c ⟨c, hc, rfl⟩ hy
      rwa [show rt l τ = be τ i from consecutiveRatio_eq_simpleRoot l τ] at this
    · refine ⟨L * M₃, Nat.mul_pos hL M0, fun τ c hc h => ?_⟩
      have hbn := right_ne_zero_of_mul h
      have hv := hb.lev _ hbn
      have hb' : be τ i = τ i := by rw [be, dif_neg l]
      rw [hb']
      exact (hlast τ c hc i l).2 L hv
  choose Li Li0 hLi using ex1
  refine ⟨∏ i, Li i, Finset.prod_pos fun i _ => Li0 i, fun τ c hc h i => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  push_cast
  rw [mul_comm (Li i : FiniteAdeles₄ F), mul_assoc]
  exact mul_mem (by exact_mod_cast natCast_mem (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F) (∏ j ∈ Finset.univ.erase i, Li j)) (hLi i τ c hc h)
theorem Wt_gauge (hn : 0 < n) (r : ℕ) : ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ {μ : Measure (G F n)} [μ.IsHaarMeasure] {DN}, IsRationalFundamentalDomain 0 μ DN →
    ∀ {U : Subgroup (GF F n)} {φy a z} {b : (Fin n → FiniteAdeles₄ F) → ℂ} {L : ℕ} {Mb : ℝ} {φ₂ : G F n → ℂ} {B₂ : ℝ}, IsOpen (U : Set (GF F n)) →
    Ker U φy a z → IsBoundedLatticeSupported b L Mb → 0 < L → Au φ₂ → HasModerateGrowth₃ r B₂ φ₂ → ∀ β : Bool,
    ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb F β) 1 (AK' φy a) g * b (fin (lr g))‖ₑ * Lam φ₂ g * ENNReal.ofReal (ad g ^ σ) ∂μ ≠ ⊤ := by
  obtain ⟨σ₀, H⟩ := gauge_abs (F := F) hn r
  refine ⟨σ₀, fun σ hσ μ _ DN hD U φy a z b L Mb φ₂ B₂ hU k hb hL a2 g2 β => ?_⟩
  have ps := ps_b (F := F) β
  have pA := mirabolicAutomorphic_of_continuous_of_invariant k.A_cont (k.A_P hn)
  have cb : Continuous fun g : G F n => b (fin (lr g)) := hb.cont.comp (EqualRankIntegral.fin_cont.comp lr_cont)
  have mW : Continuous fun g => PartialWhittakerCoefficient (χb F β) 1 (AK' φy a) g * b (fin (lr g)) := (W_cont ps k.A_cont 1).mul cb
  have Mb0 : 0 ≤ Mb := (norm_nonneg _).trans (hb.bd 0)
  refine H σ hσ hD mW.measurable (fun u hu g => ?_) (fun N => ?_) (Wt_lev hn hU k β hb hL) a2 g2
  · rw [norm_mul, norm_mul, W_norm ps pA hu, lr_N hn u hu g]
  · obtain ⟨C, C0, hC⟩ := partialWhittakerCoefficient_kernel_decay hn k β (n * N)
    refine ⟨C * Mb, by positivity, fun τ c hc => ?_⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i₀, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => 1 + ‖(ideleToAdele (be τ i)).1‖) Finset.univ_nonempty
    set x := ‖(ideleToAdele (be τ i₀)).1‖
    have x0 : 0 ≤ x := norm_nonneg _
    have P1 : SimpleRootProduct₂ τ ≤ (1 + x) ^ n := by
      calc SimpleRootProduct₂ τ ≤ ∏ i : Fin n, (1 + x) := Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hi i (Finset.mem_univ i)
        _ = _ := by simp
    have P2 : SimpleRootProduct₂ τ ^ N ≤ (1 + x) ^ (n * N) := by
      calc SimpleRootProduct₂ τ ^ N ≤ ((1 + x) ^ n) ^ N := pow_le_pow_left₀ (by linarith [one_le_simpleRootProduct τ]) P1 N
        _ = _ := (pow_mul _ _ _).symm
    rw [norm_mul]
    have p0 : 0 ≤ SimpleRootProduct₂ τ ^ N := by have := one_le_simpleRootProduct τ; positivity
    calc _ = (‖PartialWhittakerCoefficient (χb F β) 1 (AK' φy a) (dA τ * c)‖ * SimpleRootProduct₂ τ ^ N) * ‖b (fin (lr (dA τ * c)))‖ := by ring
      _ ≤ (‖PartialWhittakerCoefficient (χb F β) 1 (AK' φy a) (dA τ * c)‖ * (1 + x) ^ (n * N)) * Mb := by
          gcongr
          exact hb.bd _
      _ ≤ C * Mb := by
          gcongr
          exact hC τ c hc i₀
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def EqualRankKernelIntegrand (φy : ArchimedeanRowVector F (Fin n) → G F n → ℂ) (a : ArchimedeanRowVector F (Fin n) → ArchimedeanRowVector F (Fin n) → ℂ) (b : (Fin n → FiniteAdeles₄ F) → ℂ) (φ₂ : G F n → ℂ) (s : ℂ)
    (p : ArchimedeanRowVector F (Fin n) × G F n) : ℂ := φy p.1 p.2 * φ₂ p.2 * (pureTensor₃ (a p.1) b (lr p.2) * ((ad p.2 : ℝ) : ℂ) ^ s)
theorem ker_int (hd : Decay) (hn : 0 < n) (r : ℕ) {σ : ℝ} (hσ : ((r + (n * AutomorphicRepresentationsGL.dK F + 1) + 1 : ℕ) : ℝ) ≤ σ)
    {μ : Measure (G F n)} [μ.IsHaarMeasure] {D DP} (hD : IsRationalFundamentalDomain n μ D) (hP : IsRationalFundamentalDomain (n - 1) μ DP) {U : Subgroup (GF F n)}
    (hU : IsOpen (U : Set (GF F n))) {L : ℕ} (hL : 0 < L) {φy a z} {b : (Fin n → FiniteAdeles₄ F) → ℂ} {Mb : ℝ} {φ₂ : G F n → ℂ} {B₂ : ℝ}
    {s : ℂ} (hs : s.re = σ) (k : Ker U φy a z) (hb : IsBoundedLatticeSupported b L Mb) (a2 : Au φ₂) (g2 : HasModerateGrowth₃ r B₂ φ₂) :
    Integrable (EqualRankKernelIntegrand φy a b φ₂ s) ((μI F (Fin n)).prod (μ.restrict DP)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have : SigmaFinite μ := @MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _ _ _ _ μ _ gSig
  obtain ⟨N, R, H⟩ := fin6 (F := F) hn r hσ
  obtain ⟨k₀, C', hC'⟩ := hd F n U N hn hU
  obtain ⟨α, N₁, hα⟩ := k.ab R
  set rr : ℕ := Module.finrank ℝ (ArchimedeanRowVector F (Fin n)) + 1 with hrr
  obtain ⟨β, hβ⟩ := k.sem k₀ (N₁ + rr)
  have β0 : 0 ≤ β := by simpa using HeightIntegrability.nonneg_of_rightDerivativesBounded (hβ 0)
  have α0 : 0 ≤ α := by simpa using (mul_nonneg (norm_nonneg _) (by have := rp (0 : ArchimedeanRowVector F (Fin n)); positivity)).trans (hα 0 0)
  have Mb0 : 0 ≤ Mb := (norm_nonneg _).trans (hb.bd 0)
  have Fc : Continuous (EqualRankKernelIntegrand φy a b φ₂ s) := k.continuous_parametric_rankinSelberg_integrand hb a2.cont s
  set K₀ := |C'| * β * |B₂| * α * Mb
  have K00 : 0 ≤ K₀ := by positivity
  set T : G F n → ℝ := fun g => mm g ^ N * MM g ^ r * ad g ^ σ * wt L R (lr g)
  have T0 : ∀ g, 0 ≤ T g := fun g => by
    have := auxGroupFunction_pos g; have := zero_le_MM g; have := ad_pos g; have := wt_nonneg L (R : ℝ) (lr g); positivity
  have pt : ∀ y g, ‖EqualRankKernelIntegrand φy a b φ₂ s (y, g)‖ ≤ (1 + ‖y‖) ^ (-(rr : ℝ)) * (K₀ * T g) := fun y g => by
    have p := rp y
    have m0 := auxGroupFunction_pos g
    have M0 := zero_le_MM g
    have a0 := ad_pos g
    have e1 : ‖φy y g‖ ≤ |C'| * (β * (1 + ‖y‖) ^ (-((N₁ + rr : ℕ) : ℝ))) * mm g ^ N := by
      have := hC' (φy y) _ (k.sc y) (k.fix y) (hβ y) g
      refine this.trans ?_
      have : 0 ≤ β * (1 + ‖y‖) ^ (-((N₁ + rr : ℕ) : ℝ)) := by positivity
      show C' * _ * mm g ^ N ≤ _
      gcongr
      exact le_abs_self _
    have e2 : ‖φ₂ g‖ ≤ |B₂| * MM g ^ r := (g2 g).trans (by
      show B₂ * MM g ^ r ≤ _
      gcongr
      exact le_abs_self _)
    have e3 : ‖pureTensor₃ (a y) b (lr g)‖ ≤ (α * (1 + ‖y‖) ^ (N₁ : ℝ)) * Mb * wt L R (lr g) := by
      rw [pureTensor₃, norm_mul]
      by_cases l : Lev L (lr g)
      · have q := hα y (inf (lr g))
        have px := rp (inf (lr g))
        have w : wt L (R : ℝ) (lr g) = (1 + ‖inf (lr g)‖) ^ (-(R : ℝ)) := by rw [wt, if_pos l]
        rw [w]
        have q2 : ‖a y (inf (lr g))‖ ≤ α * (1 + ‖y‖) ^ (N₁ : ℝ) * (1 + ‖inf (lr g)‖) ^ (-(R : ℝ)) := by
          rw [Real.rpow_neg px.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact q
        calc _ ≤ (α * (1 + ‖y‖) ^ (N₁ : ℝ) * (1 + ‖inf (lr g)‖) ^ (-(R : ℝ))) * Mb := mul_le_mul q2 (hb.bd _) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · have z0 : b (fin (lr g)) = 0 := by_contra fun c => l (hb.lev _ c)
        rw [z0, norm_zero, mul_zero]
        have := wt_nonneg L (R : ℝ) (lr g)
        positivity
    have e4 : ‖((ad g : ℝ) : ℂ) ^ s‖ = ad g ^ σ := by rw [norm_cpow_ad, hs]
    have ey : (1 + ‖y‖) ^ (-((N₁ + rr : ℕ) : ℝ)) * (1 + ‖y‖) ^ (N₁ : ℝ) = (1 + ‖y‖) ^ (-(rr : ℝ)) := by
      rw [← Real.rpow_add p]; congr 1; push_cast; ring
    have w0 := wt_nonneg L (R : ℝ) (lr g)
    rw [EqualRankKernelIntegrand, norm_mul, norm_mul, norm_mul, e4]
    calc _ ≤ (|C'| * (β * (1 + ‖y‖) ^ (-((N₁ + rr : ℕ) : ℝ))) * mm g ^ N) * (|B₂| * MM g ^ r) *
          ((α * (1 + ‖y‖) ^ (N₁ : ℝ)) * Mb * wt L R (lr g) * ad g ^ σ) := by gcongr
      _ = _ := by simp only [T, K₀]; rw [← ey]; ring
  have yi := y_int (K := F) (n := n) rr (by omega)
  set Iy : ℝ := ∫ y : ArchimedeanRowVector F (Fin n), (1 + ‖y‖) ^ (-(rr : ℝ)) ∂μI F (Fin n)
  have Iy0 : 0 ≤ Iy := integral_nonneg fun y => by have := rp y; positivity
  set X : G F n → ℝ≥0∞ := fun g => ∫⁻ y, ‖EqualRankKernelIntegrand φy a b φ₂ s (y, g)‖ₑ ∂μI F (Fin n) with hX
  have mX : Measurable X := Fc.enorm.measurable.lintegral_prod_left'
  have pX : IsMirabolicRationalInvariant X := fun δ hδ g => by
    simp only [hX]
    refine lintegral_congr fun y => ?_
    obtain ⟨γ, -, rfl⟩ := id hδ
    have e1 := C2.lr_P hn _ hδ g
    have e2 := C2.ad_P _ hδ g
    simp only [EqualRankKernelIntegrand, e1, e2, (k.sc y).inv, a2.inv]
  have bX : ∀ g, X g ≤ ENNReal.ofReal ((K₀ * Iy) * (mm g ^ N * MM g ^ r * ad g ^ σ) * wt L R (lr g)) := fun g => by
    have t := T0 g
    have e : ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-(rr : ℝ)) * (K₀ * T g)) ∂μI F (Fin n) = ENNReal.ofReal (Iy * (K₀ * T g)) := by
      rw [← integral_mul_const, ofReal_integral_eq_lintegral_ofReal (yi.mul_const _)
        (.of_forall fun y => by have := rp y; positivity)]
    calc X g ≤ ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-(rr : ℝ)) * (K₀ * T g)) ∂μI F (Fin n) := lintegral_mono fun y => by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (pt y g)
      _ = _ := by rw [e]; congr 1; simp only [T]; ring
  refine ⟨Fc.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ Fc.enorm.aemeasurable]
  exact (H hD hP mX pX hL (by positivity) bX).lt_top
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem bdΨ {L : ℕ} {a : ArchimedeanRowVector F (Fin n) → ℂ} {b : (Fin n → FiniteAdeles₄ F) → ℂ} {M : ℝ} (hb : IsBoundedLatticeSupported b L M) {k R : ℕ} {α : ℝ}
    (ha : ∀ x, ‖a x‖ * (1 + ‖x‖) ^ ((k + R : ℕ) : ℝ) ≤ α) :
    Bd L k (α ^ 2 * M ^ 2) fun x => ((wt L (-(R : ℝ)) x * ‖a (inf x)‖ ^ 2 * ‖b (fin x)‖ ^ 2 : ℝ) : ℂ) :=
  RankinSelbergTheory.bd_of (by positivity) fun x => by
  have w0 := wt_nonneg L (-(R : ℝ)) x
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  unfold wt; split_ifs with hl
  · have p := rp (inf x)
    have q := ha (inf x)
    have P : 0 < (1 + ‖inf x‖) ^ ((k + R : ℕ) : ℝ) := Real.rpow_pos_of_pos p _
    have e1 : ‖a (inf x)‖ ≤ α * ((1 + ‖inf x‖) ^ ((k + R : ℕ) : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ P]; exact q
    have e2 : ‖a (inf x)‖ ^ 2 ≤ (α * ((1 + ‖inf x‖) ^ ((k + R : ℕ) : ℝ))⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    have e3 : ‖b (fin x)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb.bd _) 2
    have e4 : (1 + ‖inf x‖) ^ (-(-(R : ℝ))) * ((1 + ‖inf x‖) ^ ((k + R : ℕ) : ℝ))⁻¹ ^ 2 ≤ (1 + ‖inf x‖) ^ (-(k : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast ((1 + ‖inf x‖) ^ _), ← Real.rpow_mul p.le, ← Real.rpow_neg p.le, ← Real.rpow_add p]
      exact Real.rpow_le_rpow_of_exponent_le (by simp) (by push_cast; nlinarith [(Nat.cast_nonneg R : (0:ℝ) ≤ R), (Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    calc (1 + ‖inf x‖) ^ (-(-(R : ℝ))) * ‖a (inf x)‖ ^ 2 * ‖b (fin x)‖ ^ 2 ≤
          (1 + ‖inf x‖) ^ (-(-(R : ℝ))) * (α * ((1 + ‖inf x‖) ^ ((k + R : ℕ) : ℝ))⁻¹) ^ 2 * M ^ 2 := by gcongr
      _ = α ^ 2 * M ^ 2 * ((1 + ‖inf x‖) ^ (-(-(R : ℝ))) * ((1 + ‖inf x‖) ^ ((k + R : ℕ) : ℝ))⁻¹ ^ 2) := by ring
      _ ≤ α ^ 2 * M ^ 2 * (1 + ‖inf x‖) ^ (-(k : ℝ)) := mul_le_mul_of_nonneg_left e4 (by positivity)
  · simp
theorem chainE (hd : Decay) (hn : 0 < n) (r : ℕ) : ∃ σ₀ : ℝ, ∀ {μ : Measure (G F n)} [μ.IsHaarMeasure] {D DP DN : Set (G F n)},
    IsRationalFundamentalDomain n μ D → IsRationalFundamentalDomain (n - 1) μ DP → IsRationalFundamentalDomain 0 μ DN → ∀ {U : Subgroup (GF F n)}, IsOpen (U : Set (GF F n)) → ∀ {L : ℕ}, 0 < L →
    ∀ (s : ℂ), σ₀ < s.re → ∀ (φy : ArchimedeanRowVector F (Fin n) → G F n → ℂ) (a : ArchimedeanRowVector F (Fin n) → ArchimedeanRowVector F (Fin n) → ℂ) (z : ℂ)
      (b : (Fin n → FiniteAdeles₄ F) → ℂ) (Mb : ℝ) (φ₂ : G F n → ℂ) (B₂ : ℝ), Ker U φy a z → IsBoundedLatticeSupported b L Mb → Au φ₂ → HasModerateGrowth₃ r B₂ φ₂ →
      ∀ (β : Bool) (kk : ℕ), IntegrableOn (fun g => PartialWhittakerCoefficient (χb F β) 1 (AK' φy a) g * PartialWhittakerCoefficient (χb F !β) 1 (tr kk φ₂) g * ρE b s g) DN μ ∧
      ∫ g in DP, AK' φy a g * tr kk φ₂ g * ρE b s g ∂μ =
        ∫ g in DN, PartialWhittakerCoefficient (χb F β) 1 (AK' φy a) g * PartialWhittakerCoefficient (χb F !β) 1 (tr kk φ₂) g * ρE b s g ∂μ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨S, R', h4⟩ := fin5 (F := F) hn r
  refine ⟨((S : ℝ) + 2) / 2, fun {μ _ D DP DN} hD hP hN U hU L hL s hs φy a z b Mb φ₂ B₂ k hb a2 g2 β kk => ?_⟩
  have : SigmaFinite μ := @MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _ _ _ _ μ _ gSig
  set σ := s.re with hσ
  have p1 : 1 < 2 * σ := by have : (0 : ℝ) ≤ S := Nat.cast_nonneg S; linarith
  have p2 : 1 < 2 * σ - S := by linarith
  obtain ⟨k₁, C₁, j₁⟩ := jlW hd hP hU hL p1 0
  obtain ⟨k₂, C₂, j₂⟩ := jlW hd hP hU hL p2 0
  set rr : ℕ := Module.finrank ℝ (ArchimedeanRowVector F (Fin n)) + 1 with hrr
  have adm : Measurable (ad : G F n → ℝ) := RankinSelbergTheory.ad_cont.measurable
  let w₂ : G F n → ℝ≥0∞ := fun g => ENNReal.ofReal (wt L R' (lr g) * min 1 (ad g) ^ S)
  let w₁ : G F n → ℝ≥0∞ := fun g => ENNReal.ofReal ((wt L (-(R' : ℝ)) (lr g) * ‖b (fin (lr g))‖ ^ 2) *
    (ad g ^ (2 * σ) * (min 1 (ad g) ^ S)⁻¹))
  have m2 : Measurable w₂ := ((C2.wt_meas L _).mul
    ((measurable_const.min adm).pow_const S)).ennreal_ofReal
  have m1 : Measurable w₁ := (((C2.wt_meas L _).mul
    (((hb.cont.comp (fin_cont.comp C2.lr_cont)).norm).measurable.pow_const 2)).mul ((adm.pow_const _).mul
      ((measurable_const.min adm).pow_const S).inv)).ennreal_ofReal
  let Ψy : ArchimedeanRowVector F (Fin n) → AdelicRowVector F (Fin n) → ℂ := fun y x =>
    ((wt L (-(R' : ℝ)) x * ‖a y (inf x)‖ ^ 2 * ‖b (fin x)‖ ^ 2 : ℝ) : ℂ)
  have pw : ∀ y g, ‖φy y g * a y (inf (lr g))‖ₑ ^ 2 * w₁ g ≤
      ‖φy y g‖ₑ ^ 2 * ENNReal.ofReal 1 * ‖Ψy y (lr g)‖ₑ * ENNReal.ofReal (ad g ^ (2 * σ)) +
      ‖φy y g‖ₑ ^ 2 * ENNReal.ofReal 1 * ‖Ψy y (lr g)‖ₑ * ENNReal.ofReal (ad g ^ (2 * σ - S)) := fun y g => by
    have a0 := RankinSelbergTheory.ad_pos g
    have W0 : 0 ≤ wt L (-(R' : ℝ)) (lr g) * ‖b (fin (lr g))‖ ^ 2 := mul_nonneg (wt_nonneg _ _ _) (sq_nonneg _)
    have Ψ0 : 0 ≤ wt L (-(R' : ℝ)) (lr g) * ‖a y (inf (lr g))‖ ^ 2 * ‖b (fin (lr g))‖ ^ 2 :=
      mul_nonneg (mul_nonneg (wt_nonneg _ _ _) (sq_nonneg _)) (sq_nonneg _)
    rw [show ‖Ψy y (lr g)‖ₑ = _ from enorm_ofReal_of_nonneg₃ _ Ψ0, enorm_mul, mul_pow, ENNReal.ofReal_one, mul_one, ← mul_add, mul_assoc (‖φy y g‖ₑ ^ 2)]
    have hh : ‖a y (inf (lr g))‖ₑ ^ 2 * w₁ g ≤
        ENNReal.ofReal (wt L (-(R' : ℝ)) (lr g) * ‖a y (inf (lr g))‖ ^ 2 * ‖b (fin (lr g))‖ ^ 2) *
          (ENNReal.ofReal (ad g ^ (2 * σ)) + ENNReal.ofReal (ad g ^ (2 * σ - S))) := by
      rw [← ENNReal.ofReal_add (Real.rpow_nonneg a0.le _) (Real.rpow_nonneg a0.le _),
        ← ENNReal.ofReal_mul Ψ0, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have q : (ad g ^ (2 * σ) * (min 1 (ad g) ^ S)⁻¹) ≤ (ad g ^ (2 * σ) + ad g ^ (2 * σ - S)) := rpow_mul_inv_min_one_pow_le S a0
      calc ‖a y (inf (lr g))‖ ^ 2 * ((wt L (-(R' : ℝ)) (lr g) * ‖b (fin (lr g))‖ ^ 2) *
            (ad g ^ (2 * σ) * (min 1 (ad g) ^ S)⁻¹)) ≤ ‖a y (inf (lr g))‖ ^ 2 *
              ((wt L (-(R' : ℝ)) (lr g) * ‖b (fin (lr g))‖ ^ 2) * (ad g ^ (2 * σ) + ad g ^ (2 * σ - S))) := by gcongr
        _ = _ := by ring
    exact (mul_le_mul_right hh _).trans_eq (by ring)
  have hyb : ∃ C' : ℝ, ∀ y, ∫⁻ g in DP, ‖φy y g * a y (inf (lr g))‖ₑ ^ 2 * w₁ g ∂μ ≤
      ENNReal.ofReal (C' * (1 + ‖y‖) ^ (-(2 * ((2 * (Module.finrank ℝ (ArchimedeanRowVector F (Fin n)) + 1) : ℕ) : ℝ)))) := by
    obtain ⟨α₁, N₁, hα₁⟩ := k.ab (k₁ + R')
    obtain ⟨α₂, N₂, hα₂⟩ := k.ab (k₂ + R')
    obtain ⟨β₁, hβ₁⟩ := k.sem k₁ (N₁ + 2 * rr)
    obtain ⟨β₂, hβ₂⟩ := k.sem k₂ (N₂ + 2 * rr)
    refine ⟨|C₁| * β₁ ^ 2 * (α₁ ^ 2 * Mb ^ 2) + |C₂| * β₂ ^ 2 * (α₂ ^ 2 * Mb ^ 2), fun y => ?_⟩
    have e1 := j₁ (φy y) _ (fun _ => 1) 1 (Ψy y) _ z (k.sc y) (k.fix y) (hβ₁ y) k.z0 (k.cen y) measurable_const (fun _ => zero_le_one)
      (fun _ _ => rfl) (fun _ _ => rfl) zero_le_one (fun g hg => by simp) (bdΨ hb (fun x => hα₁ y x))
    have e2 := j₂ (φy y) _ (fun _ => 1) 1 (Ψy y) _ z (k.sc y) (k.fix y) (hβ₂ y) k.z0 (k.cen y) measurable_const (fun _ => zero_le_one)
      (fun _ _ => rfl) (fun _ _ => rfl) zero_le_one (fun g hg => by simp) (bdΨ hb (fun x => hα₂ y x))
    have Ψm : Measurable fun g : G F n => ‖Ψy y (lr g)‖ₑ :=
      (Complex.measurable_ofReal.comp (((C2.wt_meas L _).mul ((k.ja.comp (continuous_const.prodMk
        (inf_cont.comp C2.lr_cont))).norm.measurable.pow_const 2)).mul
          ((hb.cont.comp (fin_cont.comp C2.lr_cont)).norm.measurable.pow_const 2))).enorm
    refine (lintegral_mono (pw y)).trans ?_
    have hm : AEMeasurable (fun g => ‖φy y g‖ₑ ^ 2 * ENNReal.ofReal 1 * ‖Ψy y (lr g)‖ₑ *
        ENNReal.ofReal (ad g ^ (2 * σ))) (μ.restrict DP) :=
      ((((k.sc y).cont.enorm.measurable.pow_const 2).mul measurable_const).mul Ψm).mul
        (adm.pow_const _).ennreal_ofReal |>.aemeasurable
    rw [lintegral_add_left' hm]
    refine (add_le_add e1 e2).trans ?_
    have p := rp y
    have ey : ∀ N : ℕ, ((1 + ‖y‖) ^ (-((N + 2 * rr : ℕ) : ℝ))) ^ 2 * ((1 + ‖y‖) ^ (N : ℝ)) ^ 2 =
        (1 + ‖y‖) ^ (-(2 * ((2 * rr : ℕ) : ℝ))) := fun N => by
      rw [← mul_pow, ← Real.rpow_add p, ← Real.rpow_natCast, ← Real.rpow_mul p.le]; congr 1; push_cast; ring
    have t1 : C₁ * (β₁ * (1 + ‖y‖) ^ (-((N₁ + 2 * rr : ℕ) : ℝ))) ^ 2 * 1 * ((α₁ * (1 + ‖y‖) ^ (N₁ : ℝ)) ^ 2 * Mb ^ 2) ≤
        |C₁| * β₁ ^ 2 * (α₁ ^ 2 * Mb ^ 2) * (1 + ‖y‖) ^ (-(2 * ((2 * rr : ℕ) : ℝ))) := by
      rw [← ey N₁]
      have : 0 ≤ (β₁ * (1 + ‖y‖) ^ (-((N₁ + 2 * rr : ℕ) : ℝ))) ^ 2 * ((α₁ * (1 + ‖y‖) ^ (N₁ : ℝ)) ^ 2 * Mb ^ 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₁) this]
    have t2 : C₂ * (β₂ * (1 + ‖y‖) ^ (-((N₂ + 2 * rr : ℕ) : ℝ))) ^ 2 * 1 * ((α₂ * (1 + ‖y‖) ^ (N₂ : ℝ)) ^ 2 * Mb ^ 2) ≤
        |C₂| * β₂ ^ 2 * (α₂ ^ 2 * Mb ^ 2) * (1 + ‖y‖) ^ (-(2 * ((2 * rr : ℕ) : ℝ))) := by
      rw [← ey N₂]
      have : 0 ≤ (β₂ * (1 + ‖y‖) ^ (-((N₂ + 2 * rr : ℕ) : ℝ))) ^ 2 * ((α₂ * (1 + ‖y‖) ^ (N₂ : ℝ)) ^ 2 * Mb ^ 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₂) this]
    refine (add_le_add (ENNReal.ofReal_le_ofReal t1) (ENNReal.ofReal_le_ofReal t2)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring
  have A2 := k.A2g m1 (fun g => ENNReal.ofReal_ne_top) hyb
  have B2 : ∫⁻ g in DP, ‖tr kk φ₂ g‖ₑ ^ 2 * w₂ g ∂μ ≠ ∞ := h4 hD hP kk a2 g2 hL
  have sq : ∀ g, ‖ρE b s g‖ₑ ^ 2 ≤ w₁ g * w₂ g := fun g => by
    have a0 := RankinSelbergTheory.ad_pos g
    have s0 : 0 < min 1 (ad g) ^ S := pow_pos (lt_min one_pos a0) S
    have wa := wt_nonneg L (-(R' : ℝ)) (lr g)
    have wb := wt_nonneg L R' (lr g)
    rw [← ENNReal.ofReal_mul (by positivity), ρE, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul,
      norm_cpow_ad]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (wt L (-(R' : ℝ)) (lr g) * ‖b (fin (lr g))‖ ^ 2) * (ad g ^ (2 * σ) * (min 1 (ad g) ^ S)⁻¹) *
        (wt L R' (lr g) * min 1 (ad g) ^ S) = wt L 0 (lr g) * ‖b (fin (lr g))‖ ^ 2 * ad g ^ (2 * σ) := by
      have w0 : wt L (-(R' : ℝ)) (lr g) * wt L R' (lr g) = wt L 0 (lr g) := by rw [C2.wt_mul]; simp
      calc _ = (wt L (-(R' : ℝ)) (lr g) * wt L R' (lr g)) * ‖b (fin (lr g))‖ ^ 2 *
            ad g ^ (2 * σ) * ((min 1 (ad g) ^ S)⁻¹ * min 1 (ad g) ^ S) := by ring
        _ = _ := by rw [w0, inv_mul_cancel₀ s0.ne']; ring
    rw [e, mul_pow, ← Real.rpow_natCast (ad g ^ σ), ← Real.rpow_mul a0.le]
    by_cases hl : Lev L (lr g)
    · simp only [wt, if_pos hl, neg_zero, Real.rpow_zero, one_mul]; norm_num; rw [mul_comm (2 : ℝ)]
    · have z : b (fin (lr g)) = 0 := by_contra fun c => hl (hb.lev _ c)
      simp [z]
  obtain ⟨-, hI, heq⟩ := C2.chain F n (χb F β) μ DP DN (AK' φy a) (tr kk φ₂) w₁ w₂ (ρE b s) hn (L2.ps_χb β) inferInstance hP hN
    k.A_cont (tr_cont kk a2.cont) (k.A_P hn) (fun γ hγ g => by obtain ⟨δ, -, rfl⟩ := hγ; exact tr_rat kk a2 δ g)
    (Or.inl (k.kernel_mirabolicCuspidal hn (L2.ps_χb β))) m1 m2 (ρE_cont hb s).measurable
    (fun δ a g => by simp only [w₁, C2.lr_P hn δ a, C2.ad_P δ a])
    (fun δ a g => by simp only [w₂, C2.lr_P hn δ a, C2.ad_P δ a]) (ρE_P hn s)
    (fun δ a g => by simp only [w₁, C2.lr_N hn δ a, C2.ad_N δ a])
    (fun δ a g => by simp only [w₂, C2.lr_N hn δ a, C2.ad_N δ a]) (ρE_N hn s) sq A2 B2
  rw [L2.χb_not]
  exact ⟨hI, heq⟩
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
theorem kernelUnfolding_holds : RankinSelbergTheory.GenericDualIntegral.KernelUnfolding := by
  intro F _ _ n μ DP DN U L r hn hμ hP hN hU hL
  have hd := A2.decay
  have : NeZero n := ⟨hn.ne'⟩
  have : SigmaFinite μ := @MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _ _ _ _ μ _ gSig
  obtain ⟨D, hD⟩ := L2.exists_FD n μ
  obtain ⟨y₀, hy⟩ := chainE (F := F) hd hn r
  obtain ⟨σ₀, hσ⟩ := Wt_gauge (F := F) hn r
  refine ⟨max y₀ (max σ₀ ((r + (n * AutomorphicRepresentationsGL.dK F + 1) + 1 : ℕ) : ℝ)), fun s hs φy a z b Mb φ₂ B₂ k hb a2 g2 β => ?_⟩
  have s1 : y₀ < s.re := (le_max_left _ _).trans_lt hs
  have s2 : σ₀ ≤ s.re := (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hs).le
  have s3 : ((r + (n * AutomorphicRepresentationsGL.dK F + 1) + 1 : ℕ) : ℝ) ≤ s.re := (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hs).le
  have ck := fun kk => hy hD hP hN hU hL s s1 φy a z b Mb φ₂ B₂ k hb a2 g2 β kk
  have gg := hσ s.re s2 hN hU k hb hL a2 g2 β
  have Fi := ker_int hd hn r s3 hD hP hU hL rfl k hb a2 g2
  have hχ := ps_b (F := F) β
  have hχ' := ps_b (F := F) !β
  set WA : G F n → ℂ := fun g => PartialWhittakerCoefficient (χb F β) 1 (AK' φy a) g with eWA
  have cWA : Continuous WA := W_cont hχ k.A_cont 1
  have cb : Continuous fun g : G F n => b (fin (lr g)) := hb.cont.comp (EqualRankIntegral.fin_cont.comp lr_cont)
  set Gf : G F n → ℝ≥0∞ := fun g => ‖WA g * b (fin (lr g))‖ₑ * Lam φ₂ g * ENNReal.ofReal (ad g ^ s.re) with eG
  have mG : Measurable Gf := ((cWA.mul cb).measurable.enorm.mul (Lam_meas a2.cont)).mul
    (ad_cont.measurable.pow_const _).ennreal_ofReal
  have bd : ∀ {Φ : G F n → ℂ}, (∀ g, ‖Φ g‖ ≤ ‖φ₂ g‖) → ∀ g, ‖WA g * PartialWhittakerCoefficient (χb F !β) 1 Φ g * ρE b s g‖ₑ ≤ Gf g := fun {Φ} h g => by
    have e : WA g * PartialWhittakerCoefficient (χb F !β) 1 Φ g * ρE b s g = (WA g * b (fin (lr g))) * PartialWhittakerCoefficient (χb F !β) 1 Φ g * ((ad g : ℝ) : ℂ) ^ s := by
      simp only [ρE]; ring
    rw [e, enorm_mul, enorm_mul]
    have e2 : ‖((ad g : ℝ) : ℂ) ^ s‖ₑ = ENNReal.ofReal (ad g ^ s.re) := by rw [← ofReal_norm, norm_cpow_ad]
    rw [e2]
    show _ ≤ ‖WA g * b (fin (lr g))‖ₑ * Lam φ₂ g * ENNReal.ofReal (ad g ^ s.re)
    gcongr
    exact enorm_partialWhittakerCoefficient_le_majorant hχ' h g
  have cρ := ρE_cont (K := F) (n := n) hb s
  have I0 : IntegrableOn (fun g => WA g * PartialWhittakerCoefficient (χb F !β) 1 φ₂ g * ρE b s g) DN μ :=
    ⟨((cWA.mul (W_cont hχ' a2.cont 1)).mul cρ).aestronglyMeasurable,
      ((lintegral_mono fun g => bd (fun g => le_rfl) g).trans_lt gg.lt_top)⟩
  refine ⟨I0, ?_⟩
  have eF : ∀ g, ∫ y, EqualRankKernelIntegrand φy a b φ₂ s (y, g) ∂μI F (Fin n) = AK' φy a g * φ₂ g * ρE b s g := fun g => by
    have e : ∀ y, EqualRankKernelIntegrand φy a b φ₂ s (y, g) = (φy y g * a y (inf (lr g))) * (φ₂ g * ρE b s g) := fun y => by
      simp only [EqualRankKernelIntegrand, pureTensor₃, ρE]; ring
    simp only [e]
    rw [integral_mul_const, AK']; ring
  have sw := integral_integral_swap (f := fun y g => EqualRankKernelIntegrand φy a b φ₂ s (y, g)) Fi
  have I1 : IntegrableOn (fun g => AK' φy a g * φ₂ g * ρE b s g) DP μ := by
    have := Fi.integral_prod_right
    simp only [eF] at this
    exact this
  have eL : ∫ y, EqualRankIntegral₂ μ DP (φy y) φ₂ (pureTensor₃ (a y) b) s ∂μI F (Fin n) = ∫ g in DP, AK' φy a g * φ₂ g * ρE b s g ∂μ :=
    sw.trans (integral_congr_ae (.of_forall eF))
  rw [eL]
  have L1 : Tendsto (fun kk : ℕ => ∫ g in DP, AK' φy a g * tr kk φ₂ g * ρE b s g ∂μ) atTop
      (𝓝 (∫ g in DP, AK' φy a g * φ₂ g * ρE b s g ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun g => ‖AK' φy a g * φ₂ g * ρE b s g‖)
      (fun kk => ((k.A_cont.mul (tr_cont kk a2.cont)).mul cρ).aestronglyMeasurable) I1.norm (fun kk => .of_forall fun g => ?_)
      (.of_forall fun g => ?_)
    · rw [norm_mul, norm_mul, norm_mul, norm_mul]
      have := tr_norm kk φ₂ g
      gcongr
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tr_lim φ₂ g] with kk hk
      rw [hk]
  have L2 : Tendsto (fun kk : ℕ => ∫ g in DN, WA g * PartialWhittakerCoefficient (χb F !β) 1 (tr kk φ₂) g * ρE b s g ∂μ) atTop
      (𝓝 (∫ g in DN, WA g * PartialWhittakerCoefficient (χb F !β) 1 φ₂ g * ρE b s g ∂μ)) := by
    have ae : ∀ᵐ g ∂(μ.restrict DN), Gf g < ⊤ := ae_lt_top mG gg
    refine tendsto_integral_of_dominated_convergence (fun g => (Gf g).toReal)
      (fun kk => ((cWA.mul (W_cont hχ' (tr_cont kk a2.cont) 1)).mul cρ).aestronglyMeasurable)
      (integrable_toReal_of_lintegral_ne_top mG.aemeasurable gg) (fun kk => ?_) (.of_forall fun g => ?_)
    · filter_upwards [ae] with g hg
      have := bd (tr_norm kk φ₂) g
      rw [← ofReal_norm] at this
      exact (ENNReal.ofReal_le_iff_le_toReal hg.ne).1 this
    · exact ((tendsto_const_nhds.mul (tendsto_WK_tr hχ' a2.cont g)).mul tendsto_const_nhds)
  have E : (fun kk : ℕ => ∫ g in DP, AK' φy a g * tr kk φ₂ g * ρE b s g ∂μ) =
      fun kk : ℕ => ∫ g in DN, WA g * PartialWhittakerCoefficient (χb F !β) 1 (tr kk φ₂) g * ρE b s g ∂μ := funext fun kk => (ck kk).2
  rw [E] at L1
  exact tendsto_nhds_unique L1 L2
end RankinSelbergTheory.UnfoldingMajorant
end
end
