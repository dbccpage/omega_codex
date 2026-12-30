import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.JetUniqueness
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.ChangeOfFrame
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.SectionSums

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.J
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}

theorem thetaValue_neg (Ω : Mat ℂ g) (x) : thetaConstantWithChar Ω (-x) = thetaConstantWithChar Ω x := by
  unfold thetaConstantWithChar
  rw [← (Equiv.neg _).tsum_eq]
  refine tsum_congr fun m => ?_
  have a : zc (Equiv.neg _ m) + rc (fs (-x)) = -(zc m + rc (fs x)) := by funext i; simp [zc, rc, fs]; ring
  have b : (2 : ℂ) • zc (Equiv.neg _ m) + rc (fs (-x)) = -((2 : ℂ) • zc m + rc (fs x)) := by funext i; simp [zc, rc, fs]; ring
  have c : rc (sn (-x)) = -rc (sn x) := by funext i; simp [rc, sn]
  rw [a, b, c, mulVec_neg, neg_dotProduct_neg, neg_dotProduct_neg]
theorem thetaChar_neg_eq_eighthRoot_zpow_mul (hF : Facts g) (β : CharacteristicVector₂ (g + g)) : ∃ k : ℤ, ∀ Ω, Sieg Ω → ∀ x, X0 Ω β (-x) = ee (1 / 8) ^ k * X0 Ω (-β) x := by
  let m : Fin (g + g) → ℤ := fun i => if β i = 0 then 0 else -1
  have e : ch (-β) + zr m = -ch β := by
    funext i
    simp only [ch, zr, m, Pi.add_apply, Pi.neg_apply]
    generalize β i = t
    fin_cases t <;> simp [Fin.val_neg'] <;> norm_num
  have e' : ch (-β) = (1 / 4 : ℝ) • zr (iz (-β)) := by funext i; simp [ch, zr, iz]; ring
  obtain ⟨N, hN⟩ : ∃ N : ℤ, RealAlternatingForm (zr m) (ch (-β)) = N / 4 :=
    ⟨_, by rw [← symplecticForm_intCast m (iz (-β)), e', RealAlternatingForm, RealAlternatingForm, mulVec_smul, dotProduct_smul, smul_eq_mul]; ring⟩
  refine ⟨4 * (fs m ⬝ᵥ sn m) - N, fun Ω s x => ?_⟩
  have a := congrFun (tr_tr (ch (-β)) (zr m) (thetaConstantWithChar Ω)) x
  rw [hF.per Ω s, translate_smul₂, e, hN, neg_one_zpow_eq_expTwoPiI_half] at a
  have b : X0 Ω β (-x) = tr (-ch β) (thetaConstantWithChar Ω) x := by
    rw [X0, tr, tr, ← thetaValue_neg, neg_add, neg_neg]
    simp [RealAlternatingForm, mulVec_neg]
  have c : ee (-(N / 4 / 2)) * ee (N / 4 / 2) = 1 := by rw [← expTwoPiI_add₂, neg_add_cancel, expTwoPiI_zero]
  have d : ee (1 / 8) ^ (4 * (fs m ⬝ᵥ sn m) - N) = ee (-(N / 4 / 2)) * ee (((fs m ⬝ᵥ sn m : ℤ) : ℝ) / 2) := by
    rw [← expTwoPiI_int_mul, ← expTwoPiI_add₂]; congr 1
    rw [Int.cast_sub, Int.cast_mul]; norm_num; ring
  simp only [Pi.smul_apply, smul_eq_mul] at a
  rw [b, d, X0, mul_assoc, a, ← mul_assoc, c, one_mul]
theorem zeta_mem (b : Bas Φ l) : ee (1 / 8) ∈ K₀ := by
  have h : (l : ℝ) ≠ 0 := by exact_mod_cast b.b_dvd.1.pos.ne'
  have : ee (1 / 8) = ee (1 / (32 * l)) ^ (4 * l) := by
    rw [← expTwoPiI_natCast_mul]; congr 1; push_cast; field_simp; norm_num
  exact this ▸ pow_mem b.b_dvd.2.2.2 _

def JointlyAnalyticOn (T : Set (Fin n → ℂ)) (G : (Fin n → ℂ) → (Fin g → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => G w.1 w.2) (T ×ˢ Set.univ)
section
variable {T : Set (Fin n → ℂ)} {G : (Fin n → ℂ) → (Fin g → ℂ) → ℂ}
theorem JointlyAnalyticOn.jets (h : JointlyAnalyticOn T G) {τ} (t : τ ∈ T) : AnalyticEverywhere (G τ) := fun z =>
  (h (τ, z) ⟨t, trivial⟩).comp (f := fun z => (τ, z)) (analyticAt_const.prod analyticAt_id)
theorem JointlyAnalyticOn.zero (h : JointlyAnalyticOn T G) : AnalyticOnNhd ℂ (fun τ => G τ 0) T := fun τ t =>
  (h (τ, 0) ⟨t, trivial⟩).comp (f := fun τ => (τ, 0)) (analyticAt_id.prod analyticAt_const)
theorem JointlyAnalyticOn.pd (o : IsOpen T) (h : JointlyAnalyticOn T G) (k) : JointlyAnalyticOn T fun τ => pd k (G τ) := by
  have a : AnalyticOnNhd ℂ (fun w => fderiv ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => G w.1 w.2) w (0, Pi.single k 1)) (T ×ˢ Set.univ) :=
    fun w hw => ((ContinuousLinearMap.apply ℂ ℂ ((0, Pi.single k 1) : (Fin n → ℂ) × (Fin g → ℂ))).analyticAt _).comp (h w hw).fderiv
  refine a.congr (o.prod isOpen_univ) fun w hw => ?_
  have : HasFDerivAt (G w.1) _ w.2 := HasFDerivAt.comp (f := fun z => (w.1, z)) (g := fun w : (Fin n → ℂ) × (Fin g → ℂ) => G w.1 w.2) w.2
    (h w hw).differentiableAt.hasFDerivAt (hasFDerivAt_prodMk_right w.1 w.2)
  simp only [MumfordTateTateForms.pd, this.fderiv]
  rfl
theorem JointlyAnalyticOn.fj {κ : Type} [Fintype κ] {θ : κ → (Fin n → ℂ) → (Fin g → ℂ) → ℂ} (h : ∀ i, JointlyAnalyticOn T (θ i)) (r j) :
    JointlyAnalyticOn T fun τ => fj r (fun i => θ i τ) j := Finset.analyticOnNhd_fun_sum _ fun i _ => analyticOnNhd_const.mul (h i)
end

theorem analyticOnNhd_of_regular (b : Bas Φ l) {f} (hf : f ∈ Φ.Reg) : AnalyticOnNhd ℂ f Φ.T := by
  have y : ∀ i, AnalyticOnNhd ℂ (fun τ => Φ.y τ i) Φ.T := fun i τ t => analyticAt_pi_iff.1 (b.chart.1 τ t) i
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | rfl | ⟨i, rfl⟩
    · exact b.an.1
    · refine AnalyticOnNhd.fun_inv ?_ fun τ t => (b.dom.2.2 τ t).1
      induction Φ.d using MvPolynomial.induction_on with
      | C a => simpa using analyticOnNhd_const
      | add p q u v => simpa using u.fun_add v
      | mul_X p i u => simpa using u.mul (y i)
    · exact y i
  | algebraMap c => exact analyticOnNhd_const
  | add _ _ _ _ u v => exact u.add v
  | mul _ _ _ _ u v => exact u.mul v
theorem reg_eq {τ τ'} (y : Φ.y τ = Φ.y τ') (a : Φ.a τ = Φ.a τ') {f} (hf : f ∈ Φ.Reg) : f τ = f τ' := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf => rcases hf with rfl | rfl | ⟨i, rfl⟩ <;> simp only [y, a]
  | algebraMap c => rfl
  | add _ _ _ _ u v => simp only [Pi.add_apply, u, v]
  | mul _ _ _ _ u v => simp only [Pi.mul_apply, u, v]

structure Fib (Φ : Raw K₀ n g) (Z : Lin n g) (β : Φ.ι ≃ CharacteristicVector₂ (g + g)) (τ : Fin n → ℂ) : Prop where
  sieg : Sieg (Z τ)
  an : ∀ i, AnalyticEverywhere (Φ.θ i τ)
  val : ∀ z, ∃ (x : _) (a : ℂ), ∀ i, Φ.θ i τ z = a * X0 (Z τ) (β i) x ∧ Φ.θ i τ (-z) = a * X0 (Z τ) (β i) (-x)
  zero : (∃ i, Φ.θ i τ 0 ≠ 0) ∧ ∃ ν ≠ (0 : ℂ), ∀ i, Φ.θ i τ 0 = ν * nul (Z τ) (β i)
  imm : ∀ v, (∀ i, gr (Φ.θ i τ) ⬝ᵥ v = 0) → v = 0
theorem fib {Z c} (s : Std Φ Z c) (b : Bas Φ l) (k : Kl Φ) : ∃ β, ∀ τ ∈ Φ.T, Fib Φ Z β τ := by
  obtain ⟨β, hβ⟩ := s.th
  refine ⟨β, fun τ t => ?_⟩
  obtain ⟨ν, a, h⟩ := hβ τ t
  obtain ⟨Θ, -, -, p, -, q⟩ := k τ t
  have e : ∀ i x, Φ.θ i τ (Φ.P τ *ᵥ rc x) = exp ((Φ.η τ *ᵥ rc x) ⬝ᵥ (1 / 2 : ℂ) • Φ.P τ *ᵥ rc x) * ν * X0 (Z τ) (β i) x := fun i x => by
    rw [mul_assoc, ← h, Raw.Ψ, add_zero, add_zero, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  refine ⟨(s.sieg τ t).1, fun i => JointlyAnalyticOn.jets (b.an.2.2 i) t, fun z => ?_, ⟨by simpa only [q] using Θ.nz 0, ν, a, fun i => ?_⟩, fun v hv => Θ.imm 0 v 0 fun i => ?_⟩
  · obtain ⟨x, rfl⟩ := Θ.onto z
    have : rc (-x) = -rc x := by funext i; simp [rc]
    refine ⟨x, _, fun i => ⟨p ▸ e i x, ?_⟩⟩
    have f := e i (-x)
    rwa [this, mulVec_neg, mulVec_neg, smul_neg, neg_dotProduct_neg, ← p] at f
  · have r0 : rc (0 : Fin (g + g) → ℝ) = 0 := by ext; simp [rc]
    simpa [r0, X0, tr, symplecticForm_zero_right, expTwoPiI_zero, nul] using e i 0
  · rw [q, fderiv_eq_partialDeriv_dotProduct, zero_mul]; exact hv i

end MumfordTateTateForms.LG.LevelRing.J
