import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.CuspidalPairing
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.ArchimedeanSubgroup
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.KirillovKernel
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.A1 (isBoundedCuspidal_rightTranslate smoothFunction_rightTranslate sem_rt_mul_pow smoothFunction_const_mul sem_const_mul RightDerivativesBounded.norm RightDerivativesBounded.nn RightDerivativesBounded.mono)
open RankinSelbergTheory.EqualRankIntegral (AK' rp y_int inf_cont)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
structure KirillovKernelFamily (Ψ : ArchimedeanRowVector K (Fin n) → G K n → ℂ) (a : ArchimedeanRowVector K (Fin n) → ArchimedeanRowVector K (Fin n) → ℂ) : Prop where
  joint : Continuous fun p : ArchimedeanRowVector K (Fin n) × G K n => Ψ p.1 p.2
  sc : ∀ y, IsSmoothBoundedCuspidal (Ψ y)
  lev : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ ∀ y, Fix U (Ψ y)
  sem : ∀ k M : ℕ, ∃ β : ℝ, ∀ y, RightDerivativesBounded₂ k (β * (1 + ‖y‖) ^ (-(M : ℝ))) (Ψ y)
  ja : Continuous fun p : ArchimedeanRowVector K (Fin n) × ArchimedeanRowVector K (Fin n) => a p.1 p.2
  ab : ∀ k : ℕ, ∃ (α : ℝ) (N : ℕ), ∀ y x, ‖a y x‖ * (1 + ‖x‖) ^ (k : ℝ) ≤ α * (1 + ‖y‖) ^ (N : ℝ)
variable {Ψ : ArchimedeanRowVector K (Fin n) → G K n → ℂ} {a : ArchimedeanRowVector K (Fin n) → ArchimedeanRowVector K (Fin n) → ℂ}
theorem one_add_norm_rpow_neg_add_mul (y : ArchimedeanRowVector K (Fin n)) (N r : ℕ) : (1 + ‖y‖) ^ (-((N + r : ℕ) : ℝ)) * (1 + ‖y‖) ^ (N : ℝ) = (1 + ‖y‖) ^ (-(r : ℝ)) := by
  rw [← Real.rpow_add (rp y)]; congr 1; push_cast; ring
theorem lr_mul (g h : G K n) : lr (g * h) = act (lr g) h := act_mul _ _ _
theorem KirillovKernelFamily.cont_g (k : KirillovKernelFamily Ψ a) : Continuous fun p : ArchimedeanRowVector K (Fin n) × G K n => Ψ p.1 p.2 * a p.1 (inf (lr p.2)) :=
  k.joint.mul (k.ja.comp (continuous_fst.prodMk ((inf_cont.comp C2.lr_cont).comp continuous_snd)))
theorem KirillovKernelFamily.A_cont (k : KirillovKernelFamily Ψ a) : Continuous (AK' Ψ a) := by
  obtain ⟨α, N, hα⟩ := k.ab 0
  set r : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1
  obtain ⟨β, hβ⟩ := k.sem 0 (N + r)
  refine continuous_of_dominated (bound := fun y => β * α * (1 + ‖y‖) ^ (-(r : ℝ))) (fun g => ?_) (fun g => .of_forall fun y => ?_)
    ((y_int r (by omega)).const_mul _) (.of_forall fun y => ?_)
  · exact (k.cont_g.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · have e1 := RightDerivativesBounded.norm (hβ y) g
    have e2 := hα y (inf (lr g))
    simp only [CharP.cast_eq_zero, Real.rpow_zero, mul_one] at e2
    rw [norm_mul]
    have b0 : 0 ≤ β * (1 + ‖y‖) ^ (-((N + r : ℕ) : ℝ)) := (norm_nonneg _).trans e1
    calc _ ≤ β * (1 + ‖y‖) ^ (-((N + r : ℕ) : ℝ)) * (α * (1 + ‖y‖) ^ (N : ℝ)) := mul_le_mul e1 e2 (norm_nonneg _) b0
      _ = _ := by rw [← one_add_norm_rpow_neg_add_mul y N r]; ring
  · exact k.cont_g.comp (continuous_const.prodMk continuous_id)
theorem KirillovKernelFamily.A_P (k : KirillovKernelFamily Ψ a) (hn : 0 < n) : IsMirabolicRationalInvariant (AK' Ψ a) := fun γ hγ g => by
  simp only [AK', C2.lr_P hn γ hγ g, EqualRankIntegral.pInv_of_SC (k.sc _) γ hγ g]
def cU (U : Subgroup (GF K n)) (x : G K n) : Subgroup (GF K n) := U.comap (MulAut.conj x.2⁻¹).toMonoidHom
theorem isOpen_conjugateLevel {U : Subgroup (GF K n)} (h : IsOpen (U : Set (GF K n))) (x : G K n) : IsOpen (cU U x : Set (GF K n)) := by
  have c : Continuous fun u : GF K n => x.2⁻¹ * u * x.2 := (continuous_const.mul continuous_id).mul continuous_const
  have := h.preimage c
  convert this using 1
  ext u
  simp [cU]
theorem fix_tr {U : Subgroup (GF K n)} {φ : G K n → ℂ} (h : Fix U φ) (x : G K n) : Fix (cU U x) (SymplecticTransfer.rt x φ) := fun u hu g => by
  have hu' : x.2⁻¹ * u * x.2 ∈ U := by simpa [cU] using hu
  have e : g * (1, u) * x = g * x * (1, x.2⁻¹ * u * x.2) := by
    rw [mul_assoc, mul_assoc]; congr 1; ext <;> simp [mul_assoc]
  show φ (g * (1, u) * x) = φ (g * x)
  rw [e, h _ hu']
theorem KirillovKernelFamily.tr (k : KirillovKernelFamily Ψ a) (x : G K n) (kk M : ℕ) : ∃ β : ℝ, ∀ y, RightDerivativesBounded₂ kk (β * (1 + ‖y‖) ^ (-(M : ℝ))) (SymplecticTransfer.rt x (Ψ y)) := by
  obtain ⟨β, hβ⟩ := k.sem kk M
  set D : ℝ := 1 + ‖rI x.1⁻¹‖ * ‖rI x.1‖
  have D1 : 1 ≤ D := by simp only [D]; nlinarith [mul_nonneg (norm_nonneg (rI x.1⁻¹)) (norm_nonneg (rI x.1))]
  refine ⟨β * D ^ kk, fun y => ?_⟩
  have := sem_rt_mul_pow (k.sc y).sm (hβ y) x D1 (by simp only [D]; linarith)
  rwa [show β * (1 + ‖y‖) ^ (-(M : ℝ)) * D ^ kk = β * D ^ kk * (1 + ‖y‖) ^ (-(M : ℝ)) by ring] at this
theorem KirillovKernelFamily.fam (k : KirillovKernelFamily Ψ a) (x : G K n) (z : ArchimedeanRowVector K (Fin n)) : RankinSelbergTheory.A1.Fam (μI K (Fin n)) fun y p => a y z * Ψ y (p * x) where
  cont := (k.ja.comp (continuous_fst.prodMk continuous_const)).mul
    (k.joint.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const)))
  cu y := isBoundedCuspidal_rightTranslate (k.sc y).toCu _ x
  sm y := smoothFunction_const_mul (smoothFunction_rightTranslate (k.sc y).sm x) _
  lev := by
    obtain ⟨U, hU, hf⟩ := k.lev
    exact ⟨cU U x, isOpen_conjugateLevel hU x, fun y u hu g => by
      have := fix_tr (hf y) x u hu g
      simp only [SymplecticTransfer.rt] at this
      simp only [this]⟩
  bd kk := by
    obtain ⟨α, N, hα⟩ := k.ab 0
    set r : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1
    obtain ⟨β, hβ⟩ := k.tr x kk (N + r)
    refine ⟨fun y => β * α * (1 + ‖y‖) ^ (-(r : ℝ)), (y_int r (by omega)).const_mul _, fun y => ?_⟩
    have s := sem_const_mul (smoothFunction_rightTranslate (k.sc y).sm x) (hβ y) (a y z)
    refine RightDerivativesBounded.mono s le_rfl ?_
    have e2 := hα y z
    simp only [CharP.cast_eq_zero, Real.rpow_zero, mul_one] at e2
    have b0 := RightDerivativesBounded.nn (hβ y)
    calc _ ≤ α * (1 + ‖y‖) ^ (N : ℝ) * (β * (1 + ‖y‖) ^ (-((N + r : ℕ) : ℝ))) := mul_le_mul_of_nonneg_right e2 b0
      _ = _ := by beta_reduce; rw [← one_add_norm_rpow_neg_add_mul y N r]; ring
theorem KirillovKernelFamily.rest (k : KirillovKernelFamily Ψ a) (x : G K n) : ∃ φ' : G K n → ℂ, IsSmoothBoundedCuspidal φ' ∧ ∀ p, lr p = lr 1 → AK' Ψ a (p * x) = φ' p := by
  refine ⟨_, (k.fam x (inf (lr x))).sc, fun p hp => ?_⟩
  have e : lr (p * x) = lr x := by rw [lr_mul, hp, ← lr_mul, one_mul]
  simp only [AK', e, mul_comm]
theorem KirillovKernelFamily.dec (k : KirillovKernelFamily Ψ a) (hn : 0 < n) (x : G K n) (N : ℕ) :
    ∃ C, ∀ g, ‖AK' Ψ a (g * x)‖ ≤ C * CMBaseChange.m1 g ^ N * (1 + ‖inf (lr g)‖) ^ (-(N : ℝ)) := by
  obtain ⟨U, hU, hf⟩ := k.lev
  obtain ⟨kd, Cd, hd⟩ := A2.decay K n (cU U x) N hn (isOpen_conjugateLevel hU x)
  obtain ⟨α, M, hα⟩ := k.ab N
  set r : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1
  obtain ⟨β, hβ⟩ := k.tr x kd (M + r)
  obtain ⟨c, Mm, c1, M0, hc⟩ := act_bd (S := {x⁻¹}) isCompact_singleton
  have yi := y_int (K := K) (n := n) r (by omega)
  refine ⟨Cd * β * α * c ^ N * ∫ y, (1 + ‖y‖) ^ (-(r : ℝ)) ∂μI K (Fin n), fun g => ?_⟩
  set w := inf (lr g)
  set z := inf (lr (g * x))
  have hw : 1 + ‖w‖ ≤ c * (1 + ‖z‖) := by
    have := (hc x⁻¹ rfl (lr (g * x))).1
    rw [← lr_mul, mul_inv_cancel_right] at this
    have p := norm_nonneg z
    have : ‖w‖ ≤ c * ‖z‖ := this
    nlinarith
  have c0 : 0 < c := by linarith
  have hs : (1 + ‖z‖) ^ (-(N : ℝ)) ≤ c ^ N * (1 + ‖w‖) ^ (-(N : ℝ)) := by
    have q : (1 + ‖w‖) ^ N ≤ c ^ N * (1 + ‖z‖) ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (rp w).le hw N
    rw [Real.rpow_neg (rp z).le, Real.rpow_neg (rp w).le, Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv,
      inv_eq_one_div, div_le_div_iff₀ (pow_pos (rp z) _) (pow_pos (rp w) _)]
    linarith
  have bd : ∀ y, ‖Ψ y (g * x) * a y z‖ ≤ (Cd * β * α * c ^ N * CMBaseChange.m1 g ^ N * (1 + ‖w‖) ^ (-(N : ℝ))) * (1 + ‖y‖) ^ (-(r : ℝ)) := fun y => by
    have e1 := hd (SymplecticTransfer.rt x (Ψ y)) _ (L2.smoothCuspidal_rightTranslate (k.sc y) x) (fix_tr (hf y) x) (hβ y) g
    have e2 := hα y z
    have pz : 0 < (1 + ‖z‖) ^ (N : ℝ) := Real.rpow_pos_of_pos (rp z) _
    have A0 : 0 ≤ α * (1 + ‖y‖) ^ (M : ℝ) := (mul_nonneg (norm_nonneg _) pz.le).trans e2
    have e3 : ‖a y z‖ ≤ α * (1 + ‖y‖) ^ (M : ℝ) * (1 + ‖z‖) ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg (rp z).le, ← div_eq_mul_inv, le_div_iff₀ pz]; exact e2
    have X0 := (norm_nonneg _).trans e1
    calc _ = ‖SymplecticTransfer.rt x (Ψ y) g‖ * ‖a y z‖ := norm_mul _ _
      _ ≤ _ := mul_le_mul e1 (e3.trans (mul_le_mul_of_nonneg_left hs A0)) (norm_nonneg _) X0
      _ = _ := by rw [← one_add_norm_rpow_neg_add_mul y M r, CMBaseChange.m1]; ring
  have := norm_integral_le_of_norm_le (yi.const_mul _) (.of_forall bd)
  rw [integral_const_mul] at this
  refine (show ‖AK' Ψ a (g * x)‖ ≤ _ from this).trans (le_of_eq ?_)
  ring
theorem topK : CMBaseChange.KirillovKernelExistence := fun L _ _ n hn Ω hΩ => by
  obtain ⟨f, T, a, fc, f1, fN, fS, Tg, -, ac, as, TW, Tb⟩ := A1.kirillovKernelEqualRank_holds L n true hn Ω hΩ
  refine ⟨f, ⟨fc, f1, fN, fS⟩, fun φ hφ => ?_⟩
  have hk : KirillovKernelFamily (fun y => lift (T 0 y) φ) (fun y x => a y x) :=
    { joint := (TW 0 φ hφ).1
      sc := fun y => (Tg 0 y).sc φ hφ
      lev := let ⟨U, hU, h⟩ := hφ.lev; ⟨U, hU, fun y => LocalIntegrandEulerProduct.fix_lift h⟩
      sem := fun k M => by
        obtain ⟨k', N, C, h⟩ := Tb k M
        obtain ⟨B, hB⟩ := hφ.bd k'
        refine ⟨C * (1 + |(0 : ℝ)|) ^ N * B, fun y => ?_⟩
        have := h 0 y φ B hφ hB
        rwa [show C * (1 + |(0 : ℝ)|) ^ N * (1 + ‖y‖) ^ (-(M : ℝ)) * B = C * (1 + |(0 : ℝ)|) ^ N * B * (1 + ‖y‖) ^ (-(M : ℝ)) by ring] at this
      ja := ac
      ab := EqualRankIntegral.ab_of as }
  refine ⟨AK' _ _, hk.A_cont, hk.A_P hn, hk.rest, fun h r => ?_, hk.dec hn⟩
  have := (TW 0 φ hφ).2 h r
  have e : AK' (fun y => lift (T 0 y) φ) (fun y x => a y x) = fun g => ∫ y, lift (T 0 y) φ g * a y (inf (lr g)) ∂μI L (Fin n) := rfl
  rw [e]
  simpa [χb] using this
end RankinSelbergTheory.KirillovKernel
theorem CMBaseChange.topK : CMBaseChange.KirillovKernelExistence := RankinSelbergTheory.KirillovKernel.topK
