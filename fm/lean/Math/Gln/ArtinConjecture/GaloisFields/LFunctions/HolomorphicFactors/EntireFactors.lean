import Gln.ArtinConjecture.GaloisFields.LFunctions.HolomorphicFactors.CoefficientBounds
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Filter Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FactorsWithoutClearing
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

theorem one_le_growth {h : ℕ} {C : ℝ} (hC : 0 ≤ C) (z : Fin h → ℂ) : 1 ≤ ∏ k, (1 + ‖z k‖) ^ C :=
  Finset.one_le_prod₀ fun k _ => Real.one_le_rpow (by linarith [norm_nonneg (z k)]) hC

theorem bd_lift {h : ℕ} {C X Bd : ℝ} (hC : 0 ≤ C) (hX : X ≤ Bd) (hB : 0 ≤ Bd) (z z' : Fin h → ℂ) :
    X ≤ Bd * (∏ k, (1 + ‖z k‖) ^ C) * ∏ k, (1 + ‖z' k‖) ^ C := by
  rw [mul_assoc]
  exact hX.trans (le_mul_of_one_le_right hB
    (one_le_mul_of_one_le_of_one_le (one_le_growth hC z) (one_le_growth hC z')))

theorem one_le_mul_one_add_abs_rpow {C : ℝ} (hC : 0 ≤ C) (a b : ℝ) : 1 ≤ ((1 + |a|) * (1 + |b|)) ^ C :=
  Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg a]) (by linarith [abs_nonneg b])) hC

theorem gPhi (hMono : ArtinGalois.MeanValueSeriesProperties.Mono) : ContinuesWithoutClearing pPhi := by
  intro B c Y p _ hY _ h e₂ e₃ _ _
  refine ⟨2 * h, by positivity, fun W hW => ?_⟩
  obtain ⟨hbar', -⟩ := hMono B.toPlaces hW.pl
  have hn : ∀ p : B.P, 2 ≤ nm p := fun p => (hbar' p).2.2.2
  have hbar : ∀ p : B.P, bar (bar p) = p ∧ nm (bar p) = nm p := fun p => ⟨(hbar' p).1, (hbar' p).2.1⟩
  obtain ⟨K, -, T₀, hT₀⟩ := data_bd hW hn
  refine ⟨1, T₀, one_pos, fun i hi ψ u u' y' f cf k k' υ₁ α₁ υ₂ α₂ hs => ?_⟩
  obtain ⟨hι, hexp, ⟨hsφ, hnφ, -⟩, hd⟩ := hT₀ i hi
  have hψ := fun a => hd Y hY (ψ a) (hs.1 a).1 (hs.1 a).2
  set f₂ : B.P → ℂ := fun p => conj (W.φ p)
  set g₁ : Fin h → B.P → ℂ := fun a p => conj (dd W ψ a p)
  have hsh : ∀ (d : B.P → ℂ) (x : ℂ) p, ‖sh (fun p => conj (d p)) x p‖ = ‖sh d x p‖ := fun d x p => by
    simp [sh]
  have hf₂ : Summable (fun p => ‖sh f₂ (W.ι i) p‖ ^ 2) ∧ nsq (sh f₂ (W.ι i)) ≤ W.𝓛 i := by
    simp only [f₂, nsq, hsh]; exact ⟨hsφ, hnφ⟩
  have hg₁ : ∀ a, Summable (fun p => ‖sh (g₁ a) (W.ι i) p‖ ^ 2) ∧ nsq (sh (g₁ a) (W.ι i)) ≤ W.𝓛 i := fun a => by
    simp only [g₁, nsq, hsh]; exact ⟨(hψ a).1, (hψ a).2.1⟩
  have hg : ∀ a, Summable (fun p => ‖sh (dd W ψ a) (W.ι i) p‖ ^ 2) ∧ nsq (sh (dd W ψ a) (W.ι i)) ≤ W.𝓛 i :=
    fun a => ⟨(hψ a).1, (hψ a).2.1⟩
  have hw₁ := summable_wgt hsφ fun a => (hg₁ a).1
  have hw₂ := summable_wgt hf₂.1 fun a => (hg a).1
  refine ⟨fun z z' => exp (ser W.φ g₁ z) * exp (ser f₂ (dd W ψ) z'), ⟨?_, fun z hz z' hz' => ⟨?_, fun k => ⟨?_, ?_⟩⟩⟩, ?_⟩
  · exact (((ser_cont hn hw₁).comp continuous_fst.continuousOn fun x hx => hx.1).cexp).mul
      (((ser_cont hn hw₂).comp continuous_snd.continuousOn fun x hx => hx.2).cexp)
  · have hT := zero_le_one.trans ((by norm_num : (1 : ℝ) ≤ 2).trans (hW.T1 i))
    have h1 := exp_ser_le hn ⟨hsφ, hnφ⟩ hg₁ z (le_re_of_mem_rg hz)
    have h2 := exp_ser_le hn hf₂ hg z' (le_re_of_mem_rg hz')
    refine bd_lift (by positivity) ?_ (by positivity) z z'
    rw [norm_mul, one_mul]
    refine ((mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_).trans
      (le_mul_of_one_le_right (by positivity) (one_le_mul_one_add_abs_rpow (by positivity) υ₁ υ₂))
    rw [← Real.exp_add, ← hexp, ← Real.exp_mul]
    congr 1; ring
  · exact ((ser_diff hn hw₁ hz k).cexp).mul_const _
  · exact ((ser_diff hn hw₂ hz' k).cexp).const_mul _
  · intro z z' hz hz'
    simp only [pPhi, Phi, lz_tz_eq_self W hz, lz_tz_eq_conj W hz', D_az_eq_exp_ser W ψ hbar, g₁, f₂]
    rw [← D_az' W ψ hbar, D_az_eq_exp_ser W ψ hbar]

theorem gFlat (hApi : ArtinGalois.MeanValueSeriesProperties.MeanValueBasicProperties) : ContinuesWithoutClearing pFlat := by
  intro B c Y p _ hY _ h e₂ e₃ _ he₃
  refine ⟨8 * e₃, by positivity, fun W hW => ?_⟩
  obtain ⟨hMono, -, -, hTriv, -⟩ := hApi
  obtain ⟨hbar', -⟩ := hMono B.toPlaces hW.pl
  have hfin := fun Y => ((hMono B.toPlaces hW.pl).2.1 Y).2
  have hn : ∀ p : B.P, 2 ≤ nm p := fun p => (hbar' p).2.2.2
  have hbar : ∀ p : B.P, bar (bar p) = p ∧ nm (bar p) = nm p := fun p => ⟨(hbar' p).1, (hbar' p).2.1⟩
  obtain ⟨K, hK, T₀, hT₀⟩ := data_bd hW hn
  obtain ⟨L, hL⟩ := numReg_bd hW.pl hMono hTriv (2 * (h + 1) * K)
  refine ⟨|L| ^ 4 + 1, T₀, by positivity, fun i hi ψ u u' y' f cf k k' υ₁ α₁ υ₂ α₂ hs => ?_⟩
  obtain ⟨hι, -, ⟨-, -, hφ⟩, hd⟩ := hT₀ i hi
  have hψ : ∀ a p, ‖dd W ψ a p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ) := fun a => (hd Y hY (ψ a) (hs.1 a).1 (hs.1 a).2).2.2
  have hy : 0 ≤ y' := hs.2.2.2.2.2.1
  have hy' : y' ≤ c.y := hs.2.2.2.2.2.2.1
  have hϑ : 0 ≤ c.ϑ := by unfold Consts.ϑ; positivity
  have hyϑ : y' ≤ c.ϑ := by rw [Consts.y] at hy'; linarith
  set Y₃ := W.T i ^ e₃
  have hY₃ : 1 ≤ Y₃ := Real.one_le_rpow (by linarith [hW.T1 i]) he₃
  set t₁ : ArtinGalois.A9.LineParameters h := (υ₁, fun _ => 0, α₁)
  set t₂ : ArtinGalois.A9.LineParameters h := (υ₂, fun _ => 0, α₂)
  set a₁ := ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t₁
  set a₂ := st (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u' t₂)
  set v₁ := u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t₁
  set v₂ := u' + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u' t₂
  set w₁ := ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t₁
  set w₂ := ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t₂
  set H : (Fin h → ℂ) → (Fin h → ℂ) → ℂ := fun z z' =>
    numReg a₁ a₂ Y₃ * numReg a₁ (ent' W ψ v₂ w₂ z') Y₃ * numReg (ent W ψ v₁ w₁ z) a₂ Y₃ *
      numReg (ent W ψ v₁ w₁ z) (ent' W ψ v₂ w₂ z') Y₃
  have hdiff : Differentiable ℂ fun z : (Fin h → ℂ) × (Fin h → ℂ) => H z.1 z.2 := by
    have d₁ : ∀ p, Differentiable ℂ fun z : (Fin h → ℂ) × (Fin h → ℂ) => ent W ψ v₁ w₁ z.1 p := fun p =>
      (ent_diff W ψ hn v₁ w₁ p).1.comp differentiable_fst
    have d₂ : ∀ p, Differentiable ℂ fun z : (Fin h → ℂ) × (Fin h → ℂ) => ent' W ψ v₂ w₂ z.2 p := fun p =>
      (ent_diff W ψ hn v₂ w₂ p).2.comp differentiable_snd
    have c₁ : ∀ p, Differentiable ℂ fun _ : (Fin h → ℂ) × (Fin h → ℂ) => a₁ p := fun p => differentiable_const _
    have c₂ : ∀ p, Differentiable ℂ fun _ : (Fin h → ℂ) × (Fin h → ℂ) => a₂ p := fun p => differentiable_const _
    exact (((numReg_diff hfin hY₃ c₁ c₂).mul (numReg_diff hfin hY₃ c₁ d₂)).mul
      (numReg_diff hfin hY₃ d₁ c₂)).mul (numReg_diff hfin hY₃ d₁ d₂)
  have hupd : ∀ (z : Fin h → ℂ) (k : Fin h), Differentiable ℂ fun w : ℂ => Function.update z k w := fun z k => by
    refine differentiable_pi.2 fun a => ?_
    rcases eq_or_ne a k with rfl | ha
    · simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne ha]; fun_prop
  refine ⟨H, ⟨hdiff.continuous.continuousOn, fun z hz z' hz' => ⟨?_, fun k => ⟨?_, ?_⟩⟩⟩, ?_⟩
  · have hv : ∀ (u : ℂ) (t : ArtinGalois.A9.LineParameters h), (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t).re ≤ c.ϑ + 2 * W.ι i := fun u t => by
      simp [ArtinGalois.CoefficientwiseIntegralClaims.lυ]; linarith
    have hw : ∀ t : ArtinGalois.A9.LineParameters h, 0 ≤ (ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t).re := fun t => by
      simp [ArtinGalois.CoefficientwiseIntegralClaims.lα]; linarith
    have hA : ∀ x : ℝ, x ≤ 2 * K ∨ x ≤ 2 * h * K → x ≤ 2 * (h + 1) * K := by
      have h2 : 0 ≤ 2 * (h : ℝ) * K := by positivity
      rintro x (hx | hx) <;> nlinarith
    have b₁ : ∀ p, ‖a₁ p‖ ≤ 2 * (h + 1) * K := fun p =>
      hA _ (.inl (phi_bd W hn hK hϑ hφ hy hι.le u t₁ p).1)
    have b₂ : ∀ p, ‖a₂ p‖ ≤ 2 * (h + 1) * K := fun p =>
      hA _ (.inl (phi_bd W hn hK hϑ hφ hy hι.le u' t₂ p).2)
    have e₁ : ∀ p, ‖ent W ψ v₁ w₁ z p‖ ≤ 2 * (h + 1) * K := fun p =>
      hA _ (.inr (ent_bd W ψ hbar hn hK hψ (hw t₁) (hv u t₁) (le_re_of_mem_rg hz) p).1)
    have e₂' : ∀ p, ‖ent' W ψ v₂ w₂ z' p‖ ≤ 2 * (h + 1) * K := fun p =>
      hA _ (.inr (ent_bd W ψ hbar hn hK hψ (hw t₂) (hv u' t₂) (le_re_of_mem_rg hz') p).2)
    have hb : ∀ a a' : B.P → ℂ, (∀ p, ‖a p‖ ≤ 2 * (h + 1) * K) → (∀ p, ‖a' p‖ ≤ 2 * (h + 1) * K) →
        ‖numReg a a' Y₃‖ ≤ |L| * Y₃ ^ 2 := fun a a' ha ha' =>
      (hL a a' Y₃ hY₃ ha ha').trans (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity))
    have hT : 0 ≤ W.T i := by linarith [hW.T1 i]
    refine bd_lift (by positivity) ?_ (by positivity) z z'
    simp only [H, norm_mul]
    calc _ ≤ |L| * Y₃ ^ 2 * (|L| * Y₃ ^ 2) * (|L| * Y₃ ^ 2) * (|L| * Y₃ ^ 2) := by
          gcongr <;> exact hb _ _ (by assumption) (by assumption)
      _ = |L| ^ 4 * W.T i ^ (8 * e₃) := by
          rw [mul_comm 8 e₃, Real.rpow_mul hT, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
      _ ≤ (|L| ^ 4 + 1) * W.T i ^ (8 * e₃) * 1 := by rw [mul_one]; gcongr; linarith
      _ ≤ _ := by gcongr; exact one_le_mul_one_add_abs_rpow (by positivity) υ₁ υ₂
  · exact (hdiff.comp ((hupd z k).prodMk (differentiable_const z'))).differentiableOn
  · exact (hdiff.comp ((differentiable_const z).prodMk (hupd z' k))).differentiableOn
  · intro z z' hz hz'
    simp only [pFlat, ArtinGalois.BlockClearingSplit.Flat, ArtinGalois.CoefficientwiseIntegralClaims.FlatPairing, psi_eq, lz_tz_eq_self W hz, lz_tz_eq_conj W hz', st_ent W ψ hbar]
    rfl

end ArtinGaloisProofs.FactorsWithoutClearing

namespace ArtinGalois.BlockClearingSplit

theorem gPhiN_holds : PhiPieceContinues := fun hH => ArtinGaloisProofs.FactorsWithoutClearing.gPhi hH.1.1.1

theorem gFlatN_holds : GFlatN := fun hH => ArtinGaloisProofs.FactorsWithoutClearing.gFlat hH.1.1

end ArtinGalois.BlockClearingSplit
