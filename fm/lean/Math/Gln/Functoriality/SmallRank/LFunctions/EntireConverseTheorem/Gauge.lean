import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.LocalGauges
import Gln.Functoriality.SmallRank.LFunctions.EntireConverseTheorem.FiniteWhittakerBound
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C.CogdellPiatetskiShapiroConverse
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp
namespace WhittakerGauges
open UnitaryConverseTheorem.Cp.LocalGauges
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter χK finiteAdeleAddChar psi)
open SymplecticTransfer (rt rightTranslate_apply₂ FSmooth UniT supA)
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n}
theorem fs_prod (L : D.L) (b) (T : Finset (AutomorphicTensorProduct.Pl k)) : FSmooth fun a : GLFiniteAdeles k (n + 1) => ∏ u ∈ T, (L u).w b (cp u a) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (SymplecticTransfer.FSmooth.zero (H := GLFiniteAdeles k (n + 1)) (X := ℂ)).comp (fun _ => (1 : ℂ))
  | insert v T hv ih =>
    have := fs_mul (fs_w ((L v).sm b)) ih
    simp only [Finset.prod_insert hv]
    exact this
theorem finiteWhittaker_smooth (hl : LF D) (L : D.L) (b) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) : FSmooth (fL L b ξ) :=
  fs_mul (fsmooth_Pif hl.1 hξ) (fs_prod L b D.S)
theorem pif_unitriangular_mul (hl : LF D) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) {u : GLFiniteAdeles k (n + 1)} (hu : UniT u) (g) :
    ξ (u * g) = ph D.S (supA u.val) * ξ g := by
  refine Pif_ind (p := fun ξ => ξ (u * g) = ph D.S (supA u.val) * ξ g) (fun W hW => ?_) (by simp)
    (fun x _ y _ a b => by simp only [Pi.add_apply, a, b, mul_add])
    (fun c x _ a => by simp only [Pi.smul_apply, a, smul_eq_mul]; ring) hξ
  have f1 : (Function.mulSupport fun v : SymplecticTransfer.Pf k D.S => pv (supA u.val) v.1).Finite :=
    (finite_mulSupport_localAddChar _).preimage Subtype.val_injective.injOn
  rw [productOutside_def, productOutside_def, ph, ← finprod_mul_distrib f1 (finite_mulSupport_local_factors hW.2 g)]
  refine finprod_congr fun v => ?_
  rw [map_mul, whittaker_unipotent_mul_of_pure hl hW v _ (uniT_cp₂ hu v.1), superdiagonalSum_localComponent]; rfl
theorem finiteWhittaker_unitriangular_mul (hl : LF D) (L : D.L) (b) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) {u : GLFiniteAdeles k (n + 1)} (hu : UniT u) (g) :
    fL L b ξ (u * g) = ((finiteAdeleAddChar (supA u.val) : Circle) : ℂ) * fL L b ξ g := by
  have e : ∏ w ∈ D.S, (L w).w b (cp w (u * g)) = (∏ w ∈ D.S, pv (supA u.val) w) * ∏ w ∈ D.S, (L w).w b (cp w g) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [map_mul, (L w).wh b _ (uniT_cp₂ hu w), superdiagonalSum_localComponent]; rfl
  rw [fL, fL, pif_unitriangular_mul hl hξ hu, e, finiteAddChar_eq_finprod, finprod_split D.S (finite_mulSupport_localAddChar _), ph]
  ring
theorem globalWhittakerTensor_apply (L : D.L) (b W ξ) (g : G k (n + 1)) : GlobalWhittakerTensor L b W ξ g = W g.1 * fL L b ξ g.2 := by
  rw [GlobalWhittakerTensor, fL, mul_assoc]
theorem gauge_globalWhittakerTensor (hl : LF D) (L : D.L) {W} (hW : W ∈ D.𝒲) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (b) : IsGaugeBounded true (GlobalWhittakerTensor L b W ξ) := by
  have hs := finiteWhittaker_smooth hl L b hξ
  refine ⟨?_, fun u hu g => ?_, ?_, ?_⟩
  · have : GlobalWhittakerTensor L b W ξ = fun g => W g.1 * fL L b ξ g.2 := funext (globalWhittakerTensor_apply L b W ξ)
    rw [this]
    exact ((D.fam.cont W hW).comp continuous_fst).mul (hs.isLocallyConstant.continuous.comp continuous_snd)
  · obtain ⟨h1, h2⟩ := uni_parts hu
    rw [globalWhittakerTensor_apply, globalWhittakerTensor_apply, Prod.fst_mul, Prod.snd_mul, D.fam.wh W hW _ h1, finiteWhittaker_unitriangular_mul hl L b hξ h2]
    have : RankinSelbergTheory.χb k true (supA (jG u).val) = genericUnipotentCharacter u.1 * finiteAdeleAddChar (supA u.2.val) := chi_split u
    rw [this, RankinSelbergTheory.cb, if_pos rfl]
    ring
  · refine ⟨SymplecticTransfer.stab (fL L b ξ), SymplecticTransfer.iff_stab.1 hs, fun u hu g => ?_⟩
    rw [globalWhittakerTensor_apply, globalWhittakerTensor_apply, Prod.fst_mul, Prod.snd_mul]
    have := congrFun hu g.2
    rw [rightTranslate_apply₂] at this
    simp only [mul_one]
    rw [this]
  · obtain ⟨A₁, hA₁⟩ := D.fam.bd W hW
    obtain ⟨A₀, hF⟩ := finiteWhittaker_gauge_bound hl L b hξ
    refine ⟨max A₁ A₀, fun Ω hΩ => ?_⟩
    obtain ⟨Lf, Cf, p, c0, hf⟩ := fg_cpt hs (hF _ (le_max_right _ _)) hΩ
    refine ⟨Lf, p, fun M => ?_⟩
    obtain ⟨C, B, h⟩ := hA₁ (M + (max A₁ A₀ - A₁))
    refine ⟨C * Cf, B, fun t g ht hd hg e => ?_⟩
    rw [globalWhittakerTensor_apply, Prod.fst_mul, Prod.snd_mul] at e
    obtain ⟨m1, m2⟩ := hf t.2 hd g.2 hg (right_ne_zero_of_mul e)
    refine ⟨m1, ?_⟩
    have l1 := h t.1 g.1 ht
    have l2 : ‖W (t.1 * g.1)‖ * TotallyRealFunctoriality.gau (max A₁ A₀) M t.1 ≤ C * hI (K := k) g ^ B :=
      (mul_le_mul_of_nonneg_left (gauge_le_gauge_of_le (le_max_left _ _) M t.1) (norm_nonneg _)).trans l1
    rw [globalWhittakerTensor_apply, Prod.fst_mul, Prod.snd_mul, norm_mul]
    have X : 0 ≤ (∏ i, af (rtF t.2 i)) ^ max A₁ A₀ := pow_nonneg (Finset.prod_nonneg fun _ _ => zero_le_af _) _
    calc ‖W (t.1 * g.1)‖ * ‖fL L b ξ (t.2 * g.2)‖ * TotallyRealFunctoriality.gau (max A₁ A₀) M t.1 * (∏ i, af (rtF t.2 i)) ^ max A₁ A₀
        = (‖W (t.1 * g.1)‖ * TotallyRealFunctoriality.gau (max A₁ A₀) M t.1) * (‖fL L b ξ (t.2 * g.2)‖ * (∏ i, af (rtF t.2 i)) ^ max A₁ A₀) := by ring
      _ ≤ (C * hI (K := k) g ^ B) * Cf := mul_le_mul l2 m2 (mul_nonneg (norm_nonneg _) X)
          ((mul_nonneg (norm_nonneg _) (gauge_nonneg₂ _ _ _)).trans l2)
      _ = C * Cf * hI (K := k) g ^ B := by ring
end WhittakerGauges
theorem gaugeImplication_holds : GaugeImplication := fun hLF hIn k _ n D L W hW ξ hξ b => by
  have hl : WhittakerGauges.LF D := hLF hIn k n D
  have h := WhittakerGauges.gauge_globalWhittakerTensor hl L hW hξ b
  exact ⟨h, LocalGauges.isGaugeBounded_dualWhittaker h⟩
end CyclicBaseChange.C.CogdellPiatetskiShapiroConverse
