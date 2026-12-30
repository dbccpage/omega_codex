import Gln.ArtinConjecture.GaloisFields.Analysis.SegmentHomotopy.Basic
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6seg
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy

section gen
variable {E H F W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}

def cur : (H [⋀^Fin (m + 1)]→L[ℝ] F) →L[ℝ] H →L[ℝ] H [⋀^Fin m]→L[ℝ] F :=
  (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := H) (F := F) (n := m)).toContinuousLinearMap

lemma cur_eq_curryLeft (α : H [⋀^Fin (m + 1)]→L[ℝ] F) (c : H) : cur α c = α.curryLeft c := rfl

lemma norm_iteratedFDeriv_zero_affine (Q : E →L[ℝ] H) (q : H) (z : E) : ‖iteratedFDeriv ℝ 0 (fun z => Q z + q) z‖ = ‖Q z + q‖ :=
  norm_iteratedFDeriv_zero

lemma fderiv_aff (Q : E →L[ℝ] H) (q : H) : fderiv ℝ (fun z => Q z + q) = fun _ => Q := by
  funext z; rw [fderiv_add_const, ContinuousLinearMap.fderiv]

lemma norm_iteratedFDeriv_one_affine (Q : E →L[ℝ] H) (q : H) (z : E) : ‖iteratedFDeriv ℝ 1 (fun z => Q z + q) z‖ = ‖Q‖ := by
  rw [norm_iteratedFDeriv_one, fderiv_aff]

lemma norm_iteratedFDeriv_add_two_affine (Q : E →L[ℝ] H) (q : H) (z : E) (j : ℕ) : ‖iteratedFDeriv ℝ (j + 2) (fun z => Q z + q) z‖ = 0 := by
  rw [← norm_iteratedFDeriv_fderiv, fderiv_aff, iteratedFDeriv_const_of_ne (by omega)]; simp

lemma norm_iteratedFDeriv_contraction_le {A : H → H [⋀^Fin (m + 1)]→L[ℝ] F} {U : Set H} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (L Q : E →L[ℝ] H) (q : H) (Ct : (H [⋀^Fin m]→L[ℝ] F) →L[ℝ] W) {c : ℝ} (hc0 : 0 ≤ c)
    (hCt : ∀ φ, ‖Ct φ‖ ≤ c * ‖φ‖) {s : Set E} (hs : IsOpen s) (hsU : ∀ z ∈ s, L z ∈ U) :
    ContDiffOn ℝ ∞ (fun z => Ct ((A (L z)).curryLeft (Q z + q))) s ∧
    ∀ z ∈ s, ∀ k : ℕ, ‖iteratedFDeriv ℝ k (fun z => Ct ((A (L z)).curryLeft (Q z + q))) z‖ ≤
      c * (‖iteratedFDeriv ℝ k A (L z)‖ * ‖L‖ ^ k * ‖Q z + q‖ +
        k * (‖iteratedFDeriv ℝ (k - 1) A (L z)‖ * ‖L‖ ^ (k - 1) * ‖Q‖)) := by
  have hf : ContDiffOn ℝ ∞ (fun z => A (L z)) s := hA.comp L.contDiff.contDiffOn hsU
  have hg : ContDiffOn ℝ ∞ (fun z => Q z + q) s := (Q.contDiff.add contDiff_const).contDiffOn
  have hcd : ContDiff ℝ ∞ (cur (H := H) (F := F) (m := m)) := by exact ContinuousLinearMap.contDiff _
  have hc : ContDiffOn ℝ ∞ (fun z => cur (A (L z))) s := hcd.comp_contDiffOn hf
  have hB : ContDiffOn ℝ ∞ (fun z => cur (A (L z)) (Q z + q)) s := hc.clm_apply hg
  refine ⟨Ct.contDiff.comp_contDiffOn hB, fun z hz k => ?_⟩
  have hfa : ∀ i : ℕ, ‖iteratedFDeriv ℝ i (fun z => A (L z)) z‖ ≤ ‖iteratedFDeriv ℝ i A (L z)‖ * ‖L‖ ^ i := by
    intro i
    have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
    have h := L.iteratedFDerivWithin_comp_right hA hU.uniqueDiffOn hpre.uniqueDiffOn (hsU z hz)
      (i := i) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen i hpre (show z ∈ L ⁻¹' U from hsU z hz),
      iteratedFDerivWithin_of_isOpen i hU (hsU z hz)] at h
    have h' := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ i A (L z)) (fun _ => L)
    rw [← h] at h'
    simpa [Finset.prod_const, Function.comp_def] using h'
  have h1 := Ct.norm_iteratedFDerivWithin_comp_left (hB.contDiffWithinAt hz) hs.uniqueDiffOn hz
    (n := k) (by exact_mod_cast le_top)
  have h2 := cur.norm_iteratedFDerivWithin_le_of_bilinear hf hg hs.uniqueDiffOn hz (n := k) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k hs hz, iteratedFDerivWithin_of_isOpen k hs hz] at h1
  rw [iteratedFDerivWithin_of_isOpen k hs hz] at h2
  have e : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun z => A (L z)) s z‖ *
      ‖iteratedFDerivWithin ℝ (k - i) (fun z => Q z + q) s z‖ =
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z => A (L z)) z‖ * ‖iteratedFDeriv ℝ (k - i) (fun z => Q z + q) z‖ :=
    fun i _ => by rw [iteratedFDerivWithin_of_isOpen i hs hz, iteratedFDerivWithin_of_isOpen (k - i) hs hz]
  rw [Finset.sum_congr rfl e] at h2
  have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z => A (L z)) z‖ *
      ‖iteratedFDeriv ℝ (k - i) (fun z => Q z + q) z‖ ≤
      ‖iteratedFDeriv ℝ k A (L z)‖ * ‖L‖ ^ k * ‖Q z + q‖ +
        k * (‖iteratedFDeriv ℝ (k - 1) A (L z)‖ * ‖L‖ ^ (k - 1) * ‖Q‖) := by
    rcases k with _ | k
    · simp [norm_iteratedFDeriv_zero]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
        have hi := Finset.mem_range.1 hi
        obtain ⟨j, hj⟩ : ∃ j, k + 1 - i = j + 2 := ⟨k - 1 - i, by omega⟩
        rw [hj, norm_iteratedFDeriv_add_two_affine]; simp)]
      rw [Nat.sub_self, Nat.add_sub_cancel_left, norm_iteratedFDeriv_zero_affine, norm_iteratedFDeriv_one_affine, Nat.choose_self, Nat.choose_succ_self_right,
        Nat.add_sub_cancel]
      simp only [Nat.cast_one, one_mul, zero_add]
      have ha := hfa k
      have hb := hfa (k + 1)
      have : ((k + 1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ k (fun z => A (L z)) z‖ * ‖Q‖ ≤
          ((k + 1 : ℕ) : ℝ) * (‖iteratedFDeriv ℝ k A (L z)‖ * ‖L‖ ^ k * ‖Q‖) := by
        rw [mul_assoc]; gcongr
      nlinarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (Q z + q))]
  have h3 := h2.trans (mul_le_mul (by exact LinearIsometry.norm_toContinuousLinearMap_le _) hsum
    (Finset.sum_nonneg fun i _ => by positivity) zero_le_one)
  rw [one_mul] at h3
  calc ‖iteratedFDeriv ℝ k (fun z => Ct ((A (L z)).curryLeft (Q z + q))) z‖ =
      ‖iteratedFDeriv ℝ k (⇑Ct ∘ fun z => cur (A (L z)) (Q z + q)) z‖ := rfl
    _ ≤ _ := h1
    _ ≤ _ := mul_le_mul (Ct.opNorm_le_bound hc0 hCt) h3 (norm_nonneg _) hc0

end gen

lemma dom_bound (hD : ArtinGalois.Z.DominatedParametricIntegralSmooth) : ∀ (k : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {O : Set E} (_ : IsOpen O) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (μ : Measure ℝ) (f : E → ℝ → F), (∀ᵐ a ∂μ, ContDiffOn ℝ ∞ (f · a) O) →
    (∀ x ∈ O, AEStronglyMeasurable (f x) μ) →
    (∀ x₀ ∈ O, ∀ k : ℕ, ∃ b : ℝ → ℝ, Integrable b μ ∧ ∀ᶠ x in nhds x₀, ∀ᵐ a ∂μ,
      ‖iteratedFDeriv ℝ k (f · a) x‖ ≤ b a) →
    ∀ x ∈ O, ∀ b : ℝ → ℝ, Integrable b μ → (∀ᵐ a ∂μ, ‖iteratedFDeriv ℝ k (f · a) x‖ ≤ b a) →
      ‖iteratedFDeriv ℝ k (fun x => ∫ a, f x a ∂μ) x‖ ≤ ∫ a, b a ∂μ := by
  intro k
  induction k with
  | zero =>
    intro E _ _ _ O hO F _ _ _ μ f h1 h2 h3 x hx b hb hbd
    simp only [norm_iteratedFDeriv_zero] at hbd ⊢
    exact norm_integral_le_of_norm_le hb hbd
  | succ k ih =>
    intro E _ _ _ O hO F _ _ _ μ f h1 h2 h3 x hx b hb hbd
    have hD2 := (hD E O hO F ℝ μ f h1 h2 h3).2
    have hev : fderiv ℝ (fun x => ∫ a, f x a ∂μ) =ᶠ[nhds x] fun y => ∫ a, fderiv ℝ (f · a) y ∂μ :=
      Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => (hD2 y hy).2
    rw [← norm_iteratedFDeriv_fderiv, (hev.iteratedFDeriv ℝ k).eq_of_nhds]
    refine ih hO μ (fun y a => fderiv ℝ (f · a) y) ?_ ?_ ?_ x hx b hb ?_
    · filter_upwards [h1] with a ha using ha.fderiv_of_isOpen hO (le_of_eq rfl)
    · intro y hy; exact (hD2 y hy).1.aestronglyMeasurable
    · intro x₀ hx₀ j
      obtain ⟨b', hb', hev'⟩ := h3 x₀ hx₀ (j + 1)
      exact ⟨b', hb', hev'.mono fun y hy => hy.mono fun a ha => by rwa [norm_iteratedFDeriv_fderiv]⟩
    · exact hbd.mono fun a ha => by rwa [norm_iteratedFDeriv_fderiv]

end ArtinGaloisProofs.z6seg
