import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormIntegrability.ThetaPullback
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.OmegaIntegrability
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma contDiffOn_psi3_left (w : X.ι → X.H × X.H) (y : X.H) : ContDiffOn ℝ ∞ (fun x => Ψ3 X w (x, y)) X.cone :=
  (contDiffOn_psi_three X w).comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx => ⟨hx, Set.mem_univ _⟩

theorem contDiffOn_thetaFun (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) {α : Frac X.ι} (hα : Good α)
    (hDom : ∀ x ∈ X.cone, ∀ y ∈ X.cone, (fun i j => X.form x y i j) ∈ Dom X.ι)
    (w : X.ι → X.H × X.H) {y : X.H} (hy : y ∈ X.cone) : ContDiffOn ℝ ∞ (Θf X α w y) X.cone := by
  have hT : ContDiffOn ℝ ∞ (T X α) (Dom X.ι ×ˢ Set.univ) := (hD X.ι α hα).1
  have hin : ContDiffOn ℝ ∞ (fun x : X.H => ((fun i j => X.form x y i j : X.ι → X.ι → ℂ),
      fun i => X.formDerivative x y (w i))) X.cone := by
    intro x hx
    have h1 := (contDiffAt_form X (p := (x, y)) hx).comp x (contDiff_id.prodMk contDiff_const).contDiffAt
    have h2 := (contDiffAt_pi.2 fun i => contDiffAt_dform X (w i) (p := (x, y)) hx).comp x
      (contDiff_id.prodMk contDiff_const).contDiffAt
    exact (h1.prodMk h2).contDiffWithinAt
  exact (hT.comp hin fun x hx => ⟨hDom x hx y hy, Set.mem_univ _⟩).congr fun x _ => rfl

theorem thBound (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) {α : Frac X.ι} (hα : Good α)
    (hDom : ∀ x ∈ X.cone, ∀ y ∈ X.cone, (fun i j => X.form x y i j) ∈ Dom X.ι)
    (w : X.ι → X.H × X.H) {x₀ : X.H} {ρ : ℝ} (hcb : closedBall x₀ ρ ⊆ X.cone) {C : Set X.H} (hC : IsCompact C)
    (hCc : C ⊆ X.cone) (k M : ℕ) : ∃ c : ℝ, ∀ x ∈ ball x₀ ρ, ∀ y ∈ C, ∀ r : ℝ, 0 < r →
      ‖iteratedFDeriv ℝ k (Θf X α w (r • y)) x‖ ≤
        c * (max 1 r) ^ (k + Fintype.card X.ι) * (min r r⁻¹) ^ M := by
  set S : Set (X.H × X.H) := closedBall x₀ ρ ×ˢ C with hS
  have hSc : IsCompact S := (isCompact_closedBall x₀ ρ).prod hC
  have hSO : S ⊆ X.cone ×ˢ Set.univ := fun p hp => ⟨hcb hp.1, Set.mem_univ _⟩
  have hO : IsOpen (X.cone ×ˢ (Set.univ : Set X.H)) := (cone_open X).prod isOpen_univ
  have hDO : IsOpen (Dom X.ι ×ˢ (Set.univ : Set (X.ι → X.ι → X.ι → ℂ))) := ArtinGaloisProofs.ThetaSmoothness.dom_open.prod isOpen_univ
  set CH : Set (X.ι → X.ι → ℂ) := (fun p : X.H × X.H => (Ψ3 X w p).1) '' S with hCH
  have hCHc : IsCompact CH := hSc.image_of_continuousOn
    ((continuous_fst.comp_continuousOn (contDiffOn_psi_three X w).continuousOn).mono hSO)
  have hCHD : CH ⊆ Dom X.ι := by
    rintro _ ⟨p, hp, rfl⟩
    exact hDom p.1 (hcb hp.1) p.2 (hCc hp.2)
  obtain ⟨B0, hB0⟩ := hSc.exists_bound_of_continuousOn ((contDiffOn_psi_three X w).continuousOn.mono hSO)
  have hT := fun i => (hD X.ι α hα).2 CH hCHD hCHc i M (2 * B0)
  choose cT hcT using hT
  set CT := ∑ i ∈ Finset.range (k + 1), |cT i| with hCT
  obtain ⟨G, hG0, hG⟩ := bd_iter hO (contDiffOn_psi_three X w) hSc hSO k
  set G' := max 1 G with hG'
  have hG'1 : 1 ≤ G' := le_max_left _ _
  refine ⟨k.factorial * CT * (2 * G') ^ k, fun x hx y hy r hr => ?_⟩
  have hxc : x ∈ X.cone := hcb (ball_subset_closedBall hx)
  have hxS : (x, y) ∈ S := ⟨ball_subset_closedBall hx, hy⟩
  set s := max 1 r with hs
  have hs1 : 1 ≤ s := le_max_left _ _
  set f : X.H → E2 X := fun x => ThetaPieceScaling X r (Ψ3 X w (x, y)) with hf
  have hTcd : ContDiffOn ℝ ∞ (T X α) (Dom X.ι ×ˢ Set.univ) := (hD X.ι α hα).1
  have hfcd : ContDiffOn ℝ ∞ f X.cone := (ThetaPieceScaling X r).contDiff.comp_contDiffOn (contDiffOn_psi3_left X w y)
  have hmaps : Set.MapsTo f X.cone (Dom X.ι ×ˢ Set.univ) := fun x' hx' =>
    ⟨ArtinGaloisProofs.ThetaSmoothness.dom_smul (hDom x' hx' y (hCc hy)) hr, Set.mem_univ _⟩
  have hmin : 0 ≤ (min r r⁻¹) ^ M := pow_nonneg (le_min hr.le (inv_nonneg.2 hr.le)) _
  have hC' : ∀ i ≤ k, ‖iteratedFDerivWithin ℝ i (T X α) (Dom X.ι ×ˢ Set.univ) (f x)‖ ≤ CT * (min r r⁻¹) ^ M := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hDO (hmaps hxc)]
    have hA : ‖(f x).2‖ ≤ 2 * B0 := by
      have hb := hB0 _ hxS
      have h2 : ‖(Ψ3 X w (x, y)).2.1‖ ≤ B0 := ((norm_fst_le _).trans (norm_snd_le _)).trans hb
      have h3 : ‖(Ψ3 X w (x, y)).2.2‖ ≤ B0 := ((norm_snd_le _).trans (norm_snd_le _)).trans hb
      simp only [hf, Lr_apply]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
      have ha : ‖r • (Ψ3 X w (x, y)).2.1 + (Ψ3 X w (x, y)).2.2‖ ≤ s * B0 + B0 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        gcongr
        exact le_max_right _ _
      have hB0p : 0 ≤ B0 := (norm_nonneg _).trans hb
      calc s⁻¹ * ‖r • (Ψ3 X w (x, y)).2.1 + (Ψ3 X w (x, y)).2.2‖ ≤ s⁻¹ * (s * B0 + B0) := by gcongr
        _ = B0 + s⁻¹ * B0 := by field_simp
        _ ≤ B0 + 1 * B0 := by gcongr; exact inv_le_one_of_one_le₀ hs1
        _ = 2 * B0 := by ring
    have hH : (Ψ3 X w (x, y)).1 ∈ CH := ⟨(x, y), hxS, rfl⟩
    have e : f x = (r • (Ψ3 X w (x, y)).1, (f x).2) := rfl
    rw [e]
    refine (hcT i _ hH _ hA r hr).trans ?_
    gcongr
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |cT i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  have hD' : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i f X.cone x‖ ≤ (2 * G' * s) ^ i := by
    intro i hi1 hi
    rw [iteratedFDerivWithin_of_isOpen i (cone_open X) hxc]
    have h1 : ‖iteratedFDeriv ℝ i f x‖ ≤ ‖ThetaPieceScaling X r‖ * ‖iteratedFDeriv ℝ i (fun x => Ψ3 X w (x, y)) x‖ :=
      (ThetaPieceScaling X r).norm_iteratedFDeriv_comp_left (((contDiffOn_psi3_left X w y).contDiffAt ((cone_open X).mem_nhds hxc)))
        (by exact_mod_cast le_top)
    have h2 := partial_le X (contDiffOn_psi_three X w) y hxc i
    have h3 := hG _ hxS i hi
    have hL := Lr_norm X hr.le
    have hbase : 1 ≤ 2 * G' * s := by nlinarith
    calc ‖iteratedFDeriv ℝ i f x‖ ≤ (2 * s) * G' := by
          refine h1.trans ?_
          have := h2.trans (h3.trans (le_max_right 1 G))
          gcongr
      _ = 2 * G' * s := by ring
      _ ≤ (2 * G' * s) ^ i := le_self_pow₀ hbase (by omega)
  have hfd := norm_iteratedFDerivWithin_comp_le hTcd hfcd (n := k) (by exact_mod_cast le_top) hDO.uniqueDiffOn
    (cone_open X).uniqueDiffOn hmaps hxc hC' hD'
  rw [iteratedFDerivWithin_of_isOpen k (cone_open X) hxc] at hfd
  have heq : Θf X α w (r • y) = (ContinuousLinearMap.mul ℝ ℂ (((s : ℝ) : ℂ) ^ Fintype.card X.ι)) ∘ (T X α ∘ f) := by
    funext x'
    simp only [Function.comp, ContinuousLinearMap.mul_apply', hf, Θf_eq, ← hs]
  have hTf : ContDiffAt ℝ ∞ (T X α ∘ f) x :=
    (hTcd.comp hfcd hmaps).contDiffAt ((cone_open X).mem_nhds hxc)
  rw [heq]
  refine ((ContinuousLinearMap.mul ℝ ℂ _).norm_iteratedFDeriv_comp_left hTf (by exact_mod_cast le_top)).trans ?_
  have hm := ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ (((s : ℝ) : ℂ) ^ Fintype.card X.ι)
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hm
  have hCT0 : 0 ≤ CT := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc ‖ContinuousLinearMap.mul ℝ ℂ (((s : ℝ) : ℂ) ^ Fintype.card X.ι)‖ * ‖iteratedFDeriv ℝ k (T X α ∘ f) x‖
      ≤ s ^ Fintype.card X.ι * (k.factorial * (CT * (min r r⁻¹) ^ M) * (2 * G' * s) ^ k) := by
        gcongr
    _ = k.factorial * CT * (2 * G') ^ k * s ^ (k + Fintype.card X.ι) * (min r r⁻¹) ^ M := by ring

end ArtinGaloisProofs.OmegaIntegrability
