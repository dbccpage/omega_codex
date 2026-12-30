import Gln.ArtinConjecture.GaloisFields.Analysis.DifferentialForms.SimplexFaces
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Set ArtinGalois.Z
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.SimplexStokesLemmas

theorem cont_of {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {φ : X → ℂ} {S : Set X}
    (h : ∀ x ∈ S, ContDiffAt ℝ ∞ φ x) :
    ContinuousOn φ S ∧ ∀ v, ContinuousOn (fun x => fderiv ℝ φ x v) S :=
  ⟨fun x hx => (h x hx).continuousAt.continuousWithinAt, fun v x hx =>
    (((h x hx).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).continuousWithinAt⟩

theorem removeNth_succ_cons {X : Type*} {n : ℕ} (a : X) (v : Fin (n + 1) → X) (i : Fin (n + 1)) :
    (i.succ).removeNth (Fin.cons a v : Fin (n + 2) → X) = Fin.cons a (fun m => v (i.succAbove m)) := by
  funext m; induction m using Fin.cases <;> simp [Fin.removeNth, Fin.succ_succAbove_succ]

section hom
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hom_main (O : Set E) (hO : IsOpen O) (n : ℕ) (β : E → E [⋀^Fin (n + 1)]→L[ℝ] ℂ)
    (h : ℝ × (Fin (n + 1) → ℝ) → E) (hβ : ContDiffOn ℝ ∞ β O) (hcl : ∀ x ∈ O, extDeriv β x = 0)
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Setup.simp (n + 1), ContDiffAt ℝ ∞ h (s, t) ∧ h (s, t) ∈ O) :
    simplexFormIntegral β (fun t => h (1, t)) - simplexFormIntegral β (fun t => h (0, t)) =
      ∑ j : Fin (n + 2), (-1) ^ j.val * prism β fun z => h (z.1, face j z.2) := by
  let Q : Set (ℝ × (Fin (n + 1) → ℝ)) := Icc 0 1 ×ˢ Setup.simp (n + 1)
  have hQ : ∀ x ∈ Q, ContDiffAt ℝ ∞ h x ∧ h x ∈ O := fun x hx => hh x.1 hx.1 x.2 hx.2
  let e : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun i => Pi.single i 1
  let V0 : ℝ × (Fin (n + 1) → ℝ) := (1, 0)
  let Vt : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) := fun i => (0, e i)
  let om : ℝ × (Fin (n + 1) → ℝ) → (ℝ × (Fin (n + 1) → ℝ)) [⋀^Fin (n + 1)]→L[ℝ] ℂ :=
    fun x => (β (h x)).compContinuousLinearMap (fderiv ℝ h x)
  let G0 : ℝ × (Fin (n + 1) → ℝ) → ℂ := fun x => om x Vt
  let P : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ := fun i x => om x (Fin.cons V0 fun m => Vt (i.succAbove m))
  have hβa : ∀ x ∈ Q, ContDiffAt ℝ ∞ β (h x) := fun x hx => hβ.contDiffAt (hO.mem_nhds (hQ x hx).2)
  have hG0s : ∀ x ∈ Q, ContDiffAt ℝ ∞ G0 x := fun x hx => pull_smooth (hβa x hx) (hQ x hx).1 _
  have hPs : ∀ i, ∀ x ∈ Q, ContDiffAt ℝ ∞ (P i) x := fun i x hx => pull_smooth (hβa x hx) (hQ x hx).1 _
  obtain ⟨hG0c, hG0d⟩ := cont_of hG0s
  have hPc : ∀ i, ContinuousOn (P i) Q := fun i => (cont_of (hPs i)).1
  have hPd : ∀ i v, ContinuousOn (fun x => fderiv ℝ (P i) x v) Q := fun i => (cont_of (hPs i)).2
  have hclo : ∀ x ∈ Q, fderiv ℝ G0 x V0 = ∑ i, (-1 : ℂ) ^ i.val * fderiv ℝ (P i) x (Vt i) := by
    intro x hx
    have h1 : DifferentiableAt ℝ om x :=
      (((hβa x hx).differentiableAt (by simp)).comp x
        ((hQ x hx).1.differentiableAt (by simp))).continuousAlternatingMapCompContinuousLinearMap
        (((hQ x hx).1.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp))
    have h2 := extDeriv_pullback (f := h) (x := x) ((hβa x hx).differentiableAt (by simp))
      (hQ x hx).1 (by simp; skip)
    have h3 : extDeriv om x (Fin.cons V0 Vt) = 0 := by
      rw [h2, hcl _ (hQ x hx).2]; rfl
    rw [extDeriv_apply h1] at h3
    simp only [neg_one_pow_zsmul_eq_smul, smul_eq_mul] at h3
    rw [Fin.sum_univ_succ] at h3
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, removeNth_succ_cons,
      Fin.cons_zero, Fin.cons_succ, Fin.removeNth_zero, Fin.tail_cons, mul_neg, mul_one, neg_mul,
      Finset.sum_neg_distrib] at h3
    simp only [G0, P]
    linear_combination h3
  have hsl : ∀ s ∈ Icc (0 : ℝ) 1, simplexFormIntegral β (fun t => h (s, t)) = ∫ t in Setup.simp (n + 1), G0 (s, t) := by
    intro s hs
    refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas _) fun t ht => ?_
    have hD : HasFDerivAt (fun t : Fin (n + 1) → ℝ => (s, t))
        ((0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) t :=
      (hasFDerivAt_const s t).prodMk (hasFDerivAt_id t)
    have hF : fderiv ℝ (fun t : Fin (n + 1) → ℝ => h (s, t)) t =
        (fderiv ℝ h (s, t)).comp ((0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) :=
      (((hQ (s, t) ⟨hs, ht⟩).1.differentiableAt (by simp)).hasFDerivAt.comp t hD).fderiv
    simp only [hF, G0, om, Vt, e, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rfl
  have hint : ∀ s ∈ Icc (0 : ℝ) 1, IntegrableOn (fun t => G0 (s, t)) (Setup.simp (n + 1)) := fun s hs =>
    (hG0c.comp (Continuous.continuousOn (by fun_prop)) fun t ht => ⟨hs, ht⟩).integrableOn_compact
      (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact _)
  have hftc : ∀ t ∈ Setup.simp (n + 1), G0 (1, t) - G0 (0, t) = ∫ s in (0 : ℝ)..1, fderiv ℝ G0 (s, t) V0 := by
    intro t ht
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => G0 (s, t))
    · intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have h2 : HasFDerivAt G0 (fderiv ℝ G0 (s, t)) (s, t) :=
        ((hG0s (s, t) ⟨hs, ht⟩).differentiableAt (by simp)).hasFDerivAt
      exact h2.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact (hG0d V0).comp (Continuous.continuousOn (by fun_prop)) fun s hs => ⟨hs, ht⟩
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, ∫ t in Setup.simp (n + 1), fderiv ℝ G0 (s, t) V0 =
      ∑ i : Fin (n + 1), (-1 : ℂ) ^ i.val * ((∫ r in Setup.simp n, P i (s, Fin.cons (1 - ∑ k, r k) r)) -
        ∫ r in Setup.simp n, P i (s, i.insertNth (0 : ℝ) r)) := by
    intro s hs
    rw [setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas _) fun t ht => hclo (s, t) ⟨hs, ht⟩]
    exact core (fun i t => P i (s, t)) (fun i t => fderiv ℝ (P i) (s, t) (Vt i))
      (fun i => (hPc i).comp (Continuous.continuousOn (by fun_prop)) fun t ht => ⟨hs, ht⟩)
      (fun i => (hPd i (Vt i)).comp (Continuous.continuousOn (by fun_prop)) fun t ht => ⟨hs, ht⟩)
      (fun i τ r hr => by
        have h2 : HasFDerivAt (P i) (fderiv ℝ (P i) (s, i.insertNth τ r)) (s, i.insertNth τ r) :=
          ((hPs i _ ⟨hs, hr⟩).differentiableAt (by simp)).hasFDerivAt
        exact h2.comp_hasDerivAt τ ((hasDerivAt_const τ s).prodMk (hasDerivAt_insert i τ r)))
  have hmapj : ∀ j : Fin (n + 2), MapsTo (fun x : ℝ × (Fin n → ℝ) => (x.1, face j x.2))
      (Icc 0 1 ×ˢ Setup.simp n) Q := fun j x hx => ⟨hx.1, face_mem j hx.2⟩
  have hcj : ∀ j : Fin (n + 2), Continuous (fun x : ℝ × (Fin n → ℝ) => (x.1, face j x.2)) := fun j =>
    continuous_fst.prodMk ((face_cont j).comp continuous_snd)
  have hPj : ∀ i j, ContinuousOn (fun x : ℝ × (Fin n → ℝ) => P i (x.1, face j x.2)) (Icc 0 1 ×ˢ Setup.simp n) :=
    fun i j => (hPc i).comp (hcj j).continuousOn (hmapj j)
  have hA : ∀ i, IntervalIntegrable (fun s => ∫ r in Setup.simp n, P i (s, Fin.cons (1 - ∑ k, r k) r))
      volume 0 1 := by
    intro i
    have := int_param (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact n) (hPj i 0)
    simpa only [face_zero] using this
  have hB : ∀ i : Fin (n + 1), IntervalIntegrable (fun s => ∫ r in Setup.simp n, P i (s, i.insertNth (0 : ℝ) r))
      volume 0 1 := by
    intro i
    have := int_param (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact n) (hPj i i.succ)
    simpa only [face_succ] using this
  have hprism : ∀ j : Fin (n + 2), ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Setup.simp n,
      β (h (s, face j r)) (Fin.cons (fderiv ℝ (fun z : ℝ × (Fin n → ℝ) => h (z.1, face j z.2)) (s, r) (1, 0))
        fun i => fderiv ℝ (fun z : ℝ × (Fin n → ℝ) => h (z.1, face j z.2)) (s, r) (0, Pi.single i 1)) =
      om (s, face j r) (Fin.cons V0 fun i => (0, faceLinearMap j (Pi.single i 1))) := by
    intro j s hs r hr
    have hD : HasFDerivAt (fun z : ℝ × (Fin n → ℝ) => (z.1, face j z.2))
        ((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).prod ((faceLinearMap j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))))
        (s, r) :=
      have hsnd : HasFDerivAt (fun z : ℝ × (Fin n → ℝ) => z.2) (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)) (s, r) :=
        hasFDerivAt_snd
      have hfs : HasFDerivAt (fun z : ℝ × (Fin n → ℝ) => face j z.2)
          ((faceLinearMap j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))) (s, r) :=
        HasFDerivAt.comp (g := face j) (f := fun z : ℝ × (Fin n → ℝ) => z.2) (s, r) (hasFDerivAt_face j r) hsnd
      hasFDerivAt_fst.prodMk hfs
    have hF : fderiv ℝ (fun z : ℝ × (Fin n → ℝ) => h (z.1, face j z.2)) (s, r) =
        (fderiv ℝ h (s, face j r)).comp ((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).prod
          ((faceLinearMap j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)))) :=
      have hh1 : HasFDerivAt h (fderiv ℝ h (s, face j r)) (s, face j r) :=
        ((hQ (s, face j r) (hmapj j (x := (s, r)) ⟨hs, hr⟩)).1.differentiableAt (by simp)).hasFDerivAt
      (hh1.comp (s, r) hD).fderiv
    rw [hF]
    simp only [om, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext m
    induction m using Fin.cases <;> simp [V0]
  have hP0 : prism β (fun z => h (z.1, face 0 z.2)) = ∫ s in (0 : ℝ)..1,
      ∑ k : Fin (n + 1), (-1 : ℂ) ^ k.val * ∫ r in Setup.simp n, P k (s, Fin.cons (1 - ∑ i, r i) r) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have hI : ∀ k, IntegrableOn (fun r => P k (s, Fin.cons (1 - ∑ i, r i) r)) (Setup.simp n) := fun k => by
      have hfun : (fun r => P k (s, Fin.cons (1 - ∑ i, r i) r)) =
          (fun x : ℝ × (Fin n → ℝ) => P k (x.1, face 0 x.2)) ∘ (fun r => (s, r)) := funext fun r => by
        simp [face_zero]
      rw [hfun]
      exact ((hPj k 0).comp (continuous_const.prodMk continuous_id :
        Continuous fun r : Fin n → ℝ => (s, r)).continuousOn fun r hr => ⟨hs, hr⟩).integrableOn_compact
        (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact n)
    dsimp only
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => (hI k).const_mul _]
    refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun r hr => ?_
    rw [hprism 0 s hs r hr]
    simp only [faceLinearMap_zero]
    have hv : (fun i : Fin n => ((0 : ℝ), (Pi.single i.succ (1 : ℝ) - Pi.single 0 1 : Fin (n + 1) → ℝ))) =
        fun i => Vt i.succ - Vt 0 := by
      funext i; simp [Vt, e]
    rw [hv]
    have h4 := ArtinGaloisProofs.DeRhamCocycleStokes.alt_sum ((om (s, face 0 r)).curryLeft V0) Vt
    simp only [ContinuousAlternatingMap.curryLeft_apply_apply, neg_one_pow_zsmul_eq_smul, smul_eq_mul, Function.comp_def] at h4
    simp only [P, face_zero] at h4 ⊢
    exact h4.symm
  have hPsucc : ∀ i : Fin (n + 1), prism β (fun z => h (z.1, face i.succ z.2)) =
      ∫ s in (0 : ℝ)..1, ∫ r in Setup.simp n, P i (s, i.insertNth (0 : ℝ) r) := by
    intro i
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun r hr => ?_
    dsimp only
    rw [hprism i.succ s hs r hr]
    simp only [faceLinearMap_succ, face_succ, P, Vt, e]
  rw [hsl 1 ⟨zero_le_one, le_rfl⟩, hsl 0 ⟨le_rfl, zero_le_one⟩,
    ← integral_sub (hint 1 ⟨zero_le_one, le_rfl⟩) (hint 0 ⟨le_rfl, zero_le_one⟩),
    setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas _) hftc,
    show (∫ t in Setup.simp (n + 1), ∫ s in (0 : ℝ)..1, fderiv ℝ G0 (s, t) V0) =
      ∫ s in (0 : ℝ)..1, ∫ t in Setup.simp (n + 1), fderiv ℝ G0 (s, t) V0 from
      int_swap (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact _) (hG0d V0),
    intervalIntegral.integral_congr (fun s hs => hin s (by rwa [uIcc_of_le zero_le_one] at hs))]
  conv_rhs => rw [Fin.sum_univ_succ]
  rw [hP0]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, hPsucc]
  rw [intervalIntegral.integral_finsetSum (fun k _ => ((hA k).sub (hB k)).const_mul _),
    intervalIntegral.integral_finsetSum (fun k _ => (hA k).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_sub (hA _) (hB _), mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

end hom
end ArtinGaloisProofs.SimplexStokesLemmas
