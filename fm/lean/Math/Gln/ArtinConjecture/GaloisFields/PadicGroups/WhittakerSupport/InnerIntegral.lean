import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.Continuity
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerSupport
variable {x : LF}

theorem r0_eq {n : ℕ} (hn : 2 ≤ n) (ρ : Fin (n - 1) → x.K) : r0 ρ = ρ ⟨0, by omega⟩ := by
  unfold r0
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n - 1))]
  · simp
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

def eR (k : ℕ) : Fin k × Fin 1 ≃ Fin k := (Equiv.prodUnique (Fin k) (Fin 1)).trans Fin.revPerm

theorem int_T (D : Ms x) (k : ℕ) (G : (Fin k → x.K) → ℂ) :
    ∫ u, G (fun j => -u (Fin.rev j, 0)) ∂(Measure.pi fun _ : Fin k × Fin 1 => D.dx) =
      ∫ v, G v ∂(Measure.pi fun _ : Fin k => D.dx) := by
  have := D.haar
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin k => D.dx) (eR k)
  have e1 : ∀ u : Fin k × Fin 1 → x.K, (fun j => -u (Fin.rev j, 0)) =
      -(MeasurableEquiv.piCongrLeft (fun _ : Fin k => x.K) (eR k) u) := by
    intro u; funext j
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply (eR k) (β := fun _ => x.K) u (Fin.rev j, 0)
    have h2 : eR k (Fin.rev j, 0) = j := by simp [eR]
    rw [h2] at h1
    rw [Pi.neg_apply, h1]
  simp_rw [e1]
  rw [hmp.integral_comp' (g := fun v => G (-v)), integral_neg_eq_self]

theorem inner_eq {k m : ℕ} (D : Ms x) (W : x.G (k + 2) → ℂ) (f : x.K → ℂ) (hf1 : IsLocallyConstant f)
    (hf2 : HasCompactSupport f) (hinv : ∀ g j : x.G (k + 2), InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) {θ : x.K} (hθ : θ ≠ 0)
    (h : x.G 1) (hh : h.val 0 0 = θ) (R : ℝ)
    (hsupp : ∀ ρ : Fin (k + 2 - 1) → x.K, fc D f (r0 ρ) ≠ 0 → ev W (CompanionTorusMatrix θ ρ) ≠ 0 → ∀ i, ‖ρ i‖ ≤ R) :
    ∫ u : Fin (k + 2 - 2) × Fin 1 → x.K, ev (partialLongWeylTranslate 1 (tilde (FourierSmoothedWhittaker D f W))) (blk (k + 2) h u) ∂(Measure.pi fun _ => D.dx) =
      ∫ ρ, ev W (CompanionTorusMatrix θ ρ) * fc D f (r0 ρ) ∂(Measure.pi fun _ => D.dx) := by
  have := D.haar
  have hn : 2 ≤ k + 2 := by omega
  let F : (Fin (k + 1) → x.K) → ℂ := fun ρ => ev W (CompanionTorusMatrix (n := k + 2) θ ρ) * fc D f (ρ 0)
  have hF : ∀ ρ : Fin (k + 2 - 1) → x.K, ev W (CompanionTorusMatrix θ ρ) * fc D f (r0 ρ) = F ρ := fun ρ => by
    rw [r0_eq hn]; rfl
  have hFc : Continuous F :=
    (ev_cont hn W hinv hθ).mul ((ArtinGaloisProofs.ElementaryZetaIntegral.continuous_fch D hf1 hf2).comp (continuous_apply 0))
  have hFs : HasCompactSupport F := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin (k + 1) → x.K) (max R 0)) fun ρ hρ => ?_
    by_contra hne
    apply hρ
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_
    have h1 : ev W (CompanionTorusMatrix (n := k + 2) θ ρ) ≠ 0 := left_ne_zero_of_mul hne
    have h2 : fc D f (r0 (n := k + 2) ρ) ≠ 0 := by rw [r0_eq hn]; exact right_ne_zero_of_mul hne
    exact (hsupp ρ h2 h1 i).trans (le_max_left _ _)
  have hFi : Integrable F (Measure.pi fun _ => D.dx) := hFc.integrable_of_hasCompactSupport hFs
  have step1 : ∀ u : Fin (k + 2 - 2) × Fin 1 → x.K, ev (partialLongWeylTranslate 1 (tilde (FourierSmoothedWhittaker D f W))) (blk (k + 2) h u) =
      ∫ y, F (Fin.cons y (fun j : Fin k => -u (Fin.rev j, 0))) ∂D.dx := by
    intro u
    rw [ev_wnm_tilde_Vf_eq_integral hn hθ h hh]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have hs : shift (negReversedCons u) y = (Fin.cons y (fun j : Fin k => -u (Fin.rev j, 0)) : Fin (k + 1) → x.K) := by
      funext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [shift, negReversedCons]
      · have hj : ((Fin.succ j' : Fin (k + 1)) : ℕ) ≠ 0 := by simp
        simp only [shift, negReversedCons, Fin.cons_succ]
        rw [dif_neg hj, if_neg hj, add_zero]
        congr 2
    simp only [F]
    rw [hs, Fin.cons_zero, mul_comm]
  simp_rw [step1]
  refine (int_T D k (fun v => ∫ y, F (Fin.cons y v) ∂D.dx)).trans ?_
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => D.dx) 0
  have hcons : ∀ ρ : Fin (k + 1) → x.K, (Fin.cons ((Fin.insertNthEquiv (fun _ => x.K) 0).symm ρ).1
      ((Fin.insertNthEquiv (fun _ => x.K) 0).symm ρ).2 : Fin (k + 1) → x.K) = ρ := by
    intro ρ
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.insertNthEquiv]
    · simp [Fin.insertNthEquiv, Fin.tail]
  have hFi' : Integrable (fun p : x.K × (Fin k → x.K) => F (Fin.cons p.1 p.2)) (D.dx.prod (Measure.pi fun _ => D.dx)) := by
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    refine hFi.congr (.of_forall fun ρ => ?_)
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply]
    rw [hcons]
  rw [← integral_prod_symm _ hFi']
  rw [← hmp.integral_comp' (g := fun p : x.K × (Fin k → x.K) => F (Fin.cons p.1 p.2))]
  refine integral_congr_ae (.of_forall fun ρ => ?_)
  beta_reduce
  rw [hF]
  simp only [MeasurableEquiv.piFinSuccAbove_apply]
  rw [hcons]

end ArtinGaloisProofs.WhittakerSupport
