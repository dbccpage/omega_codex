import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.EvaluationKernel
set_option autoImplicit false
noncomputable section
open LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries

namespace ArtinGaloisProofs.PointPowerSeriesRing
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {d : ℕ}

instance ker_truncatedEvaluation (E : Cf p) (t : ℕ) (ht : 0 < t) : (RingHom.ker (psi E t ht (d := d))).IsTwoSided :=
  inferInstance

set_option maxHeartbeats 800000 in
theorem pts (fd : FiniteDimensional ℚ_[p] E) {t : ℕ} (ht : 1 ≤ t) {A₀ A : CompleteNoetherianLocalAlgebra E}
    {ι₀ : A₀.R →+* MvPowerSeries (Fin d) E} {ι : A.R →+* MvPowerSeries (Fin d) E}
    (h₀ : ArtinGalois.DeformationLinkStatements.IsPt E d 0 A₀ ι₀) (h : ArtinGalois.DeformationLinkStatements.IsPt E d t A ι) (j : A₀.R →ₐ[OE E] A.R)
    (hj : ∀ a, ι (j a) = ι₀ a) (x : A₀.R →ₐ[OE E] OE E)
    (hx : ∀ i a, ι₀ a = X i → ‖(x a : Ql p)‖ ^ t < ‖(p : Ql p)‖) :
    ∃ y : A.R →ₐ[OE E] OE E, y.comp j = x := by
  have ht' : 0 < t := ht
  have := complO' fd
  obtain ⟨f0, g0, hf0, hg0, hgf0, hfg0⟩ := iso_of_pt h₀ (isPt_zero E fd (d := d))
  let xi : Fin d → OE E := fun i => x (g0 (X i))
  have hxi : ∀ i, ‖(xi i : Ql p)‖ ^ t < ‖(p : Ql p)‖ := fun i => hx i _
    ((hg0 _).trans (map_X _ _))
  have hxi1 : ∀ i, ‖(xi i : Ql p)‖ < 1 := fun i => by
    by_contra hc
    push Not at hc
    exact absurd ((one_le_pow₀ hc).trans_lt ((hxi i).trans norm_l)) (lt_irrefl _)
  have hpO : ((p : OE E) : Ql p) ≠ 0 := by
    push_cast; exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hdiv : ∀ i, (p : OE E) ∣ xi i ^ t := fun i => dvd_of_norm hpO (by
    push_cast; rw [norm_pow]; exact (hxi i).le)
  choose w hw using hdiv
  have hw1 : ∀ i, ‖(w i : Ql p)‖ < 1 := fun i => by
    have h1 := congrArg (fun o : OE E => ‖(o : Ql p)‖) (hw i)
    push_cast at h1
    rw [norm_pow, norm_mul] at h1
    have h2 := hxi i
    rw [h1] at h2
    exact (mul_lt_iff_lt_one_right norm_p_pos).1 h2
  obtain ⟨F, hFC, hFX⟩ := Ultrapatching.exists_lift (maximalIdeal (OE E)) (RingHom.id (OE E)) (Sum.elim xi w)
    (fun s => by
      cases s with
      | inl i => exact mem_lam.2 (hxi1 i)
      | inr i => exact mem_lam.2 (hw1 i))
  let FA : (mvPowerSeriesCompleteLocal fd (Fin d ⊕ Fin d)).R →ₐ[OE E] (integersCompleteLocal E fd).R :=
    { F with commutes' := fun o => hFC o }
  have hm : ∀ M g, g ∈ maximalIdeal (MvPowerSeries (Fin d ⊕ Fin d) (OE E)) ^ M →
      F g ∈ maximalIdeal (OE E) ^ M := fun M g hg => max_pow_map FA M hg
  let FA' : MvPowerSeries (Fin d ⊕ Fin d) (OE E) →ₐ[OE E] OE E :=
    { F with commutes' := fun o => hFC o }
  have hker : ∀ g ∈ RingHom.ker (psi E t ht' (d := d)), FA' g = 0 := fun g hg =>
    ev_ker E t ht' xi w F hFC hFX hw hm g hg
  let Fq0 := Ideal.Quotient.liftₐ (RingHom.ker (psi E t ht' (d := d))) FA' hker
  let Fq : (PolydiscModel E t fd ht' (d := d)).R →ₐ[OE E] OE E := Fq0
  obtain ⟨f1, -, hf1, -, -, -⟩ := iso_of_pt h (isPt_Q E t fd ht')
  refine ⟨Fq.comp f1, ?_⟩
  have hX' : ∀ i, f1 (j (g0 (X i))) = Ideal.Quotient.mk (RingHom.ker (psi E t ht' (d := d))) (X (Sum.inl i)) := fun i =>
    (isPt_Q E t fd ht').inj ((hf1 _).trans <| (hj _).trans <| (hg0 _).trans <| (map_X _ _).trans <|
      (psi_X_inl E t ht' i).symm.trans (polydiscModelEmbedding_mk E t fd ht' _).symm)
  let ρ1 : MvPowerSeries (Fin d) (OE E) →+* OE E := (((Fq.comp f1).comp j).comp g0).toRingHom
  let ρ2 : MvPowerSeries (Fin d) (OE E) →+* OE E := (x.comp g0).toRingHom
  have hX1 : ∀ i, ρ1 (X i) = xi i := fun i => by
    change Fq (f1 (j (g0 (X i)))) = _
    rw [hX']
    exact hFX (Sum.inl i)
  have key : ρ1 = ρ2 := Ultrapatching.ringHom_ext_of_hausdorff (maximalIdeal (OE E))
    (fun a => ((((Fq.comp f1).comp j).comp g0).commutes a).trans ((x.comp g0).commutes a).symm)
    (fun i => hX1 i) (fun i => by rw [hX1]; exact mem_lam.2 (hxi1 i))
  refine AlgHom.ext fun a => ?_
  have := RingHom.congr_fun key (f0 a)
  change Fq (f1 (j (g0 (f0 a)))) = x (g0 (f0 a)) at this
  rw [hgf0] at this
  exact this

end ArtinGaloisProofs.PointPowerSeriesRing
