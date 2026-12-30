import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TraceFormWeight.SemilinearMinors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TraceForm.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointOrthogonality.WeightOrthogonality

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det4
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas AbsoluteGrothendieck.WeightTowerSplitting.Det1 AbsoluteGrothendieck.WeightTowerSplitting.Pt
open AbsoluteGrothendieck.L0 (chi)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] instIsDomainPadicIntMvPowerSeries

theorem exists_ringEquiv_substitution_comm_inv {h : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]} (hL : OpenSubgroupModule.Lat p act N) {σ : padicInertiaSubgroup p}
    (hσ : σ ∈ act.G) : ∃ s : padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h, (∀ f, s f = openActionSubst p act σ f) ∧
      ∀ f, s (inv p h f) = inv p h (s f) := by
  have e : ∀ τ f, openActionSubst p act τ f = DeterminantFactorization.push p (Matrix.of (openActionMatrixEntry p act τ)) f := fun _ _ => rfl
  have k : ∀ a ∈ act.G, ∀ b ∈ act.G, a * b = 1 → ∀ f, openActionSubst p act a (openActionSubst p act b f) = f := by
    intro a ha b hb hab f
    rw [e, e, ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h _).2.2.1 h _ f, ← AbsoluteGrothendieck.SenSplittingMarkedGroup.O.of_openActionMatrixEntry_mul act hL.2.1 a b ha hb, hab,
      AbsoluteGrothendieck.SenSplittingMarkedGroup.O.actionMatrix_one_eq_one act hL.2.1, (DeterminantFactorization.groupRingSubstitutionRules_holds p).1]
  obtain ⟨R, hR⟩ := ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h (Matrix.of (openActionMatrixEntry p act σ))).1
  refine ⟨⟨⟨openActionSubst p act σ, openActionSubst p act σ⁻¹, k _ (act.G.inv_mem hσ) _ hσ (inv_mul_cancel σ),
    k _ hσ _ (act.G.inv_mem hσ) (mul_inv_cancel σ)⟩, fun x y => ?_, fun x y => ?_⟩, fun _ => rfl, fun f => ?_⟩
  · simp only [e, ← hR, map_mul]
  · simp only [e, ← hR, map_add]
  · show openActionSubst p act σ (inv p h f) = inv p h (openActionSubst p act σ f)
    rw [e, e, ap_inv_eq, ap_inv_eq, ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h _).2.2.1 h _ f, ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h _).2.2.1 h _ f]
    simp [negOneMatrix]

variable (A : ChainFormData p)

theorem b_sum_smul_right {n : ℕ} (z : A.P) (β : Fin n → padicIntMvPowerSeries p A.h) (v : Fin n → A.P) :
    A.b z (∑ i, β i • v i) = ∑ i, inv p A.h (β i) * A.b z (v i) := by
  have := map_sum (AddMonoidHom.mk' (fun w => A.b z w) (ap_b_add_right A z)) (fun i => β i • v i) Finset.univ
  simpa only [AddMonoidHom.mk'_apply, ap_b_smul_right] using this

theorem gram_det_change_of_family (hA : A.Ok) {r : ℕ} (m m' : Fin r → A.P) (hm : ∀ i, A.d (m i) = 0) (hm' : ∀ i, A.d (m' i) = 0)
    (D : Fin r → padicIntMvPowerSeries p A.h) (β : Fin r → Fin (r + 1) → padicIntMvPowerSeries p A.h)
    (h : ∀ i, D i • m' i = ∑ j, β i j • (Fin.cons A.ρ m : Fin (r + 1) → A.P) j) :
    (∏ i, D i) * inv p A.h (∏ i, D i) * (Matrix.of fun i j => A.b (m' i) (m' j)).det =
      (Matrix.of fun i j => β i (Fin.succ j)).det * inv p A.h (Matrix.of fun i j => β i (Fin.succ j)).det *
        (Matrix.of fun i j => A.b (m i) (m j)).det := by
  have e : diagonal D * (Matrix.of fun i j => A.b (m' i) (m' j)) * diagonal (fun i => inv p A.h (D i)) =
      (Matrix.of fun i j => β i (Fin.succ j)) * (Matrix.of fun i j => A.b (m i) (m j)) *
        ((inversionRingEquiv p A.h : padicIntMvPowerSeries p A.h →+* padicIntMvPowerSeries p A.h).mapMatrix (Matrix.of fun i j => β i (Fin.succ j)))ᵀ := by
    ext i j : 2
    have h1 : A.b (D i • m' i) (D j • m' j) = D i * A.b (m' i) (m' j) * inv p A.h (D j) := by
      rw [ap_b_smul_left, ap_b_smul_right]; ring
    have d1 : A.d (D i • m' i) = 0 := by rw [← boundaryLinearMap_apply, map_smul, boundaryLinearMap_apply, hm', smul_zero]
    have h2 : ∀ l, A.b (D i • m' i) (m l) = ∑ k : Fin r, β i k.succ * A.b (m k) (m l) := fun l => by
      rw [h i, b_sum_left, Fin.sum_univ_succ, Fin.cons_zero, hA.2.2.1, hm, ap_inv_zero, mul_zero, zero_add]
      rfl
    have h3 : A.b (D i • m' i) (D j • m' j) = ∑ l : Fin r, inv p A.h (β j l.succ) * A.b (D i • m' i) (m l) := by
      rw [h j, b_sum_smul_right, Fin.sum_univ_succ, Fin.cons_zero, hA.2.2.2.1, d1, neg_zero, mul_zero, zero_add]
      rfl
    rw [mul_diagonal, diagonal_mul, of_apply, ← h1, h3]
    simp only [h2, Matrix.mul_apply, transpose_apply, RingHom.mapMatrix_apply, map_apply, of_apply, RingHom.coe_coe,
      inversionRingEquiv_apply]
    congr 1
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have := congrArg det e
  rw [det_mul, det_mul, det_mul, det_mul, det_transpose, ← RingHom.map_det, det_diagonal, det_diagonal] at this
  have e2 : inv p A.h (∏ i, D i) = ∏ i, inv p A.h (D i) := map_prod (inversionRingEquiv p A.h) D Finset.univ
  rw [e2]
  simp only [RingHom.coe_coe, inversionRingEquiv_apply] at this
  linear_combination this

variable {act : OpenInertiaAction p A.h} {U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h)}
  {N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]} {T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)}

theorem linearIndependent_cons_rho_of_traceFormData (hF : UniqueFactorizationMonoid (padicIntMvPowerSeries p A.h)) {r : ℕ} {m : Fin r → A.P} {a g : padicIntMvPowerSeries p A.h}
    {lam : (Fin (r + 1) → Fin A.R) → padicIntMvPowerSeries p A.h} (hT : A.WedgeDeterminantFactorisation r m a lam g) :
    LinearIndependent (padicIntMvPowerSeries p A.h) (Fin.cons A.ρ m : Fin (r + 1) → A.P) := by
  obtain ⟨π, hπ⟩ := exists_prime_of_uniqueFactorization A hF
  obtain ⟨I, hI⟩ := hT.2.2.2.2.1 π hπ
  exact linearIndependent_of_columnMinor_ne_zero (Fin.cons A.ρ m : Fin (r + 1) → A.P) I (by
    rw [columnMinor, hT.2.2.2.1]; exact mul_ne_zero hT.2.1 fun h => hI (h ▸ dvd_zero π))

theorem traceForm_semiInvariant (hF : UniqueFactorizationMonoid (padicIntMvPowerSeries p A.h)) (hA : A.Ok) (hA0 : A.Act0 act U N T) {r : ℕ}
    (hr : Module.finrank (padicIntMvPowerSeries p A.h) A.J = r + 1) {m : Fin r → A.P} {a g : padicIntMvPowerSeries p A.h}
    {lam : (Fin (r + 1) → Fin A.R) → padicIntMvPowerSeries p A.h} (hT : A.WedgeDeterminantFactorisation r m a lam g) {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) :
    ∃ c : padicIntMvPowerSeries p A.h, (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) : padicIntMvPowerSeries p A.h) ^ (r + 2) * openActionSubst p act σ g =
        c * inv p A.h c * g ∧
      ∀ J, columnMinor (fun i => auxiliaryActionDatum p act U σ ((Fin.cons A.ρ m : Fin (r + 1) → A.P) i)) J =
        openActionSubst p act σ a * c * lam J := by
  have hi := linearIndependent_cons_rho_of_traceFormData A hF hT
  obtain ⟨hm, ha, -, hN, hl, hG⟩ := hT
  obtain ⟨s, hs, hsi⟩ := exists_ringEquiv_substitution_comm_inv hA0.1.1 hσ
  have eT : ∀ x, semilinearMulVec₂ (s : padicIntMvPowerSeries p A.h →+* padicIntMvPowerSeries p A.h) (U σ) x = auxiliaryActionDatum p act U σ x := fun x => by
    simp only [semilinearMulVec₂, auxiliaryActionDatum, RingHom.coe_coe, hs]
  have hJ := fun i => hA0.2.2.2.2.2 σ hσ _ (hm i)
  choose D β hD hβ using fun i => exists_smul_eq_sum_of_finrank_eq A.J _ (fun i => Fin.cases hA.2.2.2.2.2.1 hm i) hi hr _ (hJ i)
  set χ : padicIntMvPowerSeries p A.h := MvPowerSeries.C (inertiaCyclotomicCharVal p σ) with hχ
  have hΔ : ∏ i, D i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hD i
  obtain ⟨c, hc, hc2⟩ := exists_columnMinor_semilinearMulVec_eq (Fin.cons A.ρ m : Fin (r + 1) → A.P) a lam ha hN hl s (U σ) (Fin.cons 1 D)
    (Matrix.of (Fin.cons (Pi.single 0 χ) β : Fin (r + 1) → Fin (r + 1) → padicIntMvPowerSeries p A.h))
    (by rwa [Fin.prod_cons, one_mul]) fun i => by
      rw [eT]
      refine Fin.cases ?_ (fun i => hβ i) i
      simp [hA0.2.2.1 σ hσ, hχ]
  refine ⟨c, ?_, fun J => by rw [← hs, ← hc2]; simp only [eT]⟩
  have hd := fun i => hA.2.2.2.2.2.2 _ (hm i)
  have h1 := gram_det_change_of_family A hA m _ hd (fun i => hA.2.2.2.2.2.2 _ (hJ i)) D β hβ
  have h2 : (Matrix.of fun i j => A.b (auxiliaryActionDatum p act U σ (m i)) (auxiliaryActionDatum p act U σ (m j))) =
      χ • (s : padicIntMvPowerSeries p A.h →+* padicIntMvPowerSeries p A.h).mapMatrix (Matrix.of fun i j => A.b (m i) (m j)) := by
    ext i j : 2
    rw [of_apply, hA0.2.2.2.1 σ hσ _ _ (hd i) (hd j), ← hs]
    rfl
  rw [h2, det_smul, ← RingHom.map_det, hG, Fintype.card_fin] at h1
  simp only [RingHom.coe_coe, map_mul, hsi] at h1
  have h3 : (Matrix.of (Fin.cons (Pi.single 0 χ) β : Fin (r + 1) → Fin (r + 1) → padicIntMvPowerSeries p A.h)).det =
      χ * (Matrix.of fun i j => β i (Fin.succ j)).det := by
    rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero (fun j _ => by simp), add_zero]
    simp only [of_apply, Fin.cons_zero, Pi.single_eq_same, Fin.val_zero, pow_zero, one_mul]
    rfl
  rw [h3, Fin.prod_cons, one_mul] at hc
  have hχi : inv p A.h χ = χ := by
    rw [← inversionAlgHom_apply, hχ]
    exact (inversionAlgHom p A.h).commutes _
  have hc' := congrArg (inv p A.h) hc
  simp only [ap_inv_mul, hχi] at hc'
  have hs0 : s a ≠ 0 := fun e => ha (s.injective (e.trans (map_zero s).symm))
  have h0 : (∏ i, D i) * s a ≠ 0 := mul_ne_zero hΔ hs0
  have h0' : inv p A.h (∏ i, D i) * inv p A.h (s a) ≠ 0 := by
    rw [← ap_inv_mul]; exact fun e => h0 (ap_inv_eq_zero.1 e)
  refine mul_left_cancel₀ (mul_ne_zero h0 h0') ?_
  rw [← hs]
  linear_combination χ ^ 2 * h1 + (χ * inv p A.h (Matrix.of fun i j => β i (Fin.succ j)).det * inv p A.h a * g) * hc +
    ((∏ i, D i) * s a * c * g) * hc'

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det4
