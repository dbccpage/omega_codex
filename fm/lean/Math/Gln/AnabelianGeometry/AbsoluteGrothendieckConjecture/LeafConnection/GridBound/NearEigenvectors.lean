import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GridBound.GaussNormGrid
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantOrder.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.BasisMultiplicitiesAction

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ} {r : Fin (m + 1) → ℝ}

theorem polyGaussNorm_eq_iSup (f : MvPolynomial (Fin (m + 1)) CC) :
    polyGaussNorm₂ r f = ⨆ I : Fin (m + 1) →₀ ℕ, ‖MvPolynomial.coeff I f‖ * ∏ i, r i ^ I i := by
  unfold polyGaussNorm₂ polyradiusGaussNorm MvPowerSeries.gaussNorm
  refine congrArg iSup (funext fun I => ?_)
  rw [MvPolynomial.coeff_coe, Finsupp.prod_fintype I _ (by simp)]

theorem norm_coeff_mul_prod_le_polyGaussNorm (f : MvPolynomial (Fin (m + 1)) CC) (I : Fin (m + 1) →₀ ℕ) :
    ‖MvPolynomial.coeff I f‖ * ∏ i, r i ^ I i ≤ polyGaussNorm₂ r f := by
  rw [polyGaussNorm_eq_iSup]
  refine le_ciSup (f := fun I : Fin (m + 1) →₀ ℕ => ‖MvPolynomial.coeff I f‖ * ∏ i, r i ^ I i)
    (Set.Finite.bddAbove (((f.support.finite_toSet.image
      fun I => ‖MvPolynomial.coeff I f‖ * ∏ i, r i ^ I i).insert 0).subset ?_)) I
  rintro _ ⟨J, rfl⟩
  by_cases hJ : J ∈ f.support
  · exact Or.inr ⟨J, hJ, rfl⟩
  · left; simp [MvPolynomial.notMem_support_iff.1 hJ]

theorem polyGaussNorm_nonneg₂ (f : MvPolynomial (Fin (m + 1)) CC) : 0 ≤ polyGaussNorm₂ r f :=
  le_trans (by simp) (norm_coeff_mul_prod_le_polyGaussNorm f 0)

theorem r2_sum_le (f : MvPolynomial (Fin (m + 1)) CC) (c : (Fin (m + 1) →₀ ℕ) → CC)
    (z : (Fin (m + 1) →₀ ℕ) → CC) {η : ℝ} (hη : 0 ≤ η) (hc : ∀ I, ‖c I‖ = ‖MvPolynomial.coeff I f‖)
    (hz : ∀ I, ‖z I‖ ≤ η * ∏ i, r i ^ I i) : ‖∑ I ∈ f.support, c I * z I‖ ≤ η * polyGaussNorm₂ r f := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hη (polyGaussNorm_nonneg₂ f)) fun I _ => ?_
  rw [norm_mul, hc]
  calc _ ≤ ‖MvPolynomial.coeff I f‖ * (η * ∏ i, r i ^ I i) := mul_le_mul_of_nonneg_left (hz I) (norm_nonneg _)
    _ = η * (‖MvPolynomial.coeff I f‖ * ∏ i, r i ^ I i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_coeff_mul_prod_le_polyGaussNorm f I) hη
end

variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g} {H0 : Subgroup (padicInertiaSubgroup p)} (Y : Gal G H0)

theorem norm_character_eq_one₂ (σ : Y.Γ) (w : ℤ) : ‖Y.ch σ w‖ = 1 := by
  unfold Gal.ch
  rw [norm_zpow, G.io_norm, AbsoluteGrothendieck.W71.Ch.norm_chi_eq_one, one_zpow]

theorem galoisTwistPolynomial_eq_sum (w : Fin (m + 1) → ℤ) (σ : Y.Γ) (f : MvPolynomial (Fin (m + 1)) G.CC) :
    galoisTwistPolynomial Y w σ f = ∑ I ∈ f.support,
      MvPolynomial.monomial I ((σ • MvPolynomial.coeff I f) * ∏ i, Y.ch σ (w i) ^ I i) := by
  unfold galoisTwistPolynomial
  conv_lhs => rw [f.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype I _ (by simp), Finsupp.prod_fintype I _ (by simp)]
  simp [mul_pow, Finset.prod_mul_distrib, mul_assoc]

theorem norm_coeff_galoisTwistPolynomial (w : Fin (m + 1) → ℤ) (σ : Y.Γ) (f : MvPolynomial (Fin (m + 1)) G.CC) (I : Fin (m + 1) →₀ ℕ) :
    ‖MvPolynomial.coeff I (galoisTwistPolynomial Y w σ f)‖ = ‖MvPolynomial.coeff I f‖ := by
  classical
  rw [galoisTwistPolynomial_eq_sum, CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [CompatibilityTheory.MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [norm_mul, Y.isom, norm_prod]; simp [norm_pow, norm_character_eq_one₂]
  · simp [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 h]

theorem galois_character_mul (σ τ : Y.Γ) (w : ℤ) : Y.ch (σ * τ) w = Y.ch σ w * Y.ch τ w := by
  unfold Gal.ch chi
  simp [mul_zpow]

theorem galois_character_one (w : ℤ) : Y.ch 1 w = 1 := by
  unfold Gal.ch chi
  simp

theorem smul_galois_character (σ τ : Y.Γ) (w : ℤ) : σ • Y.ch τ w = Y.ch τ w := by
  unfold Gal.ch
  have : σ • G.io (chi p ((Y.res τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) = G.io (chi p ((Y.res τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) := by
    rw [Y.galoisEmbeddingEquivariant]
    exact congrArg G.io (padicAbsGalois_subgroup_smul_algebraMap (padicInertiaSubgroup p) (Y.res σ) _)
  have h2 := map_zpow₀ (MulSemiringAction.toRingHom Y.Γ G.CC σ)
    (G.io (chi p ((Y.res τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))) w
  simp only [MulSemiringAction.toRingHom_apply] at h2
  rw [h2, this]

theorem continuous_galois_character (w : ℤ) : Continuous fun σ : Y.Γ => Y.ch σ w := by
  refine Continuous.zpow₀ (f := fun σ : Y.Γ => G.io (chi p ((Y.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))) ?_ w fun σ => ?_
  · exact G.zp_cont.comp (padicCyclotomicChar_cont.comp (continuous_subtype_val.comp Y.res_cont))
  · left
    rw [← norm_ne_zero_iff, G.io_norm, AbsoluteGrothendieck.W71.Ch.norm_chi_eq_one]
    exact one_ne_zero

def r2_near (w : ℤ) (x : G.CC) {η : ℝ} (hη : 0 < η) : Subgroup Y.Γ where
  carrier := {σ | ‖σ • x - Y.ch σ w * x‖ < η}
  one_mem' := by simp [galois_character_one, hη]
  mul_mem' := fun {σ τ} h1 h2 => by
    have e : (σ * τ) • x - Y.ch (σ * τ) w * x =
        σ • (τ • x - Y.ch τ w * x) + Y.ch τ w * (σ • x - Y.ch σ w * x) := by
      rw [smul_sub, smul_mul', smul_galois_character, galois_character_mul, mul_smul]; ring
    change ‖_‖ < η
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [Y.isom]; exact h2
    · rw [norm_mul, norm_character_eq_one₂, one_mul]; exact h1
  inv_mem' := fun {σ} h1 => by
    have hc : Y.ch σ⁻¹ w * Y.ch σ w = 1 := by rw [← galois_character_mul, inv_mul_cancel, galois_character_one]
    have e : σ • (σ⁻¹ • x - Y.ch σ⁻¹ w * x) = -(Y.ch σ⁻¹ w * (σ • x - Y.ch σ w * x)) := by
      rw [smul_sub, smul_mul', smul_galois_character, smul_inv_smul, mul_sub, ← mul_assoc, hc]; ring
    change ‖_‖ < η
    rw [← Y.isom σ, e, norm_neg, norm_mul, norm_character_eq_one₂, one_mul]
    exact h1

theorem r2_near_open (w : ℤ) (x : G.CC) {η : ℝ} (hη : 0 < η) : IsOpen (r2_near Y w x hη : Set Y.Γ) :=
  isOpen_lt (((Y.orbit x).sub ((continuous_galois_character Y w).mul continuous_const)).norm) continuous_const

theorem r2_pt : Pt_Cut p := by
  classical
  intro g m G H0 Y H r w _ hr
  refine ⟨fun σ f => by simp only [polyGaussNorm_eq_iSup, norm_coeff_galoisTwistPolynomial], fun η hη => ?_⟩
  choose t ht using fun j => (hr j).2
  choose z hz using fun j => Y.val (t j)
  have hzr : ∀ j, ‖G.io (z j)‖ = r j := fun j => by rw [G.io_norm, hz, ht]
  have hz0 : ∀ j, G.io (z j) ≠ 0 := fun j => by rw [← norm_ne_zero_iff, hzr]; exact (hr j).1.ne'
  refine ⟨⨅ j, r2_near Y (w j) (G.io (z j)) (mul_pos hη (hr j).1), ?_, fun k _ hk => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun j => r2_near_open Y _ _ _
  obtain ⟨T0, hcard, hT0⟩ := Y.units (k.totalDegree + 1)
  set T : Finset G.CC := T0.image G.io with hT
  have hTc : T.card = k.totalDegree + 1 := by rw [hT, Finset.card_image_of_injective _ G.io.injective, hcard]
  have hT1 : ∀ x ∈ T, ‖x‖ = 1 ∧ ∀ σ : Y.Γ, σ • x = x := fun x hx => by
    obtain ⟨x0, h0, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨by rw [G.io_norm, (hT0 x0 h0).1], fun σ => by rw [Y.galoisEmbeddingEquivariant, (hT0 x0 h0).2.1]⟩
  have hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 ≤ ‖x - y‖ := fun x hx y hy hne => by
    obtain ⟨x0, h0, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y0, h1, rfl⟩ := Finset.mem_image.1 hy
    rw [← map_sub, G.io_norm, (hT0 x0 h0).2.2 y0 h1 fun h => hne (by rw [h])]
  have hne : (Fintype.piFinset fun _ : Fin (m + 1) => T).Nonempty :=
    Fintype.piFinset_nonempty.2 fun _ => Finset.card_pos.1 (by omega)
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image _
    (fun y : Fin (m + 1) → G.CC => ‖MvPolynomial.eval (fun i => G.io (z i) * y i) k‖) hne
  have hu' := Fintype.mem_piFinset.1 hu
  have hPn : ∀ j, ‖G.io (z j) * u j‖ = r j := fun j => by rw [norm_mul, hzr, (hT1 _ (hu' j)).1, mul_one]
  have hev : ∀ f : MvPolynomial (Fin (m + 1)) G.CC,
      ‖MvPolynomial.eval (fun i => G.io (z i) * u i) f‖ ≤ polyGaussNorm₂ r f := fun f => by
    rw [MvPolynomial.eval_eq']
    simpa using r2_sum_le (r := r) f (fun I => MvPolynomial.coeff I f) (fun I => ∏ i, (G.io (z i) * u i) ^ I i)
      zero_le_one (fun _ => rfl) fun I => by rw [norm_prod]; simp only [norm_pow, hPn, one_mul, le_refl]
  have hge : polyGaussNorm₂ r k ≤ ‖MvPolynomial.eval (fun i => G.io (z i) * u i) k‖ := by
    rw [polyGaussNorm_eq_iSup]
    refine ciSup_le fun I => ?_
    have := r2_grid T (fun x hx => (hT1 x hx).1.le) hsep _ k (fun i => G.io (z i)) hz0
      (fun i => by rw [hTc]; exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree k i)) _ (norm_nonneg _)
      (fun y hy => hmax y (Fintype.mem_piFinset.2 hy)) I
    simpa only [hzr] using this
  refine ⟨fun i => G.io (z i) * u i, fun j τ _ hτ => ?_, hPn, ?_, le_antisymm (hev k) hge, hev, fun σ hσ f => ?_⟩
  · rw [smul_mul', (hT1 _ (hu' j)).2, Y.galoisEmbeddingEquivariant, hτ]
    exact congrArg (fun x => G.io x * u j) (one_smul (padicAbsGaloisGroup p) (z j))
  · obtain ⟨I, hI⟩ := MvPolynomial.ne_zero_iff.1 hk
    exact lt_of_lt_of_le (mul_pos (norm_pos_iff.2 hI) (Finset.prod_pos fun i _ => pow_pos (hr i).1 _)) (norm_coeff_mul_prod_le_polyGaussNorm k I)
  · rw [galoisTwistPolynomial_eq_sum, map_sum, MvPolynomial.eval_eq', Finset.smul_sum, ← Finset.sum_sub_distrib]
    have e : ∀ I ∈ f.support, σ • (MvPolynomial.coeff I f * ∏ i, (G.io (z i) * u i) ^ I i) -
        MvPolynomial.eval (fun i => G.io (z i) * u i)
          (MvPolynomial.monomial I ((σ • MvPolynomial.coeff I f) * ∏ i, Y.ch σ (w i) ^ I i)) =
        σ • MvPolynomial.coeff I f * (∏ i, (σ • G.io (z i) * u i) ^ I i -
          ∏ i, (Y.ch σ (w i) * G.io (z i) * u i) ^ I i) := fun I _ => by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype I _ (by simp), smul_mul', Finset.smul_prod']
      simp only [smul_pow', smul_mul', (hT1 _ (hu' _)).2, mul_pow, Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl e]
    refine r2_sum_le f _ _ hη.le (fun I => Y.isom _ _) fun I => r2_prod_sub _ _ _ r _ hη.le (fun i => ?_)
      (fun i => ?_) fun i => ?_
    · rw [norm_mul, Y.isom, hzr, (hT1 _ (hu' i)).1, mul_one]
    · rw [mul_assoc, norm_mul, norm_character_eq_one₂, one_mul, hPn]
    · rw [← sub_mul, norm_mul, (hT1 _ (hu' i)).1, mul_one]
      exact le_of_lt ((Subgroup.mem_iInf.1 hσ) i)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2
