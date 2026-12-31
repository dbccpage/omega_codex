import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SchurOrthogonality
import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegree.WhittakerFunctional
import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegree.MeasurePositivity
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.Main
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SchurOrthogonalityConstant
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.ContragredientWhittakerVector ArtinGaloisProofs.a5_e1b
open ArtinGaloisProofs.WhittakerPeriodBounds (WhittakerFunctionOfVector₂ Wf_mem phi_eq)

theorem exists_vector_of_mem_whittakerModel (hU : WhittakerFunctionalUnique) {x : LocalCorrespondence.LF} {n : ℕ} {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} (hc : Continuous ψ)
    (hψ : ψ ≠ 1) {Λ : σ.V →ₗ[ℂ] ℂ} (hW : IsWhittakerFunctional ψ σ Λ) (h0 : Λ ≠ 0) {W : x.G n → ℂ} (h : W ∈ σ.Wh ψ) :
    ∃ v, W = WhittakerFunctionOfVector₂ σ Λ v := by
  obtain ⟨Λ', b, h', rfl⟩ := h
  obtain ⟨c, rfl⟩ := hU _ _ hc hψ _ σ Λ Λ' hW h' h0
  exact ⟨c • b, funext fun g => by simp [WhittakerFunctionOfVector₂]⟩

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QS G}
  {m : ℕ} {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} {L : Lam Q.x (m + 1)} (M : CompactInductionModel σ₁ L) (N : DualInducedModel σ₂ L) {Λ : σ₁.V →ₗ[ℂ] ℂ}
  {t : Q.x.G (m + 1)} {d : Fin (m + 1) → Q.x.Kˣ} {a : L.V} (B : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ) {γ : ℂ}

set_option maxHeartbeats 800000 in
theorem schur_constant_eq_of_kirillov (hW : IsWhittakerFunctional Q.D.ψ σ₁ Λ) (ht : t.val = Matrix.diagonal (fun i => (d i : Q.x.K)))
    (hs : ∀ v g, Λ (σ₁.π g v) ≠ 0 → ∃ u : Q.x.G (m + 1), IsUpperUnitriangularLocal u ∧ M.T v (t⁻¹ * u * g) ≠ 0)
    (hPa : M.P Λ t a = 1) (hca : ∀ k ∈ Kg Q.x (m + 1), conj (M.P Λ t (L.ρ k a)) = M.P Λ t (L.ρ k⁻¹ a))
    (hEig : Eig Q.D.ψ L t a) (hinv : ∀ g v b, B (σ₁.π g v) (σ₂.π g b) = B v b)
    (hB1 : ∀ a b, B (σ₁.π t (M.iota a)) b = N.T b t⁻¹ a) (hB2 : ∀ v, B v (N.vec t (M.P Λ t)) = M.P Λ t (M.T v t⁻¹))
    (hper : ∀ v b, Q.per (WhittakerFunctionOfVector₂ σ₁ Λ v) (WhittakerFunctionOfVector₂ σ₂ (N.lam Q.D.ψ t a) b) = γ * B v b)
    {κ κ' r : ℂ} (κ0 : κ ≠ 0) (hr : r = κ' / κ)
    (hκ : ∀ W W' : Q.x.G (m + 1) → ℂ, Q.per W W' =
      κ * AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h) * W' (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h))
    (hκ' : ∀ W W' : Q.x.G (m + 1) → ℂ, kirD Q.D W W' =
      κ' * AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h) * conj (W' (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h))) :
    (∀ u w, IsUpperUnitriangularLocal u → kirD Q.D (WhittakerFunctionOfVector₂ σ₁ Λ w) (WhittakerFunctionOfVector₂ σ₁ Λ (σ₁.π u (σ₁.π t (M.iota a)))) =
      r * γ * M.P Λ t (M.T w (t⁻¹ * u⁻¹))) ∧
    (∀ u w, IsUpperUnitriangularLocal u → kirD Q.D (WhittakerFunctionOfVector₂ σ₂ (N.lam Q.D.ψ t a) w)
      (WhittakerFunctionOfVector₂ σ₂ (N.lam Q.D.ψ t a) (σ₂.π u (N.vec t (M.P Λ t)))) = r * γ * N.T w (t⁻¹ * u⁻¹) a) ∧
    ∃ p : ℝ, r * γ = (p : ℂ) := by
  set v₁ := σ₁.π t (M.iota a) with hv₁
  set v₂ := N.vec t (M.P Λ t) with hv₂
  set Λ₂ := N.lam Q.D.ψ t a with hΛ₂
  have hpt : ∀ (u : Q.x.G (m + 1)), IsUpperUnitriangularLocal u → ∀ h : Q.x.G m, Λ₂ (σ₂.π (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h) (σ₂.π u v₂)) =
      conj (Λ (σ₁.π (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h) (σ₁.π u v₁))) := fun u hu' h => by
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply (σ₁.π (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h)), ← map_mul]
    exact pointwise N M hW hs hEig hca (Fin.last m) (fun i => Fin.le_last i) ht _ (d1_row h u hu')
  have hk1 : ∀ (u : Q.x.G (m + 1)) (w : σ₁.V), IsUpperUnitriangularLocal u →
      kirD Q.D (WhittakerFunctionOfVector₂ σ₁ Λ w) (WhittakerFunctionOfVector₂ σ₁ Λ (σ₁.π u v₁)) = r * γ * M.P Λ t (M.T w (t⁻¹ * u⁻¹)) := fun u w hu' => by
    have h2 := hper w (σ₂.π u v₂)
    rw [← hinv u⁻¹, ← Module.End.mul_apply (σ₂.π u⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      hB2, M.tr] at h2
    rw [mul_assoc, ← h2, hκ', hκ, hr, ← mul_assoc, div_mul_cancel₀ _ κ0]
    refine congrArg _ (congrArg AutomorphicRepresentationsGL.intN (funext fun h => ?_))
    simp only [WhittakerFunctionOfVector₂, hpt u hu' h]
  have hk2 : ∀ (u : Q.x.G (m + 1)) (w : σ₂.V), IsUpperUnitriangularLocal u →
      kirD Q.D (WhittakerFunctionOfVector₂ σ₂ Λ₂ w) (WhittakerFunctionOfVector₂ σ₂ Λ₂ (σ₂.π u v₂)) = r * γ * N.T w (t⁻¹ * u⁻¹) a := fun u w hu' => by
    have e : B (σ₁.π u v₁) w = N.T w (t⁻¹ * u⁻¹) a := by
      rw [← hinv u⁻¹, ← Module.End.mul_apply (σ₁.π u⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
        hv₁]
      exact (hB1 a (σ₂.π u⁻¹ w)).trans (by rw [N.tr])
    have h2 := hper (σ₁.π u v₁) w
    rw [e] at h2
    rw [mul_assoc, ← h2, hκ', hκ, hr, ← mul_assoc, div_mul_cancel₀ _ κ0]
    refine congrArg _ (congrArg AutomorphicRepresentationsGL.intN (funext fun h => ?_))
    simp only [WhittakerFunctionOfVector₂]
    rw [hpt u hu' h, Complex.conj_conj]
    exact mul_comm _ _
  obtain ⟨p, p0, hp⟩ : ∃ p : ℝ, 0 ≤ p ∧ kirD Q.D (WhittakerFunctionOfVector₂ σ₁ Λ v₁) (WhittakerFunctionOfVector₂ σ₁ Λ v₁) = p :=
    ArtinGaloisProofs.SupercuspidalFixedPlace.unipotentQuotientIntegral_nonneg₂ Q.D fun g => ArtinGaloisProofs.SupercuspidalFixedPlace.sq_nn _
  have hrg : r * γ = (p : ℂ) := by
    have h := hk1 1 v₁ (one_mem (Uni Q.x (m + 1)))
    rw [map_one, Module.End.one_apply, hp, hv₁, M.tr, M.T_iota, inv_one, mul_one, inv_mul_cancel, cosetVector_apply_one,
      hPa, mul_one] at h
    exact h.symm
  exact ⟨hk1, hk2, p, hrg⟩

set_option maxHeartbeats 800000 in
theorem schur_id (hU : WhittakerFunctionalUnique) (hW : IsWhittakerFunctional Q.D.ψ σ₁ Λ) (ht : t.val = Matrix.diagonal (fun i => (d i : Q.x.K)))
    (hs : ∀ v g, Λ (σ₁.π g v) ≠ 0 → ∃ u : Q.x.G (m + 1), IsUpperUnitriangularLocal u ∧ M.T v (t⁻¹ * u * g) ≠ 0)
    (hPa : M.P Λ t a = 1) (hca : ∀ k ∈ Kg Q.x (m + 1), conj (M.P Λ t (L.ρ k a)) = M.P Λ t (L.ρ k⁻¹ a))
    (hEig : Eig Q.D.ψ L t a) (hinv : ∀ g v b, B (σ₁.π g v) (σ₂.π g b) = B v b)
    (hB1 : ∀ a b, B (σ₁.π t (M.iota a)) b = N.T b t⁻¹ a) (hB2 : ∀ v, B v (N.vec t (M.P Λ t)) = M.P Λ t (M.T v t⁻¹))
    (h0 : Λ ≠ 0) (hD : Q.Dist σ₁ σ₂)
    (hphi : ∀ v b g, Q.SplitTestFunctionOfWhittaker (WhittakerFunctionOfVector₂ σ₁ Λ v) (WhittakerFunctionOfVector₂ σ₂ (N.lam Q.D.ψ t a) b) g.val = γ * B v (σ₂.π g b))
    {r : ℂ} {p : ℝ} (hrg : r * γ = (p : ℂ))
    (hk1 : ∀ u w, IsUpperUnitriangularLocal u → kirD Q.D (WhittakerFunctionOfVector₂ σ₁ Λ w) (WhittakerFunctionOfVector₂ σ₁ Λ (σ₁.π u (σ₁.π t (M.iota a)))) =
      r * γ * M.P Λ t (M.T w (t⁻¹ * u⁻¹)))
    (hk2 : ∀ u w, IsUpperUnitriangularLocal u → kirD Q.D (WhittakerFunctionOfVector₂ σ₂ (N.lam Q.D.ψ t a) w)
      (WhittakerFunctionOfVector₂ σ₂ (N.lam Q.D.ψ t a) (σ₂.π u (N.vec t (M.P Λ t)))) = r * γ * N.T w (t⁻¹ * u⁻¹) a)
    {C : ℝ} (hC : ∀ f : Q.x.G (m + 1) → ℂ, Continuous f → HasCompactSupport f →
      ArtinGaloisProofs.SupercuspidalFixedPlace.Z Q.D f = (C : ℂ) * ∫ g, f g ∂ArtinGaloisProofs.SupercuspidalFixedPlace.hG Q.x (m + 1))
    (a1 w1 : σ₁.V) (b1 w2 : σ₂.V) {lam : ℝ}
    (hlam : ∀ u₁ ∈ σ₁.Wh Q.D.ψ, ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹,
      Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker (WhittakerFunctionOfVector₂ σ₁ Λ a1) (WhittakerFunctionOfVector₂ σ₂ (N.lam Q.D.ψ t a) b1) s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) =
        (lam : ℂ) * (kirD Q.D (WhittakerFunctionOfVector₂ σ₁ Λ w1) u₁ * kirD Q.D (WhittakerFunctionOfVector₂ σ₂ (N.lam Q.D.ψ t a) w2) u₂)) :
    (C : ℂ) * (γ * conj γ) * ((((ArtinGaloisProofs.SupercuspidalFixedPlace.hG Q.x (m + 1)).real (Kg Q.x (m + 1) : Set (Q.x.G (m + 1))) : ℝ) : ℂ) /
        (Module.finrank ℂ L.V : ℂ)) * (Λ a1 * N.lam Q.D.ψ t a b1) =
      (lam : ℂ) * ((p : ℂ) * p) * (Λ w1 * N.lam Q.D.ψ t a w2) := by
  set v₁ := σ₁.π t (M.iota a) with hv₁
  set v₂ := N.vec t (M.P Λ t) with hv₂
  set Λ₂ := N.lam Q.D.ψ t a with hΛ₂
  have hW2' : IsWhittakerFunctional Q.D.ψ⁻¹ σ₂ Λ₂ := N.isWhittakerFunctional_of_eigenvector hEig
  have := SymplecticTransfer.haar_right_GL (F := Q.x.F) (v := Q.x.v) (ArtinGaloisProofs.SupercuspidalFixedPlace.hG Q.x (m + 1))
  set μK := (ArtinGaloisProofs.SupercuspidalFixedPlace.hG Q.x (m + 1)).real (Kg Q.x (m + 1) : Set (Q.x.G (m + 1))) with hμK
  set X : ℂ := (C : ℂ) * (γ * conj γ) * ((μK : ℂ) / (Module.finrank ℂ L.V : ℂ)) with hX
  set Y : ℂ := (lam : ℂ) * ((p : ℂ) * p) with hY
  have key : ∀ u u' : Q.x.G (m + 1), IsUpperUnitriangularLocal u → IsUpperUnitriangularLocal u' →
      X * (M.P Λ t (M.T a1 (t⁻¹ * u⁻¹)) * N.T b1 (t⁻¹ * u'⁻¹) a) =
      Y * (M.P Λ t (M.T w1 (t⁻¹ * u⁻¹)) * N.T w2 (t⁻¹ * u'⁻¹) a) := fun u u' hu1 hu2 => by
    have hm1 : WhittakerFunctionOfVector₂ σ₁ Λ (σ₁.π u v₁) ∈ σ₁.Wh Q.D.ψ := Wf_mem hW _
    have hm2 : WhittakerFunctionOfVector₂ σ₂ Λ₂ (σ₂.π u' v₂) ∈ σ₂.Wh Q.D.ψ⁻¹ := Wf_mem hW2' _
    have h := hlam _ hm1 _ hm2
    set f := fun s => Q.SplitTestFunctionOfWhittaker (WhittakerFunctionOfVector₂ σ₁ Λ a1) (WhittakerFunctionOfVector₂ σ₂ Λ₂ b1) s *
      conj (Q.SplitTestFunctionOfWhittaker (WhittakerFunctionOfVector₂ σ₁ Λ (σ₁.π u v₁)) (WhittakerFunctionOfVector₂ σ₂ Λ₂ (σ₂.π u' v₂)) s) with hf
    have ef : (ArtinGaloisProofs.SupercuspidalFixedPlace.cut f : Q.x.G (m + 1) → ℂ) =
        fun g => (γ * conj γ) * CoefficientIntegrand B a1 b1 (σ₁.π u v₁) (σ₂.π u' v₂) g := funext fun g => by
      simp only [ArtinGaloisProofs.SupercuspidalFixedPlace.cut, CoefficientIntegrand, hf, hphi, map_mul]
      split_ifs <;> ring
    have hfc : Continuous (ArtinGaloisProofs.SupercuspidalFixedPlace.cut f : Q.x.G (m + 1) → ℂ) :=
      (ArtinGaloisProofs.SupercuspidalFixedPlace.cut_lc ((ArtinGaloisProofs.SupercuspidalFixedPlace.phi_lc hD (Wf_mem hW a1) (Wf_mem hW2' b1)).comp₂
        (ArtinGaloisProofs.SupercuspidalFixedPlace.phi_lc hD hm1 hm2) fun p q => p * conj q)).continuous
    have hfs : HasCompactSupport (ArtinGaloisProofs.SupercuspidalFixedPlace.cut f : Q.x.G (m + 1) → ℂ) := by
      rw [ef]
      exact (hasCompactSupport_matrixCoeff_integrand m.succ_pos M N (M.P Λ t) B hinv hB2 a1 b1 hu1 hu2).mul_left
    rw [ArtinGaloisProofs.SupercuspidalFixedPlace.haarModCentre_eq_cut, hC _ hfc hfs, ef, integral_const_mul,
      core m.succ_pos hU Q.D.cont Q.D.ne M N hW h0 hPa hca B hinv hB1 hB2 _ a1 b1 hu1 hu2,
      hk1 u w1 hu1, hk2 u' w2 hu2, hrg] at h
    rw [hX, hY, hμK]
    linear_combination h
  have step : ∀ u' : Q.x.G (m + 1), IsUpperUnitriangularLocal u' →
      X * Λ a1 * N.T b1 (t⁻¹ * u') a = Y * Λ w1 * N.T w2 (t⁻¹ * u') a := fun u' hu' => by
    have hv : Λ ((X * N.T b1 (t⁻¹ * u') a) • a1 - (Y * N.T w2 (t⁻¹ * u') a) • w1) = 0 :=
      M.lam_van hW hs _ fun u hu1 => by
        have h := key u⁻¹ u'⁻¹ (inv_mem (s := Uni Q.x (m + 1)) hu1) (inv_mem (s := Uni Q.x (m + 1)) hu')
        rw [inv_inv, inv_inv] at h
        simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination h
    simp only [map_sub, map_smul, smul_eq_mul] at hv
    linear_combination hv
  have hXY : X * (Λ a1 * Λ₂ b1) = Y * (Λ w1 * Λ₂ w2) := by
    have hv : Λ₂ ((X * Λ a1) • b1 - (Y * Λ w1) • w2) = 0 := N.lam_van Q.D.ψ fun u hu1 => by
      simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination step u hu1
    simp only [map_sub, map_smul, smul_eq_mul] at hv
    linear_combination hv
  exact hXY

set_option maxHeartbeats 800000 in
theorem main (hW2 : ExplicitWhittakerVector) (hU : WhittakerFunctionalUnique) (hF : PerFormSt) (hP : PairCIndSt) : FDSizeSt := by
  intro F k _ _ _ _ _ G Q m hN hNy
  obtain ⟨κ, κ0, hκ⟩ := ArtinGaloisProofs.SupercuspidalFixedPlace.per_eq Q m
  obtain ⟨κ', κ'0, hκ'⟩ := ArtinGaloisProofs.SupercuspidalFixedPlace.kirillovForm_eq_mul_unipotentQuotientIntegral Q.D m
  obtain ⟨C, C0, hC⟩ := const_pos Q.D (m + 1)
  have hvol := vol_pos Q.x (m + 1)
  set r := κ' / κ with hr
  have r0 : r ≠ 0 := div_ne_zero κ'0 κ0
  set μK := (ArtinGaloisProofs.SupercuspidalFixedPlace.hG Q.x (m + 1)).real (Kg Q.x (m + 1) : Set (Q.x.G (m + 1))) with hμK
  have hK : 0 < C * μK / Complex.normSq r := div_pos (mul_pos C0 hvol) (Complex.normSq_pos.2 r0)
  refine ⟨C * μK / Complex.normSq r, C * μK / Complex.normSq r, hK, hK, ?_⟩
  intro e ϖ ψ₀ β L σ₁ σ₂ he hu hψ₀ hβ hL hc hg hD W₁ hW₁ W₂ hW₂ h11 h21 _ _ lam Wb₁ hWb₁ Wb₂ hWb₂ hb1 hlam
  obtain ⟨T, hT, hrT, hpT⟩ := id hc
  let M : CompactInductionModel σ₁ L := ⟨T, hT, hrT, hpT⟩
  obtain ⟨Λ, t, d, hW, h0, ht, hs⟩ := exists_fun hW2 he hu hψ₀ hβ hL M Q.D.ψ Q.D.cont Q.D.ne
  obtain ⟨a, hPa, hca, hEig⟩ := M.get_a (by omega) hW h0 hs
  have hc' : Continuous (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) := by rw [← Q.hDm.1]; exact Q.Dm.cont
  have hne' : (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) ≠ 1 := by rw [← Q.hDm.1]; exact Q.Dm.ne
  obtain ⟨W0, ⟨Λ₀, b₀, hΛ₀, rfl⟩, hW0⟩ := hg _ hc' hne'
  have h00 : Λ₀ ≠ 0 := fun h => hW0 (funext fun g => by simp [h])
  obtain ⟨B, hB0, hinv, hB⟩ := hF F k G Q m e ϖ ψ₀ β L σ₁ σ₂ Λ Λ₀ hN hNy he hu hψ₀ hβ hL hc hg hD hW hΛ₀ h0 h00
  obtain ⟨T₂, hT₂, hr₂, hp₂, hpair⟩ :=
    hP _ (m + 1) e ϖ ψ₀ β L σ₁ σ₂ T B (by omega) he hu hψ₀ hβ hL hT hrT hpT hB0 hinv
  let N : DualInducedModel σ₂ L := ⟨T₂, hT₂, hr₂, hp₂⟩
  obtain ⟨hB1, hB2⟩ := pair_vec N M (M.P Λ t) B hpair t
  set v₁ := σ₁.π t (M.iota a) with hv₁
  set v₂ := N.vec t (M.P Λ t) with hv₂
  set Λ₂ := N.lam Q.D.ψ t a with hΛ₂
  have hW2' : IsWhittakerFunctional Q.D.ψ⁻¹ σ₂ Λ₂ := N.isWhittakerFunctional_of_eigenvector hEig
  have hΛ1 : Λ v₁ = 1 := hPa
  have hΛ21 : Λ₂ v₂ = 1 := by
    show ContragredientCosetSum Q.D.ψ L t a (N.T _) = 1
    rw [N.T_vec, Ls_F2_eq_apply hEig, hPa]
  have h20 : Λ₂ ≠ 0 := fun h => by
    rw [h, LinearMap.zero_apply] at hΛ21; exact zero_ne_one hΛ21
  obtain ⟨c, hc₀⟩ := hU _ _ hc' hne' _ σ₂ Λ₂ Λ₀ hW2' hΛ₀ h20
  have hc0 : c ≠ 0 := fun h => h00 (by rw [hc₀, h, zero_smul])
  set γ := c⁻¹ with hγ
  have hphi : ∀ v b g, Q.SplitTestFunctionOfWhittaker (WhittakerFunctionOfVector₂ σ₁ Λ v) (WhittakerFunctionOfVector₂ σ₂ Λ₂ b) g.val = γ * B v (σ₂.π g b) := fun v b g => by
    have h := (hB v b).1 g
    have e1 : (fun h => Λ₀ (σ₂.π h b)) = WhittakerFunctionOfVector₂ σ₂ Λ₀ b := rfl
    have e2 : (fun h => Λ (σ₁.π h v)) = WhittakerFunctionOfVector₂ σ₁ Λ v := rfl
    have e3 : WhittakerFunctionOfVector₂ σ₂ Λ₀ (σ₂.π g b) = fun z => c * WhittakerFunctionOfVector₂ σ₂ Λ₂ (σ₂.π g b) z := funext fun z => by simp [WhittakerFunctionOfVector₂, hc₀]
    rw [e1, e2, phi_eq, e3, ArtinGaloisProofs.WhittakerPeriodBounds.per_smul_right] at h
    rw [phi_eq, ← h, hγ, inv_mul_cancel_left₀ hc0]
  have hper : ∀ v b, Q.per (WhittakerFunctionOfVector₂ σ₁ Λ v) (WhittakerFunctionOfVector₂ σ₂ Λ₂ b) = γ * B v b := fun v b => by
    have h := hphi v b 1
    rw [phi_eq, map_one, Module.End.one_apply] at h
    exact h
  obtain ⟨hk1, hk2, p, hrg⟩ := schur_constant_eq_of_kirillov M N B hW ht hs hPa hca hEig hinv hB1 hB2 hper κ0 hr hκ hκ'
  have pne : p ≠ 0 := fun h => mul_ne_zero r0 (inv_ne_zero hc0) (by rw [← hγ, hrg, h, Complex.ofReal_zero])
  obtain ⟨a1, rfl⟩ := exists_vector_of_mem_whittakerModel hU Q.D.cont Q.D.ne hW h0 hW₁
  obtain ⟨w1, rfl⟩ := exists_vector_of_mem_whittakerModel hU Q.D.cont Q.D.ne hW h0 hWb₁
  obtain ⟨b1, rfl⟩ := exists_vector_of_mem_whittakerModel hU hc' hne' hW2' h20 hW₂
  obtain ⟨w2, rfl⟩ := exists_vector_of_mem_whittakerModel hU hc' hne' hW2' h20 hWb₂
  have hXY := schur_id M N B hU hW ht hs hPa hca hEig hinv hB1 hB2 h0 hD hphi hrg hk1 hk2 hC a1 w1 b1 w2 hlam
  have e11 : Λ a1 = 1 := by simpa [WhittakerFunctionOfVector₂] using h11
  have e21 : Λ₂ b1 = 1 := by simpa [WhittakerFunctionOfVector₂] using h21
  have eb : Λ w1 * Λ₂ w2 = 1 := by simpa [WhittakerFunctionOfVector₂] using hb1
  rw [e11, e21, eb, one_mul, mul_one, mul_one, Complex.mul_conj] at hXY
  have hd : (0 : ℝ) < Module.finrank ℂ L.V := by
    haveI := L.nontriv
    exact_mod_cast Module.finrank_pos
  have hre : C * Complex.normSq γ * (μK / (Module.finrank ℂ L.V : ℝ)) = lam * (p * p) := by exact_mod_cast hXY
  have hn : Complex.normSq r * Complex.normSq γ = p * p := by
    rw [← map_mul, hrg, Complex.normSq_ofReal]
  have hγ0 : Complex.normSq γ ≠ 0 := (Complex.normSq_pos.2 (inv_ne_zero hc0)).ne'
  have hr0 : Complex.normSq r ≠ 0 := (Complex.normSq_pos.2 r0).ne'
  have : lam = C * μK / Complex.normSq r / (Module.finrank ℂ L.V : ℝ) := by
    rw [← hn] at hre
    field_simp at hre ⊢
    linear_combination -hre
  exact ⟨this.ge, this.le⟩

end ArtinGaloisProofs.SchurOrthogonalityConstant

theorem ArtinGalois.EllipticWhittakerLocal.d7Size_holds : ArtinGalois.EllipticWhittakerLocal.D7Size := fun hW2 _ _ _ hU hF hP =>
  ArtinGaloisProofs.SchurOrthogonalityConstant.main hW2 hU hF hP
