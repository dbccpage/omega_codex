import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.ScalarMatrices
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.DiagonalUnits
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.DeterminantTwistForms
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ (GL (Fin D.N) D.K) V} {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}
  {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)} {wt : (D.K →+* ℂ) → Fin D.N → ℤ}

theorem matrixExp_one_eq_scalar {m : ℕ} (t : ℝ) : AutomorphicRepresentationsGL.matrixExpGL (1 : Matrix (Fin m) (Fin m) ℂ) t = scale₃ (eu t) := by
  rw [← Matrix.diagonal_one, matrixExp_diagonal]
  refine Units.ext ?_
  rw [scalar_val₂, dh_val_eq_diagonal, Matrix.smul_one_eq_diagonal]
  simp

theorem exp_smul_one {m : ℕ} (z : ℂ) :
    NormedSpace.exp (z • (1 : Matrix (Fin m) (Fin m) ℂ)) = Complex.exp z • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Matrix.smul_one_eq_diagonal]
  congr 1
  funext a
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

theorem kron_ent {α β : Type} [DecidableEq α] [DecidableEq β] (c a b : ℂ) (q : α × β) :
    (c • Matrix.kroneckerMap (fun x y => x * y) (a • (1 : Matrix α α ℂ)) (b • (1 : Matrix β β ℂ))) q q = c * (a * b) := by
  simp

variable (hev : Function.Bijective ev) {χ : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n → ℂ}
  (hχ : ∀ g v, ev (ρi (TwistedCoordinates j ι g) v) = χ g • (M.u.w.W g *ᵥ ev v))
include hev hχ

set_option maxHeartbeats 800000 in
theorem chi_scal (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (hI : IsStandardIdentification j M ι)
    (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) (b : ArtinGalois.ArchimedeanStandardDatum.δN M.l) (p : AutomorphicRepresentationsGL.CP D.K) (t : ℝ) :
    χ (bl p (scale₃ (eu t))) = Complex.exp ((M.n + 1 : ℕ) * (M.l.ex : ℂ) * t) := by
  obtain ⟨v, hv⟩ := hev.2 (Pi.single b 1)
  obtain ⟨Y, hY, hY1, -⟩ := curve hI p (1 : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ)
  have hY' := hY1 rfl
  rw [← matrixExp_one_eq_scalar]
  let y : InfinitePlace D.K → ℝ := fun w => if w = p.1 then Real.exp t else 1
  have hy : ∀ w, 0 < y w := fun w => by simp only [y]; split_ifs; exacts [Real.exp_pos _, one_pos]
  have hk : ∀ τ, (TwistedCoordinates j ι (bl p (AutomorphicRepresentationsGL.matrixExpGL 1 t)) τ).val =
      (if Phi D j τ then (y (InfinitePlace.mk τ) : ℂ) else (y (InfinitePlace.mk τ) : ℂ)⁻¹) •
        (1 : Matrix (Fin D.N) (Fin D.N) ℂ) := by
    intro τ
    rw [TwistedCoordinates, hY t, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom_ex, ArtinGaloisProofs.DeRhamAugmentation₂.coe_eU_eq_exp, ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_smul]
    by_cases hp : Phi D j τ
    · rw [ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_of_mem D j _ τ hp, hY' τ hp, if_pos hp]
      by_cases hq : plQ τ = p
      · have : InfinitePlace.mk τ = p.1 := congrArg Subtype.val hq
        simp only [hq, if_true, y, this, exp_smul_one, Complex.ofReal_exp]
      · have : InfinitePlace.mk τ ≠ p.1 := fun h => hq (Subtype.ext h)
        simp [hq, y, this]
    · have hc := ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j τ hp
      rw [ArtinGaloisProofs.DeRhamAugmentation₂.rl_of_not_phi_eq_neg_conjTranspose D j _ τ hp, hY' _ hc, if_neg hp]
      have hm : InfinitePlace.mk (cj D τ) = InfinitePlace.mk τ := by
        rw [← ArtinGaloisProofs.DeRhamAugmentation₂.conjugate_eq_conjEmbedding]; exact InfinitePlace.mk_conjugate_eq τ
      by_cases hq : InfinitePlace.mk τ = p.1
      · have : plQ (cj D τ) = p := Subtype.ext (hm.trans hq)
        simp only [this, if_true, y, hq, Matrix.conjTranspose_one, smul_neg, ← neg_smul, exp_smul_one, Complex.exp_neg,
          Complex.ofReal_exp]
      · have : plQ (cj D τ) ≠ p := fun h => hq (hm.symm.trans (congrArg Subtype.val h))
        simp [this, y, hq]
  have h1 := rho_scal hwt hE y hy v ((LinearMap.proj b).comp ev) _ hk
  have h2 := congrFun (hχ (bl p (AutomorphicRepresentationsGL.matrixExpGL 1 t)) v) b
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, hv, Pi.single_eq_same, mul_one] at h1
  rw [h1, hv] at h2
  simp only [Pi.smul_apply, Matrix.mulVec_single_one, smul_eq_mul, Matrix.col_apply] at h2
  have hS : WeightScalarValue wt (fun τ => (y (InfinitePlace.mk τ) : ℂ)) =
      Complex.exp t ^ (∑ k, wt (AutomorphicRepresentationsGL.coE p) k) * Complex.exp t ^ (∑ k, wt (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE p)) k) := by
    rw [WeightScalarValue, Finset.prod_eq_single p]
    · simp [y, AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding, InfinitePlace.mk_conjugate_eq, Complex.ofReal_exp]
    · intro i _ hi
      have : i.1 ≠ p.1 := fun h => hi (Subtype.ext h)
      simp [y, AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding, InfinitePlace.mk_conjugate_eq, this]
    · simp
  have hw : M.u.w.W (bl p (AutomorphicRepresentationsGL.matrixExpGL 1 t)) b b =
      Complex.exp (-((M.n + 1 : ℕ) * (M.l.ex : ℂ) * t)) * WeightScalarValue wt (fun τ => (y (InfinitePlace.mk τ) : ℂ)) := by
    show (∏ i, (M.u.c i).W (bl p (AutomorphicRepresentationsGL.matrixExpGL 1 t) i) (b i) (b i)) = _
    refine (Finset.prod_eq_single p (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ p) h)).trans ?_
    · rw [bl_apply_of_ne hi, map_one, Matrix.one_apply_eq]
    · rw [bl_apply_self]
      refine (congrFun (congrFun (M.u.cW p (AutomorphicRepresentationsGL.matrixExpGL 1 t)) (b p)) (b p)).trans ?_
      rw [hS, matrixExp_one_eq_scalar]
      have hm : Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (scale₃ (eu t) : GL (Fin (M.n + 1)) ℂ) = scale₃ (eu t) := by
        rw [map_scalar_eq]; congr 1; exact Units.ext (by simp [eu, ← Complex.exp_conj])
      rw [hm, highestWeight_scl_eq_zpow_smul_one (M.l.hw p), highestWeight_scl_eq_zpow_smul_one (M.l.hw' p)]
      have hd : ‖((scale₃ (eu t) : GL (Fin (M.n + 1)) ℂ).val).det‖ ^ (-M.l.ex) = Real.exp (-((M.n + 1 : ℕ) * M.l.ex * t)) := by
        rw [scalar_val₂, Matrix.det_smul, Matrix.det_one, mul_one, norm_pow, eu, Units.val_mk0, Complex.norm_exp,
          Complex.ofReal_re, Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_mul]
        congr 1; ring
      have ea : ∀ τ, ∑ k, M.l.a τ k = ∑ k, wt τ k := fun τ => by
        simp only [ha]
        exact Fintype.sum_equiv (finCongr M.hN.symm) _ _ fun k => rfl
      rw [hd, ea, ea]
      simp [eu, Complex.ofReal_exp]
      exact kron_ent _ _ _ (b p)
  rw [hw, ← mul_assoc] at h2
  have hne : WeightScalarValue wt (fun τ => (y (InfinitePlace.mk τ) : ℂ)) ≠ 0 := by
    rw [hS]; exact mul_ne_zero (zpow_ne_zero _ (Complex.exp_ne_zero _)) (zpow_ne_zero _ (Complex.exp_ne_zero _))
  have h3 := mul_right_cancel₀ hne ((one_mul _).trans h2)
  rw [Complex.exp_neg] at h3
  exact (eq_of_mul_inv_eq_one h3.symm)

theorem differentiableAt_character_block_matrixExp (hE : IsArchimedeanExtension D j σ ρi) (hI : IsStandardIdentification j M ι) (b : ArtinGalois.ArchimedeanStandardDatum.δN M.l) (p : AutomorphicRepresentationsGL.CP D.K)
    (X : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) : DifferentiableAt ℝ (fun t => χ (bl p (AutomorphicRepresentationsGL.matrixExpGL X t))) 0 := by
  obtain ⟨Y, hY, -, -⟩ := curve hI p X
  refine chi_diff hev hχ hE b (fun t => bl p (AutomorphicRepresentationsGL.matrixExpGL X t)) (by simp [AutomorphicRepresentationsGL.Loc.expG_zero]) Y hY
    ((M.u.c p).dW ⟨X, Submodule.mem_top⟩ (b p) (b p)) ?_
  have h := (M.u.c p).hasDerivAtCoefficient ⟨X, Submodule.mem_top⟩ (b p) (b p)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show (∏ i, (M.u.c i).W (bl p (AutomorphicRepresentationsGL.matrixExpGL X t) i) (b i) (b i)) = (M.u.c p).W (AutomorphicRepresentationsGL.matrixExpGL X t) (b p) (b p)
  refine (Finset.prod_eq_single p (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ p) h)).trans ?_
  · rw [bl_apply_of_ne hi, map_one, Matrix.one_apply_eq]
  · rw [bl_apply_self]

set_option maxHeartbeats 800000 in
theorem chi_deriv (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (hI : IsStandardIdentification j M ι)
    (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) (b : ArtinGalois.ArchimedeanStandardDatum.δN M.l) (p : AutomorphicRepresentationsGL.CP D.K)
    (H : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) (hH : Hᴴ = H) :
    HasDerivAt (fun t => χ (bl p (AutomorphicRepresentationsGL.matrixExpGL H t))) ((M.l.ex : ℂ) * H.trace) 0 := by
  let χh : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n →* ℂ :=
    { toFun := χ, map_one' := chi_one hev hχ b, map_mul' := fun g h => chi_mul hev hχ b g h }
  let ψ : (Fin (M.n + 1) → ℂˣ) →* ℂ := (χh.comp (bl p)).comp (dh (M.n + 1))
  have hsw : ∀ a (z : ℂˣ), ψ (Pi.mulSingle a z) = ψ (Pi.mulSingle 0 z) := by
    intro a z
    show χh (bl p (dh _ _)) = χh (bl p (dh _ _))
    rw [← swapMatrix_conj_diagonalUnit_mulSingle 0 a z, map_mul, map_mul, map_mul, map_mul]
    have : χh (bl p (swapPermutationMatrixGL 0 a)) * χh (bl p (swapPermutationMatrixGL 0 a)⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    rw [mul_right_comm, this, one_mul]
  have hprod : ∀ c : Fin (M.n + 1) → ℂˣ, ψ c = ∏ a, ψ (Pi.mulSingle 0 (c a)) := by
    intro c
    conv_lhs => rw [← Finset.univ_prod_mulSingle c, map_prod]
    exact Finset.prod_congr rfl fun a _ => hsw a (c a)
  let F : ℝ → ℂ := fun t => ψ (Pi.mulSingle 0 (eu t))
  have hE0 : ∀ t : ℝ, F t = χ (bl p (AutomorphicRepresentationsGL.matrixExpGL (Matrix.diagonal (Pi.single (0 : Fin (M.n + 1)) (1 : ℂ))) t)) := by
    intro t
    rw [matrixExp_diagonal]
    show χ (bl p (dh _ _)) = χ (bl p (dh _ _))
    congr 3
    funext a
    by_cases h : a = 0
    · subst h; simp
    · simp only [Pi.mulSingle_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]
      exact Units.ext (by simp [eu])
  have hFd : HasDerivAt F (deriv F 0) 0 := by
    refine DifferentiableAt.hasDerivAt ?_
    rw [funext hE0]
    exact differentiableAt_character_block_matrixExp hev hχ hE hI b p _
  have hF0 : F 0 = 1 := by
    rw [hE0, AutomorphicRepresentationsGL.Loc.expG_zero, map_one]; exact chi_one hev hχ b
  have hpow : ∀ t : ℝ, F t ^ (M.n + 1) = Complex.exp ((M.n + 1 : ℕ) * (M.l.ex : ℂ) * t) := by
    intro t
    rw [← chi_scal hev hχ hwt hE hI ha b p t, ← matrixExp_one_eq_scalar, ← Matrix.diagonal_one, matrixExp_diagonal]
    show _ = ψ fun _ => eu ((t : ℂ) * 1)
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one]
  have hd : deriv F 0 = M.l.ex := by
    have h1 := hFd.pow (M.n + 1)
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((M.n + 1 : ℕ) * (M.l.ex : ℂ) * t)) ((M.n + 1 : ℕ) * (M.l.ex : ℂ)) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul ((M.n + 1 : ℕ) * (M.l.ex : ℂ))).cexp
    have h3 := (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => (hpow t).symm)).unique h2
    rw [hF0, one_pow, mul_one] at h3
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)) h3
  obtain ⟨U, d, eH, etr⟩ := herm_diag hH
  have e : ∀ t : ℝ, χ (bl p (AutomorphicRepresentationsGL.matrixExpGL H t)) = ∏ a, F (d a * t) := by
    intro t
    show χh (bl p (AutomorphicRepresentationsGL.matrixExpGL H t)) = _
    rw [eH, AutomorphicRepresentationsGL.Loc.expG_conj, map_mul, map_mul, map_mul, map_mul, mul_right_comm, ← map_mul χh, ← map_mul (bl p),
      mul_inv_cancel, map_one, map_one, one_mul, matrixExp_diagonal]
    show ψ _ = _
    rw [hprod]
    refine Finset.prod_congr rfl fun a _ => ?_
    show _ = ψ (Pi.mulSingle 0 (eu ((d a * t : ℝ) : ℂ)))
    congr 3
    push_cast; ring
  rw [funext e, ← etr]
  have h4 : ∀ a, HasDerivAt (fun t => F (d a * t)) ((d a : ℂ) * M.l.ex) 0 := by
    intro a
    have h5 := HasDerivAt.scomp (x := (0 : ℝ)) (g₁ := F) (g₁' := (M.l.ex : ℂ)) (h := fun t => d a * t) (h' := d a)
      (by simpa [hd] using hFd) (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (d a))
    simpa [Function.comp_def, Complex.real_smul] using h5
  refine (HasDerivAt.fun_finsetProd (u := Finset.univ) fun a _ => h4 a).congr_deriv ?_
  push_cast
  simp [hF0, Finset.mul_sum, mul_comm]

end ArtinGaloisProofs.DeterminantTwistForms
end
