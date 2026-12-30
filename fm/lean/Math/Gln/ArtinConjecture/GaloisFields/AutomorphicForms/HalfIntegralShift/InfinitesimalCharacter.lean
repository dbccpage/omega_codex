import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.TwistedWeight
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction

theorem phase_eq_circle_exp_im (z : ℂ) (hz : ℂˣ) (h : (hz : ℂ) = Complex.exp z) : ph hz = Circle.exp z.im := by
  refine Circle.ext ?_
  rw [complexPhase_val, h, Circle.coe_exp, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
  congr 1
  linear_combination -(Complex.re_add_im z)

theorem phase_conj_eq_inv (z : ℂˣ) : ph (Units.map (starRingEnd ℂ).toMonoidHom z) = (ph z)⁻¹ := by
  refine Circle.ext ?_
  rw [Circle.coe_inv_eq_conj, complexPhase_val, complexPhase_val, map_div₀, Complex.conj_ofReal]
  show starRingEnd ℂ (z : ℂ) / (‖starRingEnd ℂ (z : ℂ)‖ : ℝ) = _
  rw [Complex.norm_conj]

section cap
variable {H : Type} [Group H] {n : ℕ} {j : GL (Fin n) ℂ →* H} {ψ : H →* ℂ} {k : ℤ}

theorem sa_of_char (hψ : ∀ h, ψ (j h) = ((ph (GeneralLinearGroup.det h) ^ k : Circle) : ℂ)) :
    AutomorphicRepresentationsGL.SmoothG fun h : GL (Fin n) ℂ => ψ (j h) := by
  refine ⟨fun x => ((Matrix.of x).det / (‖(Matrix.of x).det‖ : ℝ)) ^ k, ?_, fun g => ?_⟩
  · intro x hx
    have h0 : (Matrix.of x).det ≠ 0 := hx
    have hd : ContDiffAt ℝ ∞ (fun y : Fin n → Fin n → ℂ => (Matrix.of y).det) x := AutomorphicRepresentationsGL.Loc.contDiff_det_matrixOf.contDiffAt
    have hq : ContDiffAt ℝ ∞ (fun y : Fin n → Fin n → ℂ => (Matrix.of y).det / (‖(Matrix.of y).det‖ : ℝ)) x := by
      simp only [div_eq_mul_inv]
      exact hd.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (hd.norm ℝ h0)).inv (by simpa using h0))
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simp only [zpow_natCast]
      exact hq.pow m
    · simp only [_root_.zpow_neg, zpow_natCast]
      exact (hq.pow m).inv (pow_ne_zero _ (div_ne_zero h0 (by simpa using h0)))
  · show ψ (j g) = _
    rw [hψ, Circle.coe_zpow, complexPhase_val]
    rfl

theorem sa_mul (hψ : ∀ h, ψ (j h) = ((ph (GeneralLinearGroup.det h) ^ k : Circle) : ℂ)) {φ : H → ℂ}
    (h : RamanujanSelberg.SmoothAt j φ) : RamanujanSelberg.SmoothAt j fun g => φ g * ψ g := fun g => by
  have := AutomorphicRepresentationsGL.Loc.smoothG_mul (show AutomorphicRepresentationsGL.SmoothG fun x => φ (g * j x) from h g) (AutomorphicRepresentationsGL.Loc.smoothG_smul (ψ g) (sa_of_char hψ))
  obtain ⟨F, h1, h2⟩ := this
  refine ⟨F, h1, fun x => ?_⟩
  show φ (g * j x) * ψ (g * j x) = F x.val
  rw [map_mul]; exact h2 x

theorem sa_lie' {φ : H → ℂ} (h : RamanujanSelberg.SmoothAt j φ) (X : Matrix (Fin n) (Fin n) ℂ) : RamanujanSelberg.SmoothAt j (RamanujanSelberg.lie j X φ) := fun g => by
  obtain ⟨F, h1, h2⟩ := AutomorphicRepresentationsGL.Loc.smoothG_lieDerivative (show AutomorphicRepresentationsGL.SmoothG fun x => φ (g * j x) from h g) X
  refine ⟨F, h1, fun x => ?_⟩
  refine Eq.trans ?_ (h2 x)
  show deriv (fun t : ℝ => φ (g * j x * j _)) 0 = deriv (fun t : ℝ => φ (g * j (x * _))) 0
  simp only [map_mul, mul_assoc]
  rfl

theorem sa_add' {φ φ' : H → ℂ} (h : RamanujanSelberg.SmoothAt j φ) (h' : RamanujanSelberg.SmoothAt j φ') : RamanujanSelberg.SmoothAt j fun g => φ g + φ' g :=
  fun g => AutomorphicRepresentationsGL.Loc.smoothG_add₂ (show AutomorphicRepresentationsGL.SmoothG fun x => φ (g * j x) from h g) (show AutomorphicRepresentationsGL.SmoothG fun x => φ' (g * j x) from h' g)

theorem sa_smul' {φ : H → ℂ} (h : RamanujanSelberg.SmoothAt j φ) (c : ℂ) : RamanujanSelberg.SmoothAt j fun g => c * φ g :=
  fun g => AutomorphicRepresentationsGL.Loc.smoothG_smul c (show AutomorphicRepresentationsGL.SmoothG fun x => φ (g * j x) from h g)

theorem det_exp_single (a b : Fin n) (z : ℂ) (t : ℝ) :
    (AutomorphicRepresentationsGL.matrixExpGL (Matrix.single a b z) t).val.det = if a = b then Complex.exp ((t : ℂ) * z) else 1 := by
  rw [AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s]
  split_ifs with h
  · subst h
    have e : (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.single a a (NormedSpace.exp ((t : ℂ) * z) - 1) =
        Matrix.diagonal (Function.update (fun _ => 1) a (NormedSpace.exp ((t : ℂ) * z))) := by
      ext x y
      by_cases e : x = y
      · subst e
        by_cases e' : x = a
        · subst e'; simp
        · simp [Ne.symm e', Function.update_of_ne e']
      · rw [Matrix.add_apply, Matrix.one_apply_ne e, Matrix.single_apply_of_ne _ _ _ _ _ (fun h => e (h.1.symm.trans h.2)),
          Matrix.diagonal_apply_ne _ e, add_zero]
    refine (congrArg Matrix.det e).trans ?_
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ a)]
    simp [Complex.exp_eq_exp_ℂ]
  · exact Matrix.det_transvection_of_ne a b h _

theorem lie_char (hψ : ∀ h, ψ (j h) = ((ph (GeneralLinearGroup.det h) ^ k : Circle) : ℂ)) (a b : Fin n) (z : ℂ)
    {φ : H → ℂ} (h : RamanujanSelberg.SmoothAt j φ) (g : H) :
    RamanujanSelberg.lie j (Matrix.single a b z) (fun x => φ x * ψ x) g =
      ψ g * (RamanujanSelberg.lie j (Matrix.single a b z) φ g + φ g * (if a = b then Complex.I * k * z.im else 0)) := by
  set γ := AutomorphicRepresentationsGL.matrixExpGL (Matrix.single a b z)
  have h1 : HasDerivAt (fun t : ℝ => φ (g * j (γ t))) (RamanujanSelberg.lie j (Matrix.single a b z) φ g) 0 := by
    have := AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG (show AutomorphicRepresentationsGL.SmoothG fun x => φ (g * j x) from h g) (Matrix.single a b z) 1
    simp only [one_mul] at this
    convert this using 1
    exact this.deriv.symm ▸ rfl
  have hval : ∀ t : ℝ, ψ (j (γ t)) = Complex.exp ((t : ℂ) * (if a = b then Complex.I * k * z.im else 0)) := fun t => by
    rw [hψ, Circle.coe_zpow]
    split_ifs with e
    · rw [phase_eq_circle_exp_im ((t : ℂ) * z) _ (by
        rw [GeneralLinearGroup.val_det_apply]; exact (det_exp_single a b z t).trans (if_pos e)),
        Circle.coe_exp, ← Complex.exp_int_mul]
      congr 1
      simp
      ring
    · rw [show GeneralLinearGroup.det (γ t) = 1 from Units.ext (by
        rw [GeneralLinearGroup.val_det_apply]; exact (det_exp_single a b z t).trans (if_neg e)), map_one]
      simp
  have h2 : HasDerivAt (fun t : ℝ => ψ (g * j (γ t))) (ψ g * (if a = b then Complex.I * k * z.im else 0)) 0 := by
    simp only [map_mul, hval]
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (if a = b then Complex.I * k * z.im else 0)).cexp.const_mul (ψ g)
    simpa using this
  refine (h1.mul h2).deriv.trans ?_
  have e0 : γ 0 = 1 := AutomorphicRepresentationsGL.Loc.expG_zero _
  simp only [e0, map_one, mul_one]
  ring

theorem dE_mul_character (hψ : ∀ h, ψ (j h) = ((ph (GeneralLinearGroup.det h) ^ k : Circle) : ℂ)) (a b : Fin n)
    {φ : H → ℂ} (h : RamanujanSelberg.SmoothAt j φ) (g : H) :
    RamanujanSelberg.elementaryLieDerivative j a b (fun x => φ x * ψ x) g = ψ g * (RamanujanSelberg.elementaryLieDerivative j a b φ g + φ g * (if a = b then (k : ℂ) / 2 else 0)) := by
  unfold RamanujanSelberg.elementaryLieDerivative
  rw [lie_char hψ a b 1 h, lie_char hψ a b _ h, Complex.finrank_real_complex]
  split_ifs
  · simp [RCLike.I_to_complex]
    ring_nf
    rw [Complex.I_sq]; ring
  · ring

theorem smoothAt_elementaryDerivative₂ {φ : H → ℂ} (h : RamanujanSelberg.SmoothAt j φ) (a b : Fin n) : RamanujanSelberg.SmoothAt j (RamanujanSelberg.elementaryLieDerivative j a b φ) := by
  have e : RamanujanSelberg.elementaryLieDerivative j a b φ = fun g => ((Module.finrank ℝ ℂ : ℂ))⁻¹ * (RamanujanSelberg.lie j (Matrix.single a b 1) φ g +
      (-Complex.I) * RamanujanSelberg.lie j (Matrix.single a b RCLike.I) φ g) := funext fun g => by
    unfold RamanujanSelberg.elementaryLieDerivative
    ring
  rw [e]
  exact sa_smul' (sa_add' (sa_lie' h _) (sa_smul' (sa_lie' h _) _)) _

theorem fold_char (hψ : ∀ h, ψ (j h) = ((ph (GeneralLinearGroup.det h) ^ k : Circle) : ℂ)) (σ : Equiv.Perm (Fin n))
    (u : ℂ) {φ : H → ℂ} (h : RamanujanSelberg.SmoothAt j φ) (L : List (Fin n)) :
    RamanujanSelberg.SmoothAt j (L.foldr (fun b f x => RamanujanSelberg.elementaryLieDerivative j (σ b) b f x +
      if σ b = b then ((u + k / 2) + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) φ) ∧
    L.foldr (fun b f x => RamanujanSelberg.elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0)
      (fun x => φ x * ψ x) = fun x => L.foldr (fun b f x => RamanujanSelberg.elementaryLieDerivative j (σ b) b f x +
        if σ b = b then ((u + k / 2) + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) φ x * ψ x := by
  induction L with
  | nil => exact ⟨h, rfl⟩
  | cons b L ih =>
    simp only [List.foldr_cons]
    refine ⟨sa_add' (smoothAt_elementaryDerivative₂ ih.1 _ _) ?_, funext fun x => ?_⟩
    · by_cases e : σ b = b
      · simp only [if_pos e]; exact sa_smul' ih.1 _
      · simp only [if_neg e]; exact fun g => AutomorphicRepresentationsGL.Loc.smoothG_const 0
    · rw [ih.2, dE_mul_character hψ _ _ ih.1]
      split_ifs <;> ring

theorem infAt_char (hψ : ∀ h, ψ (j h) = ((ph (GeneralLinearGroup.det h) ^ k : Circle) : ℂ)) {φ : H → ℂ}
    {l : Multiset ℂ} (h : RamanujanSelberg.InfAt j φ l) : RamanujanSelberg.InfAt j (fun x => φ x * ψ x) (l.map (· + (k : ℂ) / 2)) := by
  refine ⟨by rw [Multiset.card_map]; exact h.1, sa_mul hψ h.2.1, fun u g => ?_⟩
  have e : RamanujanSelberg.capelli j u (fun x => φ x * ψ x) g = RamanujanSelberg.capelli j (u + k / 2) φ g * ψ g := by
    unfold RamanujanSelberg.capelli
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [(fold_char hψ σ u h.2.1 _).2]
    ring
  rw [e, h.2.2, Multiset.map_map, mul_assoc]
  congr 2
  exact Multiset.map_congr rfl fun x _ => by simp; ring

end cap

end ArtinGaloisProofs.HalfIntegralShiftReduction
