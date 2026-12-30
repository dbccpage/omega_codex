import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.RankOneFunctional

open Filter Complex MeasureTheory Matrix
open scoped Classical Topology ContDiff ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.PeelingRankOne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions RamanujanSelberg
open GeneralLinearForms.Proofs₂.MatrixDerivatives (Sm ex)

variable {𝕜 : Type} [RCLike 𝕜]

theorem det_neg_one_fin_one : (dt (-1 : GL (Fin 1) 𝕜)).val = -1 := by
  show (-1 : Matrix (Fin 1) (Fin 1) 𝕜).det = -1
  simp

theorem character_det_neg_one (ε : ℤ) (s : ℂ) : ch (ε, s) (dt (-1 : GL (Fin 1) 𝕜)) = (-1) ^ ε := by
  unfold ArchimedeanWhittaker.ch md; rw [det_neg_one_fin_one]; simp [cc]

theorem character_mul₅ (x : CharacterEntry) (t u : 𝕜ˣ) : ch x (t * u) = ch x t * ch x u := (((GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.main GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜).2.2.2.1 x).2.2 t u).1

section
variable {f : GL (Fin 1) 𝕜 → ℂ} (hf : Sm f) (α β : ℂ) (h1 : ∀ g, lie (MonoidHom.id _) (single 0 0 1) f g = α * f g)
    (h2 : ∀ g, lie (MonoidHom.id _) (single 0 0 RCLike.I) f g = β * f g) (x : CharacterEntry)
    (hx : ∀ y : 𝕜, I * x.1 * (RCLike.im y : ℝ) + x.2 * dd 𝕜 * (RCLike.re y : ℝ) = α * (RCLike.re y : ℝ) + β * (RCLike.im y : ℝ))
include hf h1 h2

theorem integ (hb : Function.Bijective (cc : 𝕜 → ℂ)) (h0 : f 1 ≠ 0) : cexp (β * (2 * Real.pi)) = 1 := by
  obtain ⟨y, hy⟩ := hb.2 (2 * Real.pi * I)
  have e1 : eY y = 1 := gl_one_ext_det (by
    rw [dt_eY_eq_exp]; apply cc_inj; rw [cc_exp, hy, Complex.exp_two_pi_mul_I]
    rw [show dt (1 : GL (Fin 1) 𝕜) = 1 from map_one _]
    exact (GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜).2.1.symm)
  have r1 : (RCLike.re y : ℝ) = 0 := by have := congrArg Complex.re hy; simpa [cc] using this
  have r2 : (RCLike.im y : ℝ) = 2 * Real.pi := by have := congrArg Complex.im hy; simpa [cc] using this
  have e2 := feY hf α β h1 h2 1 y
  rw [e1, r1, r2, mul_one] at e2
  have e3 : (cexp (β * (2 * Real.pi)) - 1) * f 1 = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]; convert e2.symm using 2; push_cast; ring_nf
  exact sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_right h0)

include hx

theorem key2 (hb : Function.Bijective (cc : 𝕜 → ℂ)) (g : GL (Fin 1) 𝕜) : f g = ch x (dt g) * f 1 := by
  obtain ⟨y, hy⟩ := exists_eq_exp_of_bijective hb (dt g)
  have e : g = 1 * eY y := by rw [one_mul]; exact gl_one_ext_det (by rw [hy, dt_eY_eq_exp])
  rw [e, apply_mul_eq_character_mul hf α β h1 h2 x hx, one_mul]

theorem key1 (him : ∀ x : 𝕜, RCLike.im x = 0) (c : ℂ) (hc : f (-1) = c * f 1) (hx1 : ch x (dt (-1 : GL (Fin 1) 𝕜)) = c) (g : GL (Fin 1) 𝕜) :
    f g = ch x (dt g) * f 1 := by
  obtain ⟨y, hy | hy⟩ := surj1 him (dt g)
  · have e : g = 1 * eY y := by rw [one_mul]; exact gl_one_ext_det (by rw [hy, dt_eY_eq_exp])
    rw [e, apply_mul_eq_character_mul hf α β h1 h2 x hx, one_mul]
  · have hdm : dt (-1 * eY y) = dt (-1 : GL (Fin 1) 𝕜) * dt (eY y) := map_mul _ _ _
    have e : g = -1 * eY y := gl_one_ext_det (by rw [hy, hdm, Units.val_mul, det_neg_one_fin_one, dt_eY_eq_exp]; simp)
    rw [e, apply_mul_eq_character_mul hf α β h1 h2 x hx, hdm, character_mul₅, hx1, hc]; ring

end

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_rc → FunctionalCoefficientsSmooth → DetCharacterShiftsDiagonalOperators → BorelEquivariantFunctionalRankOne := by
  intro _ hrc _ _ 𝕜 _ _ _ μ X _ _ R 𝒱 𝔑 ℓ z p p' kL kR _ hS
  obtain ⟨v₀, hv₀, h0⟩ := hS.ne
  obtain ⟨a, b, hp, hp', -, -⟩ := lie_eigenvalues_rankOne (𝕜 := 𝕜) (hS.ia v₀ hv₀) (hS.ib v₀ hv₀)
  have hL : ∀ v ∈ 𝒱, (∀ g, lie (MonoidHom.id _) (single 0 0 1) (TwistedWhittakerCoefficient R ℓ z v) g = ((dd 𝕜 : ℂ) * (a + b) / 2) * TwistedWhittakerCoefficient R ℓ z v g) ∧
      ∀ g, lie (MonoidHom.id _) (single 0 0 RCLike.I) (TwistedWhittakerCoefficient R ℓ z v) g = (I * (dd 𝕜 : ℂ) * (a - b) / 2) * TwistedWhittakerCoefficient R ℓ z v g := fun v hv => by
    obtain ⟨a', b', q, q', e1, e2⟩ := lie_eigenvalues_rankOne (𝕜 := 𝕜) (hS.ia v hv) (hS.ib v hv)
    have ha : a' = a := Multiset.singleton_inj.1 (q.symm.trans hp)
    have hb : b' = b := Multiset.singleton_inj.1 (q'.symm.trans hp')
    subst ha hb; exact ⟨e1, e2⟩
  have hW1 : ∀ v, TwistedWhittakerCoefficient R ℓ z v 1 = ℓ v := fun v => by unfold TwistedWhittakerCoefficient; simp [mp, md]
  have hm : ∀ (c : ℂ), ∀ v ∈ 𝒱, v + c • R (-1) v ∈ 𝒱 := fun c v hv => 𝒱.add_mem hv (𝒱.smul_mem c (hS.tr v hv (-1)))
  rcases (hrc 𝕜).2.2.2 with ⟨hd, him⟩ | ⟨hd, hbij⟩
  · have hk : ∀ (c : ℂ) (ε : ℤ), c * c = 1 → (-1 : ℂ) ^ ε = c → ∀ v ∈ 𝒱, ∀ g, TwistedWhittakerCoefficient R ℓ z (v + c • R (-1) v) g = ch (ε, (a + b) / 2) (dt g) * ℓ (v + c • R (-1) v) := by
      intro c ε hc hε v hv g
      rw [← hW1]
      refine key1 (hS.ia _ (hm c v hv)).2.1 _ _ (hL _ (hm c v hv)).1 (hL _ (hm c v hv)).2 _ (fun y => ?_) him c ?_ (by rw [character_det_neg_one, hε]) g
      · rw [him y, hd]; simp
      · have e : R (-1) (v + c • R (-1) v) = c • (v + c • R (-1) v) := by
          have h1 : R (-1) (R (-1) v) = v := by
            have : R (-1) * R (-1) = 1 := by rw [← map_mul]; simp
            exact congrArg (fun T : X →L[ℂ] X => T v) this
          rw [map_add, map_smul, h1, smul_add, smul_smul, hc, one_smul, add_comm]
        rw [hW1]; unfold TwistedWhittakerCoefficient; rw [e, map_smul]
        have : mp (-1 : GL (Fin (1 + 0)) 𝕜).val.det z = 1 := by
          have := det_neg_one_fin_one (𝕜 := 𝕜)
          have h2 : (-1 : GL (Fin (1 + 0)) 𝕜).val.det = -1 := this
          rw [h2]; simp [mp, md]
        rw [this]; simp
    by_cases hc : ∃ v ∈ 𝒱, ℓ (v + (1 : ℂ) • R (-1) v) ≠ 0
    · exact fin hS 1 _ hc (hk 1 0 (by norm_num) (by norm_num))
    · push Not at hc
      refine fin hS (-1) _ ⟨v₀, hv₀, ?_⟩ (hk (-1) 1 (by norm_num) (by norm_num))
      have := hc v₀ hv₀
      rw [map_add, map_smul] at this ⊢
      intro h
      apply h0
      have h3 : (2 : ℂ) * ℓ v₀ = 0 := by linear_combination this + h
      simpa using h3
  · have hi := integ (hS.ia _ hv₀).2.1 _ _ (hL _ hv₀).1 (hL _ hv₀).2 hbij (by rw [hW1]; exact h0)
    obtain ⟨m, hm'⟩ := Complex.exp_eq_one_iff.1 hi
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hab : a - b = m := by
      rw [hd] at hm'
      have : (2 * Real.pi * I : ℂ) * ((a - b) - m) = 0 := by push_cast at hm'; linear_combination hm'
      have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
    refine fin hS 0 (m, (a + b) / 2) ⟨v₀, hv₀, by simpa using h0⟩ fun v hv g => ?_
    have ev : v + (0 : ℂ) • R (-1) v = v := by simp
    rw [ev, ← hW1]
    refine key2 (hS.ia _ hv).2.1 _ _ (hL _ hv).1 (hL _ hv).2 _ (fun y => ?_) hbij g
    rw [hd, hab]; push_cast; ring

end GeneralLinearForms.Proofs₂.PeelingRankOne
