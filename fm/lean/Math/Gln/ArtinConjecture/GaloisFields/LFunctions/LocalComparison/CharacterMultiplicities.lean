import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.RamifiedTwists
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Module
open ArtinGalois.LocalGlobalCompatibilityInputs (TwBy CondLe DeligneHenniartStability)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e22
variable {x : LF} {n : ℕ}

theorem isOpen_inv {ν : x.W →* ℂˣ} (h : IsOpen {w | ν w = 1}) : IsOpen {w | ν⁻¹ w = 1} := by
  simpa using h

theorem const_one {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hP : ArtinGalois.DeligneLocalConstants.Loc) (hSt : DeligneHenniartStability) (hL : IsLocalLanglandsData a ε r) (D : Ms x)
    (V W : WD x n) (hdet : ∀ w, (V.ρ w).det = (W.ρ w).det) {Φ : x.W} (hΦ : deg Φ = -1) {c : ℂ}
    (h : ∀ (χ : x.Kˣ →* ℂˣ) (U U' : WD x n) (T T' : WD x n), Continuous χ → TwBy a V χ U → U.IsDual U' →
      TwBy a W χ T → T.IsDual T' → ∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * T'.WeilDeligneLFactorInv Φ (1 - s) =
        c * (T.eps ε Φ D.ψ s * T.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s))) : c = 1 := by
  obtain ⟨V', hV⟩ := (Fin1.parameterFacts_holds LocalCorrespondence.dic).dual x n V
  obtain ⟨W', hW⟩ := (Fin1.parameterFacts_holds LocalCorrespondence.dic).dual x n W
  obtain ⟨c1, h1⟩ := condLe hP hL D V
  obtain ⟨c2, h2⟩ := condLe hP hL D W
  obtain ⟨c3, h3⟩ := condLe hP hL D V'
  obtain ⟨c4, h4⟩ := condLe hP hL D W'
  let C := c1 + c2 + c3 + c4
  obtain ⟨M, hM⟩ := hSt a ε r hL x D n C
  obtain ⟨χ, hχ, u, hu, hu1⟩ := exRam x M
  have hχ' : Continuous χ⁻¹ := Continuous.inv hχ
  have o := open_ker hL x χ hχ
  have o' := open_ker hL x χ⁻¹ hχ'
  let U := tw V (χ.comp (a x)) o
  let T := tw W (χ.comp (a x)) o
  let U' := tw V' (χ⁻¹.comp (a x)) o'
  let T' := tw W' (χ⁻¹.comp (a x)) o'
  have hd : ∀ w, (V'.ρ w).det = (W'.ρ w).det := fun w => by
    have e1 := dual_det hV w
    have e2 := dual_det hW w
    rw [hdet w] at e1
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e1) (e1.trans e2.symm)
  have dU : U.IsDual U' := tw_dual hV _ _ o o' (fun w => by simp)
  have dT : T.IsDual T' := tw_dual hW _ _ o o' (fun w => by simp)
  have s1 := hM V W U T χ Φ (h1 C (by omega)) (h2 C (by omega)) hdet hχ ⟨u, hu, hu1⟩ (tw_by o) (tw_by o) hΦ 0
  have s2 := hM V' W' U' T' χ⁻¹ Φ (h3 C (by omega)) (h4 C (by omega)) hd hχ' ⟨u, hu, by simpa using hu1⟩
    (tw_by o') (tw_by o') hΦ (1 - 0)
  have e := h χ U U' T T' hχ (tw_by o) dU (tw_by o) dT 0
  rw [s1.1, s1.2.1, s2.1, s2.2.1, s1.2.2] at e
  simp only [mul_one] at e
  obtain ⟨b, f, hb, hf⟩ := eps_exp hP hL D T
  have hne : T.eps ε Φ D.ψ 0 ≠ 0 := by
    rw [hf Φ hΦ]; exact mul_ne_zero hb (q_pow x _)
  exact mul_right_cancel₀ hne (by rw [one_mul]; exact e.symm)

def nrmHom (x : LF) (z : ℂ) : x.W →* ℂˣ where
  toFun w := Units.mk0 (nrm z w) (LocalFieldBasicFacts.nrm_ne z w)
  map_one' := by apply Units.ext; simp [nrm, deg]
  map_mul' w w' := by apply Units.ext; simp [LocalFieldBasicFacts.nrm_mul]

theorem open_nrm (x : LF) (z : ℂ) : IsOpen {w : x.W | nrmHom x z w = 1} := by
  have e : {w : x.W | nrmHom x z w = 1} = (fun w : x.W => w.1.2) ⁻¹' {d | (x.q : ℂ) ^ ((d.toAdd : ℂ) * z) = 1} := by
    ext w; simp [nrmHom, nrm, deg, Units.ext_iff]
  rw [e]
  exact (isOpen_discrete _).preimage (continuous_snd.comp continuous_subtype_val)

theorem mult_eq {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hP : ArtinGalois.DeligneLocalConstants.Loc) (hL : IsLocalLanglandsData a ε r) (D : Ms x)
    (V W : WD x n) {Φ : x.W} (hΦ : deg Φ = -1)
    (h : ∀ (χ : x.Kˣ →* ℂˣ) (U U' : WD x n) (T T' : WD x n), Continuous χ → TwBy a V χ U → U.IsDual U' →
      TwBy a W χ T → T.IsDual T' → ∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * T'.WeilDeligneLFactorInv Φ (1 - s) =
        T.eps ε Φ D.ψ s * T.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s))
    (μ : x.W →* ℂˣ) (hμ : IsOpen {w | μ w = 1}) : ArtinGalois.Par.mult V μ = ArtinGalois.Par.mult W μ := by
  let ν : ℤ → x.W → ℂ := fun k w => (μ w : ℂ) * nrm (k : ℂ) w
  have step : ∀ k : ℤ, mu V (ν k) + mu W (ν (k + 1)) = mu W (ν k) + mu V (ν (k + 1)) := by
    intro k
    let μk : x.W →* ℂˣ := (μ * nrmHom x (k : ℂ))⁻¹
    have ho : IsOpen {w | μk w = 1} := by
      refine Subgroup.isOpen_mono (H₁ := μ.ker ⊓ (nrmHom x (k : ℂ)).ker) (H₂ := μk.ker) ?_ (hμ.inter (open_nrm x _))
      rintro w ⟨h1, h2⟩
      show (μ w * nrmHom x (k : ℂ) w)⁻¹ = 1
      rw [show μ w = 1 from h1, show nrmHom x (k : ℂ) w = 1 from h2]
      simp
    obtain ⟨χ, hχ, hχa⟩ := exChar hL x μk ho
    have o := open_ker hL x χ hχ
    let U := tw V (χ.comp (a x)) o
    let T := tw W (χ.comp (a x)) o
    obtain ⟨U', hU⟩ := (Fin1.parameterFacts_holds LocalCorrespondence.dic).dual x n U
    obtain ⟨T', hT⟩ := (Fin1.parameterFacts_holds LocalCorrespondence.dic).dual x n T
    obtain ⟨b, f, hb, hf⟩ := eps_exp hP hL D U
    obtain ⟨b', f', hb', hf'⟩ := eps_exp hP hL D T
    have e := mu_id hU hT hΦ b b' hb hb' f f' (fun s => by
      rw [← hf Φ hΦ, ← hf' Φ hΦ]
      exact h χ U U' T T' hχ (tw_by o) hU (tw_by o) hT s)
    have m : ∀ (V : WD x n) (z : ℂ), mu (tw V (χ.comp (a x)) o) (nrm z) = mu V (fun w => (μ w : ℂ) * nrm ((k : ℂ) + z) w) := by
      intro V z
      suffices he : E (tw V (χ.comp (a x)) o).ρ (nrm z) = E V.ρ (fun w => (μ w : ℂ) * nrm ((k : ℂ) + z) w) by
        unfold mu; rw [he]
      ext v
      rw [mem_E, mem_E]
      refine forall_congr' fun w => ?_
      show ((χ (a x w) : ℂ) • V.ρ w) *ᵥ v = _ ↔ _
      rw [hχa, Matrix.smul_mulVec, ← nrm_add, ← mul_assoc, mul_smul]
      exact inv_smul_eq_iff (g := μ w * nrmHom x (k : ℂ) w)
    simp only [U, T, m, add_zero] at e
    simp only [ν, Int.cast_add, Int.cast_one]
    exact e
  have hq1 : (1 : ℝ) < x.q := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm x.v : 1 < x.q)
  have fin : ∀ U : WD x n, {k : ℤ | mu U (ν k) ≠ 0}.Finite := fun U => by
    have hi : Function.Injective (fun k : ℤ => ν k Φ) := fun k l e => by
      have e' := congrArg norm (mul_left_cancel₀ (Units.ne_zero (μ Φ)) e)
      simp only [nrm, hΦ] at e'
      rw [← Int.cast_mul, ← Int.cast_mul, Complex.cpow_intCast, Complex.cpow_intCast, norm_zpow, norm_zpow,
        Complex.norm_natCast] at e'
      have := (zpow_right_injective₀ (by linarith) (ne_of_gt hq1)) e'
      omega
    refine Set.Finite.of_finite_image ((Module.End.finite_hasEigenvalue (U.ρ Φ).mulVecLin).subset ?_) hi.injOn
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun e => hk (by unfold mu; rw [show E U.ρ (ν k) = ⊥ from e]; simp) : E U.ρ (ν k) ≠ ⊥)
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (mem_E.1 hv Φ), hv0⟩
  obtain ⟨k₀, hk₀⟩ := (((fin V).union (fin W)).infinite_compl).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hk₀
  have all : ∀ k, mu V (ν k) = mu W (ν k) := fun k => by
    induction k using Int.inductionOn' (b := k₀) with
    | zero => rw [hk₀.1, hk₀.2]
    | succ k _ ih => have := step k; omega
    | pred k _ ih => have := step (k - 1); rw [sub_add_cancel] at this; omega
  have e0 : ν 0 = fun w => (μ w : ℂ) := by funext w; simp [ν, nrm]
  have := all 0
  rw [e0] at this
  exact this

end ArtinGaloisProofs.e_e22
end
