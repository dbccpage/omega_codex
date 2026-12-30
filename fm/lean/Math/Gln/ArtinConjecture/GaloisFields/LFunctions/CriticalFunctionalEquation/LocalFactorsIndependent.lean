import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.StandardCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LocalDuality
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology WithZero
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CriticalFormFunctionalEquation₂
open LocalCorrespondence LocalCorrespondence.LF Matrix
variable {K : Type} [Field K] [NumberField K]

theorem stdPsi_ne {w : RamanujanSelberg.Pl K} {ψ : AddChar (LocalCorrespondence.lf w).K Circle} (h : ArtinSoluble.Z.IsStdPsi w ψ) : ψ ≠ 1 := by
  intro h1
  let b := NumberField.integralBasis K
  let b' := (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) b
  let M : WithZero (Multiplicative ℤ) := Finset.univ.sup' Finset.univ_nonempty fun i => w.valuation K (b' i)
  have bound : ∀ a : K, (∀ u : RamanujanSelberg.Pl K, u ≠ w → u.valuation K a ≤ 1) → w.valuation K a ≤ M := by
    intro a ha
    rw [← b'.sum_repr a]
    refine Valuation.map_sum_le _ fun i _ => ?_
    have hi : ∃ r : 𝓞 K, b i = algebraMap _ K r := ⟨RingOfIntegers.basis K i, integralBasis_apply K i⟩
    obtain ⟨r, hr⟩ := hi
    have hab : ∀ u : RamanujanSelberg.Pl K, u ≠ w → u.valuation K (a * b i) ≤ 1 := fun u hu => by
      rw [map_mul, hr]; exact mul_le_one' (ha u hu) (u.valuation_le_one r)
    have he := h.2 _ hab
    rw [h1, AddChar.one_apply] at he
    obtain ⟨N, hN⟩ : ∃ N : ℤ, Algebra.trace ℚ K (a * b i) = (N : ℚ) := by
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 he.symm
      refine ⟨-m, ?_⟩
      have : ((Algebra.trace ℚ K (a * b i) : ℚ) : ℝ) = ((-m : ℤ) : ℝ) := by
        push_cast
        refine mul_left_cancel₀ (a := -2 * Real.pi) (by simp [Real.pi_ne_zero]) ?_
        rw [hm]; ring
      exact_mod_cast this
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, hN, Rat.smul_def, Rat.cast_intCast, map_mul]
    refine le_trans (mul_le_of_le_one_left' ?_) (Finset.le_sup' (fun i => w.valuation K (b' i)) (Finset.mem_univ i))
    simpa using w.valuation_le_one (K := K) (N : 𝓞 K)
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  obtain ⟨m, hm⟩ : ∃ m : ℕ, M < exp (m : ℤ) := by
    rcases eq_or_ne M 0 with e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨(log M).toNat + 1, (exp_log e).ge.trans_lt (exp_lt_exp.2 (by push_cast; omega))⟩
  have hp : w.valuation K (π⁻¹ ^ m) = exp (m : ℤ) := by rw [map_pow, map_inv₀, hπ, ← WithZero.exp_neg, ← WithZero.exp_nsmul]; simp
  obtain ⟨c, h1', -, h3⟩ := exists_approx w ∅ (π⁻¹ ^ m) 0
  have hc : w.valuation K c = exp (m : ℤ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have hc' := bound 1 fun u _ => by simp
      exact absurd ((map_one (w.valuation K)).ge.trans hc' |>.trans_lt hm) (by simp)
    · rw [show c = π⁻¹ ^ m + (c - π⁻¹ ^ m) by ring, Valuation.map_add_eq_of_lt_left, hp]
      rw [hp]; exact h3.trans_lt (exp_lt_exp.2 (by simpa using hm0))
  exact (lt_irrefl _) ((hc.ge.trans (bound c h1')).trans_lt hm)

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem detOn_congr (A B : Mat n) (S : Submodule ℂ (Fin n → ℂ)) (h : ∀ a ∈ S, A.mulVecLin a = B.mulVecLin a) :
    detOn A S = detOn B S := by
  unfold detOn
  by_cases hA : ∀ a ∈ S, A.mulVecLin a ∈ S
  · have hB : ∀ a ∈ S, B.mulVecLin a ∈ S := fun a ha => h a ha ▸ hA a ha
    rw [dif_pos hA, dif_pos hB]
    exact congrArg LinearMap.det (LinearMap.ext fun a => Subtype.ext (h a.1 a.2))
  · rw [dif_neg hA, dif_neg fun hB => hA fun a ha => (h a ha).symm ▸ hB a ha]

theorem frob_inv (V : WD x n) {Φ Φ' : x.W} (h : deg Φ = -1) (h' : deg Φ' = -1) (a : Fin n → ℂ) (ha : a ∈ V.inv) :
    V.ρ Φ *ᵥ a = V.ρ Φ' *ᵥ a := by
  have hd : deg (Φ'⁻¹ * Φ) = 0 := by rw [ArtinGaloisProofs.e_l1c.deg_mul, ArtinGaloisProofs.e_l1c.deg_inv, h, h']; rfl
  simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at ha
  conv_lhs => rw [show Φ = Φ' * (Φ'⁻¹ * Φ) by group, map_mul, ← Matrix.mulVec_mulVec, ha _ hd]

theorem Linv_eq_of_deg_eq_neg_one (V : WD x n) {Φ Φ' : x.W} (h : deg Φ = -1) (h' : deg Φ' = -1) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ' s :=
  detOn_congr _ _ _ fun a ha => by
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, frob_inv V h h' a ha.1]

theorem eps_phi (ε : EpsilonFactorFunction) (V : WD x n) (ψ : AddChar x.K Circle) {Φ Φ' : x.W} (h : deg Φ = -1) (h' : deg Φ' = -1)
    (s : ℂ) : V.eps ε Φ ψ s = V.eps ε Φ' ψ s := by
  simp only [WD.eps]
  congr 2 <;> refine detOn_congr _ _ _ fun a ha => ?_
  · simp only [Matrix.mulVecLin_apply, Matrix.smul_mulVec, frob_inv V h h' a ha]
  · simp only [Matrix.mulVecLin_apply, Matrix.smul_mulVec, frob_inv V h h' a ha.1]

theorem iso_symm {V U : WD x n} (h : V.Iso U) : U.Iso V := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨X⁻¹, ?_, fun w => ?_⟩
  · have e := congrArg (fun M => (X⁻¹).val * M * (X⁻¹).val) hN
    simp only [mul_assoc, Units.mul_inv, Units.inv_mul_cancel_left, mul_one] at e
    exact e.symm
  · have e := congrArg (fun M => (X⁻¹).val * M * (X⁻¹).val) (hρ w)
    simp only [mul_assoc, Units.mul_inv, Units.inv_mul_cancel_left, mul_one] at e
    exact e.symm

theorem iso_refl (V : WD x n) : V.Iso V := ⟨1, by simp, fun w => by simp⟩

theorem iso_trans {U V W : WD x n} (h : U.Iso V) (g : V.Iso W) : U.Iso W := by
  obtain ⟨X, hN, hρ⟩ := h
  obtain ⟨Y, gN, gρ⟩ := g
  exact ⟨Y * X, by rw [Units.val_mul, ← mul_assoc, gN, mul_assoc, hN, mul_assoc],
    fun w => by rw [Units.val_mul, ← mul_assoc, gρ, mul_assoc, hρ, mul_assoc]⟩

theorem inverse_LFactor_eq_of_iso_of_deg {V U : WD x n} (hi : V.Iso U) {Φ Φ' : x.W} (h : deg Φ = -1) (h' : deg Φ' = -1) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = U.WeilDeligneLFactorInv Φ' s := ((ArtinGaloisProofs.LEpsilonFactorComparison₂.iso_facts hi Φ).1 s).trans (Linv_eq_of_deg_eq_neg_one U h h' s)

theorem eps_uniq (hL : LocalCorrespondence.LLC) {a a' : ArtinMapFamily} {ε ε' : EpsilonFactorFunction} {r r' : Rec} (h : IsLocalLanglandsData a ε r) (h' : IsLocalLanglandsData a' ε' r')
    (D : Ms x) (V : WD x n) (Φ : x.W) (s : ℂ) : V.eps ε' Φ D.ψ s = V.eps ε Φ D.ψ s := by
  obtain ⟨-, -, -, ha, he, -, -⟩ := hL
  obtain rfl := ha a a' h.1 h'.1
  simp only [WD.eps, ← ArtinGaloisProofs.e_l1c.tw_tr V s, he a ε' ε h.1 h'.2.1 h.2.1]

theorem eps_std (hL : LocalCorrespondence.LLC) {a a' : ArtinMapFamily} {ε ε' : EpsilonFactorFunction} {r r' : Rec} (h : IsLocalLanglandsData a ε r) (h' : IsLocalLanglandsData a' ε' r')
    {w : RamanujanSelberg.Pl K} {V U : WD (LocalCorrespondence.lf w) n} (hi : V.Iso U) {Φ Φ' : (LocalCorrespondence.lf w).W} (hΦ : deg Φ = -1) (hΦ' : deg Φ' = -1)
    {ψ ψ' : AddChar (LocalCorrespondence.lf w).K Circle} (hψ : ArtinSoluble.Z.IsStdPsi w ψ) (hψ' : ArtinSoluble.Z.IsStdPsi w ψ') (s : ℂ) :
    V.eps ε' Φ ψ s = U.eps ε Φ' ψ' s := by
  obtain rfl := stdPsi_unique hψ hψ'
  obtain ⟨D, hD⟩ := (hL.2.1.1 (LocalCorrespondence.lf w)).2.1 ψ hψ.1 (stdPsi_ne hψ)
  rw [← hD, (ArtinGaloisProofs.LEpsilonFactorComparison₂.iso_facts hi Φ).2, eps_uniq hL h h', eps_phi ε U D.ψ hΦ hΦ']

theorem dual_unique (hG : WeilDeligneDictionary.Operations) {V U U' : WD x n} (h : V.IsDual U) (h' : V.IsDual U') : U.Iso U' := by
  obtain ⟨U₀, h0⟩ := (hG x).2.2.2.1 n V
  exact iso_trans (iso_symm ((h0 U).1 h)) ((h0 U').1 h')

end ArtinGaloisProofs.CriticalFormFunctionalEquation₂
