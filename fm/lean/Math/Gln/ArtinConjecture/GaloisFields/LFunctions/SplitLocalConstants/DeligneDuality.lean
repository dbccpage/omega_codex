import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.TateDuality
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm

open scoped NumberField Classical Topology WithZeroTopology Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory MeasureTheory
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality
open WeilDeligneTheory.E

def dn (x : Pt) (θ : G → ℂ) : G → ℂ := fun g => θ g⁻¹ * nrm x.k x.P 1 g

theorem dn_cls {x : Pt} {n : ℕ} {θ : G → ℂ} (h : IsCh x.k x.P n θ) : IsCh x.k x.P n (dn x θ) := by
  obtain ⟨ρ, h1, h2⟩ := h
  have e : IsCh x.k x.P n (fun g => θ g⁻¹) := ⟨dualMatrixRep₅ ρ, h1.dual, by rw [character_dualMatrixRep, h2]⟩
  exact ((isWeilCharacter_iff.1 e).tw weil (z := (1 : ℂ)) False.elim).isWeilCharacter₂

theorem character_apply_one₄ {x : Pt} {n : ℕ} {θ : G → ℂ} (h : IsCh x.k x.P n θ) : θ 1 = n := (isWeilCharacter_iff.1 h).one

def cst (x : Pt) (ψ : AddChar x.K Circle) (dx : Measure x.K) : ℂ :=
  (x.q : ℂ) ^ nPsi x ψ * ((dx.real x.O : ℝ) : ℂ) ^ 2

theorem cst_ne (x : Pt) (ψ : AddChar x.K Circle) (dx : Measure x.K) [dx.IsAddHaarMeasure] : cst x ψ dx ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (ClassFieldsTheory.H.q_ne x)) (pow_ne_zero _ ClassFieldsTheory.H.vol_ne)

def eD : EpsFun := fun x ψ dx θ => cst x ψ dx ^ θ 1 / deligneEpsilon x ψ⁻¹ dx (dn x θ)

theorem isEps_eD₂ (hD : DeligneEpsilonExistsUnique₂) (hR : T.Rec) (hT : T.TrGood) : IsEps eD where
  ne x ψ dx n θ g m h := by
    have := m
    refine div_ne_zero ?_ (e_ne hD (psiInv g) m ⟨n, dn_cls h⟩)
    rw [character_apply_one₄ h, Complex.cpow_natCast]
    exact pow_ne_zero _ (cst_ne x ψ dx)
  iso x P' hP' ho' ψ dx n θ s hs hP g m h := by
    let x' : Pt := ⟨x.k, x.fd, x.v, P', hP', ho'⟩
    have ho : Ov x x' s := ⟨le_rfl, hs, hP⟩
    have e1 : restrictConjCharacter x'.W s θ 1 = θ 1 := by rw [restrictConjCharacter_of_mem (one_mem _), mul_one, inv_mul_cancel]
    have e2 : dn x' (restrictConjCharacter x'.W s θ) = restrictConjCharacter x'.W s (dn x θ) := funext fun a => by
      by_cases ha : a ∈ x'.W
      · rw [restrictConjCharacter_of_mem ha]
        simp only [dn]
        rw [restrictConjCharacter_of_mem (inv_mem ha), ho.nrm weil 1 ha]
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      · rw [dn, restrictConjCharacter_of_not_mem ha, restrictConjCharacter_of_not_mem (by simpa using ha), zero_mul]
    show cst x' ψ dx ^ restrictConjCharacter x'.W s θ 1 / deligneEpsilon x' ψ⁻¹ dx (dn x' (restrictConjCharacter x'.W s θ)) = _
    have hq : cst x' ψ dx = cst x ψ dx := by
      show (x'.q : ℂ) ^ _ * _ = _
      rw [show x'.q = x.q from ho.q]; rfl
    rw [hq, e1, e2]
    exact congrArg _ ((E.isEps hD).iso x P' hP' ho' ψ⁻¹ dx n _ s hs hP (psiInv g) m (dn_cls h))
  add x ψ dx n n' θ θ' g m h h' := by
    have := m
    have : dn x (θ + θ') = dn x θ + dn x θ' := funext fun a => by simp [dn, add_mul]
    simp only [eD, this, (E.isEps hD).add x _ dx n n' _ _ (psiInv g) m (dn_cls h) (dn_cls h'), Pi.add_apply]
    rw [Complex.cpow_add _ _ (cst_ne x ψ dx)]
    ring
  meas x ψ dx n θ a g m h ha := by
    have := m
    have hv : (a • dx).real x.O = a * dx.real x.O := by
      rw [Measure.real, Measure.real, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    simp only [eD, (E.isEps hD).meas x _ dx n _ a (psiInv g) m (dn_cls h) ha, character_apply_one₄ h, Complex.cpow_natCast]
    have : cst x ψ (a • dx) = ((a : ℝ) : ℂ) ^ 2 * cst x ψ dx := by
      simp only [cst, hv]; push_cast; ring
    rw [this]
    have a0 : ((a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha
    rw [mul_pow]
    field_simp
    ring
  ind x y ψ ψ' dx dy n θ θ' hl g hψ m m' h h' := by
    have gy : GoodPsi y ψ' := by
      obtain ⟨ψ'', k1, k2⟩ := hT x y hl ψ g
      rwa [show ψ' = ψ'' from DFunLike.ext _ _ fun b => (hψ b).trans (k2 b).symm]
    have hψi : ∀ b, ψ'⁻¹ b = ψ⁻¹ (x.tr y b) := fun b => by
      rw [AddChar.inv_apply', AddChar.inv_apply', hψ]
    have com : ∀ {θ : G → ℂ}, IsCh y.k y.P n θ → induceCharacter x.W y.W (dn y θ) = dn x (induceCharacter x.W y.W θ) := by
      intro θ hθ
      have hd : IsCh y.k y.P n (fun a => θ a⁻¹) := by
        obtain ⟨ρ, h1, h2⟩ := hθ
        exact ⟨dualMatrixRep₅ ρ, h1.dual, by rw [character_dualMatrixRep, h2]⟩
      refine (induceCharacter_mul_norm hl hd 1).trans (funext fun a => ?_)
      show induceCharacter x.W y.W (fun b => θ b⁻¹) a * _ = induceCharacter x.W y.W θ a⁻¹ * _
      congr 1
      by_cases ha : a ∈ x.W
      · simp only [induceCharacter, subgroupExtendByZero_of_mem₂ _ ha, subgroupExtendByZero_of_mem₂ _ (inv_mem ha)]
        refine finsum_congr fun t => congrArg θ ?_
        push_cast
        group
      · simp [induceCharacter, subgroupExtendByZero_of_not_mem _ ha, subgroupExtendByZero_of_not_mem _ (show a⁻¹ ∉ x.W by simpa using ha)]
    have key := (E.isEps hD).ind x y ψ⁻¹ ψ'⁻¹ dx dy n _ _ hl (psiInv g) hψi m m' (dn_cls h) (dn_cls h')
    rw [com h, com h'] at key
    simp only [eD]
    have o : induceCharacter x.W y.W θ 1 = induceCharacter x.W y.W θ' 1 := by
      simp only [induceCharacter, subgroupExtendByZero_of_mem₂ _ (one_mem _)]
      exact finsum_congr fun t => by simp [character_apply_one₄ h, character_apply_one₄ h']
    rw [o, character_apply_one₄ h, character_apply_one₄ h', div_mul_div_comm, div_mul_div_comm, key]
  one x ψ dx χ g m hχ := by
    have := m
    have e1 : IsCh x.k x.P 1 (chQ x χ) := (hR.ch1 x _).2 ⟨χ, hχ, rfl⟩
    have e2 : dn x (chQ x χ) = chQ x (χ⁻¹ * om x 1) := by
      rw [character_mul_normQuasicharacter hR]
      funext a
      simp only [dn, Pi.mul_apply]
      congr 1
      by_cases ha : a ∈ x.W
      · lift a to x.W using ha
        simp only [chQ, ← InvMemClass.coe_inv, subgroupExtendByZero_coe, map_inv, MonoidHom.inv_apply]
      · simp [chQ, subgroupExtendByZero_of_not_mem _ ha, subgroupExtendByZero_of_not_mem _ (show a⁻¹ ∉ x.W by simpa using ha)]
    have hc : Continuous ⇑χ⁻¹ := hχ.inv
    simp only [eD, e2, character_apply_one₄ e1, Nat.cast_one, Complex.cpow_one]
    rw [(E.isEps hD).one x _ dx _ (psiInv g) m (hc.mul (continuous_normQuasicharacter 1)),
      div_eq_iff (fun e => ?_), cst, ← tateDual g hχ]
    have := (E.isEps hD).ne x ψ⁻¹ dx 1 _ (psiInv g) m ((hR.ch1 x _).2 ⟨χ⁻¹ * om x 1, hc.mul (continuous_normQuasicharacter 1), rfl⟩)
    rw [(E.isEps hD).one x _ dx _ (psiInv g) m (hc.mul (continuous_normQuasicharacter 1))] at this
    exact this e

theorem eps0Dual {x : Pt} {ψ : AddChar x.K Circle} (g : GoodPsi x ψ) {θ : G → ℂ} (h : Ch x θ) :
    deligneEpsilon x ψ (WeilDeligneTheory.sd x ψ) θ * deligneEpsilon x ψ⁻¹ (WeilDeligneTheory.sd x ψ⁻¹) (dn x θ) = 1 := by
  obtain ⟨n, h⟩ := h
  have hD := ClassFieldsTheory.deligne41
  obtain ⟨m, v⟩ := LocalCoefficients.Loc.WeilGroupRankOne.psi.sd x ψ g
  have := m
  have u := hD.2 _ _ (E.isEps hD) (isEps_eD₂ hD LocalCoefficients.Loc.WeilGroupRankOne.rc trGood) x ψ (WeilDeligneTheory.sd x ψ) n θ g m h
  have c : cst x ψ (WeilDeligneTheory.sd x ψ) = 1 := by
    rw [cst, v, sq, ← Complex.ofReal_mul, ← Real.rpow_add (ClassFieldsTheory.H.q_pos x), show
      -(nPsi x ψ : ℝ) / 2 + -(nPsi x ψ : ℝ) / 2 = ((-nPsi x ψ : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    push_cast
    rw [← zpow_add₀ (ClassFieldsTheory.H.q_ne x)]
    simp
  rw [sdInv, u, eD, c, Complex.one_cpow, one_div, inv_mul_cancel₀]
  exact e_ne hD (psiInv g) m ⟨n, dn_cls h⟩

end ArtinGaloisProofs.SplitTateLocalConstantDuality
