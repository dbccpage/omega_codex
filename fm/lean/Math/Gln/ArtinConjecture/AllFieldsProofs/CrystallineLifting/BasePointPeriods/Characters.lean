import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UnramifiedQuadraticCharacters.SquareRootField
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BasePointPeriods.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.Existence
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.CoefficientDescent
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCharacterSlope

noncomputable section
namespace ArtinAllFieldsProofs.BasePointCharacterPeriods
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.CrystallinePath PadicHodge

variable {p : ℕ} [Fact p.Prime]

theorem fix_open (K : ArtinSoluble.L.PField p) [FiniteDimensional ℚ_[p] K] : IsOpen (K.fixingSubgroup : Set (Γ p)) :=
  IntermediateField.fixingSubgroup_isOpen K

theorem isResidueDegree_resDeg (K : ArtinSoluble.L.PField p) [FiniteDimensional ℚ_[p] K] : PeriodModule.RDx K.fixingSubgroup (resDeg K) := by
  obtain ⟨f, hf⟩ := PeriodModule.ResidueDegreeRestriction.exists_least_residueDegree (fix_open K)
  obtain ⟨g, hg, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex (fix_open K) hf
  have hm : f ∈ {f | 0 < f ∧ ∃ s ∈ K.fixingSubgroup, ArtinSoluble.L.HasDeg s f} :=
    ⟨hf.1.1, g, hg, fun x hx => by simpa using hd x hx⟩
  obtain ⟨r0, s, hs, hr⟩ := Nat.sInf_mem (⟨f, hm⟩ : Set.Nonempty _)
  have hrd : EichlerShimuraIwahori.ResidueFieldDegreeDivides K.fixingSubgroup (resDeg K) := ⟨r0, fun x hx h1 => by
    have := hr x h1
    rwa [hx s hs] at this⟩
  have e : resDeg K = f := le_antisymm (Nat.sInf_le hm) (Nat.le_of_dvd r0 (hf.2 _ hrd))
  rw [e]; exact hf

theorem fix_le (C : Const p) {K : ArtinSoluble.L.PField p} (h : UnramifiedQuadraticBase C ≤ K) : K.fixingSubgroup ≤ H0 p := by
  change _ ≤ (K0 p).fixingSubgroup
  rw [ArtinAllFieldsProofs.LubinTateCrystallineCharacter.k0_eq C]
  exact IntermediateField.fixingSubgroup_antitone h

theorem resDeg_even (C : Const p) (K : ArtinSoluble.L.PField p) [FiniteDimensional ℚ_[p] K] (h : UnramifiedQuadraticBase C ≤ K) :
    2 ∣ resDeg K :=
  PeriodModule.ResidueDegreeRestriction.least_residueDegree_dvd (fix_le C h) ArtinAllFieldsProofs.LubinTateCrystallineCharacter.isResidueDegree_unramifiedQuadratic_two (isResidueDegree_resDeg K)

theorem mem_H0 (C : Const p) {δ : Γ p} : δ ∈ H0 p ↔ δ (C.B.j C.B.root) = C.B.j C.B.root := by
  change δ ∈ (K0 p).fixingSubgroup ↔ _
  rw [ArtinAllFieldsProofs.LubinTateCrystallineCharacter.k0_eq C, IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h => h _ (IntermediateField.mem_adjoin_simple_self _ _), fun h x hx => ?_⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, h]
  | algebraMap x => exact AlgEquiv.commutes δ x
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]

theorem exists_sq_eq_chrB_of_unramified {u : Γ p → (Qp p)ˣ} {z : Qp p} (hu : IsUnr u z) :
    ∃ b, b ^ 2 = z ∧ SemistableCompatibility.IsIntegralCrystallineCharacter (H0 p) u b 0 := by
  obtain ⟨hc, hht⟩ := PadicHodge.crystalline_weight_zero_of_unramified p 1 (H0 p) (SemistableCompatibility.ch1 u) hu.rep fun g hg hd => by
    ext i j
    simp [dgL, hu.inert g hg hd, Matrix.one_apply]
  obtain ⟨g, hg, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex (H := H0 p) ArtinAllFieldsProofs.LubinTateCrystallineCharacter.H0_open ArtinAllFieldsProofs.LubinTateCrystallineCharacter.isResidueDegree_unramifiedQuadratic_two
  have hz : z ≠ 0 := hu.frob g hg hd ▸ (u g).ne_zero
  have hF : EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) (SemistableCompatibility.ch1 u) 2 (Matrix.scalar (Fin 1) z) := by
    have := (EichlerShimuraIwahori.laws_holds p).unr 1 (H0 p) (SemistableCompatibility.ch1 u) 2 g ArtinAllFieldsProofs.LubinTateCrystallineCharacter.isResidueDegree_unramifiedQuadratic_two.1 hu.rep (fun g hg hd => by
      ext i j
      simp [dgL, hu.inert g hg hd, Matrix.one_apply]) hg hd
    convert this using 1
    ext i j
    simp [dgL, hu.frob g hg hd, Matrix.diagonal_apply]
  exact PeriodModule.CharacterValueProduct.exists_crystallineCharacter_pow_eq ArtinAllFieldsProofs.LubinTateCrystallineCharacter.isResidueDegree_unramifiedQuadratic_two hc hF hz fun δ =>
    EichlerShimuraIwahori.CharacterHodgeTateInvariance.deRhamBasis_weight_of_hasHT (SemistableCompatibility.A.lawN p) hc (by simpa using hht δ)

open Classical in
theorem exists_sq_eq_chrB_of_isChi {χ : Γ p → (Qp p)ˣ} (hχ : IsChi χ) :
    ∃ b, b ^ 2 = (p : Qp p)⁻¹ ∧ SemistableCompatibility.IsIntegralCrystallineCharacter (H0 p) χ b fun δ => if δ ∈ H0 p then -1 else 0 :=
  PeriodModule.CharacterValueProduct.exists_crystallineCharacter_pow_eq ArtinAllFieldsProofs.LubinTateCrystallineCharacter.isResidueDegree_unramifiedQuadratic_two hχ.crys hχ.root
    (inv_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    fun δ => EichlerShimuraIwahori.CharacterHodgeTateInvariance.deRhamBasis_weight_of_hasHT (SemistableCompatibility.A.lawN p) hχ.crys (hχ.ht δ)

theorem chrB_cyclotomic (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) :
    SemistableCompatibility.IsIntegralCrystallineCharacter H epsL (p : Qp p)⁻¹ fun _ => -1 := by
  have e : SemistableCompatibility.ch1 (epsL : Γ p → (Qp p)ˣ) = PeriodModule.chL (PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter (⊥ : PadicCoeffField p)) := by
    funext g
    refine Units.ext ?_
    rw [PeriodModule.CharacterGroupOperations.charRep_val]
    rfl
  have hC := fun (H' : Subgroup (Γ p)) f (ho : IsOpen (H' : Set (Γ p))) =>
    PeriodModule.CrystallineDataRestriction.crystallineChar_cyclotomic (PhiModuleTheory.T.deRhamBasis_laws p) (PeriodModule.cycFAll p) (⊥ : PadicCoeffField p) (H := H') f ho
  unfold SemistableCompatibility.IsIntegralCrystallineCharacter
  rw [e]
  have c0 := hC H 1 hH
  refine ⟨c0.2.1, fun g _ i j => ?_, inv_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), fun δ => ?_,
    fun H' _ hH' f _ => ?_⟩
  · fin_cases i; fin_cases j
    simp only [PeriodModule.CharacterGroupOperations.charRep_val, Matrix.diagonal_apply_eq]
    exact ((PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter (⊥ : PadicCoeffField p) g : OE (⊥ : PadicCoeffField p))).2.2
  · exact c0.2.2.2 δ
  · have := (hC H' f hH').2.2.1
    rwa [inv_pow]

theorem w_even (C : Const p) {w : ℕ} (h : p ^ 2 - 1 ∣ w) : 2 ∣ w := by
  refine dvd_trans ?_ h
  have := C.B.seven_le
  rcases (Fact.out : p.Prime).eq_two_or_odd with e | e
  · omega
  · have : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, e]
    omega

theorem exists_pow_eq_rootPsi_chrB_psi (C : Const p) (K : ArtinSoluble.L.PField p) [FiniteDimensional ℚ_[p] K] (hK : UnramifiedQuadraticBase C ≤ K)
    {w : ℕ} (hw : 2 ∣ w) {χ : Γ p → (Qp p)ˣ} (hχ : IsChi χ) {u : Fin C.N → Γ p → (Qp p)ˣ}
    (hu : ∀ j, IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1))) (j : Fin C.N) :
    ∃ b, b ^ resDeg K = rootPsi C K w (basePointMarks C K) j ∧
      SemistableCompatibility.IsIntegralCrystallineCharacter K.fixingSubgroup (twistedOrdinaryCharacter C χ u w j) b (htPsi C w j) := by
  have ho := fix_open K
  have hl := fix_le C hK
  obtain ⟨bu, eu, hU⟩ := exists_sq_eq_chrB_of_unramified (hu j)
  obtain ⟨bc, ec, hC⟩ := exists_sq_eq_chrB_of_isChi hχ
  have hE := SemistableCompatibility.CharacterNearOne.chrB_zpow ho (chrB_cyclotomic K.fixingSubgroup ho) (C.h j)
  have hU' := EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup hU hl ho
  have hC' := EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_pow (EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup hC hl ho) ho (if j = Fin.last _ then w else 0)
  have hP := EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_mul (EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_mul hE hU') hC'
  obtain ⟨t, ht⟩ := resDeg_even C K hK
  obtain ⟨v, rfl⟩ := hw
  refine ⟨(p : Qp p)⁻¹ ^ C.h j * bu * bc ^ (if j = Fin.last _ then 2 * v else 0), ?_, ?_⟩
  swap
  · convert hP using 1
    · funext g
      simp only [twistedOrdinaryCharacter, Pi.mul_apply, Pi.pow_apply]
      split_ifs <;> simp <;> rfl
    · funext δ
      simp only [htPsi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero, ← mem_H0 C]
      by_cases hj : j = Fin.last _ <;> by_cases hd : δ ∈ H0 p
      all_goals (have hd' := hd; rw [mem_H0 C] at hd'; simp [hj, hd, hd'] <;> ring)
  · have p0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have e1 : ((p : Qp p)⁻¹ ^ C.h j) ^ resDeg K = (p : Qp p) ^ (-((resDeg K : ℤ) * C.h j)) := by
      rw [← zpow_natCast, ← zpow_mul, inv_zpow', mul_comm]
    have e2 : bu ^ resDeg K = basePointMarks C K j := by
      rw [basePointMarks, zs, ht, pow_mul, eu, Nat.mul_div_cancel_left t two_pos]
    rw [mul_pow, mul_pow, e1, e2, rootPsi]
    by_cases hj : j = Fin.last _
    · subst hj
      have e3 : (bc ^ (2 * v)) ^ resDeg K = (p : Qp p) ^ (-((resDeg K : ℤ) * v)) := by
        rw [pow_mul, ec, ← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 1; push_cast; ring
      simp only [if_true, e3, Nat.mul_div_cancel_left v two_pos]
      rw [mul_add, neg_add, zpow_add₀ p0]; ring
    · simp [hj]

end ArtinAllFieldsProofs.BasePointCharacterPeriods
