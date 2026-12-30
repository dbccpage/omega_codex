import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.LocalSelections
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.ProductLevelIsLevel
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.WeightPart
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.GeneralisedEigenvectors
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrdinaryPartLine
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)
open ArtinGaloisProofs.f42 (ord ord_mul ord_unit ord_pi)

section ext
variable {x : LocalCorrespondence.LF} {ϖ : x.Kˣ}

theorem unit_part (hu : RamanujanSelberg.Unif x.v ϖ) {z : x.K} (hz : z ≠ 0) : Valued.v (z * (ϖ : x.K) ^ (-ord z)) = 1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (Valued.v z : WithZero (Multiplicative ℤ)) = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff (Valued.v (R := x.K))).2 hz)).symm⟩
  rw [map_mul, map_zpow₀, show Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) from hu, ← WithZero.exp_zsmul,
    ord, hk, WithZero.log_exp, ← WithZero.exp_add, ← WithZero.exp_zero]
  congr 1
  simp

def extChi (hu : RamanujanSelberg.Unif x.v ϖ) (Ψ : x.K → ℂ) (h1 : Ψ 1 = 1)
    (hm : ∀ a b : x.K, Valued.v a = 1 → Valued.v b = 1 → Ψ (a * b) = Ψ a * Ψ b) : x.K →*₀ ℂ where
  toFun z := if z = 0 then 0 else Ψ (z * (ϖ : x.K) ^ (-ord z))
  map_zero' := if_pos rfl
  map_one' := by rw [if_neg one_ne_zero, ord_unit (map_one _), neg_zero, zpow_zero, mul_one, h1]
  map_mul' z z' := by
    by_cases hz : z = 0
    · simp [hz]
    by_cases hz' : z' = 0
    · simp [hz']
    rw [if_neg (mul_ne_zero hz hz'), if_neg hz, if_neg hz', ← hm _ _ (unit_part hu hz) (unit_part hu hz'),
      ord_mul hz hz', neg_add, zpow_add₀ ϖ.ne_zero, mul_mul_mul_comm]

theorem extChi_unit (hu : RamanujanSelberg.Unif x.v ϖ) (Ψ : x.K → ℂ) (h1 : Ψ 1 = 1)
    (hm : ∀ a b : x.K, Valued.v a = 1 → Valued.v b = 1 → Ψ (a * b) = Ψ a * Ψ b) {z : x.K} (hz : Valued.v z = 1) :
    extChi hu Ψ h1 hm z = Ψ z := by
  show (if z = 0 then 0 else _) = _
  rw [if_neg (fun h => by simp [h] at hz), ord_unit hz, neg_zero, zpow_zero, mul_one]

theorem extChi_pi (hu : RamanujanSelberg.Unif x.v ϖ) (Ψ : x.K → ℂ) (h1 : Ψ 1 = 1)
    (hm : ∀ a b : x.K, Valued.v a = 1 → Valued.v b = 1 → Ψ (a * b) = Ψ a * Ψ b) :
    extChi hu Ψ h1 hm (ϖ : x.K) = 1 := by
  show (if (ϖ : x.K) = 0 then 0 else _) = _
  rw [if_neg ϖ.ne_zero, ord_pi hu]
  simp [h1]
end ext

section place
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}
variable (χ : Arith D) {w : RamanujanSelberg.Pl D.K} (h : ∃ v : D.P, PlaceLiesAbove w v.1)

theorem hex (x : (w.adicCompletionIntegers D.K)ˣ) : ∃ y : (h.choose.1.adicCompletionIntegers D.F)ˣ,
    IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
      ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) :=
  (ArtinGalois.Fam.locNorm_holds B D h.choose.1 w h.choose.2 h.choose_spec).2.1 x

theorem hEmb : Nonempty (Emb (D := D) h.choose.1) :=
  (ArtinGalois.Fam.locNorm_holds B D h.choose.1 w h.choose.2 h.choose_spec).1

def Psi (z : w.adicCompletion D.K) : ℂ :=
  if hz : Valued.v z = 1 then B.iC ((χ.χ h.choose (hex h (ArtinGaloisProofs.NebentypusWeightPart.toUnit z hz)).choose : (Ql B.p)ˣ) : Ql B.p) else 0

theorem Psi_eq {z : w.adicCompletion D.K} (hz : Valued.v z = 1) {y : (h.choose.1.adicCompletionIntegers D.F)ˣ}
    (hy : IsNorm (D := D) z ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F)) :
    Psi χ h z = B.iC ((χ.χ h.choose y : (Ql B.p)ˣ) : Ql B.p) := by
  rw [Psi, dif_pos hz]
  have e := ArtinGaloisProofs.NebentypusWeightPart.isNorm_unique (hEmb h) (hex h (ArtinGaloisProofs.NebentypusWeightPart.toUnit z hz)).choose_spec hy
  rw [show (hex h (ArtinGaloisProofs.NebentypusWeightPart.toUnit z hz)).choose = y from Units.ext (Subtype.ext e)]

theorem Psi_mul (a b : w.adicCompletion D.K) (ha : Valued.v a = 1) (hb : Valued.v b = 1) :
    Psi χ h (a * b) = Psi χ h a * Psi χ h b := by
  have hab : Valued.v (a * b) = 1 := by rw [map_mul, ha, hb, one_mul]
  have e := ArtinGaloisProofs.NebentypusWeightPart.isNorm_mul (hex h (ArtinGaloisProofs.NebentypusWeightPart.toUnit a ha)).choose_spec (hex h (ArtinGaloisProofs.NebentypusWeightPart.toUnit b hb)).choose_spec
  rw [Psi_eq χ h hab (y := (hex h (ArtinGaloisProofs.NebentypusWeightPart.toUnit a ha)).choose * (hex h (ArtinGaloisProofs.NebentypusWeightPart.toUnit b hb)).choose)
    (by push_cast; exact e), Psi, dif_pos ha, Psi, dif_pos hb, map_mul, Units.val_mul, map_mul]

theorem Psi_one : Psi χ h 1 = 1 := by
  have h1 := Psi_mul χ h 1 1 (map_one _) (map_one _)
  have hne : Psi χ h 1 ≠ 0 := by
    rw [Psi, dif_pos (map_one _)]; exact (map_ne_zero _).2 (Units.ne_zero _)
  rw [mul_one] at h1
  exact (mul_eq_left₀ hne).1 h1.symm

theorem mu_eq (hm : ∀ τ, χ.m τ = 0) (v : D.P) (y : (v.1.adicCompletionIntegers D.F)ˣ) :
    (χ.μ (QuotientGroup.mk (atv v y)) : Ql B.p) = (χ.χ v y : Ql B.p) := by
  rw [χ.eq v y]
  simp [hm]

theorem exists_c0 (hfin : IsOfFinOrder χ.μ) (hm : ∀ τ, χ.m τ = 0) :
    ∃ c0 : ℕ, 1 ≤ c0 ∧ ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ D.P w → ∀ (h : ∃ v : D.P, PlaceLiesAbove w v.1) (z : w.adicCompletion D.K),
      Valued.v z = 1 → Valued.v (z - 1) ≤ WithZero.exp (-(c0 : ℤ)) → Psi χ h z = 1 := by
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.NebentypusLocalLevels.ker_open χ hfin
  have hw : ∀ w : RamanujanSelberg.Pl D.K, ∃ m : ℕ, ∀ (h : ∃ v : D.P, PlaceLiesAbove w v.1) (z : w.adicCompletion D.K),
      Valued.v z = 1 → Valued.v (z - 1) ≤ WithZero.exp (-(m : ℤ)) → Psi χ h z = 1 := by
    intro w
    by_cases h : ∃ v : D.P, PlaceLiesAbove w v.1
    · obtain ⟨k, hk⟩ := ArtinGaloisProofs.NebentypusWeightPart.weightGroup_mem_nhds_of_congr_one U h.choose
      obtain ⟨_, _, hc3⟩ := ArtinGalois.Fam.locNorm_holds B D h.choose.1 w h.choose.2 h.choose_spec
      obtain ⟨m, hm'⟩ := hc3 k
      refine ⟨m, fun h' z hz hz1 => ?_⟩
      have hy := (hex h' (ArtinGaloisProofs.NebentypusWeightPart.toUnit z hz)).choose_spec
      have hmem := hk _ (hm' (ArtinGaloisProofs.NebentypusWeightPart.toUnit z hz) _ hz1 hy)
      rw [Psi_eq χ h' hz hy, ← mu_eq χ hm, hU _ hmem, Units.val_one, map_one]
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm' using hw
  refine ⟨(ArtinGaloisProofs.NebentypusWeightPart.finite_In (D := D)).toFinset.sup m + 1, Nat.le_add_left _ _, fun w hw h z hz hz1 => hm' w h z hz
    (hz1.trans (WithZero.exp_le_exp.2 ?_))⟩
  have := Finset.le_sup (f := m) ((ArtinGaloisProofs.NebentypusWeightPart.finite_In (D := D)).mem_toFinset.2 hw)
  omega

variable {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}

theorem one_mem_parahoric (u : RamanujanSelberg.Pl D.K) (k a : ℕ) : (1 : GL (Fin D.N) (u.adicCompletion D.K)) ∈ BlockCongruenceSubgroup D u k a := by
  refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, fun i j hij => ?_⟩
  · rw [Units.val_one, Matrix.one_apply]; split_ifs <;> simp
  · rw [inv_one, Units.val_one, Matrix.one_apply]; split_ifs <;> simp
  · have hne' : i ≠ j := by rintro rfl; split_ifs at hij <;> omega
    simp [Matrix.one_apply_ne hne']

theorem notRn' {w : RamanujanSelberg.Pl D.K} (hP : D.LiesAbovePlaceSet₂ D.P w) (hR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : False := by
  obtain ⟨v, hv, hov⟩ := hP
  obtain ⟨v', hv', hov'⟩ := hR
  obtain rfl : v = v' := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hov'
  unfold Datum.AuxiliaryPlaceSet₂ at hv'
  split_ifs at hv' with h0
  · exact hv'
  · obtain ⟨i, rfl⟩ := hv'
    exact D.qS i n (D.hS0 _ (ArtinGaloisProofs.NebentypusWeightPart.p_mem_of_P hv))

set_option maxHeartbeats 800000 in
theorem complexNebentypus_single_place (hm : ∀ τ, χ.m τ = 0) (hE : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))))
    (hP : D.LiesAbovePlaceSet₂ D.P w) {cc : ℕ} (hcc : 1 ≤ cc) {g : GL (Fin D.N) (w.adicCompletion D.K)}
    (hg : g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) (hgi : g⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) :
    inverseNebentypusValue f (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = (Psi χ h (g.val (ArtinGaloisProofs.NebentypusWeightPart.iN D) (ArtinGaloisProofs.NebentypusWeightPart.iN D))) ^ (if Str D w then (1 : ℤ) else -1) := by
  have hL : logLowerBlockDet D n (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = 1 := by
    rw [ArtinGaloisProofs.NebentypusDeterminant.logDet_eq_finprod_local_factors]
    refine finprod_mem_eq_one_of_forall_eq_one fun u hu => ArtinGaloisProofs.ProductLevelGenEigenspace.fac_one ?_
    have hne : u ≠ w := by rintro rfl; exact notRn' hP hu
    rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hne g, ArtinGaloisProofs.NebentypusDeterminant.lowerBlockDet_one, sub_self, map_zero]
    exact zero_lt_one
  have hone : ∀ (u : RamanujanSelberg.Pl D.K) (h' : ∃ v : D.P, PlaceLiesAbove u v.1), ArtinGaloisProofs.NebentypusWeightPart.yE h' (1 : GL (Fin D.N) (u.adicCompletion D.K)) = 1 := by
    intro u h'
    have he := ArtinGaloisProofs.NebentypusWeightPart.eps_spec ArtinGalois.Fam.locNorm_holds h' hcc (one_mem_parahoric u (D.N - 1) cc) (by rw [inv_one]; exact one_mem_parahoric u _ _)
    rw [Units.val_one, Matrix.one_apply_eq] at he
    have h1 : IsNorm (D := D) (1 : u.adicCompletion D.K) (1 : h'.choose.1.adicCompletion D.F) := fun τ => by simp
    exact Units.ext (Subtype.ext (ArtinGaloisProofs.NebentypusWeightPart.isNorm_unique (hEmb h') he h1))
  have hW : normDetCharacter D (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = ArtinGaloisProofs.NebentypusWeightPart.NebentypusLocalFactor h g := by
    rw [ArtinGaloisProofs.NebentypusWeightPart.normDetCharacter_eq, finprod_eq_single _ w fun u hu => ?_]
    · rw [finprod_eq_if, if_pos hP, dif_pos h, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
    · rw [finprod_eq_if]
      split_ifs with h1 h2
      · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu g, ArtinGaloisProofs.NebentypusWeightPart.NebentypusLocalFactor, hone u h2]
        simp only [atv, Pi.mulSingle_one, QuotientGroup.mk_one, one_zpow]
      · rfl
      · rfl
  have hy := ArtinGaloisProofs.NebentypusWeightPart.eps_spec ArtinGalois.Fam.locNorm_holds h hcc hg hgi
  rw [Psi_eq χ h (ArtinGaloisProofs.NebentypusWeightPart.entry_val_one hcc hg hgi) hy, ← mu_eq χ hm, ArtinGalois.Fam.inverseNebentypusValue, ArtinGaloisProofs.ProductLevelExistence.invNebentypusAtPoint_eq hE, hL, hW]
  simp only [inv_one, map_one, mul_one, map_inv, inv_inv, ArtinGaloisProofs.NebentypusWeightPart.NebentypusLocalFactor, map_zpow, Units.val_zpow_eq_zpow_val, map_zpow₀]

end place
end ArtinGaloisProofs.OrdinaryPartLine
