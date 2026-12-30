import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonunitarySums
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.ProductFunctionOperator
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ExactBaseChange
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticExtensionPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NoSelfTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.FunctionalEquation
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingSteps
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.PotentialModularity
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.Descent
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.TransportToStatements
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.QuadraticExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.Main
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Criterion
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.AutomorphicInduction
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.WeightZeroSelfDuality
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (CP RP incl weilInductionComplexReal restrictRealParameterToComplex)
open AutomorphicTensorProduct (Isob cf satI dualI WBC IsWeakAutomorphicInduction und fd eulerPolynomial₂ cv)

theorem complexParameter_dual {K : Fld} [NumberField K] (A : Isob K) (w : CP K) :
    TotallyRealFunctoriality.coI (dualI A) w = (TotallyRealFunctoriality.coI A w).map (fun a => (-a.1, -a.2)) := by
  rw [TotallyRealFunctoriality.coI, TotallyRealFunctoriality.coI, dualI, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π _ => ((LocalCoefficients.locInf K π.rk π.f).2 w).2.1

theorem dual_self (I : AutomorphicTensorProduct.In) (S : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) {K : Fld} [NumberField K] (A : Isob K) (u : AutomorphicTensorProduct.Unit A) (r : AutomorphicTensorProduct.rank A = 2)
    (hp : ∀ᶠ v in cofinite, (satI A v).prod = 1) : dualI A = A := by
  refine S K _ _ (BaseChangeAndInduction.LocalBaseChange₃.unit_dual u) u ?_
  filter_upwards [BaseChangeAndInduction.ae_dual I.glob A, BaseChangeAndInduction.ae_card I.glob A, hp] with v e c p
  rw [e]
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 (c.1.trans r)
  rw [hab] at p ⊢
  have p' : a * b = 1 := by simpa using p
  have e1 : a⁻¹ = b := inv_eq_of_mul_eq_one_right p'
  have e2 : b⁻¹ = a := inv_eq_of_mul_eq_one_left p'
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, e1, e2]
  exact Multiset.pair_comm _ _

theorem w0 (I : AutomorphicTensorProduct.In) (S : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) : WeightZeroOrTowerImplication := by
  intro K _ _ A u r hp hC w
  have d := dual_self I S A u r hp
  have e := complexParameter_dual A w
  rw [d] at e
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.1 ((TotallyRealModularity.Bx.card_coI_eq_rank A w).trans r)
  have hx := hC w x (by rw [hxy]; simp)
  have hy := hC w y (by rw [hxy]; simp)
  rw [hxy] at e ⊢
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exfalso
    have m : (((1 : ℤ), (0 : ℂ))) ∈ (({(1, 0), (1, 0)} : Multiset (ℤ × ℂ))) := by simp
    rw [e] at m
    simp at m
  · rfl
  · exact Multiset.pair_comm _ _
  · exfalso
    have m : (((-1 : ℤ), (0 : ℂ))) ∈ (({(-1, 0), (-1, 0)} : Multiset (ℤ × ℂ))) := by simp
    rw [e] at m
    simp at m

def D1 : SymmetricPowerDeduction.RI × ℝ := (.inr (1, 0), 0)

theorem weilInductionComplexReal_of_plusMinus_one {φ : Multiset (ℤ × ℂ)} (h : ∀ x ∈ φ, x = (1, 0) ∨ x = (-1, 0)) : ∀ a ∈ weilInductionComplexReal φ, a = D1 := fun a ha => by
  obtain ⟨x, hx, m⟩ := Multiset.mem_bind.1 ha
  rcases h x hx with rfl | rfl <;> simpa [SymmetricPowerDeduction.RI.D, D1] using m

theorem plusMinus_one_of_induction {x : ℤ × ℂ} (h : ∀ a ∈ (SymmetricPowerDeduction.RI.D x.1.natAbs x.2.im).map (fun c => (c, x.2.re)), a = D1) :
    x = (1, 0) ∨ x = (-1, 0) := by
  obtain ⟨n, z⟩ := x
  by_cases k : 0 < n.natAbs
  · have t := h ((.inr (⟨n.natAbs, k⟩, z.im), z.re) : SymmetricPowerDeduction.RI × ℝ) (by simp [SymmetricPowerDeduction.RI.D, k])
    have t1 := Sum.inr.inj (congrArg Prod.fst t)
    have c : z.re = 0 := congrArg Prod.snd t
    have a : (⟨n.natAbs, k⟩ : ℕ+) = 1 := congrArg Prod.fst t1
    have b : z.im = 0 := congrArg Prod.snd t1
    have n1 : n.natAbs = 1 := congrArg PNat.val a
    have z0 : z = 0 := Complex.ext c b
    subst z0
    have n2 : n = 1 ∨ n = -1 := by omega
    rcases n2 with rfl | rfl <;> simp
  · have t := h ((.inl (false, z.im), z.re) : SymmetricPowerDeduction.RI × ℝ) (by simp [SymmetricPowerDeduction.RI.D, k])
    simp [D1] at t

theorem restriction_plusMinus_one {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} (h : ∀ a ∈ φ, a = D1) : ∀ x ∈ restrictRealParameterToComplex φ, x = (1, 0) ∨ x = (-1, 0) := fun x hx => by
  obtain ⟨a, ha, m⟩ := Multiset.mem_bind.1 hx
  rw [h a ha] at m
  simpa [D1] using m

section
variable {F K : Fld} [NumberField F] [IsTotallyReal F] [NumberField K] [IsCMField K]

theorem realParameterOfSum_of_isWeakInduction (ri : TotallyRealFunctoriality.ReInd) (h : F ≤ K) {B : Isob K} {C : Isob F} (uB : AutomorphicTensorProduct.Unit B) (uC : AutomorphicTensorProduct.Unit C) (W : IsWeakAutomorphicInduction h B C)
    (H : ∀ w, ∀ x ∈ TotallyRealFunctoriality.coI B w, x = (1, 0) ∨ x = (-1, 0)) (v : RP F) : ∀ a ∈ TotallyRealFunctoriality.realParameterOfSum C v, a = D1 := by
  intro a ha
  rw [ri F K h B C uB uC W v] at ha
  rcases Multiset.mem_add.1 ha with m | m
  · obtain ⟨w, -, -⟩ := Multiset.mem_sum.1 m
    exact absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
  · obtain ⟨w, -, m⟩ := Multiset.mem_sum.1 m
    exact weilInductionComplexReal_of_plusMinus_one (H w) a m

theorem co_of_re (ri : TotallyRealFunctoriality.ReInd) (h : F ≤ K) {B : Isob K} {C : Isob F} (uB : AutomorphicTensorProduct.Unit B) (uC : AutomorphicTensorProduct.Unit C) (W : IsWeakAutomorphicInduction h B C)
    {v : RP F} (H : ∀ a ∈ TotallyRealFunctoriality.realParameterOfSum C v, a = D1) (w : CP K) (hw : w.1.comap (incl h) = v.1) :
    ∀ x ∈ TotallyRealFunctoriality.coI B w, x = (1, 0) ∨ x = (-1, 0) := by
  intro x hx
  have t : ∀ a ∈ weilInductionComplexReal (TotallyRealFunctoriality.coI B w), a = D1 := fun a ha => H a (by
    rw [ri F K h B C uB uC W v]
    exact Multiset.mem_add.2 (.inr (Multiset.mem_sum.2 ⟨w, by simp [hw], ha⟩)))
  exact plusMinus_one_of_induction fun a ha => t a (Multiset.mem_bind.2 ⟨x, hx, ha⟩)
end

section
variable {k K : Fld} [NumberField k] [IsCMField k] [NumberField K] [IsCMField K]

def vK (h : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k ≤ K) (w : CP K) : RP (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k) := ⟨w.1.comap (incl h), IsTotallyReal.isReal _⟩

theorem ind_cl (aw : TotallyRealFunctoriality.WeakInductionRealOrCM) (ri : TotallyRealFunctoriality.ReInd) (h : k ≤ K) {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A')
    (W : IsWeakAutomorphicInduction h A' A) (H : ∀ w, ∀ x ∈ TotallyRealFunctoriality.coI A' w, x = (1, 0) ∨ x = (-1, 0)) :
    ∀ w, ∀ x ∈ TotallyRealFunctoriality.coI A w, x = (1, 0) ∨ x = (-1, 0) := by
  obtain ⟨C, uC, WC⟩ := aw _ k (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) (Or.inl inferInstance) (Or.inr inferInstance) A uA
  intro w
  exact co_of_re ri (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) uA uC WC (v := vK _ w)
    (realParameterOfSum_of_isWeakInduction ri ((AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k).trans h) uA' uC (TotallyRealFunctoriality.isWeakInduction_trans WC W) H _) w rfl
end
end ModularityOverCMFields.WeightZeroSelfDuality
end
end
section
open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.WeightZeroSelfDuality
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (CP RP incl weilInductionComplexReal restrictRealParameterToComplex plE)
open AutomorphicTensorProduct (Isob cf satI dualI WBC IsWeakAutomorphicInduction und fd eulerPolynomial₂ cv)

theorem sq_roots (M : Multiset ℂ) : (M.bind (nthRoots 2)).map (· ^ 2) = M + M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    obtain ⟨r, e, n⟩ := TotallyRealModularity.Se.exists_nthRoots_two_eq_pair a
    rw [Multiset.cons_bind, Multiset.map_add, ih, n]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, sq, neg_mul_neg, e]
    simp only [Multiset.singleton_add, Multiset.cons_add, Multiset.add_cons]

theorem roots_ne {M : Multiset ℂ} (h : ∀ a ∈ M, a ≠ 0) : ∀ b ∈ M.bind (nthRoots 2), b ≠ 0 := fun b hb e => by
  obtain ⟨a, ha, m⟩ := Multiset.mem_bind.1 hb
  have := (mem_nthRoots two_pos).1 m
  subst e
  exact h a ha (by simpa using this.symm)

theorem eul_add (M N : Multiset ℂ) : eulerPolynomial₂ (M + N) = eulerPolynomial₂ M * eulerPolynomial₂ N := by
  simp [eulerPolynomial₂, Multiset.map_add, Multiset.prod_add]

variable {k : Fld} [NumberField k] [IsCMField k]

abbrev cc (k : Fld) [NumberField k] [IsCMField k] : k ≃+* k := (IsCMField.complexConj k).toRingEquiv

theorem place_complexConj (w : AutomorphicTensorProduct.Pl k) : plE (cc k) w = cv w := (NonSolubleDescent.SatakeConjugation.below_eq_placeEquiv _ w).symm

theorem fix_cc : TotallyRealFunctoriality.IsAutomorphismOver (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) (cc k) := RingHom.ext (TotallyRealFunctoriality.conj_real _)

theorem fib (w w' : AutomorphicTensorProduct.Pl k) (e : und (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) w = und (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) w') : w' = w ∨ w' = cv w := by
  obtain ⟨P, hP, rfl⟩ := exists_over w
  obtain ⟨Q, hQ, rfl⟩ := exists_over w'
  have a := AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) (w := placeUnderMaximalIdeal₃ k P) (P := P) rfl
  have b := AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) (w := placeUnderMaximalIdeal₃ k Q) (P := Q) rfl
  obtain ⟨g, hg, rfl⟩ := trans_primes (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k) P Q (by rw [a, b, e])
  by_cases m : g ∈ Gal k
  · exact .inl (IsDedekindDomain.HeightOneSpectrum.ext (Same.under ⟨g, m, rfl⟩).symm)
  · exact .inr (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conjPlace_place k P hg m).symm

theorem sat_cc (I : AutomorphicTensorProduct.In) (A : Isob k) : ∀ᶠ w in cofinite, satI (BaseChangeAndInduction.cjI (cc k) A) w = satI A (cv w) := by
  have ev : ∀ᶠ v in cofinite, ∀ π ∈ A.toFinset, AutomorphicTensorProduct.sat ((π.f.cj (cc k)).loc (plE (cc k) v)) = AutomorphicTensorProduct.sat (π.f.loc v) :=
    (Filter.eventually_all_finset _).2 fun π _ => NonSolubleDescent.SatakeConjugation.sat_cj' I (cc k) π
  have ev' := (plE (cc k)).injective.tendsto_cofinite.eventually ev
  filter_upwards [ev'] with w h
  rw [place_complexConj, place_complexConj, AutomorphicTensorProduct.conjPlace_conjPlace₂] at h
  rw [satI, BaseChangeAndInduction.cjI, Multiset.bind_map, satI]
  exact Multiset.bind_congr fun π m => h π (Multiset.mem_toFinset.2 m)

theorem rel_two : (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k).relfinrank k = 2 := by
  rw [TotallyRealFunctoriality.QuadraticStepLifting.rf (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k)]; exact AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two k

theorem weakBaseChange_of_isWeakInduction (I : AutomorphicTensorProduct.In) {A : Isob k} {C : Isob (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k)} (W : IsWeakAutomorphicInduction (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) A C) :
    WBC (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) C (A + BaseChangeAndInduction.cjI (cc k) A) := by
  have ev5 := (plE (cc k)).injective.tendsto_cofinite.eventually (BaseChangeAndInduction.ae_card I.glob A)
  filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) (TotallyRealFunctoriality.isWeakInduction_iff_eulerPoly.1 W), BaseChangeAndInduction.eventually_placeUnder (h := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) (CMBaseChange.eventually_unramifiedIn (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k)),
    BaseChangeAndInduction.eventually_placeUnder (h := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) (BaseChangeAndInduction.ae_card I.glob C), BaseChangeAndInduction.ae_card I.glob A, ev5, sat_cc I A] with w e1 e2 e3 e4 e5 e6
  rw [place_complexConj] at e5
  rw [satI, Multiset.add_bind, ← satI, ← satI, e6]
  have sf := CMBaseChange.sum_inertiaDeg_eq_relfinrank (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) e2
  rw [rel_two] at sf
  by_cases c : cv w = w
  · have o : BaseChangeAndInduction.ov (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) (und (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) w) = {w} := by
      ext x
      rw [BaseChangeAndInduction.mem_placesOver₆, Finset.mem_singleton]
      refine ⟨fun e => ?_, fun e => by rw [e]⟩
      rcases fib w x e.symm with r | r
      · exact r
      · exact r.trans c
    rw [o, Finset.prod_singleton] at e1
    rw [o, Finset.sum_singleton] at sf
    rw [sf, ← TotallyRealModularity.Bx.eul_root _ 2 two_pos] at e1
    rw [sf, BaseChangeAndInduction.eq_of_eulerPoly_eq e3.2 (roots_ne e4.2) e1, sq_roots, c]
  · have o : BaseChangeAndInduction.ov (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) (und (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) w) = {w, cv w} := by
      ext x
      rw [BaseChangeAndInduction.mem_placesOver₆, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun e => fib w x e.symm, fun e => ?_⟩
      rcases e with rfl | rfl
      · rfl
      · exact TotallyRealFunctoriality.und_cv_eq_und_of_isTotallyReal _ _
    have nw : w ≠ cv w := fun e => c e.symm
    have fc : fd (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) (cv w) = fd (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) w := by
      rw [← place_complexConj]; exact TotallyRealFunctoriality.residueDegree_conjPlace fix_cc w
    rw [o, Finset.prod_pair nw, fc] at e1
    rw [o, Finset.sum_pair nw, fc] at sf
    have f1 : fd (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) w = 1 := by omega
    rw [f1, expand_one, expand_one, ← eul_add] at e1
    rw [f1, BaseChangeAndInduction.eq_of_eulerPoly_eq e3.2 (fun a m => (Multiset.mem_add.1 m).elim (e4.2 a) (e5.2 a)) e1]
    simp

variable {K : Fld} [NumberField K] [IsCMField K]

theorem res_cl (I : AutomorphicTensorProduct.In) (aw : TotallyRealFunctoriality.WeakInductionRealOrCM) (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (ri : TotallyRealFunctoriality.ReInd) (rr : TotallyRealFunctoriality.ReRes) (bf : CyclicBaseChange.BcF) (h : k ≤ K)
    {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC h A A')
    (H : ∀ w, ∀ x ∈ TotallyRealFunctoriality.coI A w, x = (1, 0) ∨ x = (-1, 0)) : ∀ w, ∀ x ∈ TotallyRealFunctoriality.coI A' w, x = (1, 0) ∨ x = (-1, 0) := by
  obtain ⟨C, uC, WC⟩ := aw _ k (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) (Or.inl inferInstance) (Or.inr inferInstance) A uA
  obtain ⟨B, uB, WB⟩ := bw k K h (Or.inr inferInstance) (Or.inr inferInstance) (BaseChangeAndInduction.cjI (cc k) A) (AutomorphicTensorProduct.unitary_galoisConj uA _)
  have W1 := (bf k K h).2.1 _ _ _ _ W WB
  have W2 := (bf _ k (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k)).2.2.2 K h _ _ _ (weakBaseChange_of_isWeakInduction I WC) W1
  have u : AutomorphicTensorProduct.Unit (A' + B) := fun π m => (Multiset.mem_add.1 m).elim (uA' π) (uB π)
  intro w x hx
  have e := (rr _ K ((AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k).trans h) C (A' + B) (Or.inr inferInstance) uC u W2).2 (vK _ w) w rfl
  have m : x ∈ TotallyRealFunctoriality.coI (A' + B) w := by
    rw [TotallyRealFunctoriality.coI, Multiset.add_bind]; exact Multiset.mem_add.2 (.inl hx)
  rw [e] at m
  exact restriction_plusMinus_one (realParameterOfSum_of_isWeakInduction ri (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) uA uC WC H _) x m
end ModularityOverCMFields.WeightZeroSelfDuality
end
end
section
noncomputable section
namespace ModularityOverCMFields
theorem weightZeroImplication_of_multiplicityOne (I : AutomorphicTensorProduct.In) (S : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) : WeightZeroOrTowerImplication := WeightZeroSelfDuality.w0 I S
theorem wtC (I : AutomorphicTensorProduct.In) (aw : TotallyRealFunctoriality.WeakInductionRealOrCM) (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (ri : TotallyRealFunctoriality.ReInd) (rr : TotallyRealFunctoriality.ReRes) (bf : CyclicBaseChange.BcF) : WtC :=
  fun _ _ _ _ _ _ h _ _ uA uA' => ⟨fun W H => WeightZeroSelfDuality.res_cl I aw bw ri rr bf h uA uA' W H,
    fun W H => WeightZeroSelfDuality.ind_cl aw ri h uA uA' W H⟩
end ModularityOverCMFields
end
end
section
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
structure Core : Prop where
  lift : Lift'
  localGlobalPower : LGp
structure WeightZeroAssemblyHypotheses : Prop where
  setup : Setup
  bigC : BigImageTrichotomyCM
  imIrr : ImIrr
  loc4 : Loc4Of
  ex : SphericalBaseChangeExactCM
  tmp : WeightZeroTempered
namespace ModularityAssembly
theorem w0 : WeightZeroOrTowerImplication := weightZeroImplication_of_multiplicityOne op.core.gl BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂
theorem wt : WtC := wtC op.core.gl op.aiW op.bcW op.op4.op3.reI' CyclicBaseChange.T.reRes (CyclicBaseChange.bcF op.core.gl)
theorem cusp : TotallyRealModularity.CuspCM := TotallyRealModularity.cuspCMOf TotallyRealModularity.chebotarevDegreeOne_holds
theorem seed : Seed := seedOf RamanujanSelberg.parU op.op4.op3.supercuspidalCorrespondenceExists_holds op.op4.op3.op2.smF op.op4.op3.recS op.aiW op.op4.op3.X2' TotallyRealModularity.cc cusp w0 wt
theorem potentialModularityGaloisCMField_of_baseChange (e : SphericalBaseChangeExactCM) : PotentialModularityGaloisCMField :=
  potentialModularity_galois_cmField_implication ⟨op.core.gl, op.op4.op3.supercuspidalCorrespondenceExists_holds⟩ LocalLanglandsCorrespondence.Top.theoremC TotallyRealModularity.chebotarevDegreeOne_holds cusp TotallyRealModularity.baseChangeInductionTraces_holds op.bcW w0 wt e
theorem cmFieldConclusion_of_sphericalBaseChange (e : SphericalBaseChangeExactCM) : EGc := egcOf op.aiW op.bcW TotallyRealModularity.adj (CyclicBaseChange.bcF op.core.gl) TotallyRealModularity.trEq' TotallyRealModularity.baseChangeInductionTraces_holds TotallyRealModularity.cc w0 wt e
theorem cmCriterionAlgClosure_holds : TotallyRealModularity.X.CMCriterionAlgClosure := TotallyRealModularity.X.cmCriterionAlgClosureOfInputs_holds (TotallyRealModularity.X.reductionEndomorphismsOfInputs_holds TotallyRealModularity.X.ker (TotallyRealModularity.X.endOf TotallyRealModularity.X.ker) TotallyRealModularity.X.gal) TotallyRealModularity.X.lif TotallyRealModularity.X.rat
theorem cmFieldAuxiliaryStatement_holds : STc := satoTate_cmField_implication TotallyRealModularity.dn CyclicBaseChange.satoTate2 CyclicBaseChange.primeIdealThm TotallyRealModularity.gm TotallyRealModularity.quad
theorem mod2 (L : Lift') (o : WeightZeroAssemblyHypotheses) : ModularAtConjugateGoodPlaces := mod2Of TotallyRealModularity.gm o.setup (chainOf L o.tmp seed o.imIrr) (potentialModularityGaloisCMField_of_baseChange o.ex) (cmFieldConclusion_of_sphericalBaseChange o.ex)
theorem modularity_of_weightZeroAssembly (c : Core) (o : WeightZeroAssemblyHypotheses) : EllipticModularityOverCMFields := modTOf (EllipticTateModule.UnitaryHeckeCharacterCM.partialLFunction_entire RankinSelbergTheory.Main.part BaseChangeAndInduction.Main.glob)
  (modFOf cmCriterionAlgClosure_holds EllipticTateModule.UnitaryHeckeCharacterCM.asm' o.bigC (mod2 c.lift o) (o.loc4 c.localGlobalPower))
end ModularityAssembly
theorem final_of (o : WeightZeroAssemblyHypotheses) (c : Core) : Main := (mainOf (ModularityAssembly.modularity_of_weightZeroAssembly c o) ModularityAssembly.cmFieldAuxiliaryStatement_holds).1
theorem finalEnd_of (o : WeightZeroAssemblyHypotheses) (h : TwoCharactersForceCM) (c : Core) : ModularityOverCMViaEndomorphismRing := (mainOf (ModularityAssembly.modularity_of_weightZeroAssembly c o) ModularityAssembly.cmFieldAuxiliaryStatement_holds).2 TotallyRealModularity.cmCrit h
end ModularityOverCMFields
end
