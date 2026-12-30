import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.StatementPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part01

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.D
open Module Filter AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.VirtuallySolubleAction Multiplicative Finset MvPowerSeries ProPGrothendieck.MonodromyTensorLemmas.M
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂ twistedCocycle_rel exists_cocycle_with_values₂ onePlusXMulPderiv)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MonodromyTensorLemmas.K (IsSlotTensor ac PreservesLinesSemilinearly od lf wg)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical Matrix
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {ev : Pt p h} {D : CharacterVariety.DerivationFamily p h}
theorem coeff_derivation_eq_sum (d : CharacterVariety.IsInvariantDerivation D) (x f e) : coeff e (D x f) = ∑ j, x (Pi.single j 1) * (e j * coeff e f + (e j + 1) * coeff (e + .single j 1) f) := by
  obtain ⟨D', d', q⟩ := exists_dr_proj_eq_klD (p := p) (h := h)
  let T : Dual ℤ_[p] (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] padicIntMvPowerSeries p h := ⟨⟨fun x => D' x f, by simp⟩, by simp⟩
  rw [show D x f = T x from (eq_top_of_isClosed_of_groupElement_mem (LinearMap.eqLocus (D x).toLinearMap (D' x).toLinearMap) (isClosed_eq (d x).1 (d' x).1) fun a => ((d x).2 a).trans ((d' x).2 a).symm).ge (Submodule.mem_top (x := f)), congrArg T (dual_eq_sum_smul_proj x), map_sum, map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, map_smul, show T _ = _ from q j f, IR.kl_co]; rfl
def homogeneousPartCondition (i : ℕ) (f : padicIntMvPowerSeries p h) : Prop := ∀ e, e.degree < i → coeff e f = 0
def homogeneousPartPoly (i : ℕ) (f : padicIntMvPowerSeries p h) : MvPolynomial (Fin h) ℤ_[p] := ∑ e ∈ univ.finsuppAntidiag i, .monomial e (coeff e f)
theorem coeff_homogeneousPartPoly (i) (f : padicIntMvPowerSeries p h) (e) : (homogeneousPartPoly i f).coeff e = if e.degree = i then coeff e f else 0 := by simp [homogeneousPartPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finsupp.degree_eq_sum]
theorem order_condition_foldr_derivation (d : CharacterVariety.IsInvariantDerivation D) {B : Submodule ℤ_[p] (Fin h → ℤ_[p])} {P : ℕ → padicIntMvPowerSeries p h → Prop} (e : ∀ i f, P i f ↔ homogeneousPartCondition i f ∧ ∀ ξ, (∀ b ∈ B, ξ ⬝ᵥ b = 0) → (homogeneousPartPoly i f).eval ξ = 0) (l : List _) (o : ∀ x ∈ l, B ≤ LinearMap.ker x) {f} :
    ∀ i, P (i + l.length) f → P i (l.foldr (D ·) f) := by
  induction' l with x l ih <;> intro i q
  · exact q
  obtain ⟨u, v⟩ := (e ..).1 (ih (fun y m => o y (.tail _ m)) (i + 1) (by rwa [add_right_comm]))
  rw [List.foldr_cons]
  generalize List.foldr _ f l = f at u v
  refine (e ..).2 ⟨fun a m => by rw [coeff_derivation_eq_sum d]; exact sum_eq_zero fun j _ => by rw [u a (by omega), u _ (by simpa)]; simp, fun ξ m => ?_⟩
  have c (P : MvPolynomial (Fin h) ℤ_[p]) s (q : s = P.aeval fun j => Polynomial.C (ξ j) + Polynomial.C (x (Pi.single j 1)) * .X) : (∀ t, s.eval t = P.eval fun j => ξ j + x (Pi.single j 1) * t) ∧ s.derivative.eval 0 = (∑ j, x (Pi.single j 1) • P.pderiv j).eval ξ := by
    subst q
    induction' P using MvPolynomial.induction_on with _ _ _ a b _ j a
    exacts [by simp, by simp [a, b, sum_add_distrib], by simp [a, sum_add_distrib, Pi.single_apply, mul_left_comm _ (ξ j), ← mul_sum]; ring]
  obtain ⟨c1, c2⟩ := c (homogeneousPartPoly (i + 1) f) _ rfl
  rw [Polynomial.funext (q := 0) fun t => (c1 t).trans ((v _ fun b r => ?_).trans Polynomial.eval_zero.symm)] at c2
  · refine .trans (congrArg _ (MvPolynomial.ext _ _ fun a => ?_)) (c2.symm.trans (by simp))
    simp only [coeff_homogeneousPartPoly, coeff_derivation_eq_sum d, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_pderiv, map_add, Finsupp.degree_single, add_left_inj]
    split_ifs with r
    exacts [by simp [u a (by omega), mul_comm], by simp]
  have := (DFunLike.congr_fun (dual_eq_sum_smul_proj x) b).symm.trans (o x (.head _) r)
  exact (add_dotProduct ..).trans (by simp_all [dotProduct, mul_right_comm _ t, ← sum_mul])
theorem le_order_iff_homogeneousPartCondition {i : ℕ} {f : padicIntMvPowerSeries p h} : i ≤ (MvPowerSeries.map (zC p) f).order ↔ homogeneousPartCondition i f := ⟨fun o e m => IR.padicInt_to_padicComplex_injective ((coeff_of_lt_order ((Nat.cast_lt.2 m).trans_le o)).trans (map_zero _).symm), fun o => nat_le_order fun e m => by simp [o e m]⟩
theorem monodromyOrbit_holds : JetsAtOriginLemma := by
  rintro p _ h Y δ D ev i _ rfl d l
  obtain rfl := level_zero_iff_constantCoeff.1 l
  simp only [od, le_iInf_iff, le_order_iff_homogeneousPartCondition]
  have s (B : Submodule ..) (l : List _) (o : ∀ x ∈ l, B ≤ LinearMap.ker x) y (v : homogeneousPartCondition l.length (δ y)) (z : ∀ ξ, (∀ b ∈ B, ξ ⬝ᵥ b = 0) → (homogeneousPartPoly l.length (δ y)).eval ξ = 0) : zC p (constantCoeff (l.foldr (D ·) (δ y))) = 0 := by simpa [homogeneousPartPoly, map_eq_zero_iff _ IR.padicInt_to_padicComplex_injective] using (order_condition_foldr_derivation d (B := B) (fun _ _ => .rfl) l o 0 (by rw [zero_add]; exact ⟨v, z⟩)).2 0 (by simp)
  have t B (o : ∀ y, homogeneousPartCondition i (δ y)) : HasOrderAlong δ D B ((zC p).comp constantCoeff) i := fun l y u r => s B l u y (fun e m => o y e (m.trans r)) fun ξ _ => by rw [MvPolynomial.ext _ 0 fun a => (coeff_homogeneousPartPoly ..).trans (ite_eq_right_iff.2 fun q => o y a (q ▸ r)), map_zero]
  refine ⟨⟨fun o y => ?_, t ⊥⟩, fun o B n => ((t B o).ex n).elim fun l ⟨y, u, r, z⟩ => by_contra fun q => z (s B l u y (r ▸ o y) fun ξ m => IR.padicInt_to_padicComplex_injective (by
    simpa [homogeneousPartPoly, lf, MvPolynomial.eval_monomial, Finsupp.prod_fintype, r] using congrFun (by_contra fun k => q ⟨ξ, m, k⟩) y))⟩
  replace o (l : List _) (r) : constantCoeff (l.foldr (D ·) (δ y)) = 0 := IR.padicInt_to_padicComplex_injective ((o l y (by simp) r).trans (map_zero _).symm)
  generalize δ y = f at o
  clear t
  induction' i with i ih generalizing f <;> intro e m
  · omega
  by_cases z : e = 0
  · exact z ▸ o [] (by simp)
  obtain ⟨j, r⟩ := Finsupp.ne_iff.1 z
  obtain ⟨e, rfl⟩ : ∃ d', e = d' + .single j 1 := ⟨_, (Finsupp.sub_add_single_one_cancel r).symm⟩
  simpa [coeff_derivation_eq_sum d, Pi.single_apply, ih f (fun l r => o l (by omega)) e (by simpa using m), Nat.cast_add_one_ne_zero] using ih (D (.proj j) f) (fun l r => by have := o (l ++ [LinearMap.proj j]) (by simpa); rwa [List.foldr_append] at this) e (by simpa using m)
end ProPGrothendieck.MonodromyTensorLemmas.D
