import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.KummerExtensionAction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.DistinctConstants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.MissedPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.PowerRelationReduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.MobiusCoordinate

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def closureConstantSubfield₂ (p : ℕ) [Fact p.Prime] : Subfield (HE.Cl (RatFunc (ZMod p))) where
  carrier := HE.kSet (K := RatFunc (ZMod p)) p
  zero_mem' := ConstantMapPowerRelations.zeroMem
  one_mem' := ⟨1, le_rfl, one_pow _⟩
  add_mem' := by
    intro x y hx hy
    have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
    obtain ⟨n, hn, hxn⟩ := hx
    obtain ⟨m, hm, hym⟩ := hy
    refine ⟨n * m, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [add_pow_char_pow, HitPointsOnLine.pow_prime_pow_mul_eq_self hxn m, Nat.mul_comm, HitPointsOnLine.pow_prime_pow_mul_eq_self hym n]
  neg_mem' := by
    intro x hx
    have := HitPointsOnLine.kSub (ConstantMapPowerRelations.zeroMem (p := p)) hx
    rwa [zero_sub] at this
  mul_mem' := by
    intro x y hx hy
    obtain ⟨n, hn, hxn⟩ := hx
    obtain ⟨m, hm, hym⟩ := hy
    refine ⟨n * m, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [mul_pow, HitPointsOnLine.pow_prime_pow_mul_eq_self hxn m, Nat.mul_comm, HitPointsOnLine.pow_prime_pow_mul_eq_self hym n]
  inv_mem' := fun x hx => ConstantMapPowerRelations.invMem hx

theorem transcendental_closureConstantSubfield_zz (p : ℕ) [Fact p.Prime] :
    Transcendental (closureConstantSubfield₂ p) (HE.ratFuncVariableInClosure (F := ZMod p)) :=
  transcendental_X_of_subset_kSet p (closureConstantSubfield₂ p) (fun x hx => hx)

theorem kz_subset_ratFunc_closure_constants (p : ℕ) [Fact p.Prime] (b : HE.Cl (RatFunc (ZMod p)))
    (hb : b ∈ HE.kz (F := ZMod p) p) :
    b ∈ IntermediateField.adjoin (closureConstantSubfield₂ p) {HE.ratFuncVariableInClosure (F := ZMod p)} := by
  set E := IntermediateField.adjoin (closureConstantSubfield₂ p) {HE.ratFuncVariableInClosure (F := ZMod p)} with hE
  have hzE : HE.ratFuncVariableInClosure (F := ZMod p) ∈ E := IntermediateField.mem_adjoin_simple_self _ _
  have hkE : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, x ∈ E := fun x hx =>
    IntermediateField.algebraMap_mem E (⟨x, hx⟩ : closureConstantSubfield₂ p)
  have polarization_condition : ∀ q : Polynomial (ZMod p), Polynomial.aeval (HE.ratFuncVariableInClosure (F := ZMod p)) q ∈ E := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      rw [Polynomial.aeval_C]
      apply hkE
      refine ⟨1, le_rfl, ?_⟩
      rw [pow_one, ← map_pow, ZMod.pow_card]
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | monomial n a _ =>
      rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      refine mul_mem ?_ (pow_mem hzE _)
      apply hkE
      refine ⟨1, le_rfl, ?_⟩
      rw [pow_one, ← map_pow, ZMod.pow_card]
  have hR : ∀ x : RatFunc (ZMod p), algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) x ∈ E := by
    intro x
    have hq : ∀ q : Polynomial (ZMod p), algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))
        (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) q) = Polynomial.aeval (HE.ratFuncVariableInClosure (F := ZMod p)) q := by
      intro q
      rw [HE.ratFuncVariableInClosure, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
    rw [← RatFunc.num_div_denom x, map_div₀, hq, hq]
    exact div_mem (polarization_condition _) (polarization_condition _)
  let E' : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) := E.toSubfield.toIntermediateField hR
  have hle : HE.kz (F := ZMod p) p ≤ E' := IntermediateField.adjoin_le_iff.mpr (fun x hx => hkE x hx)
  exact hle hb


theorem pow_ne_prod_X_sub_C_zpow {K : Type} [Field K] {m : ℕ} (c : Fin m → K) (hc : Function.Injective c)
    (k : Fin m → ℤ) (r : ℕ) (i₀ : Fin m) (hk : ¬ (r : ℤ) ∣ k i₀) (β : RatFunc K) :
    β ^ r ≠ ∏ i, (algebraMap K[X] (RatFunc K) (X - C (c i))) ^ (k i) := by
  intro h
  have hne : ∀ i, (X - C (c i) : K[X]) ≠ 0 := fun i => X_sub_C_ne_zero (c i)
  let v : IsDedekindDomain.HeightOneSpectrum K[X] :=
    ⟨Ideal.span {X - C (c i₀)}, (Ideal.span_singleton_prime (hne i₀)).mpr (prime_X_sub_C (c i₀)),
      by rw [Ne, Ideal.span_singleton_eq_bot]; exact hne i₀⟩
  have h0 : v.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) (X - C (c i₀))) = WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact v.intValuation_singleton (hne i₀) rfl
  have h1 : ∀ j, j ≠ i₀ → v.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) (X - C (c j))) = 1 := by
    intro j hj
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
    intro hmem
    have hdvd : (X - C (c i₀)) ∣ (X - C (c j) : K[X]) := Ideal.mem_span_singleton.mp hmem
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_X, eval_C, sub_eq_zero] at hdvd
    exact hj (hc hdvd).symm
  have h2 := congrArg (v.valuation (RatFunc K)) h
  rw [map_pow, map_prod, Finset.prod_eq_single i₀ (fun j _ hj => by rw [map_zpow₀, h1 j hj, one_zpow])
    (fun h => absurd (Finset.mem_univ i₀) h), map_zpow₀, h0] at h2
  have h3 := congrArg WithZero.log h2
  rw [WithZero.log_pow, WithZero.log_zpow, WithZero.log_exp] at h3
  apply hk
  refine ⟨-(WithZero.log (v.valuation (RatFunc K) β)), ?_⟩
  have : ((r : ℕ) : ℤ) * WithZero.log (v.valuation (RatFunc K) β) = - k i₀ := by
    rw [← nsmul_eq_mul, h3, smul_eq_mul]; ring
  linarith


theorem kummerExtensionDegreeBound_holds : KummerExtensionDegreeBound := by
  intro p _ m c hcinj hck r hr hrp k hk u hu
  obtain ⟨i₀, hi₀⟩ := hk
  set Fb := closureConstantSubfield₂ p with hFb
  set E := IntermediateField.adjoin Fb {HE.ratFuncVariableInClosure (F := ZMod p)} with hE
  have htr := transcendental_closureConstantSubfield_zz p
  set φ := RatFunc.algEquivOfTranscendental (HE.ratFuncVariableInClosure (F := ZMod p)) htr with hφ
  set a := ∏ i, (HE.ratFuncVariableInClosure (F := ZMod p) - c i) ^ (k i) with ha
  have hzkz : HE.ratFuncVariableInClosure (F := ZMod p) ∈ HE.kz (F := ZMod p) p := IntermediateField.algebraMap_mem _ _
  have hckz : ∀ i, c i ∈ HE.kz (F := ZMod p) p := fun i => IntermediateField.subset_adjoin _ _ (hck i)
  have hakz : a ∈ HE.kz (F := ZMod p) p := prod_mem (fun i _ => zpow_mem (sub_mem hzkz (hckz i)) _)
  set c' : Fin m → Fb := fun i => ⟨c i, hck i⟩ with hc'
  have hc'inj : Function.Injective c' := fun i j h => hcinj (congrArg Subtype.val h)
  have hφt : ∀ i, (E.val (φ (algebraMap Fb[X] (RatFunc Fb) (X - C (c' i))))) = HE.ratFuncVariableInClosure (F := ZMod p) - c i := by
    intro i
    rw [RatFunc.algEquivOfTranscendental_algebraMap, ← Polynomial.aeval_algHom_apply, map_sub, aeval_X, aeval_C]
    rfl
  have hnot : ∀ b : HE.kz (F := ZMod p) p, b ^ r ≠ ⟨a, hakz⟩ := by
    intro b hb
    have hbE : (b : HE.Cl (RatFunc (ZMod p))) ∈ E := kz_subset_ratFunc_closure_constants p b b.2
    apply pow_ne_prod_X_sub_C_zpow c' hc'inj k r i₀ hi₀ (φ.symm ⟨b, hbE⟩)
    apply φ.injective
    apply E.val.injective
    rw [map_pow, map_pow, AlgEquiv.apply_symm_apply, map_prod, map_prod]
    have hb' := congrArg Subtype.val hb
    simp only [IntermediateField.coe_pow] at hb'
    show (b : HE.Cl (RatFunc (ZMod p))) ^ r = _
    rw [hb']
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [map_zpow₀, map_zpow₀, ← hφt i]
    rfl
  set a' : HE.kz (F := ZMod p) p := ⟨a, hakz⟩ with ha'
  have hirr : Irreducible (X ^ r - C a' : (HE.kz (F := ZMod p) p)[X]) :=
    X_pow_sub_C_irreducible_of_prime hr (fun b hb => hnot b hb)
  have hroot : aeval u (X ^ r - C a' : (HE.kz (F := ZMod p) p)[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hu]
    exact sub_eq_zero.mpr rfl
  have hmon : (X ^ r - C a' : (HE.kz (F := ZMod p) p)[X]).Monic := monic_X_pow_sub_C a' hr.ne_zero
  have hmin : minpoly (HE.kz (F := ZMod p) p) u = X ^ r - C a' :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
  have hint : IsIntegral (HE.kz (F := ZMod p) p) u := ⟨_, hmon, hroot⟩
  have hfin : Module.finrank (HE.kz (F := ZMod p) p)
      (IntermediateField.adjoin (HE.kz (F := ZMod p) p) {u}) = r := by
    rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  have hle : HE.kz (F := ZMod p) p ≤ kummerExtensionField p u :=
    IntermediateField.adjoin_le_iff.mpr (fun x hx => IntermediateField.subset_adjoin _ _ (Or.inl hx))
  have hext : IntermediateField.extendScalars hle = IntermediateField.adjoin (HE.kz (F := ZMod p) p) {u} := by
    apply IntermediateField.restrictScalars_injective (RatFunc (ZMod p))
    rw [IntermediateField.extendScalars_restrictScalars]
    exact (IntermediateField.adjoin_adjoin_left (F := RatFunc (ZMod p))
      (S := HE.kSet (K := RatFunc (ZMod p)) p) {u}).symm
  rw [IntermediateField.relfinrank_eq_finrank_of_le hle, hext, hfin]

end G
end PadicSections
