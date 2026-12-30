import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.WeightPreserving
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.SmallSubspaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open MvPolynomial Vl
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open MumfordTateTateForms.AW
section
variable {R K V ι κ : Type} [CommRing R] [Field K] [Fintype ι] [Fintype κ] {mo : ι → V →₀ ℕ}
variable (mo) in
def cy (L : MvPolynomial V R →ₗ[R] κ → R) : Matrix κ ι R := fun y e => L (monomial (mo e) 1) y
variable (mo R) in
def monomialCoefficientMap₂ : MvPolynomial V R →ₗ[R] ι → R := .pi fun d => lcoeff R (mo d)
variable (mo) in
def SupportedOnMonomials (p : MvPolynomial V R) : Prop := ∀ s, p.coeff s ≠ 0 → s ∈ Set.range mo
theorem ncard_eq (B : ι → Prop) [Fintype {z // B z}] : Set.ncard {z | B z} = card {z // B z} := by
  rw [← Nat.card_eq_fintype_card]; rfl
theorem rank_cols (θ : Matrix κ ι K) (B : ι → Prop) (h : ∀ y z, ¬B z → θ y z = 0) : (θ.rank : ℝ) ≤ Set.ncard {z | B z} := by
  have := rank_le_cod (θ := θ) (U := zc K B) (U' := ⊥) fun x a => funext fun y => Finset.sum_eq_zero fun z _ => by
    by_cases b : B z
    exacts [mul_eq_zero_of_right _ (mem_zeroCoordinates_iff.1 a z b), mul_eq_zero_of_left (h y z b) _]
  rw [finrank_bot, Nat.cast_zero, add_zero] at this
  exact ncard_eq B ▸ this.trans (codim_zeroCoordinates_le_card B)
variable (i : mo.Injective)
include i
theorem low_sum {A : Type} [AddCommGroup A] [Module R A] (L : MvPolynomial V R →ₗ[R] A) (p : MvPolynomial V R)
    (h : ∀ s, p.coeff s ≠ 0 → s ∈ Set.range mo ∨ L (monomial s 1) = 0) : ∑ c, p.coeff (mo c) • L (monomial (mo c) 1) = L p := by
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_bij_ne_zero (fun c _ _ => mo c) (fun c _ z => mem_support_iff.2 fun a => z (by rw [a, zero_smul]))
    (fun _ _ _ _ _ _ e => i e) (fun s hs z => ?_) fun c _ _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have q : L (monomial s (p.coeff s)) = p.coeff s • L (monomial s 1) := by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  obtain ⟨c, rfl⟩ := (h s (mem_support_iff.1 hs)).resolve_right fun a => z (by rw [q, a, _root_.smul_zero])
  exact ⟨c, Finset.mem_univ _, q ▸ z, rfl⟩
theorem monomialMatrix_mulVec_coeff (L : MvPolynomial V R →ₗ[R] κ → R) {p} (h : SupportedOnMonomials mo p) : cy mo L *ᵥ monomialCoefficientMap₂ R mo p = L p := by
  rw [← low_sum i L p fun s z => .inl (h s z)]
  ext y; simp [mulVec, dotProduct, cy, monomialCoefficientMap₂, mul_comm]
theorem monomialMatrix_mul_apply (L : MvPolynomial V R →ₗ[R] κ → R) (f : MvPolynomial V R →ₗ[R] MvPolynomial V R) {e} (h : SupportedOnMonomials mo (f (monomial (mo e) 1))) (y) :
    (cy mo L * cy mo (monomialCoefficientMap₂ R mo ∘ₗ f)) y e = cy mo (L ∘ₗ f) y e := congrFun (monomialMatrix_mulVec_coeff i L h) y
theorem exists_supported_coefficientMap_eq (x : ι → R) : ∃ p, SupportedOnMonomials mo p ∧ monomialCoefficientMap₂ R mo p = x :=
  ⟨∑ e, monomial (mo e) (x e), fun s z => by
    rw [coeff_sum] at z
    obtain ⟨e, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    exact ⟨e, by_contra fun n => z (by rw [coeff_monomial, if_neg n])⟩, funext fun d => by simp [monomialCoefficientMap₂, coeff_sum, coeff_monomial, i.eq_iff]⟩
variable [Fintype V]
omit i in
variable (R mo) in
def evL : MvPolynomial V R →ₗ[R] ι → R := .pi fun s => (aeval fun v => (mo s v : R)).toLinearMap
omit i in
theorem monomialMatrix_eval_apply (s e) : cy mo (evL R mo) s e = ∏ v, (mo s v : R) ^ mo e v := by simp [cy, evL, aeval_monomial, Finsupp.prod_fintype]
theorem ev_unit [DecidableEq ι] (l : ∀ e s, s ≤ mo e → s ∈ Set.range mo) (n : ∀ e v, ∀ a : ℕ, 0 < a → a ≤ mo e v → (a : K) ≠ 0) : IsUnit (cy mo (evL K mo)) := by
  let N : ι → MvPolynomial V K := fun a => ∏ v, ∏ r ∈ Finset.range (mo a v), (X v - C (r : K))
  have o : ∀ a, SupportedOnMonomials mo (N a) := fun a s z => l a s fun u => (monomial_le_degreeOf u (mem_support_iff.2 z)).trans ((degreeOf_prod_le _ _ _).trans
    ((Finset.sum_le_sum fun v _ => (degreeOf_prod_le _ _ _).trans (Finset.sum_le_card_nsmul _ _ (if u = v then 1 else 0) fun r _ =>
      (degreeOf_sub_le _ _ _).trans (by rw [degreeOf_C, degreeOf_X]; simp))).trans (by simp)))
  have e : ∀ s a, (cy mo (evL K mo) * Matrix.of fun d a => monomialCoefficientMap₂ K mo (N a) d) s a = ∏ v, ∏ r ∈ Finset.range (mo a v), ((mo s v : K) - r) := fun s a =>
    (congrFun (monomialMatrix_mulVec_coeff i _ (o a)) s).trans (by simp [evL, N])
  generalize (Matrix.of fun d a => monomialCoefficientMap₂ K mo (N a) d) = D at e
  have u : IsUnit (cy mo (evL K mo) * D) := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (mulVecLin _)).2 fun x h => funext fun s => by
    induction' t : ∑ v, mo s v using Nat.strong_induction_on with m ih generalizing s
    have := congrFun h s
    rw [mulVecLin_apply, mulVec, dotProduct, Finset.sum_eq_single s (fun a _ ne => ?_) (by simp), e] at this
    · refine (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 fun r k => ?_)
      have k := Finset.mem_range.1 k
      simpa [k.le] using n s v (mo s v - r) (by omega) (by omega)
    by_cases c : ∀ v, mo a v ≤ mo s v
    · rw [ih _ (t ▸ Finset.sum_lt_sum (fun v _ => c v) (by_contra fun z => ne (i (Finsupp.ext fun v => (c v).eq_or_lt.resolve_right fun w =>
        z ⟨v, Finset.mem_univ _, w⟩)))) a rfl, Pi.zero_apply, mul_zero]
    · obtain ⟨v, c⟩ := not_forall.1 c
      rw [e, Finset.prod_eq_zero (Finset.mem_univ v) (Finset.prod_eq_zero (Finset.mem_range.2 (not_le.1 c)) (sub_self _)), zero_mul])
  rw [isUnit_iff_isUnit_det] at u ⊢
  exact isUnit_of_mul_isUnit_left (det_mul _ D ▸ u)
end

end JetModuleSystems.S
