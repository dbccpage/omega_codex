import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.ProductOverDivisor
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.EulerProducts₂
open HE HR
open InductionInGroup BrauerInductionTensorProduct InductiveInvariant LocalFrobenius ProductOverDivisor
variable {K R : Type} [Field K] [CommRing R] {p : ℕ} {H H' N H₀ : Subgroup (GK K)} {Z : ValuationSubringSet K} {A : Type} [CommGroup A]
def EulerProductFacts (p : ℕ) (K R : Type) [Field K] [CommRing R] : Prop := ∀ (H : Subgroup (GK K)) Z (κ κ' : GK K → R[X]), IsOpenGaloisSubgroup₂ H → (∀ n t n' t', IsNormalizedPolynomialClassFunction H Z κ → IsNormalizedPolynomialClassFunction H Z κ' → HasLFunctionTopTerm p H Z κ n t →
    (HasLFunctionTopTerm p H Z κ n' t' → n' = n ∧ t' = t) ∧ IsUnit t ∧ (HasLFunctionTopTerm p H Z κ' n' t' ↔ HasLFunctionTopTerm p H Z (κ * κ') (n + n') (t * t'))) ∧
  ∀ H' ≤ H, IsOpenGaloisSubgroup₂ H' → H.carrier ∩ InertiaOff₂ Z ⊆ H' → IsNormalizedPolynomialClassFunction H' Z κ' → (∀ g : H, κ g = ik H' H κ' g) → IsNormalizedPolynomialClassFunction H Z κ ∧ ∀ P Q, IsLFunctionQuotient p H Z κ P Q ↔ IsLFunctionQuotient p H' Z κ' P Q
theorem eulerFactorFunction_mul {κ κ' : GK K → R[X]} (a : IsNormalizedPolynomialClassFunction H Z κ) (b : IsNormalizedPolynomialClassFunction H Z κ') : IsNormalizedPolynomialClassFunction H Z (κ * κ') := fun g hg =>
  ⟨by rw [Pi.mul_apply, mul_coeff_zero, (a g hg).1, (b g hg).1, mul_one], fun h hh =>
    ⟨by rw [Pi.mul_apply, Pi.mul_apply, ((a g hg).2 h hh).1, ((b g hg).2 h hh).1],
     fun i => by rw [Pi.mul_apply, Pi.mul_apply, ((a g hg).2 h hh).2 i, ((b g hg).2 h hh).2 i]⟩⟩
theorem cf_congr₂ {κ κ' : GK K → R[X]} (a : IsNormalizedPolynomialClassFunction H Z κ) (e : ∀ g : H, κ' g = κ g) : IsNormalizedPolynomialClassFunction H Z κ' := fun g hg => by
  have e' : ∀ g ∈ H, κ' g = κ g := fun g hg => e ⟨g, hg⟩
  refine ⟨by rw [e' g hg, (a g hg).1], fun h hh => ?_⟩
  rw [e' g hg, e' _ (H.mul_mem hg hh), e' _ (H.mul_mem (H.mul_mem hh hg) (H.inv_mem hh))]
  exact (a g hg).2 h hh
theorem cf_k2_of_trivial_on_iz {d d' : ℕ} {f : MatrixValuedFunction (GK K) R d} {W : MatrixValuedFunction (GK K) R d'} (hf : IsMultiplicativeOn₄ H f) (hW : IsMultiplicativeOn₄ H W)
    (h1 : ∀ g ∈ H, g ∈ InertiaOff₂ Z → f g = 1) (h2 : ∀ g ∈ H, g ∈ InertiaOff₂ Z → W g = 1) : IsNormalizedPolynomialClassFunction H Z (k2 f W) := fun g hg => by
  refine ⟨by rw [coeff_zero_eq_eval_zero, k2, Matrix.eval_charpolyRev], fun h hh => ⟨?_, fun i => ?_⟩⟩
  · show (tn hf hW (⟨h, hh⟩ * ⟨g, hg⟩ * ⟨h, hh⟩⁻¹)).charpolyRev = (tn hf hW ⟨g, hg⟩).charpolyRev
    rw [map_mul, map_mul, charpolyRev_conj₂ _ _ _ (by rw [← map_mul, inv_mul_cancel, map_one])]
  · rw [k2, k2, hf.2 g hg h hh, hW.2 g hg h hh, h1 h hh i, h2 h hh i, mul_one, mul_one]
theorem op_le (h : IsOpenGaloisSubgroup₂ N) (hl : N ≤ H) : IsOpenGaloisSubgroup₂ H := Subgroup.isOpen_mono hl h
def Tr (p : ℕ) (Z : ValuationSubringSet K) (H : Subgroup (GK K)) (κ : GK K → R[X]) (x : Multiplicative ℤ × Rˣ) : Prop :=
  IsOpenGaloisSubgroup₂ H ∧ IsNormalizedPolynomialClassFunction H Z κ ∧ HasLFunctionTopTerm p H Z κ x.1.toAdd x.2
theorem topTerm_inductive (E : LocalFrobeniusFacts p K) (L : EulerProductFacts p K R) (hN : IsOpenGaloisSubgroup₂ N) (hz : H₀.carrier ∩ InertiaOff₂ Z ⊆ N) : IsInductiveInvariant N H₀ (fun H => IsNormalizedPolynomialClassFunction H Z) (Tr (R := R) p Z) where
  uniq a b := by
    have := ((L _ Z _ _ a.1).1 _ _ _ _ a.2.1 a.2.1 b.2.2).1 a.2.2
    exact Prod.ext (Multiplicative.toAdd.injective this.1) (Units.ext this.2)
  one a _ := ⟨op_le hN a, fun g _ => by simp, 1, 1, ⟨by simp, fun n => by simp⟩, by simp⟩
  mul a b := ⟨a.1, eulerFactorFunction_mul a.2.1 b.2.1, ((L _ Z _ _ a.1).1 _ _ _ _ a.2.1 b.2.1 a.2.2).2.2.1 b.2.2⟩
  div {H κ κ' x z} a b c := by
    refine ⟨a.1, c, ((L _ Z _ _ a.1).1 _ _ _ _ a.2.1 c a.2.2).2.2.2 ?_⟩
    have := b.2.2
    rwa [← mul_div_cancel x z] at this
  cg {H κ κ' x} a e := by
    obtain ⟨h, hc, P, Q, hq, hr⟩ := a
    refine ⟨h, cf_congr₂ hc e, P, Q, ⟨hq.1, fun n => ?_⟩, hr⟩
    convert hq.2 n using 3
    exact finprod_congr fun o => finprod_congr fun ho => by rw [e ⟨_, H.inv_mem (E H h _ ho.1.1).1⟩]
  ind h1 h2 h3 a e := by
    have h := op_le hN (h1.trans h2)
    obtain ⟨h', hc, P, Q, hq, hr⟩ := a
    have := (L _ Z _ _ h).2 _ h2 h' (fun g hg => h1 (hz ⟨h3 hg.1, hg.2⟩)) hc e
    exact ⟨h, this.1, P, Q, (this.2 P Q).2 hq, hr⟩
def TopCoefficientProductOverDivisor (p : ℕ) (Z : ValuationSubringSet K) (c : ClosureValuationSubring K → ℤ) (j : Rˣ →* A) (H : Subgroup (GK K)) (κ : GK K → R[X]) (x : A) : Prop :=
  IsOpenGaloisSubgroup₂ H ∧ IsNormalizedPolynomialClassFunction H Z κ ∧ IsInvariantDivisorOff H Z c ∧ ∃ f : GK K → Rˣ, (∀ g ∈ H, (f g : R) = (κ g).leadingCoeff) ∧ x = j (FrobeniusProductOverDivisor p H c f)
theorem ty_cf_lr_of_inter_iz_subset [Nontrivial R] (E : LocalFrobeniusFacts p K) (L : EulerProductFacts p K R) (hN : IsOpenGaloisSubgroup₂ N) (hz : H₀.carrier ∩ InertiaOff₂ Z ⊆ N) {c : ClosureValuationSubring K → ℤ} (hc : IsInvariantDivisorOff H₀ Z c)
    (j : Rˣ →* A) : IsInductiveInvariant N H₀ (fun H => IsNormalizedPolynomialClassFunction H Z) (TopCoefficientProductOverDivisor p Z c j) where
  uniq := by
    rintro H κ _ _ ⟨h, -, d, f, a, rfl⟩ ⟨-, -, -, f', b, rfl⟩
    rw [pd_congr₂ E h d fun g hg => Units.ext ((a g hg).trans (b g hg).symm)]
  one a b := ⟨op_le hN a, fun g _ => by simp, isInvariantDivisorOff_of_le E (op_le hN (a.trans b)) (op_le hN a) b hc, 1, by simp, by simp [FrobeniusProductOverDivisor]⟩
  mul := by
    rintro H κ κ' _ _ ⟨h, c1, d, f, a, rfl⟩ ⟨-, c2, -, f', b, rfl⟩
    refine ⟨h, eulerFactorFunction_mul c1 c2, d, f * f', fun g hg => ?_, by rw [prodOverDivisor_mul d, map_mul]⟩
    rw [Pi.mul_apply, Pi.mul_apply, (leadingCoeff_natDegree_mul_of_isUnit (a g hg ▸ (f g).isUnit) (leadingCoeff_ne_zero.1 (b g hg ▸ (f' g).ne_zero))).1,
      Units.val_mul, a g hg, b g hg]
  div := by
    rintro H κ κ' _ _ ⟨h, c1, d, f, a, rfl⟩ ⟨-, -, -, f', b, rfl⟩ c2
    refine ⟨h, c2, d, f⁻¹ * f', fun g hg => ?_, by rw [div_eq_iff_eq_mul', ← map_mul, ← prodOverDivisor_mul d, mul_inv_cancel_left]⟩
    have h0 : κ g * κ' g ≠ 0 := leadingCoeff_ne_zero.1 (fun e => (f' g).ne_zero ((b g hg).trans e))
    rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul, b g hg, Pi.mul_apply,
      (leadingCoeff_natDegree_mul_of_isUnit (a g hg ▸ (f g).isUnit) (right_ne_zero_of_mul h0)).1, ← a g hg, Units.inv_mul_cancel_left]
  cg := by
    rintro H κ κ' _ ⟨h, c1, d, f, a, rfl⟩ e
    exact ⟨h, cf_congr₂ c1 e, d, f, fun g hg => by rw [a g hg, e ⟨g, hg⟩], rfl⟩
  ind := by
    rintro H H' κ κ' _ h1 h2 h3 ⟨h', c1, d', f', a, rfl⟩ e
    have h := op_le hN (h1.trans h2)
    have hz' : H.carrier ∩ InertiaOff₂ Z ⊆ H' := fun g hg => h1 (hz ⟨h3 hg.1, hg.2⟩)
    have d := isInvariantDivisorOff_of_le E (op_le h h3) h h3 hc
    have hu : ∀ g ∈ H', IsUnit (κ' g).leadingCoeff := fun g hg => a g hg ▸ (f' g).isUnit
    have : ∀ g, ∃ u : Rˣ, g ∈ H → (u : R) = (κ g).leadingCoeff := fun g => by
      by_cases hg : g ∈ H
      · have := fi h'
        obtain ⟨ι, _, y, m, rp, hm, -, e'⟩ := exists_inducedFactor_eq_prod_expand (H'.subgroupOf H) ⟨g, hg⟩
        have hi := fun i => hu _ ((rp.2.2 i _).1 dvd_rfl)
        have : IsUnit (κ g).leadingCoeff := by
          rw [e ⟨g, hg⟩, ik_eq_ig_subgroupOf, e']
          exact (leadingCoeff_natDegree_prod_expand _ m hm hi).1.symm ▸ IsUnit.prod_univ_iff.2 hi
        exact ⟨this.unit, fun _ => rfl⟩
      · exact ⟨1, fun h => absurd h hg⟩
    choose f hf using this
    refine ⟨h, ((L _ Z _ _ h).2 _ h2 h' hz' c1 e).1, d, f, hf, ?_⟩
    rw [FrobeniusProductOverDivisor, fp H _ (finite_mulSupport_zpow_divisor d'.2.1 _)]
    refine congrArg j (finprod_congr fun o => ?_)
    rw [finprod_congr fun o' : PlaceOrbitQuotient H' => finprod_congr fun ho : ∃ g ∈ H, act g o.out = o'.out =>
      congrArg (f' (fr p H' o'.out)⁻¹ ^ ·) (show c o'.out = c o.out by obtain ⟨g, hg, e⟩ := ho; rw [← e, d.1 g hg])]
    by_cases h0 : c o.out = 0
    · simp only [h0, zpow_zero, finprod_one]
    have ho := d.2.2 _ h0
    have hm := H.inv_mem (E H h _ ho.1).1
    obtain ⟨T, hT, e'⟩ := bij E h h' h2 hz' ho c1 hu ⟨_, hm⟩ rfl
    simp only [← hT]
    rw [finprod_mem_finset_eq_prod, Finset.prod_zpow]
    congr 1
    refine Units.ext ?_
    rw [hf _ hm, e ⟨_, hm⟩, e', Units.coe_prod]
    refine Finset.prod_congr rfl fun x hx => a _ (H'.inv_mem (E H' h' _ ?_).1)
    obtain ⟨g, -, e⟩ := (hT x).1 hx
    exact e ▸ act_ne g ho.1

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.EulerProducts₂
