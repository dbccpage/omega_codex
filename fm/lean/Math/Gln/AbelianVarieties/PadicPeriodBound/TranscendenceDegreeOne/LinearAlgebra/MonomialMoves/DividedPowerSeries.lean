import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.CyclicPolynomials
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsAtReading

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open MvPolynomial JetModuleSystems.Vl
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {σ ι κ μ ν k S S' : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
  [CommRing k] [CommRing S] [CommRing S']
theorem support_apply_coeff_subset (φ : (σ →₀ ℕ) → k →+ S) (P : MvPolynomial σ k) : (Function.support fun d => φ d (P.coeff d)) ⊆ P.support :=
  fun d h => mem_support_iff.2 fun z => h (by simp only [z, map_zero])
def prA (φ : (σ →₀ ℕ) → k →+ S) : MvPolynomial σ k →+ S := .mk' (fun P => ∑ᶠ d, φ d (P.coeff d)) fun P Q => by
  simp only [show ∀ d, (P + Q).coeff d = P.coeff d + Q.coeff d from fun d => (lcoeff k d).map_add P Q, map_add]
  exact finsum_add_distrib ((Finset.finite_toSet _).subset (support_apply_coeff_subset φ P)) ((Finset.finite_toSet _).subset (support_apply_coeff_subset φ Q))
theorem pairingAdd_monomial (φ : (σ →₀ ℕ) → k →+ S) (d a) : prA φ (monomial d a) = φ d a :=
  (finsum_eq_single _ d fun e n => by rw [coeff_monomial, if_neg n.symm, map_zero]).trans (by rw [coeff_monomial, if_pos rfl])
def pr (n : (σ →₀ ℕ) → S) : MvPolynomial σ ℤ →+ S := prA fun d => zmultiplesHom S (n d)
theorem coeffSum_eq_sum_support (n : (σ →₀ ℕ) → S) (P) : pr n P = ∑ d ∈ P.support, P.coeff d • n d := finsum_eq_sum_of_support_subset _ (support_apply_coeff_subset _ P)
theorem pairing_monomial₂ (n : (σ →₀ ℕ) → S) (d a) : pr n (monomial d a) = a • n d := pairingAdd_monomial _ _ _
def pr₂ (n n' : (σ →₀ ℕ) → S) : MvPolynomial σ (MvPolynomial σ ℤ) →+ S := prA fun d => (AddMonoidHom.mulLeft (n d)).comp (pr n')
theorem pr₂_mul (n n' : (σ →₀ ℕ) → S) (P Q) : pr₂ n n' (MvPolynomial.map C P * C Q) = pr n P * pr n' Q := by
  induction P using induction_on' with
  | monomial d a =>
    rw [map_monomial, mul_comm, C_mul_monomial, pr₂, pairingAdd_monomial, pairing_monomial₂, mul_comm Q, C_mul']
    simp only [map_zsmul, smul_mul_assoc]; rfl
  | add P P' a b => simp only [map_add, add_mul, a, b]
def dv (F : MvPowerSeries σ S) (d : σ →₀ ℕ) : S := (∏ i, (d i).factorial : ℕ) * MvPowerSeries.coeff d F
theorem pr₂_sh (F G : MvPowerSeries σ S) (P) : pr₂ (dv F) (dv G) (sh P) = pr (dv (F * G)) P := by
  induction P using induction_on' with
  | add P P' a b => simp only [map_add, a, b]
  | monomial a z =>
    rw [pairing_monomial₂, show monomial a z = z • monomial a (1 : ℤ) by simp [smul_monomial], map_zsmul, map_zsmul, dv, MvPowerSeries.coeff_mul, Finset.mul_sum]
    congr 1
    refine (finsum_eq_sum_of_support_subset (s := (Finset.HasAntidiagonal.antidiagonal a).image Prod.fst) _ fun s h => ?_).trans
      ((Finset.sum_image fun p h q h' e => Prod.ext e (add_left_cancel (a := p.1) ((Finset.HasAntidiagonal.mem_antidiagonal.1 h).trans
        (e ▸ (Finset.HasAntidiagonal.mem_antidiagonal.1 h').symm)))).trans (Finset.sum_congr rfl fun p h => ?_))
    · have : s ≤ a := fun v => not_lt.1 fun l => h (by
        simp only [sh_mon]; rw [Finset.prod_eq_zero (Finset.mem_univ v) (by rw [Nat.choose_eq_zero_of_lt l, Nat.cast_zero]), map_zero, map_zero])
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(s, a - s), Finset.HasAntidiagonal.mem_antidiagonal.2 (add_tsub_cancel_of_le this), rfl⟩)
    · rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 h, sh_mon, add_tsub_cancel_left]
      change dv F p.1 * pr _ _ = _
      simp only [pairing_monomial₂, dv, Finsupp.add_apply, add_comm (p.1 _), ← Nat.add_choose_mul_factorial_mul_factorial, Finset.prod_mul_distrib, zsmul_eq_mul]
      push_cast; ring
variable {T T' : Matrix ι ι (MvPolynomial σ ℤ)}
theorem map_pairing_mul (T T' : Matrix ι ι (MvPolynomial σ ℤ)) (n n' : (σ →₀ ℕ) → S) :
    T.map (pr n) * T'.map (pr n') = (T.map (MvPolynomial.map C) * T'.map C).map (pr₂ n n') ∧
      T'.map (pr n') * T.map (pr n) = (T'.map C * T.map (MvPolynomial.map C)).map (pr₂ n n') := by
  constructor <;> ext <;> simp only [Matrix.mul_apply, map_apply, map_sum]
  · simp only [pr₂_mul]
  · exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm (C _), pr₂_mul, mul_comm]
def OneP (T : Matrix ι ι (MvPolynomial σ ℤ)) : Prop := T.map constantCoeff = 1 ∧ T.map sh = T.map (MvPolynomial.map C) * T.map C
theorem pairing_dividedPowers_C (s : S) (P : MvPolynomial σ ℤ) : pr (dv (MvPowerSeries.C s)) P = constantCoeff P • s := by
  induction P using induction_on' with
  | add P P' a b => simp only [map_add, a, b, add_smul]
  | monomial a z => rw [pairing_monomial₂, constantCoeff_monomial]; by_cases h : a = 0 <;> simp [dv, MvPowerSeries.coeff_C, h]
theorem OneP.C (h : OneP T) (s : S) : T.map (pr (dv (MvPowerSeries.C s))) = s • 1 := by
  ext y x
  rw [map_apply, pairing_dividedPowers_C, show constantCoeff (T y x) = _ from congrFun₂ h.1 y x]; simp [one_apply]
def OneP.hs (h : OneP T) (S : Type) [CommRing S] : MvPowerSeries σ S →+* Matrix ι ι S where
  toFun F := T.map (pr (dv F))
  map_one' := (h.C 1).trans (one_smul _ _)
  map_mul' F G := by rw [(map_pairing_mul _ _ _ _).1, ← h.2]; ext; exact (pr₂_sh _ _ _).symm
  map_zero' := by ext; simp [coeffSum_eq_sum_support, dv]
  map_add' F G := by ext; simp [coeffSum_eq_sum_support, dv, mul_add, Finset.sum_add_distrib]
theorem OneP.hs_apply (h : OneP T) (F : MvPowerSeries σ S) : h.hs S F = T.map (pr (dv F)) := rfl
theorem OneP.hs_map (h : OneP T) (f : S →+* S') (F) : (h.hs S F).map f = h.hs S' (MvPowerSeries.map f F) := by
  ext; simp [hs_apply, coeffSum_eq_sum_support, dv]
theorem OneP.hs_congr (h : OneP T) {w : ℕ} (l : ∀ y x, (T y x).totalDegree ≤ w) {F G : MvPowerSeries σ S}
    (e : ∀ d : σ →₀ ℕ, d.degree ≤ w → MvPowerSeries.coeff d F = MvPowerSeries.coeff d G) : h.hs S F = h.hs S G := by
  ext y x
  exact (coeffSum_eq_sum_support _ _).trans ((Finset.sum_congr rfl fun d m => by
    rw [dv, dv, e d (le_trans (le_totalDegree m) (l y x))]).trans (coeffSum_eq_sum_support _ _).symm)
theorem OneP.hs_pow (h : OneP T) {w : ℕ} (l : ∀ y x, (T y x).totalDegree ≤ w) {F : MvPowerSeries σ S} (e : MvPowerSeries.constantCoeff F = 0) :
    h.hs S (F ^ (w + 1)) = 0 := (h.hs_congr l fun _ m =>
      MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) (by rw [e, pow_one]) (by omega)).trans (map_zero _)

variable (ψ : S →+* Matrix ν ν k)
theorem via_smul' (s : S) (t : Matrix κ ι S) : via ψ (s • t) = via ψ t * oneKronecker ι (ψ s) := by rw [oneKronecker, ← via_smul, ← via_mul, Matrix.mul_smul, Matrix.mul_one]
def blkH {A R : Type} [Fintype A] [Ring R] [DecidableEq κ] {e : A → Matrix κ κ S} (h : CompleteOrthogonalIdempotents e) (φ : R →+* Matrix ι ι S) :
    (A → R) →+* Matrix (κ × ι) (κ × ι) S where
  toFun F := ∑ x, e x ⊗ₖ φ (F x)
  map_one' := by
    rw [← one_kronecker_one, ← h.complete]; ext; simp [Matrix.sum_apply, Finset.sum_mul]
  map_mul' F G := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul]
    exact Finset.sum_congr rfl fun x _ => ((Finset.sum_eq_single x (fun y _ n => by rw [h.ortho n, zero_kronecker]) (by simp)).trans
      (by rw [(h.idem x).eq, Pi.mul_apply, map_mul])).symm
  map_zero' := by simp
  map_add' F G := by simp [kronecker_add, Finset.sum_add_distrib]
theorem blk_unit {A : Type} [Fintype A] [DecidableEq κ] {e : A → Matrix κ κ S} (h : CompleteOrthogonalIdempotents e) (o : OneP T) {w : ℕ}
    (l : ∀ y x, (T y x).totalDegree ≤ w) (F : A → MvPowerSeries σ S) (u : IsUnit (ψ (∏ x, MvPowerSeries.constantCoeff (F x)))) :
    IsUnit (via ψ (blkH h (o.hs S) F)) := by
  let Λ := (blockMatrixHom ψ _).comp (blkH h (o.hs S))
  let c : A → MvPowerSeries σ S := fun x => .C (MvPowerSeries.constantCoeff (F x))
  have a : IsUnit (Λ c) := isUnit_of_mul_isUnit_left (y := Λ fun x => .C (∏ y ∈ Finset.univ.erase x, MvPowerSeries.constantCoeff (F y))) (by
    rw [← map_mul, show Λ _ = oneKronecker _ (ψ (∏ x, MvPowerSeries.constantCoeff (F x))) from (congrArg (via ψ) (by
      rw [← map_one (blkH h (o.hs S))]
      refine (Finset.sum_congr rfl fun x _ => ?_).trans Finset.smul_sum.symm
      rw [Pi.mul_apply, ← map_mul, Finset.mul_prod_erase _ (fun y => MvPowerSeries.constantCoeff (F y)) (Finset.mem_univ x), Pi.one_apply, map_one, ← kronecker_smul]
      exact congrArg _ (o.C _))).trans (via_smul ψ _)]
    exact isUnit_one.kronecker u)
  have n : IsNilpotent (Λ (F - c)) := ⟨w + 1, by
    rw [← map_pow, ← map_zero (blockMatrixHom ψ (κ × ι))]
    exact congrArg (via ψ) (Finset.sum_eq_zero fun x _ => by rw [Pi.pow_apply, o.hs_pow l (by simp [c]), kronecker_zero])⟩
  have := n.isUnit_add_left_of_commute a ((Commute.all _ _).map Λ)
  rwa [← map_add, add_sub_cancel] at this
end
section
variable {σ κ S : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] [CommRing S] {N : ℕ} [NeZero N] {ζ : S} {M : Matrix σ σ (ZMod N)}
  {p : (σ → ZMod N) → Matrix κ κ S}
theorem chi_add (h : ζ ^ N = 1) (a b : ZMod N) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := (AddChar.zmodChar N h).map_add_eq_mul a b
theorem sum_chi [IsDomain S] (h : IsPrimitiveRoot ζ N) (y : σ → ZMod N) : ∑ μ, ζ ^ (y ⬝ᵥ μ).val = if y = 0 then (card (σ → ZMod N) : S) else 0 := by
  split_ifs with z
  · simp [z]
  · obtain ⟨i, n⟩ := Function.ne_iff.1 z
    have := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod N) : σ → ZMod N)) fun μ => ζ ^ (y ⬝ᵥ μ).val
    simp only [Equiv.coe_addRight, dotProduct_add, chi_add h.1, ← Finset.sum_mul, dotProduct_single, mul_one] at this
    by_contra k
    exact n ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt (h.2 _ (mul_left_cancel₀ k (this.trans (mul_one _).symm))) (ZMod.val_lt _)))
variable (ζ M p) in
def CharacterBlockMatrix (x : σ → ZMod N) : Matrix κ κ S := ∑ μ, ζ ^ (x ⬝ᵥ M *ᵥ μ).val • p μ
theorem characterBlock_mul (h : ζ ^ N = 1) (a : ∀ μ μ', p (μ + μ') = p μ * p μ') (x μ) : CharacterBlockMatrix ζ M p x * p μ = ζ ^ (-x ⬝ᵥ M *ᵥ μ).val • CharacterBlockMatrix ζ M p x := by
  rw [CharacterBlockMatrix, Finset.sum_mul, Finset.smul_sum, ← Equiv.sum_comp (Equiv.addRight μ) fun μ' => ζ ^ (-x ⬝ᵥ M *ᵥ μ).val • ζ ^ (x ⬝ᵥ M *ᵥ μ').val • p μ']
  exact Finset.sum_congr rfl fun μ' _ => by
    rw [Equiv.coe_addRight, smul_smul, ← chi_add h, smul_mul_assoc, a, mulVec_add, dotProduct_add, neg_dotProduct, neg_add_cancel_comm_assoc]
theorem characterBlocks_completeOrthogonalIdempotents [IsDomain S] (h : IsPrimitiveRoot ζ N) (m : IsUnit M) (a : ∀ μ μ', p (μ + μ') = p μ * p μ') (o : p 0 = 1) {u : S}
    (e : u * card (σ → ZMod N) = 1) : CompleteOrthogonalIdempotents fun x => u • CharacterBlockMatrix ζ M p x := by
  have k : ∀ x x', CharacterBlockMatrix ζ M p x * CharacterBlockMatrix ζ M p x' = (if x = x' then (card (σ → ZMod N) : S) else 0) • CharacterBlockMatrix ζ M p x := fun x x' => by
    rw [CharacterBlockMatrix.eq_1 _ _ _ x', Finset.mul_sum]
    simp only [mul_smul_comm, characterBlock_mul h.1 a, smul_smul, ← chi_add h.1, ← add_dotProduct, ← Finset.sum_smul, dotProduct_mulVec, sum_chi h]
    congr 2
    rw [← add_vecMul, ← zero_vecMul M, (vecMul_injective_of_isUnit m).eq_iff, add_neg_eq_zero]; exact propext eq_comm
  refine ⟨⟨fun x => ?_, fun x x' n => ?_⟩, ?_⟩
  · change u • CharacterBlockMatrix ζ M p x * u • CharacterBlockMatrix ζ M p x = u • CharacterBlockMatrix ζ M p x
    rw [smul_mul_smul_comm, k, if_pos rfl, smul_smul, mul_assoc, e, mul_one]
  · change u • CharacterBlockMatrix ζ M p x * u • CharacterBlockMatrix ζ M p x' = 0
    rw [smul_mul_smul_comm, k, if_neg n, zero_smul, _root_.smul_zero]
  · simp only [← Finset.smul_sum, CharacterBlockMatrix]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, dotProduct_comm _ (M *ᵥ _), sum_chi h]
    rw [Finset.sum_eq_single 0 (fun μ _ n => by
      rw [if_neg fun z => n (mulVec_injective_of_isUnit m (z.trans (mulVec_zero _).symm)), zero_smul]) (by simp), mulVec_zero, if_pos rfl, smul_smul, e, o, one_smul]
theorem free_fac {A G : Type} [AddCommGroup A] [Fintype A] [Group G] (e : κ ≃ G) (s : Multiplicative A →* G) (i : Function.Injective s) :
    ∃ (T : Type) (_ : Fintype T), card T * card A = card κ ∧ ∀ (S : Type) [CommRing S] (E : Matrix κ κ S) (χ : A → S),
      (∀ μ, E * mx S (fun x => e.symm (e x * s (.ofAdd μ))) = χ μ • E) → ∃ (U : Matrix κ T S) (C : Matrix T κ S), E = U * C := by
  haveI : Finite G := .of_equiv _ e
  letI := Fintype.ofFinite (G ⧸ s.range)
  refine ⟨G ⧸ s.range, this, ?_, fun S _ E χ h => ?_⟩
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr e,
      Subgroup.card_eq_card_quotient_mul_card_subgroup s.range, ← Nat.card_congr (MonoidHom.ofInjective i).toEquiv]; rfl
  · have a : ∀ z : κ, ∃ μ : A, (e z : G ⧸ s.range).out * s (.ofAdd μ) = e z := fun z => by
      obtain ⟨⟨_, μ, rfl⟩, q⟩ := QuotientGroup.mk_out_eq_mul s.range (e z)
      exact ⟨-μ.toAdd, by rw [q]; simp⟩
    choose μ a using a
    refine ⟨.of fun y t => E y (e.symm t.out), .of fun t z => if t = e z then χ (μ z) else 0, Matrix.ext fun y z => ?_⟩
    have := congrFun₂ (h (μ z)) y (e.symm (e z : G ⧸ s.range).out)
    rw [mul_functionMatrix, e.apply_symm_apply, a, e.symm_apply_apply] at this
    simpa [Matrix.mul_apply, mul_comm] using this
end

end TranscendenceDegreeOne.E
