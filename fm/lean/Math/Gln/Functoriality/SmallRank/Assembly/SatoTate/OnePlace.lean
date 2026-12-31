import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.GaloisEmbeddings
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.GaloisReciprocity
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.SeparatingDirection
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.MassDeterminantBounds
import Gln.Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.BranchingRule
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.Main
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.SeparatingLinearForm
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.GradedRingOfWords
section
open Filter Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
namespace FibreRecurrence
variable {n : ℕ}

def lf (n : ℕ) : IntLaurentPolynomialRing n →+* ShiftOperatorAlgebra n := (AddMonoidAlgebra.lift ℤ (ShiftOperatorAlgebra n) (W n)
  { toFun := fun w => tau (Multiplicative.toAdd w)
    map_one' := rfl
    map_mul' := fun a b => by simp [tau, AddMonoidAlgebra.single_mul_single] }).toRingHom

theorem toShiftOperator_monomial (w : W n) : lf n (laurentMonomial₃ w) = tau w := by
  simp [lf, laurentMonomial₃, AddMonoidAlgebra.lift_single]
  rfl

theorem op_toShiftOperator_eq_sum_smul (hOp : OperatorRules) (F : W n → O) (f : IntLaurentPolynomialRing n) (M : W n) :
    op (lf n f) F M = f.coeff.sum fun w c => c • F (M + w) := by
  obtain ⟨oA, -, -, -, oT, -, oZ, -⟩ := hOp n F
  let H : ShiftOperatorAlgebra n →+ O := { toFun := fun c => op c F M, map_zero' := oZ M, map_add' := fun a b => oA a b M }
  let L : IntLaurentPolynomialRing n →+ O := H.comp (lf n).toAddMonoidHom
  have e : op (lf n f) F M = L f := rfl
  have hL : ∀ w, L (laurentMonomial₃ w) = F (M + w) := fun w => by
    show op (lf n (laurentMonomial₃ w)) F M = _
    rw [toShiftOperator_monomial, oT]
  rw [e]
  conv_lhs => rw [eq_sum_smul_laurentMonomial f]
  rw [map_finsuppSum]
  simp only [map_zsmul, hL]

theorem field_below {A O : Type} [CommRing A] [CommRing O] [IsDomain O] (e : O →+* A) (I : Ideal A)
    (hI : ∀ a : O, e a ∈ I → a = 0) :
    ∃ (Ω : Type) (inst : Field Ω) (π : A →+* Ω), (∀ c ∈ I, π c = 0) ∧ Function.Injective (π.comp e) := by
  obtain ⟨p, hp, hIp, hd⟩ := I.exists_le_prime_disjoint
    ((nonZeroDivisors O).map e.toMonoidHom) (by
      refine Set.disjoint_left.2 fun x hx hS => ?_
      obtain ⟨a, ha, e'⟩ := Submonoid.mem_map.1 hS
      have e'' : e a = x := e'
      exact nonZeroDivisors.ne_zero ha (hI a (e'' ▸ hx)))
  have := hp
  refine ⟨FractionRing (A ⧸ p), inferInstance,
    (algebraMap (A ⧸ p) (FractionRing (A ⧸ p))).comp (Ideal.Quotient.mk p), ?_, ?_⟩
  · intro c hc
    simp [Ideal.Quotient.eq_zero_iff_mem.2 (hIp hc)]
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    by_contra h0
    have h1 : Ideal.Quotient.mk p (e a) = 0 :=
      IsFractionRing.injective (A ⧸ p) (FractionRing (A ⧸ p)) (by simpa using ha)
    have h2 : e a ∈ p := Ideal.Quotient.eq_zero_iff_mem.1 h1
    exact Set.disjoint_left.1 hd h2 (Submonoid.mem_map.2 ⟨a, mem_nonZeroDivisors_of_ne_zero h0, rfl⟩)

theorem desc {Ω : Type} [Field Ω] (ι : O →+* Ω) (hι : Function.Injective ι) (q : ℕ → Ω) (N d : ℕ)
    (hd : d < N) (hq : q d ≠ 0) : ∃ P : O[X], P ≠ 0 ∧ ∀ a : ℕ → O,
      ∑ l ∈ Finset.range N, q l * ι (a l) = 0 → P.sum (fun l c => c * a l) = 0 := by
  let K := FractionRing O
  let j : K →+* Ω := IsFractionRing.lift hι
  have hj : ∀ x : O, j (algebraMap O K x) = ι x := fun x => IsFractionRing.lift_algebraMap hι x
  let _ : Algebra K Ω := j.toAlgebra
  obtain ⟨lam, hlam⟩ : ∃ lam : Module.Dual K Ω, lam (q d) ≠ 0 := by
    by_contra h
    push Not at h
    exact hq ((Module.forall_dual_apply_eq_zero_iff K _).1 h)
  let p : K[X] := ∑ l ∈ Finset.range N, monomial l (lam (q l))
  have hp : ∀ l, p.coeff l = if l < N then lam (q l) else 0 := by
    intro l
    simp only [p, finsetSum_coeff, coeff_monomial]
    simp [Finset.sum_ite_eq', Finset.mem_range]
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors O) p
  set P := IsLocalization.integerNormalization (nonZeroDivisors O) p with hPdef
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have hb0 : algebraMap O K b ≠ 0 := by
    intro h
    exact nonZeroDivisors.ne_zero hbM (hinj (by rw [h, map_zero]))
  have hc : ∀ l, algebraMap O K (P.coeff l) = algebraMap O K b * p.coeff l := by
    intro l
    have := congrArg (fun f => f.coeff l) hb
    simpa [coeff_map, Algebra.smul_def] using this
  have hP0 : P ≠ 0 := by
    intro h
    have := hc d
    rw [h, coeff_zero, map_zero, hp, if_pos hd] at this
    exact (mul_ne_zero hb0 hlam) this.symm
  have hdeg : P.natDegree < N := by
    rw [natDegree_lt_iff_degree_lt hP0, degree_lt_iff_coeff_zero]
    intro m hm
    apply hinj
    rw [hc, hp, if_neg (by omega), mul_zero, map_zero]
  refine ⟨P, hP0, fun a ha => ?_⟩
  rw [sum_over_range' P (by simp) N hdeg]
  apply hinj
  rw [map_zero, map_sum]
  have h1 := congrArg lam ha
  rw [map_sum, map_zero] at h1
  have h2 : ∀ l, lam (q l * ι (a l)) = algebraMap O K (a l) * lam (q l) := by
    intro l
    have : q l * ι (a l) = algebraMap O K (a l) • q l := by
      rw [Algebra.smul_def, ← hj, mul_comm]; rfl
    rw [this, map_smul, smul_eq_mul]
  calc _ = ∑ l ∈ Finset.range N, algebraMap O K b * lam (q l * ι (a l)) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [map_mul, hc, hp, if_pos (Finset.mem_range.1 hl), h2]; ring
    _ = 0 := by rw [← Finset.mul_sum, h1, mul_zero]

end FibreRecurrence
end SchurFunctorLifts.FibreRecurrence₂
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}
namespace LaurentMonomialCoefficients
open LaurentMonomialExponents

theorem complexEval_ofPolynomial (x : Fin n → ℂˣ) (p : MvPolynomial (Fin n) ℤ) :
    evC x (pl p) = MvPolynomial.eval (fun i => (x i : ℂ)) (MvPolynomial.map (Int.castRingHom ℂ) p) := by
  rw [MvPolynomial.eval_map]
  have : (evC x).comp pl = MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i => (x i : ℂ)) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · exact (eq_intCast (((evC x).comp pl).comp MvPolynomial.C) r).trans
        (eq_intCast ((MvPolynomial.eval₂Hom (Int.castRingHom ℂ) fun i => (x i : ℂ)).comp
        MvPolynomial.C) r).symm
    · simp only [RingHom.comp_apply, polyToLaurent_X₂, evalUnits_monomial, MvPolynomial.eval₂Hom_X']
      rw [Finset.prod_eq_single i]
      · simp [er]
      · intro j _ hj; simp [er, hj]
      · simp
  exact congrArg (fun φ : MvPolynomial (Fin n) ℤ →+* ℂ => φ p) this

theorem coeff_mul_laurentMonomial (f : IntLaurentPolynomialRing n) (a w : W n) : (f * laurentMonomial₃ a).coeff w = f.coeff (w - a) := by
  rw [mul_comm, coeff_laurentMonomial_mul]

end LaurentMonomialCoefficients
open LaurentMonomialCoefficients LaurentMonomialExponents

theorem eq_zero_of_complexEval_rootsOfUnity_eq_zero {f : IntLaurentPolynomialRing n} (M l : ℕ) (hM : ∀ w, f.coeff w ≠ 0 → ∀ i, |w i| ≤ M) (hl : 2 * M < l)
    (h : ∀ x : Fin n → ℂˣ, (∀ i, x i ^ l = 1) → evC x f = 0) : f = 0 := by
  have hl0 : 0 < l := by omega
  set g := f * laurentMonomial₃ (M • one n) with hg
  have hgc : ∀ v, g.coeff v ≠ 0 → ∀ i, 0 ≤ v i ∧ v i ≤ 2 * M := by
    intro v hv i
    rw [hg, coeff_mul_laurent_monomial] at hv
    have := hM _ hv i
    have e : (M • one n) i = M := by simp [one_apply]
    rw [Pi.sub_apply, e] at this
    rw [abs_le] at this
    constructor <;> omega
  have hsupp : (↑g.coeff.support : Set (W n)) ⊆ Set.range ew := by
    intro v hv
    have hv' := hgc v (Finsupp.mem_support_iff.1 hv)
    refine ⟨Finsupp.equivFunOnFinite.symm fun i => (v i).toNat, ?_⟩
    ext i
    simp [ew, Int.toNat_of_nonneg (hv' i).1]
  set p : MvPolynomial (Fin n) ℤ := AddMonoidAlgebra.comapDomain ew exponentWeight_injective g with hp
  have hpl : pl p = g := AddMonoidAlgebra.mapDomain_comapDomain hsupp exponentWeight_injective
  set P := MvPolynomial.map (Int.castRingHom ℂ) p
  have hP : P = 0 := by
    refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
      (fun _ => Polynomial.nthRootsFinset l (1 : ℂ)) (fun i => ?_) (fun x hx => ?_)
    · rw [(Complex.isPrimitiveRoot_exp l (by omega)).card_nthRootsFinset,
        MvPolynomial.degreeOf_lt_iff hl0]
      intro m hm
      rw [CompatibilityTheory.MvPolynomial.mem_support_iff, CompatibilityTheory.MvPolynomial.coeff_map] at hm
      have hm' : g.coeff (ew m) ≠ 0 := by
        intro h0
        apply hm
        have : MvPolynomial.coeff m p = g.coeff (ew m) := by
          change (AddMonoidAlgebra.comapDomain ew exponentWeight_injective g).coeff m = _
          rw [AddMonoidAlgebra.coeff_comapDomain, Finsupp.comapDomain_apply]
        rw [this, h0]; simp
      have := (hgc _ hm' i).2
      simp only [ew, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
      omega
    · have hx0 : ∀ i, x i ≠ 0 := fun i h0 => by
        have := (Polynomial.mem_nthRootsFinset hl0 (1 : ℂ)).1 (hx i)
        rw [h0, zero_pow (by omega)] at this
        exact zero_ne_one this
      let xu : Fin n → ℂˣ := fun i => Units.mk0 (x i) (hx0 i)
      have := complexEval_ofPolynomial xu p
      simp only [xu, Units.val_mk0] at this
      rw [← this, hpl, hg, map_mul, h xu (fun i => Units.ext (by
        simpa [xu] using (Polynomial.mem_nthRootsFinset hl0 (1 : ℂ)).1 (hx i))), zero_mul]
  have hp0 : p = 0 := MvPolynomial.map_injective _ (RingHom.injective_int _) (by simpa using hP)
  have : g = 0 := by rw [← hpl, hp0, map_zero]
  rw [hg] at this
  exact (mul_eq_zero.1 this).resolve_right (laurentMonomial_ne_zero _)

theorem eq_zero_of_complexEval_unitary_eq_zero {f : IntLaurentPolynomialRing n} (h : ∀ x : Fin n → ℂˣ, (∀ i, ‖(x i : ℂ)‖ = 1) → evC x f = 0) : f = 0 := by
  let M : ℕ := ∑ w ∈ f.coeff.support, ∑ i, (w i).natAbs
  refine eq_zero_of_complexEval_rootsOfUnity_eq_zero M (2 * M + 1) (fun w hw i => ?_) (by omega) (fun x hx => h x fun i => ?_)
  · have h1 : (w i).natAbs ≤ ∑ j, (w j).natAbs :=
      Finset.single_le_sum (f := fun j => (w j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : ∑ j, (w j).natAbs ≤ M :=
      Finset.single_le_sum (f := fun v => ∑ j, (v j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hw)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans h2
  · have := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (hx i)
    simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this

end SchurFunctorLifts
end
end
section
open Filter Polynomial Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
namespace FibreRecurrence
open LineRecurrenceExtension

theorem recΦ {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n) (β : W n) (r : Fin n) :
    ∑ l ∈ Finset.range (n + 1), (VariableRootPolynomial n).coeff l * g.Φ (β + l • er r) = 0 := by
  have h := recur g.G g.h β r
  simp_rw [← g.hΦ] at h
  have h2 : Del n ^ g.m * ∑ l ∈ Finset.range (n + 1), (VariableRootPolynomial n).coeff l * g.Φ (β + l • er r) = 0 := by
    rw [Finset.mul_sum, ← h]
    exact Finset.sum_congr rfl fun l _ => by ring
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ Del_ne_zero)

end FibreRecurrence
open FibreRecurrence LineRecurrenceExtension in
theorem fib : Fib := by
  intro hOp n R B _ D hn g φ hφ r
  let F : W n → O := fun M => φ (D.b (g.v M))
  obtain ⟨oA, oS, -, -, -, oC, oZ, oP, oL, -⟩ := hOp n F
  let I : Ideal (ShiftOperatorAlgebra n) :=
    { carrier := {c | OperatorAnnihilates c F}
      add_mem' := fun {a b} ha hb => (Filter.Eventually.and ha hb).mono fun M h => by
        rw [oA, h.1, h.2, add_zero]
      zero_mem' := Eventually.of_forall oZ
      smul_mem' := fun c x hx => oL x c hx }
  have hI : ∀ a : O, cst a ∈ I → a = 0 := by
    intro a ha
    have ha' : ∀ᶠ M in deep n, op (cst a) F M = 0 := ha
    obtain ⟨M, hM⟩ := ha'.exists
    rw [oC] at hM
    exact (mul_eq_zero.1 hM).resolve_right (hφ _)
  obtain ⟨Ω, inst, π, hπ, hinj⟩ := field_below cst I hI
  have hkI : ∀ x, lf n (g.k x) - cst (φ x) ∈ I := by
    intro x
    have h : ∀ᶠ M in deep n, op (lf n (g.k x) - cst (φ x)) F M = 0 := by
      filter_upwards [g.mul x] with M hM
      have := congrArg φ hM
      rw [map_mul, map_finsuppSum] at this
      simp only [map_zsmul] at this
      rw [oS, oC, op_toShiftOperator_eq_sum_smul hOp]
      exact sub_eq_zero.2 this.symm
    exact h
  have hk : ∀ x, π (lf n (g.k x)) = π (cst (φ x)) := fun x =>
    sub_eq_zero.1 (by rw [← map_sub]; exact hπ _ (hkI x))
  obtain ⟨P, hP, hPa⟩ := desc (π.comp cst) hinj (fun l => π (lf n ((VariableRootPolynomial n).coeff l))) (n + 1) n
    (by omega) (by simp [coeff_Pz_top_eq_one])
  refine ⟨P, hP, ?_⟩
  have hv : ∀ᶠ M in deep n, ∀ l ∈ Finset.range (n + 1),
      g.k (D.b (g.v (M + l • er r))) = g.Φ (M + l • er r) :=
    (Filter.eventually_all_finset _).2 fun l _ => deep_shift_ev _ g.vΦ
  filter_upwards [hv] with M hM
  rw [oP]
  apply hPa (fun l => F (M + l • er r))
  have e := congrArg (fun y => π (lf n y)) (recΦ g M r)
  simp only [map_sum, map_mul, map_zero] at e
  rw [← e]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [← hM l hl, hk]
  rfl

end SchurFunctorLifts.FibreRecurrence₂
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂.MassSumInduction
variable {n : ℕ}

theorem cs_add {A : Type} [AddCommMonoid A] (c c' : ShiftOperatorAlgebra n) (h : W n → O → A)
    (h0 : ∀ g, h g 0 = 0) (ha : ∀ g x y, h g (x + y) = h g x + h g y) :
    (c + c').coeff.sum h = c.coeff.sum h + c'.coeff.sum h := by
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' h0 ha

theorem cs_single {A : Type} [AddCommMonoid A] (g : W n) (x : O) (h : W n → O → A)
    (h0 : ∀ g, h g 0 = 0) : (AddMonoidAlgebra.single g x : ShiftOperatorAlgebra n).coeff.sum h = h g x := by
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (h0 g)

theorem single0 (g : W n) : (AddMonoidAlgebra.single g (0 : O) : ShiftOperatorAlgebra n) = 0 := by simp

theorem expandOperator_add (m : ℕ) (c c' : ShiftOperatorAlgebra n) : exO m (c + c') = exO m c + exO m c' :=
  cs_add c c' _ (fun g => by simp) (fun g x y => by simp [AddMonoidAlgebra.single_add])

theorem expandOperator_single (m : ℕ) (g : W n) (x : O) :
    exO m (AddMonoidAlgebra.single g x : ShiftOperatorAlgebra n) = AddMonoidAlgebra.single g (ex m x) :=
  cs_single g x _ (fun g => by simp)

theorem expandOperator_zero (m : ℕ) : exO m (0 : ShiftOperatorAlgebra n) = 0 := by simp [exO]

theorem red_add (w : ℤ) (c c' : ShiftOperatorAlgebra (n + 1)) : red w (c + c') = red w c + red w c' :=
  cs_add c c' _ (fun g => by simp) (fun g x y => by simp [add_mul, AddMonoidAlgebra.single_add])

theorem red_single (w : ℤ) (g : W (n + 1)) (x : O) :
    red w (AddMonoidAlgebra.single g x : ShiftOperatorAlgebra (n + 1)) =
      AddMonoidAlgebra.single (Fin.tail g) (x * yy (w * g 0)) :=
  cs_single g x _ (fun g => by simp)

theorem red_zero (w : ℤ) : red w (0 : ShiftOperatorAlgebra (n + 1)) = 0 := by simp [red]

theorem operatorEval_add (m : ℕ) (a : W n) (c c' : ShiftOperatorAlgebra n) : auxEvaluation m a (c + c') = auxEvaluation m a c + auxEvaluation m a c' :=
  cs_add c c' _ (fun g => by simp) (fun g x y => by simp [add_mul])

theorem operatorEval_single (m : ℕ) (a : W n) (g : W n) (x : O) :
    auxEvaluation m a (AddMonoidAlgebra.single g x : ShiftOperatorAlgebra n) = ex m x * yy (∑ i, g i * a i) :=
  cs_single g x _ (fun g => by simp)

theorem operatorEval_zero (m : ℕ) (a : W n) : auxEvaluation m a (0 : ShiftOperatorAlgebra n) = 0 := by simp [auxEvaluation]

theorem operatorEval_reduce_expandOperator (hE : MonomialValueRules) (m₁ m₂ : ℕ) (w : ℤ) (a' : W n) (c : ShiftOperatorAlgebra (n + 1)) :
    auxEvaluation m₂ a' (red w (exO m₁ c)) = auxEvaluation (m₁ * m₂) (Fin.cons ((m₂ : ℤ) * w) a' : W (n + 1)) c := by
  obtain ⟨y1, -, y3, -, y5, -⟩ := hE
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => simp [expandOperator_zero, red_zero, operatorEval_zero]
  | add f g hf hg => rw [expandOperator_add, red_add, operatorEval_add, operatorEval_add, hf, hg]
  | single g x =>
    rw [expandOperator_single, red_single, operatorEval_single, operatorEval_single, map_mul, y3, y5, mul_comm m₂ m₁, mul_assoc,
      ← y1, Fin.sum_univ_succ]
    congr 2
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    ring

theorem realEval_zero (X : ℝ) : rv X 0 = 0 := by simp [rv]

theorem ind_zero (hE : MonomialValueRules) (F : W 0 → O) (hF : Inv F) : ∃ (m : ℕ) (a : W 0), 0 < m ∧ ∀ c, OperatorAnnihilates c F → auxEvaluation m a c = 0 := by
  obtain ⟨C, hC⟩ := hF.1 2 (by norm_num)
  have hC' : ∀ M, 0 < rv 2 (F M) ∧ ∀ h : ℂˣ, ‖(h : ℂ)‖ = 2 → ‖vl h (F M)‖ ≤ C * rv 2 (F M) := hC
  have h0 : F 0 ≠ 0 := fun h => by
    have := (hC' 0).1
    rw [h, realEval_zero] at this
    exact lt_irrefl _ this
  refine ⟨1, 0, one_pos, fun c hc => ?_⟩
  have hc' : ∀ M, op c F M = 0 := hc
  have e1 : op c F 0 = (c.coeff.sum fun _ a => a) * F 0 := by
    rw [op, Finsupp.sum_mul]
    refine Finsupp.sum_congr fun g _ => ?_
    rw [Subsingleton.elim (0 + g) 0]
  have e2 : (c.coeff.sum fun _ a => a) = 0 := by
    have := hc' 0
    rw [e1] at this
    exact (mul_eq_zero.mp this).resolve_right h0
  have e3 : auxEvaluation 1 (0 : W 0) c = ex 1 (c.coeff.sum fun _ a => a) := by
    rw [auxEvaluation, map_finsuppSum]
    refine Finsupp.sum_congr fun g _ => ?_
    simp [hE.2.1]
  rw [e3, e2, map_zero]

def lf (f : IntLaurentPolynomialRing n) : ShiftOperatorAlgebra n := f.coeff.sum fun w c => AddMonoidAlgebra.single w ((c : ℤ) : O)

theorem toShiftOperator_add (f f' : IntLaurentPolynomialRing n) : lf (f + f') = lf f + lf f' := by
  rw [lf, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun g => by simp)
    (fun g x y => by simp [AddMonoidAlgebra.single_add])

theorem toShiftOperator_zero : lf (0 : IntLaurentPolynomialRing n) = 0 := by simp [lf]

theorem lf_zsmul_monomial (c : ℤ) (w : W n) : lf (c • laurentMonomial₃ w) = AddMonoidAlgebra.single w ((c : ℤ) : O) := by
  have : c • laurentMonomial₃ w = (AddMonoidAlgebra.single w c : IntLaurentPolynomialRing n) := by
    simp [laurentMonomial₃, AddMonoidAlgebra.smul_single]
  rw [this, lf, AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

theorem toShiftOperator_monomial_eq_shift (w : W n) : lf (laurentMonomial₃ w) = tau w := by
  have := lf_zsmul_monomial 1 w
  simpa [tau] using this

theorem toShiftOperator_sum {ι : Type} (s : Finset ι) (f : ι → IntLaurentPolynomialRing n) : lf (∑ i ∈ s, f i) = ∑ i ∈ s, lf (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [toShiftOperator_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toShiftOperator_add, ih]

theorem op_toShiftOperator_eq_sum_mul (hO : OperatorRules) (F : W n → O) (f : IntLaurentPolynomialRing n) (M : W n) :
    op (lf f) F M = f.coeff.sum fun w c => ((c : ℤ) : O) * F (M + w) := by
  obtain ⟨p1, -, -, p4, -, -, p7, -⟩ := hO n F
  let A : ShiftOperatorAlgebra n →+ O := ⟨⟨fun c => op c F M, p7 M⟩, fun c c' => p1 c c' M⟩
  have : op (lf f) F M = A (lf f) := rfl
  rw [this, lf, map_finsuppSum]
  exact Finsupp.sum_congr fun g _ => p4 g _ M

theorem specialize_monomial_eq_univariate (a : W n) (w : W n) : spec a (laurentMonomial₃ w) = yy (∑ i, w i * a i) := by
  simp [spec, laurentMonomial₃, yy, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]

theorem evo_lf_eq_spec (m : ℕ) (a : W n) (f : IntLaurentPolynomialRing n) : auxEvaluation m a (lf f) = spec a f := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp [toShiftOperator_zero, operatorEval_zero]
  | hadd f g hf hg => rw [toShiftOperator_add, operatorEval_add, hf, hg, map_add]
  | hm w c => rw [lf_zsmul_monomial, operatorEval_single, map_zsmul, specialize_monomial_eq_univariate]; simp [zsmul_eq_mul]

theorem operatorEval_sub (m : ℕ) (a : W n) (c c' : ShiftOperatorAlgebra n) : auxEvaluation m a (c - c') = auxEvaluation m a c - auxEvaluation m a c' := by
  have := operatorEval_add m a (c - c') c'
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem operatorEval_const (hE : MonomialValueRules) (m : ℕ) (a : W n) (u : O) : auxEvaluation m a (cst u) = ex m u := by
  have : (cst u : ShiftOperatorAlgebra n) = AddMonoidAlgebra.single 0 u := rfl
  rw [this, operatorEval_single]
  simp [hE.2.1]

theorem spec_mul (hE : MonomialValueRules) (m : ℕ) (b : W n) (f : IntLaurentPolynomialRing n) :
    spec (fun i => (m : ℤ) * b i) f = ex m (spec b f) := by
  have : spec (fun i => (m : ℤ) * b i) = (ex m).comp (spec b) := by
    refine laurent_ringHom_ext_monomial fun w => ?_
    rw [RingHom.comp_apply, specialize_monomial_eq_univariate, specialize_monomial_eq_univariate, hE.2.2.1, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, RingHom.comp_apply]

theorem coeff_sum_univariateMonomial (a : W n) (w : ℤ) :
    (∑ i, yy (a i)).coeff (fun _ => w) = (Fintype.card {i // a i = w} : ℤ) := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Fintype.card_subtype]
  simp only [yy, coeff_laurentMonomial]
  rw [Finset.sum_boole]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => congrFun h 0, fun h => by simp [h]⟩

theorem perm_of (a b : W n) (h : ∑ i, yy (a i) = ∑ i, yy (b i)) :
    ∃ s : Perm (Fin n), ∀ i, b (s i) = a i := by
  have e : ∀ w, Fintype.card {i // a i = w} = Fintype.card {i // b i = w} := fun w => by
    have := coeff_sum_univariateMonomial a w
    rw [h, coeff_sum_univariateMonomial b w] at this
    exact_mod_cast this.symm
  exact ⟨Equiv.ofFiberEquiv (f := a) (g := b) fun w => Fintype.equivOfCardEq (e w),
    fun i => Equiv.ofFiberEquiv_map _ i⟩

theorem mass_sum_univariateMonomial (a : W n) : mass (∑ i, yy (a i)) = n := by
  rw [mass_eq, map_sum]
  simp [← mass_eq, yy]

end SchurFunctorLifts.FibreRecurrence₂.MassSumInduction
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
open MassSumInduction

theorem indOf : IndOf := by
  intro hOp hEv hTA hRoot hPos hTop n
  induction n with
  | zero => exact fun F hF => ind_zero hEv F hF
  | succ n ih =>
    intro F hF
    obtain ⟨m₁, T, hm₁, hk⟩ := hRoot n F hF
    obtain ⟨G, hG, hGk, hGc⟩ := hPos hOp hEv n F m₁ T hF hm₁ hk
    obtain ⟨w, F', hF', hc⟩ := hTop hOp hEv hTA n G T hG hGk
    obtain ⟨m₂, a', hm₂, h⟩ := ih F' hF'
    refine ⟨m₁ * m₂, Fin.cons ((m₂ : ℤ) * w) a', Nat.mul_pos hm₁ hm₂, fun c hcK => ?_⟩
    rw [← operatorEval_reduce_expandOperator hEv]
    exact h _ (hc _ (hGc _ hcK))

theorem kl_of {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (hO : OperatorRules) (g : Gal D n) (φ : R →+* O) (x : R) :
    OperatorAnnihilates (lf (g.k x) - cst (φ x)) (fun M => φ (D.b (g.v M))) := by
  obtain ⟨-, p2, -, -, -, p6, -⟩ := hO n (fun M => φ (D.b (g.v M)))
  filter_upwards [g.mul x] with M hM
  have h := congrArg φ hM
  rw [map_mul, map_finsuppSum] at h
  rw [p2, p6, op_toShiftOperator_eq_sum_mul hO, h, sub_eq_zero]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [map_zsmul, zsmul_eq_mul]

theorem a1Of_holds : FibreInductionReduction := by
  intro hOp hEv hFib hInd n R B _ D hn g φ a hN hπ hθ
  obtain ⟨-, hk1, hk2⟩ := g.sh
  have hbar : bar (e1 n) = ∑ q, laurentMonomial₃ (-er q) := by simp [e1, map_sum]
  have hInv : Inv (fun M => φ (D.b (g.v M))) := by
    refine ⟨fun X hX => ⟨1, Eventually.of_forall fun M => ?_⟩, ⟨φ D.π, φ (D.θ D.π), ?_, ?_, ?_, ?_⟩, ?_⟩
    · have h := hEv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 X (φ (D.b (g.v M))) (by linarith) (hN _).1
      exact ⟨h.1 (hN _).2, fun u hu => by simpa using h.2.2 u hu⟩
    · rw [hπ]; exact mass_sum_univariateMonomial a
    · rw [hθ]; exact mass_sum_univariateMonomial (fun i => -a i)
    · have := kl_of hOp g φ D.π
      rwa [hk1, e1, toShiftOperator_sum, Finset.sum_congr rfl fun q _ => toShiftOperator_monomial_eq_shift (er q)] at this
    · have := kl_of hOp g φ (D.θ D.π)
      rwa [hk2, hbar, toShiftOperator_sum, Finset.sum_congr rfl fun q _ => toShiftOperator_monomial_eq_shift (-er q)] at this
    · exact hFib hOp n R B D hn g φ (fun ρ => (hN ρ).2)
  obtain ⟨m, a', hm, h⟩ := hInd n _ hInv
  have key : ∀ x, spec a' (g.k x) = ex m (φ x) := fun x => by
    have := h _ (kl_of hOp g φ x)
    rwa [operatorEval_sub, evo_lf_eq_spec, operatorEval_const hEv, sub_eq_zero] at this
  have hp : ∑ i, yy (a' i) = ∑ i, yy ((m : ℤ) * a i) := by
    have := key D.π
    rw [hk1, hπ, e1, map_sum, map_sum] at this
    simp only [specialize_monomial_eq_univariate] at this
    have e : ∀ r : Fin n, ∑ i, er r i * a' i = a' r := fun r => by simp [er, Pi.single_apply]
    simp only [e] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => hEv.2.2.1 m (a i)
  obtain ⟨s, hs⟩ := perm_of a' (fun i => (m : ℤ) * a i) hp
  refine ⟨s, fun x => hEv.2.2.2.1 m hm ?_⟩
  have e : a' = fun i => (m : ℤ) * (a ∘ s) i := by
    funext i; exact (hs i).symm
  rw [← key x, e, spec_mul hEv]

end SchurFunctorLifts.FibreRecurrence₂
end
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
namespace ReducedTopTermMass
variable {n : ℕ}

theorem red_add (w : ℤ) (c c' : ShiftOperatorAlgebra (n + 1)) : red w (c + c') = red w c + red w c' := by
  unfold red
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by simp [add_mul])

theorem red_zero (w : ℤ) : red w (0 : ShiftOperatorAlgebra (n + 1)) = 0 := by
  simp [red]

theorem red_single (w : ℤ) (g : W (n + 1)) (a : O) :
    red w (AddMonoidAlgebra.single g a) = AddMonoidAlgebra.single (Fin.tail g) (a * yy (w * g 0)) := by
  unfold red
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

def reduceOperatorAddHom (w : ℤ) : ShiftOperatorAlgebra (n + 1) →+ ShiftOperatorAlgebra n where
  toFun := red w
  map_zero' := red_zero w
  map_add' := red_add w

theorem red_eq (w : ℤ) (c : ShiftOperatorAlgebra (n + 1)) : red w c = reduceOperatorAddHom w c := rfl

theorem tail_unitVector_zero : Fin.tail (er (0 : Fin (n + 1)) : W (n + 1)) = 0 := by
  funext i; simp [Fin.tail, er]

theorem tail_unitVector_succ (q : Fin n) : Fin.tail (er q.succ : W (n + 1)) = er q := by
  funext i; simp [Fin.tail, er, Pi.single_apply]

theorem tail_neg (g : W (n + 1)) : Fin.tail (-g) = -Fin.tail g := by
  funext i; simp [Fin.tail]

theorem red_rec (hy : yy 0 = 1) (w : ℤ) (l : O) :
    red w (∑ q, tau (er q) - cst l : ShiftOperatorAlgebra (n + 1)) = ∑ q, tau (er q) - cst (l - yy w) := by
  rw [red_eq, map_sub, map_sum, Fin.sum_univ_succ, map_sub]
  have h0 : reduceOperatorAddHom w (tau (er (0 : Fin (n + 1)))) = cst (yy w) := by
    rw [← red_eq, tau, red_single, tail_unitVector_zero]
    simp [er, cst]
  have h1 : ∀ q : Fin n, reduceOperatorAddHom w (tau (er q.succ)) = tau (er q) := by
    intro q
    rw [← red_eq, tau, red_single, tail_unitVector_succ]
    simp [er, tau, hy]
  have h2 : reduceOperatorAddHom w (cst l : ShiftOperatorAlgebra (n + 1)) = cst l := by
    rw [← red_eq]
    have : (cst l : ShiftOperatorAlgebra (n + 1)) = AddMonoidAlgebra.single 0 l := rfl
    rw [this, red_single]
    have e : Fin.tail (0 : W (n + 1)) = 0 := rfl
    simp [e, hy, cst]
  simp only [h0, h1, h2]
  ring

theorem red_rec' (hy : yy 0 = 1) (w : ℤ) (l : O) :
    red w (∑ q, tau (-er q) - cst l : ShiftOperatorAlgebra (n + 1)) = ∑ q, tau (-er q) - cst (l - yy (-w)) := by
  rw [red_eq, map_sub, map_sum, Fin.sum_univ_succ, map_sub]
  have h0 : reduceOperatorAddHom w (tau (-er (0 : Fin (n + 1)))) = cst (yy (-w)) := by
    rw [← red_eq, tau, red_single, tail_neg, tail_unitVector_zero]
    simp [er, cst]
  have h1 : ∀ q : Fin n, reduceOperatorAddHom w (tau (-er q.succ)) = tau (-er q) := by
    intro q
    rw [← red_eq, tau, red_single, tail_neg, tail_unitVector_succ]
    simp [er, tau, hy]
  have h2 : reduceOperatorAddHom w (cst l : ShiftOperatorAlgebra (n + 1)) = cst l := by
    rw [← red_eq]
    have : (cst l : ShiftOperatorAlgebra (n + 1)) = AddMonoidAlgebra.single 0 l := rfl
    rw [this, red_single]
    have e : Fin.tail (0 : W (n + 1)) = 0 := rfl
    simp [e, hy, cst]
  simp only [h0, h1, h2]
  ring

theorem pol_monomial (k : ℕ) (a : O) (g : W n) :
    pol (monomial k a) g = AddMonoidAlgebra.single (k • g) a := by
  unfold pol tau
  rw [eval₂_monomial, AddMonoidAlgebra.single_pow]
  have : (cst a : ShiftOperatorAlgebra n) = AddMonoidAlgebra.single 0 a := rfl
  rw [this, AddMonoidAlgebra.single_mul_single]
  simp

theorem red_pol (hy : yy 0 = 1) (w : ℤ) (P : O[X]) (g : W (n + 1)) (hg : g 0 = 0) :
    red w (pol P g) = pol P (Fin.tail g) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : ∀ (r s : O[X]) (g : W n), pol (r + s) g = pol r g + pol s g := fun r s g => eval₂_add _ _
    have e' : pol (p + q) g = pol p g + pol q g := eval₂_add _ _
    rw [e', red_add, hp, hq, e]
  | monomial k a =>
    rw [pol_monomial, pol_monomial, red_single]
    have e : Fin.tail (k • g) = k • Fin.tail g := by funext i; simp [Fin.tail]
    have e2 : (k • g) 0 = 0 := by simp [hg]
    rw [e, e2]
    simp [hy]

theorem exists_lim (hadd : ∀ a b, yy (a + b) = yy a * yy b) (hy : yy 0 = 1) {a : ℤ → O} {w : ℤ}
    (h : ∀ᶠ j : ℤ in atTop, a (j + 1) = yy w * a j) :
    ∃ f, ∀ᶠ j : ℤ in atTop, a j = yy (w * j) * f := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  refine ⟨yy (-(w * J)) * a J, eventually_atTop.2 ⟨J, fun j hj => ?_⟩⟩
  induction j, hj using Int.le_induction with
  | base => rw [← mul_assoc, ← hadd, add_neg_cancel, hy, one_mul]
  | succ j hj ih =>
    rw [hJ j hj, ih, ← mul_assoc, ← hadd]
    congr 2
    ring

theorem op_sum (hOp : OperatorRules) (F : W n → O) {ι : Type} (s : Finset ι) (c : ι → ShiftOperatorAlgebra n) (M : W n) :
    op (∑ q ∈ s, c q) F M = ∑ q ∈ s, op (c q) F M := by
  obtain ⟨hadd, -, -, -, -, -, hz, -⟩ := hOp n F
  induction s using Finset.induction_on with
  | empty => simp [hz]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

theorem op_rec (hOp : OperatorRules) (F : W n → O) (g : Fin n → W n) (l : O) (M : W n) :
    op (∑ q, tau (g q) - cst l) F M = ∑ q, F (M + g q) - l * F M := by
  obtain ⟨-, hsub, -, -, ht, hc, -⟩ := hOp n F
  rw [hsub, op_sum hOp, hc]
  simp only [ht]

theorem op_red (hOp : OperatorRules) (hadd : ∀ a b, yy (a + b) = yy a * yy b) {H : W (n + 1) → O} {F : W n → O} {w : ℤ}
    (hF : ∀ᶠ M' in deep n, ∀ᶠ j : ℤ in atTop, H (Fin.cons j M' : W (n + 1)) = yy (w * j) * F M')
    (c : ShiftOperatorAlgebra (n + 1)) :
    ∀ᶠ M' in deep n, ∀ᶠ j : ℤ in atTop,
      op c H (Fin.cons j M' : W (n + 1)) = yy (w * j) * op (red w c) F M' := by
  obtain ⟨aH, -, -, sH, -, -, zH, -⟩ := hOp (n + 1) H
  obtain ⟨aF, -, -, sF, -, -, zF, -⟩ := hOp n F
  induction c using AddMonoidAlgebra.induction_linear with
  | zero =>
    refine Eventually.of_forall fun M' => Eventually.of_forall fun j => ?_
    rw [red_zero, zH, zF, mul_zero]
  | add c c' h h' =>
    filter_upwards [h, h'] with M' h1 h2
    filter_upwards [h1, h2] with j h3 h4
    rw [aH, h3, h4, red_add, aF, mul_add]
  | single g a =>
    filter_upwards [deep_shift_ev (tl g) hF] with M' h1
    have h2 := (tendsto_atTop_add_const_right atTop (g 0) tendsto_id).eventually h1
    filter_upwards [h2] with j h3
    simp only [id] at h3
    rw [sH, cons_add, h3, red_single, sF]
    have e : Fin.tail g = tl g := rfl
    rw [e, mul_add, hadd]
    ring

theorem kl_red (hOp : OperatorRules) (hadd : ∀ a b, yy (a + b) = yy a * yy b) (hy : yy 0 = 1)
    {H : W (n + 1) → O} {F : W n → O} {w : ℤ}
    (hF : ∀ᶠ M' in deep n, ∀ᶠ j : ℤ in atTop, H (Fin.cons j M' : W (n + 1)) = yy (w * j) * F M')
    {c : ShiftOperatorAlgebra (n + 1)} (hc : OperatorAnnihilates c H) : OperatorAnnihilates (red w c) F := by
  have h1 := mem_deep_succ.1 hc
  filter_upwards [h1, op_red hOp hadd hF c] with M' h2 h3
  obtain ⟨j, h4, h5⟩ := (h2.and h3).exists
  rw [h4] at h5
  have h6 : yy (-(w * j)) * (yy (w * j) * op (red w c) F M') = op (red w c) F M' := by
    rw [← mul_assoc, ← hadd, neg_add_cancel, hy, one_mul]
  rw [← h6, ← h5, mul_zero]

end ReducedTopTermMass
end SchurFunctorLifts.FibreRecurrence₂
end
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
namespace ReducedTopTermMass
variable {n : ℕ}

theorem cons_add_smul (j : ℤ) (M' : W n) (i : ℕ) :
    (Fin.cons j M' : W (n + 1)) + i • er (0 : Fin (n + 1)) = Fin.cons (j + i) M' := by
  funext q; refine Fin.cases ?_ (fun q => ?_) q <;> simp [er]

theorem spread {ι : Type} [Fintype ι] {X : ℝ} {ρ : O →+* ℝ} (hρ : ∀ f, ρ f = rv X f) (f : ι → O)
    (h : ∑ q, f q = 0) (hA : ∀ q, 0 ≤ rv X (f q) ∧ (rv X (f q) = 0 → f q = 0)) (q : ι) : f q = 0 := by
  have h1 : ∑ q, rv X (f q) = 0 := by
    simp only [← hρ]
    rw [← map_sum, h, map_zero]
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => (hA q).1).1 h1 q (Finset.mem_univ q)
  exact (hA q).2 h2

theorem isRadiallyDominated_of_top_relation (hOp : OperatorRules) (hEv : MonomialValueRules) (hTA : TopA) {G : W (n + 1) → O} {F : W n → O} {w : ℤ} {T' : Multiset ℤ}
    {l l' : O} (hG : IsRadiallyDominated G) (hw : ∀ x ∈ T', x ≤ w)
    (hl : OperatorAnnihilates (∑ q, tau (er q) - cst l) F) (hl' : OperatorAnnihilates (∑ q, tau (-er q) - cst l') F)
    (hF : ∀ᶠ M' in deep n, ∀ᶠ j : ℤ in atTop,
      op (pol (pp 1 T') (er 0)) G (Fin.cons j M' : W (n + 1)) = yy (w * j) * F M')
    (hN : ¬ ∀ᶠ M in deep (n + 1), op (pol (pp 1 T') (er 0)) G M = 0) : IsRadiallyDominated F := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrho, -, -, -, hcirc, -⟩ := hEv
  obtain ⟨-, -, -, -, -, -, -, polarization_condition, -⟩ := hOp (n + 1) G
  intro X hX
  have hX0 : 0 < X := by linarith
  obtain ⟨C, hC⟩ := hG X hX
  obtain ⟨C', hC'⟩ := hTA T' w X C hw hX
  obtain ⟨ρ, hρ⟩ := hrho X hX0
  have hB : ∀ᶠ M' in deep n, 0 ≤ rv X (F M') ∧
      ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h (F M')‖ ≤ C' * rv X (F M') := by
    filter_upwards [mem_deep_succ.1 hC, hF] with M' h1 h2
    refine hC' (fun j => G (Fin.cons j M' : W (n + 1))) (F M')
      (h1.mono fun j hj => ⟨hj.1.le, hj.2⟩) (h2.mono fun j hj => ?_)
    rw [← hj, polarization_condition]
    simp only [cons_add_smul]
  have hA : ∀ᶠ M' in deep n, 0 ≤ rv X (F M') ∧ (rv X (F M') = 0 → F M' = 0) := by
    filter_upwards [hB] with M' h
    refine ⟨h.1, fun h0 => hcirc X _ hX0 fun z hz => ?_⟩
    have := h.2 z hz
    rw [h0, mul_zero] at this
    exact norm_le_zero_iff.1 this
  let A : W n → Prop := fun M => 0 ≤ rv X (F M) ∧ (rv X (F M) = 0 → F M = 0)
  have hp : ∀ᶠ M in deep n, (0 ≤ rv X (F M) ∧ ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h (F M)‖ ≤ C' * rv X (F M)) ∧
      A M ∧ (∀ q, A (M + er q)) ∧ (∀ q, A (M + -er q)) ∧
      (∑ q, F (M + er q) = l * F M) ∧ (∑ q, F (M + -er q) = l' * F M) := by
    have e1 : ∀ᶠ M in deep n, ∀ q : Fin n, A (M + er q) :=
      eventually_all.2 fun q => deep_shift_ev (er q) hA
    have e2 : ∀ᶠ M in deep n, ∀ q : Fin n, A (M + -er q) :=
      eventually_all.2 fun q => deep_shift_ev (-er q) hA
    filter_upwards [hB, hA, e1, e2, hl, hl'] with M h1 h2 h3 h4 h5 h6
    rw [op_rec hOp] at h5 h6
    exact ⟨h1, h2, h3, h4, sub_eq_zero.1 h5, sub_eq_zero.1 h6⟩
  obtain ⟨D, hD, hDp, hconn⟩ := deep_conn hp
  by_cases h0 : ∃ M₀ ∈ D, F M₀ = 0
  · exfalso
    obtain ⟨M₀, hM₀, hz⟩ := h0
    have hall := hconn (fun M => F M = 0) M₀ hM₀ hz (by
      intro M hM r hMr
      constructor
      · intro h
        obtain ⟨-, -, h3, -, h5, -⟩ := hDp M hM
        rw [h, mul_zero] at h5
        exact spread hρ (fun q => F (M + er q)) h5 h3 r
      · intro h
        obtain ⟨-, -, -, h4, -, h6⟩ := hDp _ hMr
        rw [h, mul_zero] at h6
        have := spread hρ (fun q => F (M + er r + -er q)) h6 h4 r
        simpa using this)
    refine hN (mem_deep_succ.2 ?_)
    filter_upwards [hF, hD] with M' h1 h2
    refine h1.mono fun j hj => ?_
    rw [hj, hall M' h2, mul_zero]
  · refine ⟨C', ?_⟩
    filter_upwards [hD] with M hM
    obtain ⟨h1, h2, -⟩ := hDp M hM
    exact ⟨lt_of_le_of_ne h2.1 fun e => h0 ⟨M, hM, h2.2 e.symm⟩, h1.2⟩

theorem mass_sub_univariateMonomial (l : O) (a : ℤ) : mass (l - yy a) = mass l - 1 := by
  have h : mass (yy a) = 1 := mass_monomial₂ _
  rw [mass_eq] at h ⊢
  rw [map_sub, h, mass_eq]

theorem top_core (hOp : OperatorRules) (hEv : MonomialValueRules) (hTA : TopA) {G : W (n + 1) → O} {w : ℤ} {T' : Multiset ℤ}
    (hG : Inv G) (hw : ∀ x ∈ T', x ≤ w) (hK : OperatorAnnihilates (pol (pp 1 (w ::ₘ T')) (er 0)) G)
    (hN : ¬ OperatorAnnihilates (pol (pp 1 T') (er 0)) G) :
    ∃ F : W n → O, Inv F ∧ ∀ c, OperatorAnnihilates c G → OperatorAnnihilates (red w c) F := by
  have hadd : ∀ a b, yy (a + b) = yy a * yy b := hEv.1
  have hy : yy 0 = 1 := hEv.2.1
  obtain ⟨-, -, hmul, -, -, -, -, -, -, hk2, -⟩ := hOp (n + 1) G
  set H : W (n + 1) → O := op (pol (pp 1 T') (er 0)) G with hH
  obtain ⟨-, hsub, -, -, ht, hc, -⟩ := hOp (n + 1) H
  have hfac : pol (pp 1 (w ::ₘ T')) (er 0) =
      (tau (er 0) - cst (yy w)) * pol (pp 1 T') (er (0 : Fin (n + 1))) := by
    simp [pp, pol, eval₂_mul, eval₂_sub]
  have hrec : ∀ᶠ M in deep (n + 1), H (M + er 0) = yy w * H M := by
    refine Filter.Eventually.mono hK fun M h => ?_
    rw [hfac, hmul, ← hH, hsub, ht, hc] at h
    exact sub_eq_zero.1 h
  have hex : ∀ M' : W n, ∃ f : O, (∀ᶠ j : ℤ in atTop, H (Fin.cons (j + 1) M' : W (n + 1)) =
      yy w * H (Fin.cons j M' : W (n + 1))) →
      ∀ᶠ j : ℤ in atTop, H (Fin.cons j M' : W (n + 1)) = yy (w * j) * f := by
    intro M'
    by_cases h : ∀ᶠ j : ℤ in atTop, H (Fin.cons (j + 1) M' : W (n + 1)) = yy w * H (Fin.cons j M' : W (n + 1))
    · obtain ⟨f, hf⟩ := exists_lim hadd hy (a := fun j => H (Fin.cons j M' : W (n + 1))) h
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose F hF0 using hex
  have hF : ∀ᶠ M' in deep n, ∀ᶠ j : ℤ in atTop, H (Fin.cons j M' : W (n + 1)) = yy (w * j) * F M' := by
    refine (mem_deep_succ.1 hrec).mono fun M' h => hF0 M' (h.mono fun j hj => ?_)
    rwa [cons_add_unitWeight_zero] at hj
  have hkill : ∀ c, OperatorAnnihilates c G → OperatorAnnihilates (red w c) F := fun c hcG => kl_red hOp hadd hy hF (hk2 c _ hcG)
  obtain ⟨hD, ⟨l, l', hm, hm', hl, hl'⟩, hP⟩ := hG
  have h1 : OperatorAnnihilates (∑ q, tau (er q) - cst (l - yy w)) F := by
    have := hkill _ hl
    rwa [red_rec hy] at this
  have h2 : OperatorAnnihilates (∑ q, tau (-er q) - cst (l' - yy (-w))) F := by
    have := hkill _ hl'
    rwa [red_rec' hy] at this
  refine ⟨F, ⟨isRadiallyDominated_of_top_relation hOp hEv hTA hD hw h1 h2 hF hN, ⟨_, _, ?_, ?_, h1, h2⟩, fun r => ?_⟩, hkill⟩
  · rw [mass_sub_univariateMonomial, hm]; push_cast; ring
  · rw [mass_sub_univariateMonomial, hm']; push_cast; ring
  · obtain ⟨P, hP0, hPK⟩ := hP r.succ
    refine ⟨P, hP0, ?_⟩
    have := hkill _ hPK
    rwa [red_pol hy _ _ _ (by simp [er]), tail_unitVector_succ] at this

end ReducedTopTermMass

theorem top : Top := by
  intro hOp hEv hTA n G T hG hT
  have hex : ∃ k, ∃ T : Multiset ℤ, T.card = k ∧ OperatorAnnihilates (pol (pp 1 T) (er 0)) G := ⟨_, T, rfl, hT⟩
  obtain ⟨S, hS, hK⟩ := Nat.find_spec hex
  have hmin : ∀ T' : Multiset ℤ, T'.card < S.card → ¬ OperatorAnnihilates (pol (pp 1 T') (er 0)) G := by
    intro T' h hk
    rw [hS] at h
    exact Nat.find_min hex h ⟨T', rfl, hk⟩
  have hne : S ≠ 0 := by
    rintro rfl
    have h1 : ∀ᶠ M in deep (n + 1), G M = 0 := by
      obtain ⟨-, -, -, -, -, hc, -⟩ := (hOp (n + 1) G)
      refine Filter.Eventually.mono hK fun M h => ?_
      have e : pol (pp 1 (0 : Multiset ℤ)) (er (0 : Fin (n + 1))) = cst 1 := by simp [pp, pol]
      rw [e, hc, one_mul] at h
      exact h
    obtain ⟨C, hC⟩ := hG.1 2 (by norm_num)
    obtain ⟨M, h2, h3⟩ := (h1.and hC).exists
    obtain ⟨ρ, hρ⟩ := hEv.2.2.2.2.2.2.2.2.2.2.1 2 (by norm_num)
    have := h3.1
    rw [h2, ← hρ, map_zero] at this
    exact lt_irrefl _ this
  obtain ⟨w, hwS, hw⟩ := Multiset.exists_max_image id hne
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hwS
  obtain ⟨F, h1, h2⟩ := ReducedTopTermMass.top_core hOp hEv hTA hG (fun x hx => hw x (Multiset.mem_cons_of_mem hx)) hK
    (hmin T' (by simp))
  exact ⟨w, F, h1, h2⟩

end SchurFunctorLifts.FibreRecurrence₂

end
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂.EvaluationNormBounds

def ExponentsBoundedAboveBy (A : ℤ) (f : O) : Prop := ∀ w, f.coeff w ≠ 0 → w 0 ≤ A
def ExponentsBoundedBelow (L : ℕ) (f : O) : Prop := ∀ w, f.coeff w ≠ 0 → -(L : ℤ) ≤ w 0
def top (f : O) : ℤ := ofLex (ld f) 0

theorem le_top {f : O} {w : W 1} (h : f.coeff w ≠ 0) : w 0 ≤ top f := by
  have h1 := le_leadingExp_of_coeff_ne_zero h
  rcases h1.lt_or_eq with h2 | h2
  · obtain ⟨i, -, hi⟩ := h2
    have : i = 0 := Subsingleton.elim _ _
    subst this
    exact hi.le
  · rw [top, ← h2]; exact le_rfl

theorem top_mul {f g : O} (hf : f ≠ 0) (hg : g ≠ 0) : top (f * g) = top f + top g := by
  simp only [top, leadingExp_mul hf hg]; rfl

theorem top_le {A : ℤ} {f : O} (h : ExponentsBoundedAboveBy A f) (hf : f ≠ 0) : top f ≤ A := h _ (coeff_leadingExp_ne_zero hf)

theorem ExponentsBoundedAboveBy.mono {A A' : ℤ} {f : O} (h : ExponentsBoundedAboveBy A f) (hA : A ≤ A') : ExponentsBoundedAboveBy A' f := fun w hw => (h w hw).trans hA

theorem ExponentsBoundedAboveBy.mul {A A' : ℤ} {f g : O} (h : ExponentsBoundedAboveBy A f) (h' : ExponentsBoundedAboveBy A' g) : ExponentsBoundedAboveBy (A + A') (f * g) := fun w hw => by
  have hf : f ≠ 0 := by rintro rfl; simp at hw
  have hg : g ≠ 0 := by rintro rfl; simp at hw
  have h1 := le_top hw
  rw [top_mul hf hg] at h1
  have := top_le h hf
  have := top_le h' hg
  omega

theorem ExponentsBoundedAboveBy.sum {ι : Type*} (s : Finset ι) (g : ι → O) (A : ℤ) (h : ∀ i ∈ s, ExponentsBoundedAboveBy A (g i)) :
    ExponentsBoundedAboveBy A (∑ i ∈ s, g i) := fun w hw => by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hw
  obtain ⟨i, hi, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  exact h i hi w h1

theorem ExponentsBoundedAboveBy.neg {A : ℤ} {f : O} (h : ExponentsBoundedAboveBy A f) : ExponentsBoundedAboveBy A (-f) := fun w hw => h w (by simpa using hw)

theorem ExponentsBoundedAboveBy.of_mul {A : ℤ} {c f : O} (hc : c ≠ 0) (h : ExponentsBoundedAboveBy A (c * f)) : ExponentsBoundedAboveBy (A - top c) f := fun w hw => by
  have hf : f ≠ 0 := by rintro rfl; simp at hw
  have h1 := top_le h (mul_ne_zero hc hf)
  rw [top_mul hc hf] at h1
  have := le_top hw
  omega

def bd (f : O) : ℕ := (top f).toNat

theorem exponentsBoundedAbove_bound (f : O) : ExponentsBoundedAboveBy (bd f) f := fun _ h => (le_top h).trans (Int.self_le_toNat _)

theorem exponentsBoundedBelow_of_bar_boundedAbove {L : ℕ} {f : O} (h : ExponentsBoundedAboveBy L (bar f)) : ExponentsBoundedBelow L f := fun w hw => by
  have := h (-w) (by rw [coeff_bar]; simpa using hw)
  simp only [Pi.neg_apply] at this
  omega

theorem exists_lb (f : O) : ∃ L, ExponentsBoundedBelow L f := ⟨_, exponentsBoundedBelow_of_bar_boundedAbove (exponentsBoundedAbove_bound _)⟩

theorem bound (P : O[X]) (hP : P ≠ 0) : ∃ τ : ℕ, ∀ a : ℕ → O, Kills P a →
    ∃ τ' : ℕ, ∀ j, ExponentsBoundedBelow (τ * j + τ') (a j) := by
  obtain ⟨d, hd⟩ : ∃ d, d = P.natDegree := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c : ℕ → O, c = fun l => bar (P.coeff l) := ⟨_, rfl⟩
  have hc : c d ≠ 0 := by
    rw [hcd, hd]
    exact (map_ne_zero_iff _ bar_injective).2 (leadingCoeff_ne_zero.2 hP)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ∑ l ∈ Finset.range d, bd (c l) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ, τ = A + (-top (c d)).toNat := ⟨_, rfl⟩
  refine ⟨τ, fun a ha => ?_⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ' : ℕ, τ' = ∑ j ∈ Finset.range d, bd (bar (a j)) := ⟨_, rfl⟩
  refine ⟨τ', fun j => exponentsBoundedBelow_of_bar_boundedAbove ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j < d
  · have h1 : bd (bar (a j)) ≤ τ' := by
      rw [hτ']
      exact Finset.single_le_sum (f := fun j => bd (bar (a j))) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 hj)
    refine (exponentsBoundedAbove_bound _).mono ?_
    push_cast
    have : (0 : ℤ) ≤ τ * j := by positivity
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + d := ⟨j - d, by omega⟩
    have rc : c d * bar (a (i + d)) = -∑ l ∈ Finset.range d, c l * bar (a (i + l)) := by
      have h : P.sum (fun l c => c * a (i + l)) = 0 := ha i
      rw [Polynomial.sum_over_range _ (by simp), ← hd, Finset.sum_range_succ] at h
      have h2 := congrArg bar h
      simp only [map_add, map_sum, map_mul, map_zero] at h2
      rw [hcd]
      exact eq_neg_of_add_eq_zero_right h2
    have u : ExponentsBoundedAboveBy ((A : ℤ) + (τ * (i + d) + τ' : ℕ) - τ) (c d * bar (a (i + d))) := by
      rw [rc]
      refine ExponentsBoundedAboveBy.neg (ExponentsBoundedAboveBy.sum _ _ _ fun l hl => ?_)
      have hl' := Finset.mem_range.1 hl
      refine ((exponentsBoundedAbove_bound (c l)).mul (ih (i + l) (by omega))).mono ?_
      have h1 : bd (c l) ≤ A := by
        rw [hA]
        exact Finset.single_le_sum (f := fun l => bd (c l)) (fun _ _ => Nat.zero_le _) hl
      have h2 : τ * (i + l) + τ ≤ τ * (i + d) := by
        have : τ * (i + l + 1) ≤ τ * (i + d) := Nat.mul_le_mul_left _ (by omega)
        linarith [Nat.mul_succ τ (i + l)]
      zify at h1 h2
      push_cast
      linarith
    refine (u.of_mul hc).mono ?_
    have h3 := Int.self_le_toNat (-top (c d))
    have h4 : (τ : ℤ) = A + ((-top (c d)).toNat : ℤ) := by rw [hτ]; push_cast; rfl
    push_cast
    linarith

end SchurFunctorLifts.FibreRecurrence₂.EvaluationNormBounds
end
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂.EvaluationNormBounds

theorem specialize_monomial {n : ℕ} (a : Fin n → ℤ) (w : W n) : spec a (laurentMonomial₃ w) = laurentMonomial₃ (fun _ => ∑ i, w i * a i) := by
  simp [spec, laurentMonomial₃, AddMonoidAlgebra.mapDomainRingHom_apply]

theorem expand_laurentMonomial (m : ℕ) (w : W 1) : ex m (laurentMonomial₃ w) = laurentMonomial₃ (fun _ => w 0 * (m : ℤ)) := by
  simp [ex, specialize_monomial]

theorem unitEval_monomial (h : ℂˣ) (w : W 1) : vl h (laurentMonomial₃ w) = (h : ℂ) ^ (w 0) := by
  simp [vl, evalUnits_monomial]

def realEvalHom (X : ℝ) (hX : X ≠ 0) : O →+* ℝ := (AddMonoidAlgebra.lift ℤ ℝ (W 1)
  { toFun := fun w => X ^ (Multiplicative.toAdd w 0)
    map_one' := by simp
    map_mul' := fun a b => by simp [zpow_add₀ hX] }).toRingHom

theorem realEvalHom_apply (X : ℝ) (hX : X ≠ 0) (f : O) : realEvalHom X hX f = rv X f := by
  simp [realEvalHom, rv, AddMonoidAlgebra.lift_apply, Finsupp.sum]

theorem realEval_monomial (X : ℝ) (w : W 1) : rv X (laurentMonomial₃ w) = X ^ (w 0) := by
  simp [rv, laurentMonomial₃]

theorem unitEval_eq_sum_coeff (h : ℂˣ) (f : O) : vl h f = f.coeff.sum fun w c => (c : ℂ) * (h : ℂ) ^ (w 0) := by
  conv_lhs => rw [eq_sum_smul_laurentMonomial f]
  simp [Finsupp.sum, unitEval_monomial]

end SchurFunctorLifts.FibreRecurrence₂.EvaluationNormBounds
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂.EvaluationNormBounds

def gg (L : ℕ) (f : O) : Polynomial ℂ :=
  f.coeff.sum fun w c => Polynomial.C (c : ℂ) * Polynomial.X ^ (w 0 + L).toNat

theorem eval_gg_eq_pow_mul_unitEval {L : ℕ} {f : O} (hL : ExponentsBoundedBelow L f) (h : ℂˣ) :
    (gg L f).eval (h : ℂ) = (h : ℂ) ^ L * vl h f := by
  rw [unitEval_eq_sum_coeff]
  simp only [gg, Finsupp.sum, Polynomial.eval_finsetSum, Finset.mul_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun w hw => ?_
  have h0 : 0 ≤ w 0 + L := by
    have := hL w (Finsupp.mem_support_iff.1 hw)
    omega
  rw [mul_left_comm]
  congr 1
  rw [← zpow_natCast, Int.toNat_of_nonneg h0, zpow_add₀ h.ne_zero, zpow_natCast, mul_comm]

theorem maximum_modulus_laurent_bound {R K : ℝ} {L : ℕ} {f : O} (hR : 0 < R) (hL : ExponentsBoundedBelow L f)
    (hK : ∀ h : ℂˣ, ‖(h : ℂ)‖ = R → ‖vl h f‖ ≤ K) (u : ℂˣ) (hu : ‖(u : ℂ)‖ ≤ R) :
    ‖(u : ℂ)‖ ^ L * ‖vl u f‖ ≤ R ^ L * K := by
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) R)
    (f := fun z => (gg L f).eval z) (C := R ^ L * K) (z := (u : ℂ)) Metric.isBounded_ball
    (gg L f).differentiable.diffContOnCl ?_ ?_
  · simp only [eval_gg_eq_pow_mul_unitEval hL, norm_mul, norm_pow] at key
    exact key
  · intro z hz
    rw [frontier_ball _ hR.ne'] at hz
    have hz' : ‖z‖ = R := by simpa using hz
    have z0 : z ≠ 0 := by
      rintro rfl
      simp at hz'
      exact hR.ne hz'
    have h1 := eval_gg_eq_pow_mul_unitEval hL (Units.mk0 z z0)
    simp only [Units.val_mk0] at h1
    simp only [h1, norm_mul, norm_pow, hz']
    exact mul_le_mul_of_nonneg_left (hK _ (by simpa using hz')) (by positivity)
  · rw [closure_ball _ hR.ne']
    simpa using hu

theorem eval_eq_unitEval_tc (t : T 1) (f : O) : ev t f = vl (tc t 0) f := by
  rw [evalTorus_eq_evalUnits]
  have : tc t = fun _ => tc t 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [this]
  rfl

theorem vanish_aux {R : ℝ} {f : O} (hR : 1 ≤ R) (h : ∀ u : ℂˣ, ‖(u : ℂ)‖ = R → vl u f = 0) : f = 0 := by
  obtain ⟨L, hL⟩ := exists_lb f
  refine eq_zero_of_complexEval_unitary_eq_zero fun x hx => ?_
  have h1 := maximum_modulus_laurent_bound (K := 0) (by linarith) hL (fun u hu => by simp [h u hu]) (x 0) (by rw [hx]; exact hR)
  rw [hx, one_pow, one_mul, mul_zero] at h1
  have h2 : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [h2]
  exact norm_le_zero_iff.1 h1

theorem vanish {R : ℝ} {f : O} (hR : 0 < R) (h : ∀ u : ℂˣ, ‖(u : ℂ)‖ = R → vl u f = 0) : f = 0 := by
  rcases le_total 1 R with h1 | h1
  · exact vanish_aux h1 h
  · have h2 : bar f = 0 := by
      refine vanish_aux (R := R⁻¹) ((one_le_inv₀ hR).2 h1) fun u hu => ?_
      have : vl u (bar f) = vl u⁻¹ f := evalUnits_bar _ f
      rw [this]
      exact h _ (by simp [hu])
    exact bar_injective (by simpa using h2)

theorem last (P : Polynomial O) (hP : P ≠ 0) : ∃ τ : ℕ, ∀ a : ℕ → O, Kills P a → ∃ τ' : ℕ,
    ∀ (j : ℕ) (X K : ℝ), 1 ≤ X → (∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h (a j)‖ ≤ K) →
      ∀ t : T 1, ‖ev t (a j)‖ ≤ X ^ (τ * j + τ') * K := by
  obtain ⟨τ, hτ⟩ := bound P hP
  refine ⟨τ, fun a ha => ?_⟩
  obtain ⟨τ', h⟩ := hτ a ha
  refine ⟨τ', fun j X K hX hK t => ?_⟩
  have h1 := maximum_modulus_laurent_bound (by linarith) (h j) hK (tc t 0) (by rw [norm_torusCoord]; exact hX)
  rw [norm_torusCoord, one_pow, one_mul] at h1
  rw [eval_eq_unitEval_tc]
  exact h1

end SchurFunctorLifts.FibreRecurrence₂.EvaluationNormBounds
end
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂

namespace EvaluationNormBounds

theorem yy_add_eq_mul (a b : ℤ) : yy (a + b) = yy a * yy b := by
  unfold yy
  rw [← laurentMonomial_add]
  rfl

theorem expand_univariateMonomial (m : ℕ) (a : ℤ) : ex m (yy a) = yy (m * a) := by
  unfold yy
  rw [expand_laurentMonomial]
  simp [mul_comm]

theorem ex_injective (m : ℕ) (hm : 0 < m) : Function.Injective (ex m) := by
  refine AddMonoidAlgebra.mapDomain_injective fun v w h => ?_
  have h1 := congrFun h 0
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.univ_unique, Finset.sum_singleton] at h1
  have h2 : v default = w default := mul_right_cancel₀ (by exact_mod_cast hm.ne') h1
  funext i
  rw [Subsingleton.elim i default]
  exact h2

theorem ex_ex (m m' : ℕ) (f : O) : ex m (ex m' f) = ex (m * m') f := by
  have : (ex m).comp (ex m') = ex (m * m') := laurent_ringHom_ext_monomial fun w => by
    simp only [RingHom.comp_apply, expand_laurentMonomial]
    congr 1
    funext _
    push_cast
    ring
  exact congrArg (fun φ : O →+* O => φ f) this

theorem unitEval_expand (m : ℕ) (f : O) (h : ℂˣ) : vl h (ex m f) = vl (h ^ m) f := by
  have : (vl h).comp (ex m) = vl (h ^ m) := laurent_ringHom_ext_monomial fun w => by
    simp only [RingHom.comp_apply, expand_laurentMonomial, unitEval_monomial, Units.val_pow_eq_pow_val]
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  exact congrArg (fun φ : O →+* ℂ => φ f) this

theorem realEval_expand (m : ℕ) (f : O) (X : ℝ) (hX : 0 < X) : rv X (ex m f) = rv (X ^ m) f := by
  have : (realEvalHom X hX.ne').comp (ex m) = realEvalHom (X ^ m) (pow_ne_zero _ hX.ne') := laurent_ringHom_ext_monomial fun w => by
    simp only [RingHom.comp_apply, expand_laurentMonomial, realEvalHom_apply, realEval_monomial]
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  have h1 := congrArg (fun φ : O →+* ℝ => φ f) this
  simpa only [RingHom.comp_apply, realEvalHom_apply] using h1

theorem mass_ex (m : ℕ) (f : O) : mass (ex m f) = mass f := by
  have : (massHom (n := 1)).comp (ex m) = massHom := laurent_ringHom_ext_monomial fun w => by
    simp only [RingHom.comp_apply, expand_laurentMonomial, ← mass_eq, mass_monomial₂]
  have h1 := congrArg (fun φ : O →+* ℤ => φ f) this
  simpa only [RingHom.comp_apply, ← mass_eq] using h1

theorem unitEval_eq_realEval (X : ℝ) (h : ℂˣ) (f : O) (hh : (h : ℂ) = X) : vl h f = rv X f := by
  rw [unitEval_eq_sum_coeff, hh]
  simp [rv, Finsupp.sum]

theorem tendsto_realEval_mass (f : O) : Tendsto (fun X => rv X f) (𝓝 1) (𝓝 (mass f)) := by
  have h1 : ((mass f : ℤ) : ℝ) = ∑ w ∈ f.coeff.support, (f.coeff w : ℝ) * 1 ^ (w 0) := by
    simp [mass, Finsupp.sum]
  rw [h1]
  unfold rv Finsupp.sum
  refine tendsto_finsetSum _ fun w _ => Tendsto.const_mul _ ?_
  exact (continuousAt_zpow₀ (1 : ℝ) (w 0) (Or.inl one_ne_zero)).tendsto

theorem norm_unitEval_le (X : ℝ) (f : O) (h : ℂˣ) (hh : ‖(h : ℂ)‖ = X) :
    ‖vl h f‖ ≤ ∑ w ∈ f.coeff.support, |(f.coeff w : ℝ)| * X ^ (w 0) := by
  rw [unitEval_eq_sum_coeff, Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  simp [hh]

theorem realEval_pos_and_norm_unitEval_le (X : ℝ) (f : O) (hX : 0 < X) (hf : HasNonnegCoeffs f) : (f ≠ 0 → 0 < rv X f) ∧ 0 ≤ rv X f ∧
    ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h f‖ ≤ rv X f := by
  have t0 : ∀ w, 0 ≤ (f.coeff w : ℝ) * X ^ (w 0) := fun w =>
    mul_nonneg (by exact_mod_cast hf w) (zpow_pos hX _).le
  refine ⟨fun h0 => ?_, Finset.sum_nonneg fun w _ => t0 w, fun h hh => ?_⟩
  · obtain ⟨w, hw⟩ := exists_coeff_ne h0
    refine Finset.sum_pos' (fun w _ => t0 w) ⟨w, Finsupp.mem_support_iff.2 hw, ?_⟩
    have : (0 : ℝ) < f.coeff w := by exact_mod_cast lt_of_le_of_ne (hf w) hw.symm
    exact mul_pos this (zpow_pos hX _)
  · refine (norm_unitEval_le X f h hh).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [abs_of_nonneg (by exact_mod_cast hf w)]

end EvaluationNormBounds

open EvaluationNormBounds in
theorem ev' : MonomialValueRules :=
  ⟨yy_add_eq_mul, rfl, expand_univariateMonomial, ex_injective, fun m m' f => ex_ex m m' f, fun m f h => unitEval_expand m f h,
    fun m f X hX => realEval_expand m f X hX, mass_ex, fun h a => unitEval_monomial h _, unitEval_eq_realEval,
    fun X hX => ⟨realEvalHom X hX.ne', realEvalHom_apply X hX.ne'⟩, fun X a => realEval_monomial X _, tendsto_realEval_mass,
    fun X f hX hf => realEval_pos_and_norm_unitEval_le X f hX hf, fun X f hX h => vanish hX h,
    fun X f _ => ⟨_, fun h hh => norm_unitEval_le X f h hh⟩, last⟩

end SchurFunctorLifts.FibreRecurrence₂
end
end
section
open Filter Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
namespace FibrePolynomialProduct
variable {n : ℕ}

def E (m : ℕ) : ShiftOperatorAlgebra n →+* ShiftOperatorAlgebra n := AddMonoidAlgebra.mapRingHom (W n) (ex m)

theorem expandOperator_eq (m : ℕ) (c : ShiftOperatorAlgebra n) : exO m c = E m c := by
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single c]
  rw [map_finsuppSum]
  simp [exO, E]

theorem E_tau (m : ℕ) (g : W n) : E m (tau g) = tau g := by
  simp [E, tau]

theorem E_cst (m : ℕ) (a : O) : E m (cst a : ShiftOperatorAlgebra n) = cst (ex m a) := by
  simp [E, cst]

theorem E_pol (m : ℕ) (P : O[X]) (g : W n) : E m (pol P g) = pol (P.map (ex m)) g := by
  unfold pol
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, E_tau]
  congr 1
  exact RingHom.ext fun a => E_cst m a

theorem pol_mul (P Q : O[X]) (g : W n) : pol (P * Q) g = pol P g * pol Q g :=
  Polynomial.eval₂_mul _ _

theorem pol_one (g : W n) : pol 1 g = 1 := Polynomial.eval₂_one _ _

theorem yy_pow_eq_yy_mul (hE : MonomialValueRules) (w : ℤ) (k : ℕ) : yy w ^ k = yy (k * w) := by
  obtain ⟨hadd, h0, -⟩ := hE
  induction k with
  | zero => simp [h0]
  | succ k ih => rw [pow_succ, ih, ← hadd]; congr 1; push_cast; ring

theorem isRadiallyDominated_shifted_sum (hE : MonomialValueRules) {F : W n → O} (hF : IsRadiallyDominated F) {m : ℕ} (hm : 0 < m) (a : ℕ → ℤ) (g : W n) :
    IsRadiallyDominated fun M => ∑ i ∈ Finset.range m, yy (a i) * F (M + i • g) := by
  obtain ⟨-, -, -, -, -, -, -, -, hvy, -, hρ, hry, -⟩ := hE
  intro X hX
  have hX0 : 0 < X := by linarith
  obtain ⟨C, hC⟩ := hF X hX
  obtain ⟨ρ, hρ⟩ := hρ X hX0
  refine ⟨C, ?_⟩
  have hall : ∀ᶠ M in deep n, ∀ i ∈ Finset.range m, (0 < rv X (F (M + i • g)) ∧
      ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h (F (M + i • g))‖ ≤ C * rv X (F (M + i • g))) :=
    (Filter.eventually_all_finset _).2 fun i _ => deep_shift_ev (i • g) hC
  filter_upwards [hall] with M hM
  have hrvs : rv X (∑ i ∈ Finset.range m, yy (a i) * F (M + i • g)) =
      ∑ i ∈ Finset.range m, X ^ (a i) * rv X (F (M + i • g)) := by
    rw [← hρ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hρ, hρ, hry]
  refine ⟨?_, fun h hh => ?_⟩
  · rw [hrvs]
    exact Finset.sum_pos (fun i hi => mul_pos (zpow_pos hX0 _) (hM i hi).1) ⟨0, Finset.mem_range.2 hm⟩
  · rw [hrvs, map_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [map_mul, norm_mul, hvy, norm_zpow, hh, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hM i hi).2 h hh) (zpow_pos hX0 _).le

def GeometricSumPolynomial (m : ℕ) (w : ℤ) : O[X] := ∑ i ∈ Finset.range m, C (yy w ^ (m - 1 - i)) * X ^ i

theorem geom (hE : MonomialValueRules) (m : ℕ) (w : ℤ) : (X - C (yy w)) * GeometricSumPolynomial m w = X ^ m - C (yy (m * w)) := by
  have h := Commute.mul_geom_sum₂ (Commute.all (X : O[X]) (C (yy w))) m
  have hs : GeometricSumPolynomial m w = ∑ i ∈ Finset.range m, X ^ i * C (yy w) ^ (m - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [C_pow, mul_comm]
  rw [← yy_pow_eq_yy_mul hE w m, C_pow, ← h, hs]

theorem op_sum (hO : OperatorRules) (F : W n → O) {ι : Type} (s : Finset ι) (c : ι → ShiftOperatorAlgebra n) (M : W n) :
    op (∑ i ∈ s, c i) F M = ∑ i ∈ s, op (c i) F M := by
  obtain ⟨hadd, -, -, -, -, -, h0, -⟩ := hO n F
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

theorem op_geometricSum_apply (hO : OperatorRules) (hE : MonomialValueRules) (F : W n → O) (m : ℕ) (w : ℤ) (g M : W n) :
    op (pol (GeometricSumPolynomial m w) g) F M = ∑ i ∈ Finset.range m, yy (((m - 1 - i : ℕ) : ℤ) * w) * F (M + i • g) := by
  have hs : pol (GeometricSumPolynomial m w) g = ∑ i ∈ Finset.range m, pol (C (yy w ^ (m - 1 - i)) * X ^ i) g := by
    unfold pol GeometricSumPolynomial
    exact Polynomial.eval₂_finsetSum _ _ _ _
  rw [hs, op_sum hO]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨-, -, -, -, -, -, -, hp, -⟩ := hO n F
  rw [hp, C_mul_X_pow_eq_monomial, Polynomial.sum_monomial_index _ _ (by simp), yy_pow_eq_yy_mul hE]

theorem isRadiallyDominated_op_prod (hO : OperatorRules) (hE : MonomialValueRules) {m : ℕ} (hm : 0 < m) (g : W n) (T : Multiset ℤ) :
    ∀ F : W n → O, IsRadiallyDominated F → IsRadiallyDominated (op (pol (T.map (GeometricSumPolynomial m)).prod g) F) := by
  induction T using Multiset.induction_on with
  | empty =>
    intro F hF
    have h : op (pol ((0 : Multiset ℤ).map (GeometricSumPolynomial m)).prod g) F = F := by
      funext M
      obtain ⟨-, -, -, -, -, hc, -⟩ := hO n F
      have := hc 1 M
      rw [map_one, one_mul] at this
      simpa [pol_one] using this
    rwa [h]
  | cons w T ih =>
    intro F hF
    have h : op (pol ((w ::ₘ T).map (GeometricSumPolynomial m)).prod g) F = fun M => ∑ i ∈ Finset.range m,
        yy (((m - 1 - i : ℕ) : ℤ) * w) * op (pol (T.map (GeometricSumPolynomial m)).prod g) F (M + i • g) := by
      funext M
      obtain ⟨-, -, hmul, -⟩ := hO n F
      rw [Multiset.map_cons, Multiset.prod_cons, pol_mul, hmul, op_geometricSum_apply hO hE]
    rw [h]
    exact isRadiallyDominated_shifted_sum hE (ih F hF) hm _ g

theorem map_expand_linearFactorProd (hE : MonomialValueRules) (m : ℕ) (T : Multiset ℤ) :
    (pp m T).map (ex m) = pp 1 T * (T.map (GeometricSumPolynomial m)).prod := by
  have hex := hE.2.2.1
  induction T using Multiset.induction_on with
  | empty => simp [pp]
  | cons w T ih =>
    have h1 : ∀ k, pp k (w ::ₘ T) = (X ^ k - C (yy w)) * pp k T := fun k => by simp [pp]
    rw [h1, h1, Polynomial.map_mul, ih, Multiset.map_cons, Multiset.prod_cons]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hex, pow_one]
    rw [← geom hE]
    ring

end FibrePolynomialProduct
end SchurFunctorLifts.FibreRecurrence₂
end
end
section
open Filter Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
open FibrePolynomialProduct

theorem pos : Pos := by
  intro hO hE n F m T hF hm hK
  have hinj := hE.2.2.2.1 m hm
  have hvl := hE.2.2.2.2.2.1
  have hrv := hE.2.2.2.2.2.2.1
  have hmass := hE.2.2.2.2.2.2.2.1
  obtain ⟨hD, ⟨l, l', hl, hl', k1, k2⟩, hP⟩ := hF
  have hkl : ∀ c : ShiftOperatorAlgebra (n + 1), OperatorAnnihilates c F → OperatorAnnihilates (E m c) fun M => ex m (F M) := by
    intro c hc
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hx⟩ := hO (n + 1) F
    have hc' : ∀ᶠ M in deep (n + 1), op c F M = 0 := hc
    show ∀ᶠ M in deep (n + 1), _
    filter_upwards [hc'] with M hM
    rw [← expandOperator_eq, hx, hM, map_zero]
  have hD1 : IsRadiallyDominated fun M => ex m (F M) := by
    intro X hX
    obtain ⟨C, hC⟩ := hD (X ^ m) (one_lt_pow₀ hX hm.ne')
    refine ⟨C, ?_⟩
    filter_upwards [hC] with M hM
    have hX0 : 0 < X := by linarith
    rw [hrv _ _ _ hX0]
    refine ⟨hM.1, fun h hh => ?_⟩
    rw [hvl]
    exact hM.2 (h ^ m) (by simp [hh])
  have hkG : ∀ (c c' : ShiftOperatorAlgebra (n + 1)), OperatorAnnihilates c F → OperatorAnnihilates (E m c) (op c' fun M => ex m (F M)) := fun c c' hc =>
    (hO (n + 1) _).2.2.2.2.2.2.2.2.2.1 _ c' (hkl c hc)
  have hsum : ∀ (s : W (n + 1) → W (n + 1)) (a : O), E m (∑ q, tau (s (er q)) - cst a) = ∑ q, tau (s (er q)) - cst (ex m a) := by
    intro s a
    simp [map_sub, map_sum, E_tau, E_cst]
  refine ⟨op (pol (T.map (GeometricSumPolynomial m)).prod (er 0)) fun M => ex m (F M), ⟨isRadiallyDominated_op_prod hO hE hm _ T _ hD1,
    ⟨ex m l, ex m l', by rw [hmass, hl], by rw [hmass, hl'], ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · have := hkG _ (pol (T.map (GeometricSumPolynomial m)).prod (er 0)) k1
    rwa [show (∑ q, tau (er q) - cst l : ShiftOperatorAlgebra (n + 1)) = ∑ q, tau (id (er q)) - cst l from rfl, hsum] at this
  · have := hkG _ (pol (T.map (GeometricSumPolynomial m)).prod (er 0)) k2
    rwa [show (∑ q, tau (-er q) - cst l' : ShiftOperatorAlgebra (n + 1)) = ∑ q, tau ((fun x => -x) (er q)) - cst l' from rfl, hsum] at this
  · intro r
    obtain ⟨P, hP0, hPk⟩ := hP r
    refine ⟨P.map (ex m), (Polynomial.map_ne_zero_iff hinj).2 hP0, ?_⟩
    have := hkG _ (pol (T.map (GeometricSumPolynomial m)).prod (er 0)) hPk
    rwa [E_pol] at this
  · have h := hkl _ hK
    rw [E_pol, map_expand_linearFactorProd hE, pol_mul] at h
    have h' : ∀ᶠ M in deep (n + 1), op (pol (pp 1 T) (er 0) * pol (T.map (GeometricSumPolynomial m)).prod (er 0)) (fun M => ex m (F M)) M = 0 := h
    show ∀ᶠ M in deep (n + 1), _
    filter_upwards [h'] with M hM
    rw [← (hO (n + 1) _).2.2.1]
    exact hM
  · intro c hc
    rw [expandOperator_eq]
    exact hkG c _ hc

end SchurFunctorLifts.FibreRecurrence₂
end
end
section
namespace SchurFunctorLifts
open FibreRecurrence₂
theorem a1 : A1 := a1Of_holds op' ev' fib (indOf op' ev' (topAOf ev' lim) (rootOf op' ev' har integralityBranchBound_holds mk' br ra) pos top)
end SchurFunctorLifts
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace AdditiveCircleCharacter
open SatoTateDichotomy

theorem cof {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) : ∀ᶠ v in cofinite, v ∉ S := by
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
  simpa using hv

theorem stq {F : Type} [Field F] [NumberField F] (hFI : AnalyticInputsForForms F) (hPNT : TraceMeanPrimeNumberTheorem) (hPlN : PlN) (hDT : PlaceCountRealVersusNatural)
    (hU : UltralimitsAreSheets) (h9 : N9) (hGT : GelfandTsetlinWeylFormula) (hGT2 : GT2) (hSW : WeylOrthonormality) (hWD : WeylCharacterDensity) (hWE : WeylCriterion) {n : ℕ} (h2 : 2 ≤ n)
    (S : Finset (Pl F)) (t : Pl F → Fin n → ℂ) (Q : Dominant n → Form F → Prop) (hun : ∀ v ∉ S, ∀ i, ‖t v i‖ = 1) {R B : Type} [CommRing R]
    (D : Dat R B) (L : Loc D n (Out F S)) (k : R →+* IntLaurentPolynomialRing n) (lam) (hS : IsSch D k (fun _ => 0) lam)
    (hH : L.Hom k) (hα : ∀ v i, (L.α v i : ℂ) = t v.1 i)
    (hform : ∀ ρ, ∃ g : Form F, g.n = L.rk ρ ∧ Fam S g (L.ψ · ρ) ∧ IsUnitModulusFamily (L.ψ · ρ) ∧
      ∀ l : Dominant n, k (D.b ρ) = ch l.1 → Q l g) : SatoTateWith S t Q := by
  obtain ⟨-, -, hC, hE⟩ := hGT2 hGT
  obtain ⟨e, he, hLR⟩ := hE n R B D k lam hS
  choose z hz1 hz2 hz3 hz4 using loc9 L k h9 hU h2 lam hS hH
  choose g hgn hgF hgU hgQ using hform
  obtain ⟨zc, hzc⟩ := glue S (fun v i => (z v i : ℂ)) hz1
  obtain ⟨tc, htc⟩ := glue S (fun v => t v.1) (fun v => hun v.1 v.2)
  have hzc' : ∀ v (hv : v ∉ S) i, (zc v i : ℂ) = z ⟨v, hv⟩ i := fun v hv i => hzc ⟨v, hv⟩ i
  have htc' : ∀ v (hv : v ∉ S) i, (tc v i : ℂ) = t v i := fun v hv i => htc ⟨v, hv⟩ i
  have hα' : ∀ v (hv : v ∉ S) i, (L.α ⟨v, hv⟩ i : ℂ) = t v i := fun v hv i => hα ⟨v, hv⟩ i
  have hT := (hPNT F).2.1
  have hW := fun x => hWE hGT hSW hWD n (Pl F) (PlacesOfNormLe F) x hT
  have hm : ∀ l : Dominant n, ((gelfandTsetlinWeights n l.1).card : ℤ) = L.rk (e l) := by
    intro l
    have hNn : HasNonnegCoeffs (ch l.1) := he l ▸ (hS.2.1.1 (e l)).1
    rw [← (hC n l).1, card_weights_eq_mass hNn, ← he l, (hH _).1]
  have hev : ∀ (v : Out F S) (l : Dominant n), (L.ψ v (e l)).sum = (eig l fun i => (zc v.1 i : ℂ)).sum := by
    intro v l
    rw [hz2, he, ((hC n l).2.2.2.2.2 (z v)).1]
    congr 2; funext i; exact (hzc v i).symm
  have hEz : IsWeylEquidistributed (PlacesOfNormLe F) zc := by
    refine (hW zc).1 fun l hl0 hl => ?_
    let c : Pl F → Multiset ℂ := fun v =>
      if h : v ∉ S then L.ψ ⟨v, h⟩ (e l) else {(eig l fun i => (zc v i : ℂ)).sum}
    have hc : ∀ v, (c v).sum = (eig l fun i => (zc v i : ℂ)).sum := by
      intro v; by_cases h : v ∉ S
      · simp only [c, h, not_false_eq_true, dite_true]; exact hev ⟨v, h⟩ l
      · simp only [c, h, dite_false, Multiset.sum_singleton]
    have h2l : 2 ≤ (g (e l)).n := by
      rw [hgn]
      have h1 := hm l
      have := (hC n l).2.2.2.1 hl0 hl
      omega
    have hN : Nice (PlaceNorm₃ F) c 0 := (hFI.2.2.2 S).2.2.2.2 (g (e l)) _ (hgF (e l)) (hgU (e l)) h2l c
      (fun v => by simp only [c, v.2, not_false_eq_true, dite_true])
    have hB : BdC c := ⟨L.rk (e l), by
      filter_upwards [cof S] with v hv
      simp only [c, hv, not_false_eq_true, dite_true]
      exact ⟨(L.card _ _).le, fun a ha => (hgU (e l) ⟨v, hv⟩ a ha).le⟩⟩
    have := (hPNT F).2.2 c 0 hB hN
    simp only [hc, Nat.cast_zero] at this
    exact this
  have hEq : ∀ y : Pl F → Fin n → Circle, (∀ (v : Out F S) i, (y v.1 i : ℂ) = t v.1 i) → IsWeylEquidistributed (PlacesOfNormLe F) y := by
    intro y hy
    refine (hW zc).2.2 hEz y _ ((hW zc).2.1 hEz (M0 n) (by unfold M0; exact Nat.mul_pos two_pos (primorial_pos _))) ?_
    filter_upwards [cof S] with v hv
    rcases hz3 ⟨v, hv⟩ with ⟨s, hs⟩ | ⟨i, j, hij, h⟩
    · right; refine ⟨s.symm, funext fun i => Circle.ext ?_⟩
      show (y v i : ℂ) = (zc v (s.symm i) : ℂ)
      rw [hzc' v hv, hs, Function.comp_apply, Equiv.apply_symm_apply, hα' v hv, hy ⟨v, hv⟩ i]
    · left; refine ⟨i, j, hij, Circle.ext ?_⟩
      have := congrArg Units.val h
      simp only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_one] at this
      simp only [Circle.coe_pow, Circle.coe_div, Circle.coe_one, hzc' v hv]
      exact this
  have hnull : NatNull (ExceptionalPlaces S t) := by
    have h1 := (hW tc).2.1 (hEq tc htc) (expo n) (by unfold expo; exact Nat.mul_pos (Nat.mul_pos two_pos (primorial_pos _)) (Nat.factorial_pos _))
    have h2 : DensityZeroAlong (PlacesOfNormLe F) (· ∈ ExceptionalPlaces S t) := by
      refine squeeze_zero (fun X => by positivity) (fun X => ?_) h1
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine Nat.cast_le.mpr (Finset.card_le_card fun v hv => ?_)
      simp only [Finset.mem_filter] at hv ⊢
      obtain ⟨hvT, hvS, i, j, hij, hp⟩ := hv
      refine ⟨hvT, i, j, hij, Circle.ext ?_⟩
      simp only [Circle.coe_pow, Circle.coe_div, Circle.coe_one, htc' v hvS]
      exact hp
    have h3 := (hDT hPlN F).1 _ 0 h2
    have e' : ∀ X : ℝ, {v ∈ ExceptionalPlaces S t | q v ≤ X} = {v | q v ≤ X ∧ v ∈ ExceptionalPlaces S t} := fun X => by
      ext; simp [and_comm]
    simp only [NatNull, e']
    exact h3
  have hequid : HaarEquidistributed S t := by
    intro x hx Φ hΦ
    exact (hDT hPlN F).2.1 (fun v => Φ (x v)) (weylIntegral Φ) (hEq x (fun v i => (hx v.1 v.2 i).symm) Φ hΦ)
  have hD : ∀ v (hv : v ∉ S), (∀ ρ, L.ψ ⟨v, hv⟩ ρ = (weightMultiset₂ (k (D.b ρ))).map fun w => evC (L.α ⟨v, hv⟩) (laurentMonomial₃ w)) →
      ∀ l, L.ψ ⟨v, hv⟩ (e l) = eig l (t v) := by
    intro v hv h l
    rw [h, he l, (hC n l).1]
    unfold eig
    refine Multiset.map_congr rfl fun w _ => ?_
    rw [((hC n l).2.2.2.2.2 _).2 w]
    congr 1; funext i; exact hα' v hv i
  refine ⟨hun, fun l => g (e l), fun l v => if h : v ∉ S then L.ψ ⟨v, h⟩ (e l) else 0,
    fun l => hgQ (e l) l (he l), fun l => ⟨?_, fun v hv => ?_⟩, fun l hl v hv => ?_, fun l m => ⟨_, hLR l m, fun v hv => ?_⟩,
    fun v hv hfo l => ?_, fun v hv hE l => ?_, hnull, hequid⟩
  · rw [hgn]; exact_mod_cast (hm l).symm
  · simp only [hv, not_false_eq_true, dite_true]; exact hgF (e l) ⟨v, hv⟩
  · simp only [hv, not_false_eq_true, dite_true]
    have hn : 0 < n := by omega
    rw [std L k (fun x y h => hS.1 h) hS.2.1.2.1 e l (by rw [he l]; exact (hC n l).2.2.2.2.1 hl hn), L.ψπ]
    congr 1; funext i; exact hα' v hv i
  · simp only [hv, not_false_eq_true, dite_true]
    exact (L.mul ⟨v, hv⟩ (e l) (e m)).trans (bind_fs e _ (L.ψ ⟨v, hv⟩)).symm
  · simp only [hv, not_false_eq_true, dite_true]
    rcases hz4 ⟨v, hv⟩ with h | ⟨-, i, j, hij, hfin⟩
    · exact hD v hv h l
    · exfalso; apply hij
      have h1 := hfo i j (by rw [← hα' v hv, ← hα' v hv]; exact fin_ord hfin)
      have hj : t v j ≠ 0 := by intro h0; have := hun v hv j; rw [h0, norm_zero] at this; exact zero_ne_one this
      rw [div_eq_one_iff_eq hj] at h1
      exact Units.ext (by rw [hα' v hv, hα' v hv, h1])
  · simp only [hv, not_false_eq_true, dite_true]
    rcases hz4 ⟨v, hv⟩ with h | ⟨⟨i, j, hij, hp⟩, -⟩
    · exact hD v hv h l
    · exfalso; apply hE
      refine ⟨hv, i, j, hij, ?_⟩
      have := congrArg Units.val hp
      simp only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_one, hα' v hv] at this
      exact this

theorem ex_out (A : Set ℝ) (h : A.Countable) : ∃ x, x ∉ A := by
  by_contra hc
  have hc' : ∀ x, x ∈ A := fun x => by
    by_contra hx
    exact hc ⟨x, hx⟩
  have hA : A = Set.univ := Set.eq_univ_of_forall hc'
  exact Cardinal.not_countable_real (hA ▸ h)

def chr (θ κ : ℝ) : AddChar ℂ Circle where
  toFun z := Circle.exp (θ * (z.re + κ * z.im))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [← Circle.exp_add]
    congr 1
    simp only [Complex.add_re, Complex.add_im]
    ring

theorem chr_apply (θ κ : ℝ) (z : ℂ) : chr θ κ z = Circle.exp (θ * (z.re + κ * z.im)) := rfl

theorem chi : Chi := by
  intro H hH
  obtain ⟨κ, hκ⟩ := ex_out ((fun z : ℂ => -z.re / z.im) '' H) (hH.image _)
  have hne : ∀ z ∈ H, z ≠ 0 → z.re + κ * z.im ≠ 0 := by
    intro z hz h0 h
    by_cases him : z.im = 0
    · apply h0
      apply Complex.ext
      · simpa [him] using h
      · simpa using him
    · apply hκ
      refine ⟨z, hz, ?_⟩
      show -z.re / z.im = κ
      field_simp
      linarith
  obtain ⟨θ, hθ⟩ := ex_out ((fun p : ℂ × ℤ => 2 * Real.pi * p.2 / (p.1.re + κ * p.1.im)) ''
    ((H : Set ℂ) ×ˢ Set.univ)) ((hH.prod Set.countable_univ).image _)
  refine ⟨chr θ κ, fun z hz h1 => ?_⟩
  by_contra h0
  have hL := hne z hz h0
  have h2 : Complex.exp (((θ * (z.re + κ * z.im) : ℝ) : ℂ) * Complex.I) = 1 := by
    have := congrArg (fun c : Circle => (c : ℂ)) h1
    simpa only [chr_apply, Circle.coe_exp, Circle.coe_one] using this
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h2
  have h3 : θ * (z.re + κ * z.im) = 2 * Real.pi * m := by
    have h4 : ((θ * (z.re + κ * z.im) : ℝ) : ℂ) = ((2 * Real.pi * m : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hm]
      push_cast
      ring
    exact_mod_cast h4
  apply hθ
  refine ⟨(z, m), ⟨hz, Set.mem_univ _⟩, ?_⟩
  show 2 * Real.pi * m / (z.re + κ * z.im) = θ
  rw [← h3]
  field_simp

end AdditiveCircleCharacter

theorem stQ : StQ := by
  intro hPNT hPlN hDT hU h9 hGT hGT2 hSW hWD hWE F _ _ hFI n S t Q R B _ D L k lam h2 hun hS hH hα hform
  exact AdditiveCircleCharacter.stq hFI hPNT hPlN hDT hU h9 hGT hGT2 hSW hWD hWE h2 S t Q hun D L k lam hS hH hα hform

theorem chi : Chi := AdditiveCircleCharacter.chi

end SchurFunctorLifts

end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace UpperDensityComap

def comap {n : ℕ} {R B ι κ : Type} [CommRing R] {D : Dat R B} (L : Loc D n ι) (e : κ → ι) : Loc D n κ where
  π := L.π
  deg := L.deg
  rk := L.rk
  α := fun p => L.α (e p)
  ψ := fun p => L.ψ (e p)
  hπ := L.hπ
  unit := fun p => L.unit (e p)
  card := fun p => L.card (e p)
  pos := L.pos
  one := fun p => L.one (e p)
  mul := fun p => L.mul (e p)
  ψπ := fun p => L.ψπ (e p)
  dual := fun p => L.dual (e p)
  degπ := L.degπ
  degOne₂ := L.degOne₂
  degDual := L.degDual
  degm := L.degm

def comb {n : ℕ} (a : Fin n → ℂ) : W n →+ ℂ where
  toFun w := ∑ i, (w i : ℂ) * a i
  map_zero' := by simp
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]

theorem mon_eq_complexEval_monomial {n : ℕ} (x : Fin n → ℂˣ) (w : W n) : mon (fun i => (x i : ℂ)) w = evC x (laurentMonomial₃ w) := by
  simp [evalUnits_monomial, mon, Units.coe_prod]

theorem chi_sum {κ : Type} (χ : AddChar ℂ Circle) (s : Finset κ) (g : κ → ℂ) :
    χ (∑ i ∈ s, g i) = ∏ i ∈ s, χ (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

theorem ev_chi {n : ℕ} (χ : AddChar ℂ Circle) (a : Fin n → ℂ) (w : W n) :
    evC (fun i => Circle.toUnits (χ (a i))) (laurentMonomial₃ w) = (χ (∑ i, (w i : ℂ) * a i) : ℂ) := by
  have h : (∏ i, Circle.toUnits (χ (a i)) ^ w i) = Circle.toUnits (χ (∑ i, (w i : ℂ) * a i)) := by
    rw [chi_sum, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← map_zpow, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul]
  rw [evalUnits_monomial, h]
  rfl

theorem map_eq_of_injOn {A C : Type} [Nonempty A] (f : A → C) (P : Set A) (hf : Set.InjOn f P)
    (s t : Multiset A) (hs : ∀ x ∈ s, x ∈ P) (ht : ∀ x ∈ t, x ∈ P) (h : s.map f = t.map f) : s = t := by
  have e : ∀ u : Multiset A, (∀ x ∈ u, x ∈ P) → (u.map f).map (Function.invFunOn f P) = u := fun u hu => by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id u]
    exact Multiset.map_congr rfl fun x hx => hf.leftInvOn_invFunOn (hu x hx)
  rw [← e s hs, h, e t ht]

theorem nonempty_of_mean {ι : Type} {q : ι → ℝ} (h : CyclicBaseChange.A.Mean q (fun _ => 1) 1) : Nonempty ι := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h0 : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] 1) (𝓝 1) := by simp [CyclicBaseChange.A.Mean] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h0)

theorem dnull_empty {ι : Type} (q : ι → ℝ) : DirichletDensityZero q (∅ : Set ι) := by
  simp only [DirichletDensityZero, CyclicBaseChange.A.Mean, Set.mem_empty_iff_false, if_false, zero_mul, tsum_zero, zero_div]
  exact tendsto_const_nhds

theorem upperDens_mono {F : Type} [Field F] [NumberField F] {A A' : Set (Pl F)} (h : A ⊆ A') :
    upperDens A ≤ upperDens A' := by
  unfold upperDens
  exact Filter.limsup_le_limsup (Eventually.of_forall fun s =>
    ENNReal.div_le_div_right (ENNReal.tsum_mono_subtype (fun v => ENNReal.ofReal (q v ^ (-s))) h) _)

theorem densityZero_nontrivial_torsion_monomial {F : Type} [Field F] [NumberField F] {n : ℕ} (S : Finset (Pl F)) (t : Pl F → Fin n → ℂ)
    (hud : UpperDensityComparison F) (hMB : CyclicBaseChange.A.DirichletMeanRules₂) (hP : CyclicBaseChange.A.IsSummableNormSystem (qo S)) (hM : CyclicBaseChange.A.Mean (qo S) (fun _ => 1) 1)
    (hI : ¬ RootOfUnityRelationPositiveDensity S t) (tu : Out F S → Fin n → ℂˣ) (htu : ∀ v i, (tu v i : ℂ) = t v.1 i)
    (β : W n) (hb : β ≠ 0) (hs : ∑ i, β i = 0) :
    DirichletDensityZero (qo S) {v | IsOfFinOrder (evC (tu v) (laurentMonomial₃ β)) ∧ evC (tu v) (laurentMonomial₃ β) ≠ 1} := by
  have h0 : upperDens {v | v ∉ S ∧ ∃ s : Perm (Fin n), IsOfFinOrder (mon (t v ∘ s) β) ∧
      mon (t v ∘ s) β ≠ 1} = 0 := by
    by_contra h
    exact hI ⟨β, hb, hs, pos_iff_ne_zero.2 h⟩
  let A : Set (Pl F) := {v | v ∉ S ∧ IsOfFinOrder (mon (t v) β) ∧ mon (t v) β ≠ 1}
  have hsub : A ⊆ {v | v ∉ S ∧ ∃ s : Perm (Fin n), IsOfFinOrder (mon (t v ∘ s) β) ∧
      mon (t v ∘ s) β ≠ 1} := fun v hv =>
    ⟨hv.1, 1, by simpa using hv.2.1, by simpa using hv.2.2⟩
  have hA : upperDens A = 0 := le_antisymm ((upperDens_mono hsub).trans_eq h0) zero_le
  have hD := ((hud hMB S hP hM).1 A).1 hA
  have e : ∀ v : Out F S, evC (tu v) (laurentMonomial₃ β) = mon (t v.1) β := fun v => by
    rw [← mon_eq_complexEval_monomial]
    congr 1
    funext i
    exact htu v i
  have hset : {v : Out F S | IsOfFinOrder (evC (tu v) (laurentMonomial₃ β)) ∧ evC (tu v) (laurentMonomial₃ β) ≠ 1} = {v | v.1 ∈ A} := by
    ext v
    simp only [Set.mem_ofPred_eq, e, A]
    exact ⟨fun h => ⟨v.2, h⟩, fun h => h.2⟩
  rw [hset]
  exact hD

end UpperDensityComap
open UpperDensityComap

theorem endR : InfinitesimalCharacterImplication := by
  intro hC hFI hFI2 hMB hXs hChi hUD hCore hStQ hPNT hPlN hDT hUlt hN9 hGT hGT2 hSW hWD hWE
  intro F _ _ _ f S t hn hsat hu τ a hinf hind
  obtain ⟨hC2, hC3, -⟩ := hC F
  have hFIF := hFI F
  have hFIS := hFIF.2.2.2 S
  have hne : Nonempty (Out F S) := nonempty_of_mean hFIS.2.1
  have hT : ∀ (g : Form F) (b : Out F S → Multiset ℂ), Fam S g b → IsUnitModulusFamily b → g.Tempered := fun g b hb hub =>
    hC3 g (Or.inl ⟨hne.some.1, b hne.some, hb hne.some, hub hne.some⟩)
  have ht0 : ∀ (v : Out F S) i, t v.1 i ≠ 0 := fun v i h => by
    have h1 := hu v.1 v.2 i
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hmap : Fam S f (fun v => Finset.univ.val.map (t v.1)) := fun v => hsat v.1 v.2
  have hun : IsUnitModulusFamily (fun v : Out F S => Finset.univ.val.map (t v.1)) := by
    intro v z hz
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact hu v.1 v.2 i
  refine ⟨hT f _ hmap hun, ?_⟩
  by_cases hI : RootOfUnityRelationPositiveDensity S t
  · exact Or.inl hI
  right
  obtain ⟨χ, hχ⟩ := hChi (comb a).range (by rw [AddMonoidHom.coe_range]; exact Set.countable_range _)
  have hH : ∀ w : W f.n, ∑ i, (w i : ℂ) * a i ∈ (comb a).range := fun w => ⟨w, rfl⟩
  have hHa : ∀ i, a i ∈ (comb a).range := fun i =>
    ⟨Pi.single i 1, by simp [comb, Pi.single_apply]⟩
  have hinj : Set.InjOn (fun z : ℂ => (χ z : ℂ)) ((comb a).range : Set ℂ) := by
    intro x hx y hy h
    have h1 : χ x = χ y := Circle.ext h
    have h2 : χ (x - y) = 1 := by
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, h1, mul_inv_cancel]
    exact sub_eq_zero.1 (hχ _ ((comb a).range.sub_mem hx hy) h2)
  obtain ⟨hPl, hMe, htr, X, inf, hX, hXall⟩ := hXs F hMB hFIF (hFI2 F) hC2 S τ (comb a).range χ
  obtain ⟨π, hπs, hπi⟩ := hXall f _ _ hmap hun hinf (by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact hHa i)
  let tu : Out F S → Fin f.n → ℂˣ := fun v i => Units.mk0 (t v.1 i) (ht0 v i)
  let α : Option (Out F S) → Fin f.n → ℂˣ := fun p => p.elim (fun i => Circle.toUnits (χ (a i))) tu
  have hsa : ∀ p, X.sa π p = Finset.univ.val.map fun i => (α p i : ℂ) := by
    rintro (_ | v)
    · rw [(hX π).1, hπi, Multiset.map_map]
      rfl
    · rw [hπs v]
      rfl
  have hIndependentModAlgebraic : Indep α (pure none) := fun β hβ hs => by
    rw [eventually_pure]
    show evC (fun i => Circle.toUnits (χ (a i))) (laurentMonomial₃ β) ≠ 1
    rw [ev_chi]
    intro h1
    exact hind β hβ hs (hχ _ (hH β) (Circle.ext (by simpa using h1)))
  have hD : ∀ β : W f.n, ∑ i, β i = 0 →
      DirichletDensityZero (qx S) {p | IsOfFinOrder (evC (α p) (laurentMonomial₃ β)) ∧ evC (α p) (laurentMonomial₃ β) ≠ 1} := by
    intro β hs
    by_cases hb : β = 0
    · have he : {p | IsOfFinOrder (evC (α p) (laurentMonomial₃ β)) ∧ evC (α p) (laurentMonomial₃ β) ≠ 1} = ∅ := by
        ext p
        simp [hb]
      rw [he]
      exact dnull_empty _
    · exact htr _ (densityZero_nontrivial_torsion_monomial S t (hUD F) hMB hFIS.1 hFIS.2.1 hI tu (fun _ _ => rfl) β hb hs)
  obtain ⟨R, B, inst, D, L, cl, k, lam, hsch, hhom, hLα, hψ, hrk, hdom⟩ :=
    hCore _ (qx S) X f.n α π none hn hPl hMe hsa hIndependentModAlgebraic hD
  refine hStQ hPNT hPlN hDT hUlt hN9 hGT hGT2 hSW hWD hWE F hFIF f.n S t _ R B D (comap L some) k lam hn hu
    hsch hhom ?_ ?_
  · intro v i
    show (L.α (some v) i : ℂ) = t v.1 i
    rw [hLα]
    rfl
  · intro ρ
    obtain ⟨hs, hin, g, hg, hfam, hInf⟩ := hX (cl ρ)
    have hfam' : Fam S g (fun v => (comap L some).ψ v ρ) := by
      intro v
      show Sat v.1 g.φ (L.ψ (some v) ρ)
      rw [hψ]
      exact hfam v
    have hun' : IsUnitModulusFamily (fun v => (comap L some).ψ v ρ) := by
      intro v z hz
      have hz' : z ∈ L.ψ (some v) ρ := hz
      rw [hψ] at hz'
      exact (X.card (cl ρ) (some v)).2 z hz'
    refine ⟨g, ?_, hfam', hun', fun l hl => ⟨hT g _ hfam' hun', ?_⟩⟩
    · show g.n = L.rk ρ
      rw [hrk, hg]
    · have key : inf (cl ρ) = (gelfandTsetlinWeights f.n l.1).map fun w => ∑ i, (w i : ℂ) * a i := by
        refine map_eq_of_injOn _ _ hinj _ _ hin ?_ ?_
        · intro z hz
          obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hz
          exact hH w
        · rw [← hs, ← hψ, hdom ρ l hl, eig, Multiset.map_map]
          exact Multiset.map_congr rfl fun w _ => (mon_eq_complexEval_monomial _ w).trans (ev_chi χ a w)
      rw [← key]
      exact hInf

end SchurFunctorLifts
end
end
section
open NumberField
namespace SchurFunctorLifts
open RamanujanSelberg
theorem onePlaceCriterion_of_finite_of_real (hC : TotallyRealFunctorialityTheorem) (hne : ∀ (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)), ∃ v, v ∉ S)
    (h1 : OnePlaceCriterionFinite) (h2 : OnePlaceCriterionReal) : OnePlaceCriterion₂ := by
  intro F _ _ _ f S t hn hs
  have un : f.Tempered → ∀ v ∉ S, ∀ i, ‖t v i‖ = 1 := fun h v hv i =>
    h.2.2.2.1 v _ (hs v hv) _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  have tm : ∀ v ∉ S, (∀ i, ‖t v i‖ = 1) → f.Tempered := fun v hv h =>
    (hC F).2.1 f (Or.inl ⟨v, _, hs v hv, fun z hz => by obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz; exact h i⟩)
  refine ⟨fun v hv h => ⟨tm v hv h, h1 F f S t hn hs (un (tm v hv h)) v hv⟩, fun τ a ha h => ?_⟩
  have T : f.Tempered := by
    rcases h with h | h
    · obtain ⟨v, hv⟩ := hne F S
      exact tm v hv (h v hv)
    · exact (hC F).2.1 f (Or.inr (Or.inr ⟨τ, _, ha, fun z hz => by
        obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz; exact h i⟩))
  exact ⟨T, fun hi => (h2 F f S t hn hs (un T) τ a ha hi).2⟩
theorem core2 : ClassificationFromIndependentIndex := coreOf CyclicBaseChange.A.meanB ring ult a3 mu a1 a3' ga' me uc cl n9 gT gT2
theorem theorem2Fin : OnePlaceCriterionFinite :=
  endF RamanujanSelberg.main fi CyclicBaseChange.A.meanB xsAll equidistributionAllRanks_holds core2 stQ CyclicBaseChange.pnt CyclicBaseChange.plN CyclicBaseChange.placeCountRealVersusNatural_holds ult n9 gT gT2 sanWeyl wD wE
theorem theorem2Real : OnePlaceCriterionReal :=
  endR RamanujanSelberg.main fi fi2 CyclicBaseChange.A.meanB xsInfAll chi equidistributionAllRanks_holds core2 stQ CyclicBaseChange.pnt CyclicBaseChange.plN CyclicBaseChange.placeCountRealVersusNatural_holds ult n9 gT gT2 sanWeyl wD wE
theorem ex_out (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) : ∃ v, v ∉ S := by
  by_contra h
  push Not at h
  have t := (CyclicBaseChange.pnt F).2.1
  obtain ⟨X, hX⟩ := (t.eventually_gt_atTop S.card).exists
  exact absurd (Finset.card_le_card fun v _ => h v) (not_le.2 hX)
theorem theorem2 : OnePlaceCriterion₂ := onePlaceCriterion_of_finite_of_real RamanujanSelberg.main ex_out theorem2Fin theorem2Real
end SchurFunctorLifts
end
