import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.TriangleIdentity
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.K
open Matrix Finset MvPowerSeries
variable {k R I ι n : Type} [Field k] [CommRing R] [Fintype I] [DecidableEq I]
def lp (m : ℕ) (F : MvPowerSeries I k) : MvPolynomial I k := ∑ e ∈ univ.finsuppAntidiag m, .monomial e (coeff e F)
theorem lp_co (m) (F : MvPowerSeries I k) (e) : (lp m F).coeff e = if e.degree = m then coeff e F else 0 := by
  simp [lp, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finsupp.degree_eq_sum]
theorem homogeneousPart_isHomogeneous (m) (F : MvPowerSeries I k) : (lp m F).IsHomogeneous m := fun e o => by_contra fun z => o (by ((first | rewrite [lp_co] | erw [lp_co] | simp only [lp_co] | skip); (first | rewrite [if_neg (by rwa [Finsupp.degree_eq_weight_one])] | erw [if_neg (by rwa [Finsupp.degree_eq_weight_one])] | simp only [if_neg (by rwa [Finsupp.degree_eq_weight_one])] | skip); (try with_reducible rfl)))
theorem leadingForm_eq_eval_homogeneousPart (φ : R →+* MvPowerSeries I k) (m ξ r) : lf φ m ξ r = (lp m (φ r)).eval ξ := by simp [lf, lp, MvPolynomial.eval_monomial, Finsupp.prod_fintype]
def gr : MvPowerSeries I k →+* PowerSeries (MvPolynomial I k) where
  toFun F := .mk (lp · F)
  map_zero' := by ext; simp [lp_co]
  map_add' F G := by ext; simp [lp_co]; split_ifs <;> simp
  map_one' := by ext m e; by_cases e = 0 <;> by_cases m = 0 <;> simp [lp_co, PowerSeries.coeff_one, coeff_one, MvPolynomial.coeff_one, eq_comm (a := 0), eq_comm (b := e), *]
  map_mul' F G := by
    ext m e
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_mul, lp_co, coeff_mul, ite_sum_zero]
    refine .trans (sum_congr rfl fun x o => ?_) sum_comm
    simp only [ite_zero_mul_ite_zero, ← mem_antidiagonal.1 o, map_add, ← Prod.ext_iff (x := (x.1.degree, x.2.degree)), sum_ite_eq, HasAntidiagonal.mem_antidiagonal]
theorem exists_grading_eq_X_pow_mul {F : MvPowerSeries I k} {D : ℕ} (h : D ≤ F.order) : ∃ G, gr F = .X ^ D * G ∧ G.constantCoeff = lp D F :=
  (PowerSeries.X_pow_dvd_iff.2 fun m l => (PowerSeries.coeff_mk ..).trans (MvPolynomial.ext _ _ fun e => (lp_co ..).trans (ite_eq_right_iff.2 fun q => coeff_of_lt_order ((Nat.cast_lt.2 (q.trans_lt l)).trans_le h)))).imp fun G e =>
    ⟨e, by simpa [gr, PowerSeries.coeff_X_pow_mul'] using congrArg (PowerSeries.coeff D) e.symm⟩
theorem lp_ne {F : MvPowerSeries I k} {D : ℕ} (h : F.order = D) : lp D F ≠ 0 := (order_eq_nat.1 h).1.elim fun e o z => o.1 (by simpa [z, o.2] using (lp_co D F e).symm)
theorem gr_in : Function.Injective (gr (I := I) (k := k)) := fun F G h => MvPowerSeries.ext fun e => by simpa [gr, lp_co] using congrArg (fun x => (PowerSeries.coeff e.degree x).coeff e) h
theorem lp_one {F : MvPowerSeries I k} {c : I → k} (h : 2 ≤ (F - ∑ i, c i • X i).order) : ∃ G, gr F = .X * G ∧ ∀ ξ, G.constantCoeff.eval ξ = ξ ⬝ᵥ c := by
  obtain ⟨G, e, -⟩ := exists_grading_eq_X_pow_mul h
  have : gr (∑ i, c i • X i : MvPowerSeries I k) = .X * .C (∑ i, c i • MvPolynomial.X i) := by
    ext m e
    rw [PowerSeries.coeff_mul_C]
    simp only [gr, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk, lp_co, PowerSeries.coeff_X, map_sum, map_smul, coeff_X, ite_mul, one_mul, zero_mul, apply_ite (MvPolynomial.coeff e),
      MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_X, MvPolynomial.coeff_zero, ite_sum_zero]
    exact sum_congr rfl fun i _ => by by_cases q : e = .single i 1 <;> simp [q, eq_comm]
  exact ⟨.X * G + .C (∑ i, c i • MvPolynomial.X i), by rw [mul_add, ← this, ← mul_assoc, ← sq, ← e, map_sub, sub_add_cancel], fun ξ => by simp [dotProduct, mul_comm]⟩
theorem pt_ex [Infinite k] {F : MvPolynomial I k} (h : F ≠ 0) {c c' : I → k} (o : c ≠ 0) (o' : c' ≠ 0) : ∃ ξ, F.eval ξ ≠ 0 ∧ ξ ⬝ᵥ c ≠ 0 ∧ ξ ⬝ᵥ c' ≠ 0 := by
  have l (c : I → k) (o : c ≠ 0) : ∃ G : MvPolynomial I k, G ≠ 0 ∧ ∀ ξ, G.eval ξ = ξ ⬝ᵥ c := have e ξ : (∑ i, c i • MvPolynomial.X i : MvPolynomial I k).eval ξ = ξ ⬝ᵥ c := by simp [dotProduct, mul_comm]
    ⟨_, fun z => o (funext fun i => by simpa [z] using (e (Pi.single i 1)).symm), e⟩
  obtain ⟨G, g, e⟩ := l c o
  obtain ⟨G', g', e'⟩ := l c' o'
  simpa [e, e', not_or] using mt (MvPolynomial.funext (q := 0)) (mul_ne_zero h (mul_ne_zero g g'))
variable [Fintype n] [DecidableEq n] {φ : R →+* MvPowerSeries I k} {ω : Matrix n n k} {a : Matrix I n k} {ρ d : n → R} {m D : ℕ} {y : Fin m → Bool} {δ : (Fin m → n × n) → R}
def sa (ω : Matrix n n k) (a : Matrix I n k) (b : Bool) : (I → k) →ₗ[k] n → k := (bif b then a else a * ω).vecMulLinear
omit [DecidableEq I] [DecidableEq n] in
theorem dotProduct_eq_zero_of_skew [CharZero k] (w : ωᵀ = -ω) (b x) : sa ω a (!b) x ⬝ᵥ sa ω a b x = 0 := by
  have : x ᵥ* a ᵥ* ω ⬝ᵥ x ᵥ* a = 0 := CharZero.eq_neg_self_iff.1 (by conv_lhs => rw [← dotProduct_mulVec, ← vecMul_transpose, w, vecMul_neg, dotProduct_neg, dotProduct_comm])
  cases b <;> simpa [sa, dotProduct_comm] using this
omit [Fintype I] [DecidableEq I] in
theorem map_mem_Pu_of_sl {O : Type} [CommRing O] [IsDomain O] {ψ : R →+* O} (i : Function.Injective ψ) {π : O} (π0 : π ≠ 0) (z : d ⬝ᵥ ρ = 0) {r : Bool → n → O} (e1 : ∀ b l, ψ ((bif b then ρ else d) l) = π * r b l) {t} (f1 : ∀ s, ψ (δ s) = π ^ D * t s) (s : IsSlotTensor ρ d y δ) (ε : O →+* k) :
    (∀ j, ε ∘ r (y j) ≠ 0 ∧ ε ∘ r (!y j) ≠ 0) → ε ∘ t ∈ WedgePureTensorSpan (fun j => ε ∘ r (y j)) fun j => ε ∘ r (!y j) := by
  obtain ⟨q, q0, s⟩ := s
  have dv (b w) (o : (bif b then d else ρ) ⬝ᵥ w = 0) : r (!b) ⬝ᵥ ψ ∘ w = 0 := (mul_eq_zero.1 (show π * _ = 0 by
    rw [← map_zero ψ, ← o, ψ.map_dotProduct, ← smul_eq_mul, ← smul_dotProduct]; congr 1; exact funext fun l => (e1 _ l).symm.trans (by cases b <;> rfl))).resolve_left π0
  refine map_mem_Pu_of_smul_mem ε (mul_ne_zero ((map_ne_zero_iff ψ i).2 q0) (pow_ne_zero D π0)) (Set.mem_of_eq_of_mem (y := ψ ∘ (q • δ)) (funext fun s => by simp [f1, mul_assoc]) (Submodule.span_induction (p := fun v _ => ψ ∘ v ∈ WedgePureTensorSpan _ _) ?_
    (Set.mem_of_eq_of_mem (funext fun _ => map_zero ψ) (zero_mem _)) (fun u v _ _ i j => Set.mem_of_eq_of_mem (funext fun _ => map_add ψ ..) (add_mem i j)) (fun c v _ i => Set.mem_of_eq_of_mem (funext fun _ => map_mul ψ ..) (Submodule.smul_mem _ (ψ c) i)) s))
    fun j => (mul_eq_zero.1 (show π * _ = 0 from ?_)).resolve_left π0
  · rintro _ ⟨w, o, rfl⟩
    exact Submodule.subset_span ⟨fun j => π • ψ ∘ w j, fun j => by rw [dotProduct_smul, dv _ _ (o j), smul_zero], funext fun s => (map_prod ..).trans (prod_congr rfl fun j _ => by simp [wg, e1]; ring
                                                                                                                                                                                    all_goals (first | (simp_all; done) | measurability | linarith | (push_cast; ring1) | (field_simp; done) | (field_simp; ring1) | (simp; ring1) | (norm_cast; done) | (congr 2; done) | (congr!; done) | (ext; rfl) | (funext; simp; done) | (dsimp only; rfl) | cat_disch | tauto | grind | aesop | with_unfolding_all rfl))⟩
  rw [← dv (y j) (bif y j then ρ else d) (by cases y j <;> simpa [dotProduct_comm] using z), ← smul_eq_mul, ← dotProduct_smul]; congr 1; exact funext fun l => (e1 _ l).symm
theorem gr_sl (i : Function.Injective φ) (w : ω.det ≠ 0) (z : d ⬝ᵥ ρ = 0) (h : ∀ l, 2 ≤ (φ (ρ l) - ∑ i, a i l • X i).order ∧ 2 ≤ (φ (d l) - ∑ i, (a i ᵥ* ω) l • X i).order) (s : IsSlotTensor ρ d y δ) (o : D ≤ od φ δ) (x) (x0 : ∀ j, sa ω a (y j) x ≠ 0) :
    (fun s => (lp D (φ (δ s))).eval x) ∈ WedgePureTensorSpan (fun j => sa ω a (y j) x) fun j => sa ω a (!y j) x := by
  have (b : Bool) (l) : ∃ G, gr (φ ((bif b then ρ else d) l)) = .X * G ∧ G.constantCoeff.eval x = sa ω a b x l := b.rec ((lp_one (h l).2).imp fun _ e => ⟨e.1, e.2 x⟩) ((lp_one (h l).1).imp fun _ e => ⟨e.1, e.2 x⟩)
  choose r e1 e2 using this
  choose t f1 f2 using fun s => exists_grading_eq_X_pow_mul (o.trans (iInf_le _ s))
  have := map_mem_Pu_of_sl (ψ := gr.comp φ) (gr_in.comp i) PowerSeries.X_ne_zero z e1 f1 s ((MvPolynomial.eval x).comp PowerSeries.constantCoeff)
    fun j => ⟨fun z => x0 j ((funext (e2 _)).symm.trans z), fun z => x0 j (by
      replace z := (funext (e2 _)).symm.trans z
      revert z
      cases y j <;> simp only [sa, cond, Bool.not, vecMulLinear_apply, ← vecMul_vecMul]
      exacts [fun z => by rw [z, zero_vecMul], eq_zero_of_vecMul_eq_zero w])⟩
  simpa only [Function.comp_def, RingHom.comp_apply, e2, f2] using this
omit [Fintype I] [DecidableEq I] in
theorem exists_order_attained [Finite ι] {v : ι → R} (h : od φ v ≤ m) : ∃ D ≤ m, ∃ s, od φ v = D ∧ (φ (v s)).order = D := by
  have := isEmpty_or_nonempty ι |>.resolve_left fun _ => by simp [od, iInf_of_empty] at h
  obtain ⟨s, e⟩ := exists_eq_ciInf_of_finite (f := fun i => (φ (v i)).order)
  obtain ⟨D, q, l⟩ := ENat.le_coe_iff.1 h
  exact ⟨D, l, s, q, e.trans q⟩
omit [DecidableEq I] [DecidableEq n] in
theorem sa_ne [CharZero k] (w : ωᵀ = -ω) {x z} (b) : sa ω a (!b) z ⬝ᵥ sa ω a b x = 0 ↔ z ⬝ᵥ (a * ω) *ᵥ (x ᵥ* a) = 0 := by
  rw [dotProduct_mulVec]
  cases b
  · rw [dotProduct_comm]; exact (dotProduct_antisymm (α := fun _ : Fin 1 => sa ω a true) (β := fun _ => sa ω a false) (fun _ => dotProduct_eq_zero_of_skew w true) 0 x z).congr_left.trans neg_eq_zero
  rfl
theorem chainDegreesNonneg_holds : ChainDegreesNonneg := by
  intro k R I n _ _ _ _ _ _ _ _ _ φ ω a ρ d i w w' _ ⟨u, v, o⟩ z h m y δ s
  refine le_of_not_gt fun l => ?_
  obtain ⟨D, l', r, e, e'⟩ := exists_order_attained l.le
  have c : (of a * ω) *ᵥ (Pi.single v 1 ᵥ* of a) ≠ 0 := fun c => o (by rw [single_one_vecMul] at c; exact congrFun c u)
  obtain ⟨ξ, p, q, -⟩ := pt_ex (lp_ne e') c c
  have := congrFun (tensor_eval_transport (fun j => dotProduct_eq_zero_of_skew w (y j)) (fun s => homogeneousPart_isHomogeneous ..) l' (gr_sl (a := of a) i w' z h s e.ge) fun j => mt (sa_ne w _).1 q) r
  rw [zero_pow (Nat.sub_ne_zero_of_lt (Nat.cast_lt.1 (e ▸ l))), zero_smul] at this
  exact mul_ne_zero (prod_ne_zero_iff.2 fun j _ => mt (sa_ne w _).1 q) p this
end ProPGrothendieck.MonodromyTensorLemmas.K
