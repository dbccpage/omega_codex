import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.IndexMap
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.FramesAndShears
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.DividedPowerSeries
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.TensorTransport

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open MumfordTateTateForms (slotwiseTensorAction)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {R σ : Type} [CommRing R] (Q : ℕ → R → Prop)
def Spt (T s : ℕ) (P : MvPolynomial σ R) : Prop := ∃ (J : Type) (B : Finset J) (F : J → R) (d : J → σ →₀ ℕ), B.card ≤ T ∧ (∀ i ∈ B, Q s (F i)) ∧ P = ∑ i ∈ B, .monomial (d i) (F i)
variable {Q} (one : Q 0 1) (mul : ∀ s s' x y, Q s x → Q s' y → Q (s + s') (x * y))
include mul
theorem Spt.mul' {T T' s s'} {P P' : MvPolynomial σ R} (h : Spt Q T s P) (h' : Spt Q T' s' P') : Spt Q (T * T') (s + s') (P * P') := by
  obtain ⟨J, B, F, d, a, b, rfl⟩ := h
  obtain ⟨J', B', F', d', a', b', rfl⟩ := h'
  exact ⟨J × J', B ×ˢ B', fun i => F i.1 * F' i.2, fun i => d i.1 + d' i.2, (Finset.card_product _ _).trans_le (Nat.mul_le_mul a a'),
    fun i m => mul _ _ _ _ (b _ (Finset.mem_product.1 m).1) (b' _ (Finset.mem_product.1 m).2), by
      simp only [Finset.sum_mul_sum, Finset.sum_product, MvPolynomial.monomial_mul]⟩
include one
theorem boundedSupport_aeval_monomial {T s} {f : σ → MvPolynomial σ R} (h : ∀ x, Spt Q T s (f x)) (i : ℕ) : ∀ d : σ →₀ ℕ, d.degree = i →
    Spt Q (T ^ i) (s * i) (MvPolynomial.aeval f (.monomial d (1 : R))) := by
  induction i with
  | zero => exact fun d e => ⟨Unit, {()}, fun _ => 1, fun _ => 0, by simp, fun _ _ => one, by simp [(Finsupp.degree_eq_zero_iff d).1 e]⟩
  | succ i ih =>
    intro d e
    obtain ⟨x, m⟩ := Finsupp.ne_iff.1 (show d ≠ 0 from fun z => by simp [z] at e)
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + .single x 1 := ⟨_, (Finsupp.sub_add_single_one_cancel m).symm⟩
    rw [map_add, Finsupp.degree_single] at e
    rw [MvPolynomial.monomial_add_single, pow_one, map_mul, MvPolynomial.aeval_X, pow_succ, Nat.mul_succ]
    exact Spt.mul' mul (ih d' (by omega)) (h x)
omit [Fact l.Prime] in
theorem Cx.exists_entry_eq_bounded_sum {v : Win c.F} {j s} {h : c.LevelAffineMap j R} (z : Q s 0) (a : ∀ r, (∀ r', Q s (h.a r r')) ∧ ∀ r', Q s (h.b r r')) (y x) : ∃ i ≤ c.wt (pw v 1) j,
    ∃ (J : Type) (B : Finset J) (F : J → R), B.card ≤ (card (c.LevelEntryIndex j) + 1) ^ i ∧ (∀ q ∈ B, Q (s * i) (F q)) ∧ Cx.tq v j h y x = ∑ q ∈ B, F q := by
  have d : x.mo.degree ≤ c.wt (pw v 1) j := by
    rw [show pw v 1 = fun j => (v j).p.1 from funext fun _ => pow_one _, Finsupp.degree_eq_sum]
    exact le_trans (Finset.sum_le_sum fun s _ => Nat.le_mul_of_pos_left _ (pow_pos (v j).p.2.pos _)) x.2
  obtain ⟨J, B, F, u, p, q, e⟩ := boundedSupport_aeval_monomial one mul (T := card (c.LevelEntryIndex j) + 1) (s := s) (f := fun x : c.LevelEntryIndex j × Fin (2 * k) =>
    ∑ e, MvPolynomial.C (big h x.1 e) * .X (e, x.2) + .C (h.b x.1.1 x.1.2)) (fun x => ⟨Option (c.LevelEntryIndex j), Finset.univ, (·.elim (h.b x.1.1 x.1.2) (big h x.1)),
      (·.elim 0 fun e => .single (e, x.2) 1), by simp, fun o _ => by
        rcases o with _ | e
        · exact (a _).2 _
        · change Q s (h.a x.1.1 e.1 * (1 : Matrix _ _ R) x.1.2 e.2)
          rw [one_apply]; split_ifs; exacts [(mul_one (h.a _ _)).symm ▸ (a _).1 _, (mul_zero (h.a _ _)).symm ▸ z],
      by rw [Fintype.sum_option]; simp only [MvPolynomial.C_mul_X_eq_monomial, Option.elim]; exact add_comm _ _⟩) _ x.mo rfl
  refine ⟨_, d, J, B.filter (u · = y.mo), F, (Finset.card_filter_le _ _).trans p, fun i m => q i (Finset.mem_filter.1 m).1, (congrArg (fun P : MvPolynomial _ R => P.coeff y.mo) e).trans ?_⟩
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_filter]
end
section
variable {S S' : Type} [CommRing S] [CommRing S']
def boundedSumIndex (α : (Uz δ).σ g δ) (s : Fin (2 * δ)) : Fin (g + g) := (α.1.1 s.castSucc).get ((α.2.2 _).2 s.2)
theorem tensorEntry_eq_apply_index {S : Type} [Zero S] (x : TensorCoordinates₂ g δ S) (α) : tn x α = x (boundedSumIndex α) := dif_pos fun s => (α.2.2 _).2 s.2
theorem boundedSumIndex_spec (α : (Uz δ).σ g δ) : (∀ s : Fin (2 * δ), α.1.1 s.castSucc = some (boundedSumIndex α s)) ∧ α.1.1 (.last _) = none :=
  ⟨fun _ => (Option.some_get _).symm, by simpa using α.2.2 (.last _)⟩
theorem boundedSumIndex_bijective : Function.Bijective (boundedSumIndex (g := g) (δ := δ)) := ⟨fun α β e => Subtype.ext (Prod.ext (funext fun s => s.lastCases (by rw [(boundedSumIndex_spec α).2, (boundedSumIndex_spec β).2])
    fun s => by rw [(boundedSumIndex_spec α).1, (boundedSumIndex_spec β).1, e]) (Fin.ext (α.2.1.trans β.2.1.symm))),
  fun t => ⟨⟨(Fin.snoc (α := fun _ => Option _) (fun s => some (t s)) none, ⟨δ, by omega⟩), rfl, fun s => s.lastCases (by simp) (by simp)⟩, funext fun s => by simp [boundedSumIndex]⟩⟩
theorem tens_col {J : ℕ} [NeZero J] {C C' : Type} [DecidableEq C] (t : Mx g S) (u : S) (q : C) (x : TensorCoordinates₂ g δ S) :
    ((tens (δ := δ) (J := J) (C := C') t u).a * (∑ α, single ((Uz δ).at J α) q (tn x α) : Matrix (LtJ g δ J) C S) : Matrix (LtJ g δ J) C S) = ∑ α, single ((Uz δ).at J α) q (tn (u ^ δ • slotwiseTensorAction (fun _ => t) x) α) := by
  ext r q'
  simp only [Matrix.mul_sum, Matrix.sum_apply]
  by_cases e : q = q'; swap
  · simp [Matrix.mul_apply, single_apply, e]
  subst e
  simp only [mul_single_apply_same, single_apply, and_true, tensorEntry_eq_apply_index]
  by_cases h : ∃ β, (Uz δ).at J β = r
  · obtain ⟨β, rfl⟩ := h
    rw [Finset.sum_eq_single β (fun α _ n => if_neg fun e => n (Subtype.ext (congrArg Prod.fst e))) (by simp), if_pos rfl, Pi.smul_apply, slotwiseTensorAction, smul_eq_mul, Finset.mul_sum]
    refine Fintype.sum_bijective _ boundedSumIndex_bijective _ _ fun α => ?_
    rw [tens_a, if_pos ⟨rfl, Fin.ext (β.2.1.trans α.2.1.symm)⟩, mul_assoc, piM, Fin.prod_univ_castSucc]
    simp only [Lt.at, (boundedSumIndex_spec _).1, (boundedSumIndex_spec _).2, β.2.1]
    congr 2; exact mul_one _
  · refine (Finset.sum_eq_zero fun α _ => mul_eq_zero_of_left ?_ _).trans (Finset.sum_eq_zero fun α _ => if_neg fun e => h ⟨α, e⟩).symm
    rw [tens_a]; split_ifs with e
    · exact mul_eq_zero_of_right _ (by_contra fun n => h ⟨⟨r.1, (has_iff_of_piMatrix_ne_zero _ _ n).2 (e.2 ▸ α.2)⟩, Prod.ext rfl e.1.symm⟩)
    · rfl
theorem tensorProdAction_smul {r : ℕ} (t : Fin r → Mx g S) (u : S) (x) : slotwiseTensorAction t (u • x) = u • slotwiseTensorAction t x := by ext; simp [slotwiseTensorAction, Finset.mul_sum, mul_left_comm]
namespace Cx
omit [Fact l.Prime]
variable {j : ℕ} {v : Win c.F}
def nH : c.LevelAffineMap j (c.Zn j) →* c.AffineMapsAtLevel j where
  toFun := nA
  map_one' := Aff.ext rfl (by ext; simp [nA])
  map_mul' h h' := Aff.ext rfl (Matrix.ext fun r s => by
    change ite _ (∑ y, h.a r y * _ + _) _ = ∑ y, h.a r y * ite _ _ _ + ite _ _ _
    split_ifs; exacts [rfl, by simp])
theorem indexOperator_linear (a) : nA (c := c) (j := j) (.lin a) = .lin a := Aff.ext rfl (by ext; simp [nA, Aff.lin])
theorem at_map (f : S →+* S') (p : c.Lp j) (x : TensorCoordinates₂ g δ S) : Aff.map f (p.at x) = p.at (f ∘ x) := by
  have : ∀ t : Option _, f (t.elim 1 x) = t.elim 1 (f ∘ x) := fun t => by cases t <;> simp
  refine Aff.ext ?_ ?_ <;> ext <;> simp [Aff.map, Lp.at, Matrix.sum_apply, this]
theorem col_at (i) (x : TensorCoordinates₂ g δ S) : (colP (c := c) i j).at x = ⟨1, ∑ α, single ((Uz δ).at _ α) ((), Fin.ofNat _ i) (tn x α)⟩ := by
  refine Aff.ext (by simp [Lp.at, colP]) ?_
  ext r s
  simp only [Lp.at, colP, Fintype.sum_option, Option.elim, Aff.one_b, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, Matrix.zero_apply, Int.cast_zero,
    mul_zero, zero_add, single_apply, tensorEntry_eq_apply_index, Int.cast_sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> simp [Pi.single_apply]
theorem cov_col (i) : Cov (c := c) (colP i) := ⟨1, (c.Q_top.eventually_ge_atTop (card ((Uz δ).σ g δ) + 1)).mono fun j q => ⟨fun t r => by
  have q : (card ((Uz δ).σ g δ) + 1 : ℤ) ≤ c.Q j ^ 1 := by exact_mod_cast pow_one (c.Q j) ▸ q
  rcases t with _ | t
  · exact ⟨fun r' => le_trans (by rw [colP, Option.elim_none, Aff.one_a, one_apply]; split_ifs <;> simp; positivity) q, fun _ => by simp [colP]⟩
  · refine ⟨fun _ => by simp [colP], fun s => ?_⟩
    simp only [colP, Option.elim_some, Matrix.sum_apply]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ 1 fun α _ => ?_)).trans (le_trans (by simp) q)
    rw [single_apply, tensorEntry_eq_apply_index, Pi.single_apply]; split_ifs <;> simp, fun S _ x => ⟨by rw [col_at]; exact (Aff.tr _).isUnit, fun t u => by
    rw [col_at, col_at]
    exact Aff.ext (by simp) (by simpa [show ∀ C, (tens (J := c.J j) (δ := δ) (C := C) t u).b = 0 from fun _ => rfl] using tens_col t u _ x)⟩⟩⟩
theorem inducedMatrix_map₃ (f : S →+* S') (h j) : (bA v S h j).map f = bA v S' h j := by
  have : Aff.map f (Aff.map (Int.castRingHom S) (h j)) = Aff.map (Int.castRingHom S') (h j) := Aff.ext (by ext; simp [Aff.map]) (by ext; simp [Aff.map])
  rw [bA, bA, ← this, ← affineActionMatrix_map f, ← permutationMatrix_map f]; ext; exact map_mul f _ _
theorem blockAction_mul (h h' j) (u : IsUnit (h j)) (u' : IsUnit (h' j)) : bA v S (h * h') j = bA v S h' j * bA v S h j := by
  rw [bA, bA, bA, ← mul_kronecker_mul, ← affineActionMatrix_mul, Pi.mul_apply, map_mul, map_mul]
  exact congrArg (· ⊗ₖ _) ((congrArg _ (map_mul nH _ _)).trans (permutationMatrix_mul_of_isUnit ((u.map _).map nH) ((u'.map _).map nH)))
theorem inducedMatrix_linear (h : ∀ j, Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ) : bA v S (fun j => .lin (h j)) = both v S fun _ => h := funext fun j => by
  have : ∀ (R : Type) [CommRing R], Aff.map (Int.castRingHom R) (.lin (h j) : c.LevelAffineMap j ℤ) = .lin ((h j).map (↑)) := fun R _ => Aff.ext rfl (Matrix.map_zero _ Int.cast_zero)
  rw [bA, this, this, indexOperator_linear, both]
theorem isUnit_inducedMatrix {h j} (u : IsUnit (h j)) : IsUnit (bA v S h j) := (isUnit_permutationMatrix _).kronecker (isUnit_affineActionMatrix (u.map _))
theorem hat_cj (f : c.cov.S j →+* S) {p : c.Lp j} {m m' : SignedMove} (x : TensorCoordinates₂ g δ (c.Zn j)) (y : TensorCoordinates₂ g δ S) (u : IsUnit (p.at x))
    (e : ∀ (S : Type) [CommRing S] B μ (x : TensorCoordinates₂ g δ S), m.sh B μ * p.at x = p.at x * m'.sh B μ) (W a) :
    c.pm S (nA (p.at x)) ⊗ₖ tq v j (p.at y) * (moveMonomialMatrix v m W a j).map f = (moveMonomialMatrix v m' W a j).map f * c.pm S (nA (p.at x)) ⊗ₖ tq v j (p.at y) := by
  let φ := fun z => (MvPolynomial.basisMonomials (Fin (g + g)) S).constr S fun d => f (num' (W j) (a j) j z d)
  have q : ∀ m : SignedMove, (moveMonomialMatrix v m W a j).map f = ∑ z : Fin (g + g) → c.Zn j, (∑ μ : Fin (g + g) → c.Zn j, f (c.em j fun _ => MumfordTateTateForms.ee (1 / (l ^ c.ν j : ℕ)) ^ (-8 * (z ⬝ᵥ Φ.E.map (↑) *ᵥ μ)).val) •
      c.pm S (m.sh Φ.E μ)) ⊗ₖ (tq v j (m.sh (StandardIntegerMatrix g) (MvPolynomial.map (Int.castRingHom S) ∘ (-((StandardIntegerMatrix g).map (↑) *ᵥ MvPolynomial.X))))).map (φ z) := fun m => by
    refine (map_sum f.mapMatrix _ _).trans (Finset.sum_congr rfl fun z _ => Matrix.ext fun r r' => (map_mul f _ _).trans (congrArg₂ (· * ·) ?_ ?_))
    · rw [Matrix.sum_apply, Matrix.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun μ _ => by rw [← permutationMatrix_map f]; exact map_mul f _ _
    · rw [← sh_map, ← affineActionMatrix_map, map_apply, map_apply, map_apply]
      generalize tq (R := MvPolynomial _ ℤ) v j _ r.2 r'.2 = P
      conv_rhs => rw [P.as_sum]
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.map_monomial, ← mul_one (Int.castRingHom S _), ← smul_eq_mul (Int.castRingHom S _), ← MvPolynomial.smul_monomial, map_smul (φ z), map_zsmul, zsmul_eq_mul]
      exact congrArg _ ((Module.Basis.constr_basis (MvPolynomial.basisMonomials _ S) S (fun d => f (num' (W j) (a j) j z d)) d).symm.trans (by rw [MvPolynomial.coe_basisMonomials]))
  rw [q, q, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => (mul_kronecker_mul _ _ _ _).symm.trans ((congrArg₂ (kroneckerMap _) ?_ ?_).trans (mul_kronecker_mul _ _ _ _))
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have := congrArg nH (e _ Φ.E μ x)
    rw [map_mul, map_mul, show ∀ m : SignedMove, nH (c := c) (m.sh Φ.E μ) = m.sh Φ.E μ from fun _ => indexOperator_linear _, show ∀ m : SignedMove, nH (c := c) (m.sh Φ.E μ) = m.sh Φ.E μ from fun _ => indexOperator_linear _] at this
    rw [Matrix.mul_smul, Matrix.smul_mul]; exact congrArg _ (permutationMatrix_conj (u.map nH) this)
  · have := congrArg (tq v j) (e _ (StandardIntegerMatrix g) (MvPolynomial.map (Int.castRingHom S) ∘ (-((StandardIntegerMatrix g).map (↑) *ᵥ MvPolynomial.X))) (MvPolynomial.C ∘ y))
    rw [affineActionMatrix_mul, affineActionMatrix_mul, ← at_map, ← affineActionMatrix_map] at this
    ext r r'
    simpa only [Matrix.mul_apply, map_apply, map_sum, mul_comm _ (MvPolynomial.C _), MvPolynomial.C_mul', map_smul, smul_eq_mul, mul_comm (φ z _)] using congrArg (φ z) (congrFun₂ this r r')
theorem periodMatrix_deRham (c : Cx A Φ K l k δ Ax) (z : Φ.T) (e : TensorCoordinates₂ g δ ℤ) : (MvPowerSeries.C (2 * Real.pi * Complex.I)⁻¹ : PS n ℂ) ^ δ • slotwiseTensorAction (fun _ => Ωs z) (Int.castRingHom _ ∘ e) =
    fun t => Φ.ser z (Φ.deRhamFormOfTensor e t) := funext fun t => by
  let a : Mx g (Φ.AnalyticSubring z) := fun i i' => ⟨fun τ => 2 * Real.pi * Complex.I * Φ.per τ i i', c.std.2.1.mem_analyticSubring_of_analyticAt z.2 (analyticAt_const.mul (c.std.2.1.an.2.1 i i' _ z.2))⟩
  let u : Φ.AnalyticSubring z := ⟨fun _ => (2 * Real.pi * Complex.I)⁻¹, c.std.2.1.mem_analyticSubring_of_analyticAt z.2 analyticAt_const⟩
  have q : Φ.deRhamFormOfTensor e t = (u ^ δ * ∑ b : Fin (2 * δ) → _, (∏ s, a (t s) (b s)) * e b : Φ.AnalyticSubring z) := funext fun τ => by
    change _ = ((Pi.evalRingHom _ τ).comp (Φ.AnalyticSubring z).subtype) (u ^ δ * ∑ b : Fin (2 * δ) → _, (∏ s, a (t s) (b s)) * e b)
    simp only [map_mul, map_pow, map_sum, map_prod, map_intCast, deRhamFormOfTensor, slotwiseTensorAction, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change _ = (2 * Real.pi * Complex.I)⁻¹ ^ δ * ((∏ s, 2 * Real.pi * Complex.I * Φ.per τ (t s) (b s)) * _)
    have := Complex.two_pi_I_ne_zero
    generalize 2 * Real.pi * Complex.I = w at this ⊢
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul']
    field_simp
    rw [div_pow, one_pow]; field_simp
  rw [q]
  change _ = Φ.serHom z (u ^ δ * ∑ b : Fin (2 * δ) → _, (∏ s, a (t s) (b s)) * e b)
  simp only [map_mul, map_pow, map_sum, map_prod, map_intCast]
  rw [show Φ.serHom z u = _ from ser_const _]; rfl
end Cx
end

end TranscendenceDegreeOne.E
