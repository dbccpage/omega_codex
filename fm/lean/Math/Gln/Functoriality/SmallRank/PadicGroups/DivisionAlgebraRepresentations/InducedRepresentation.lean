import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B)
noncomputable def dv (n : ℕ) (y : (LocalAlgebraAt B w)ˣ) : ℤ := -WithZero.log (Valued.v (reducedNorm₂ n (Ew E w) (y : LocalAlgebraAt B w)))
include N
theorem valuation_reducedNorm_mul (x y : LocalAlgebraAt B w) : Valued.v (reducedNorm₂ n (Ew E w) (x * y)) =
    Valued.v (reducedNorm₂ n (Ew E w) x) * Valued.v (reducedNorm₂ n (Ew E w) y) := by rw [N.mul, map_mul]
theorem valuation_reducedNorm_eq_exp_neg_order (y : (LocalAlgebraAt B w)ˣ) : Valued.v (reducedNorm₂ n (Ew E w) (y : LocalAlgebraAt B w)) = WithZero.exp (-dv n y) := by
  have := valuation_reducedNorm_mul N (y : LocalAlgebraAt B w) (y⁻¹ : (LocalAlgebraAt B w)ˣ)
  rw [Units.mul_inv, N.one, map_one] at this
  rw [dv, neg_neg, WithZero.exp_log (left_ne_zero_of_mul_eq_one this.symm)]
theorem reducedNormOrder_eq_of_valuation {y : (LocalAlgebraAt B w)ˣ} {a : ℤ} (h : Valued.v (reducedNorm₂ n (Ew E w) (y : LocalAlgebraAt B w)) = WithZero.exp (-a)) :
    dv n y = a := by rw [dv, h]; simp
theorem reducedNormOrder_mul (x y : (LocalAlgebraAt B w)ˣ) : dv n (x * y) = dv n x + dv n y :=
  reducedNormOrder_eq_of_valuation N (by rw [Units.val_mul, valuation_reducedNorm_mul N, valuation_reducedNorm_eq_exp_neg_order N, valuation_reducedNorm_eq_exp_neg_order N, ← WithZero.exp_add, neg_add])
theorem reducedNormOrder_one : dv n (1 : (LocalAlgebraAt B w)ˣ) = 0 := by simpa using reducedNormOrder_mul N (1 : (LocalAlgebraAt B w)ˣ) 1
theorem reducedNormOrder_inv (x : (LocalAlgebraAt B w)ˣ) : dv n x⁻¹ = -dv n x := by
  have := reducedNormOrder_mul N x x⁻¹
  rw [mul_inv_cancel, reducedNormOrder_one N] at this; omega
variable (L : LocDiv n B w)
theorem reducedNormOrder_uniformiser_pow (j : ℕ) : dv n (L.P ^ j) = j := by
  induction j with
  | zero => simpa using reducedNormOrder_one N
  | succ j ih => rw [pow_succ, reducedNormOrder_mul N, ih, reducedNormOrder_eq_of_valuation N L.unif]; simp
theorem reducedNormOrder_pow_inv_mul_mul_pow (i j : ℕ) (g : (LocalAlgebraAt B w)ˣ) : dv n ((L.P ^ i)⁻¹ * g * L.P ^ j) = dv n g + j - i := by
  rw [reducedNormOrder_mul N, reducedNormOrder_mul N, reducedNormOrder_inv N, reducedNormOrder_uniformiser_pow N, reducedNormOrder_uniformiser_pow N]; ring
omit N in
theorem red_ne {x : L.O} : L.red x ≠ 0 ↔ Valued.v (reducedNorm₂ n (Ew E w) (x : LocalAlgebraAt B w)) = 1 :=
  ⟨fun hx => le_antisymm ((L.mem _).1 x.2) (not_lt.1 fun h => hx ((L.ker x).2 h)),
    fun h c => ((L.ker x).1 c).ne h⟩
variable {L} {ϖ : (Ew E w)ˣ} (hϖ : Valued.v (ϖ : Ew E w) = WithZero.exp (-1 : ℤ))
include hϖ
theorem valuation_reducedNorm_zpow_smul (r : ℤ) (x : LocalAlgebraAt B w) : Valued.v (reducedNorm₂ n (Ew E w) (((ϖ ^ r : (Ew E w)ˣ) : Ew E w) • x)) =
    WithZero.exp (-(r * n)) * Valued.v (reducedNorm₂ n (Ew E w) x) := by
  rw [Algebra.smul_def, N.mul, N.scal, map_mul, map_pow,
    Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul]
  simp [mul_comm]
theorem eta_eq (hn : 0 < n) {R : Type} [CommRing R] (η : L.κ →* R) {y} (r : ℤ) (x : L.O)
    (hx : L.red x ≠ 0) (e : y = ((ϖ ^ r : (Ew E w)ˣ) : Ew E w) • (x : LocalAlgebraAt B w)) :
    tameCharacterExtendedByZero L ϖ η y = η (L.red x) := by
  have h : ∃ p : ℤ × L.O, L.red p.2 ≠ 0 ∧ y = ((ϖ ^ p.1 : (Ew E w)ˣ) : Ew E w) • (p.2 : LocalAlgebraAt B w) :=
    ⟨(r, x), hx, e⟩
  rw [tameCharacterExtendedByZero, dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  generalize h.choose = p at h1 h2
  have : r = p.1 := by
    have := congrArg (fun z => Valued.v (reducedNorm₂ n (Ew E w) z)) (e.symm.trans h2)
    simp only [valuation_reducedNorm_zpow_smul N hϖ, (red_ne L).1 hx, (red_ne L).1 h1] at this
    simpa [hn.ne'] using this
  subst this
  congr 2
  exact Subtype.ext (smul_right_injective _ (Units.ne_zero _) (h2.symm.trans e))
theorem eta_zero {R : Type} [CommRing R] (η : L.κ →* R) {y : (LocalAlgebraAt B w)ˣ} (h : ¬ (n : ℤ) ∣ dv n y) :
    tameCharacterExtendedByZero L ϖ η y = 0 := by
  rw [tameCharacterExtendedByZero, dif_neg]
  rintro ⟨⟨r, x⟩, h1, h2⟩
  refine h ⟨r, reducedNormOrder_eq_of_valuation N ?_⟩
  rw [h2, valuation_reducedNorm_zpow_smul N hϖ, (red_ne L).1 h1, mul_one, mul_comm]
theorem eta_dec (L : LocDiv n B w) {y : (LocalAlgebraAt B w)ˣ} (h : (n : ℤ) ∣ dv n y) : ∃ (r : ℤ) (x : L.O),
    L.red x ≠ 0 ∧ (y : LocalAlgebraAt B w) = ((ϖ ^ r : (Ew E w)ˣ) : Ew E w) • (x : LocalAlgebraAt B w) := by
  obtain ⟨r, h⟩ := h
  have : Valued.v (reducedNorm₂ n (Ew E w) (((ϖ ^ (-r) : (Ew E w)ˣ) : Ew E w) • (y : LocalAlgebraAt B w))) = 1 := by
    rw [valuation_reducedNorm_zpow_smul N hϖ, valuation_reducedNorm_eq_exp_neg_order N, h, ← WithZero.exp_add]; simp [mul_comm]
  refine ⟨r, ⟨_, (L.mem _).2 this.le⟩, (red_ne L).2 this, ?_⟩
  rw [smul_smul, ← Units.val_mul]; simp
variable (hn : 0 < n) {R : Type} [CommRing R] (η : L.κ →* R)
include hn
theorem eta_O (x : L.O) (hx : L.red x ≠ 0) : tameCharacterExtendedByZero L ϖ η x = η (L.red x) :=
  eta_eq N hϖ hn η 0 x hx (by simp)
theorem eta_mul {y y' : (LocalAlgebraAt B w)ˣ} (h : (n : ℤ) ∣ dv n y) :
    tameCharacterExtendedByZero L ϖ η (y * y' : (LocalAlgebraAt B w)ˣ) = tameCharacterExtendedByZero L ϖ η y * tameCharacterExtendedByZero L ϖ η y' := by
  by_cases h' : (n : ℤ) ∣ dv n y'
  · obtain ⟨r, x, a, b⟩ := eta_dec N hϖ L h
    obtain ⟨r', x', a', b'⟩ := eta_dec N hϖ L h'
    rw [eta_eq N hϖ hn η r x a b, eta_eq N hϖ hn η r' x' a' b', ← map_mul, ← map_mul]
    refine eta_eq N hϖ hn η (r + r') _ (by simp [a, a']) ?_
    rw [Units.val_mul, b, b', smul_mul_smul_comm, zpow_add]; rfl
  · rw [eta_zero N hϖ η h', mul_zero, eta_zero N hϖ]
    rwa [reducedNormOrder_mul N, dvd_add_right h]
theorem eta_one : tameCharacterExtendedByZero L ϖ η ((1 : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) = 1 := by
  simpa using eta_O N hϖ hn η 1 (by simp)
omit N hϖ hn in
theorem fin_dvd {i j : Fin n} (h : (n : ℤ) ∣ (j : ℤ) - i) : i = j := by
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
  ext; omega
theorem rho_mul (g h : (LocalAlgebraAt B w)ˣ) : inducedTameCharacterMatrix L ϖ η (g * h) = inducedTameCharacterMatrix L ϖ η g * inducedTameCharacterMatrix L ϖ η h := by
  ext i j
  have n0 : (n : ℤ) ≠ 0 := by omega
  let k : Fin n := ⟨((i - dv n g) % n).toNat, by
    have := Int.emod_lt_of_pos (i - dv n g) (b := n) (by omega); omega⟩
  have hk : (n : ℤ) ∣ dv n g + k - i := by
    have : (k : ℤ) = (i - dv n g) % n := Int.toNat_of_nonneg (Int.emod_nonneg _ n0)
    rw [this, Int.emod_def]; exact ⟨-((i - dv n g) / n), by ring⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp only [inducedTameCharacterMatrix, Matrix.of_apply]
    rw [← eta_mul N hϖ hn η (by rwa [reducedNormOrder_pow_inv_mul_mul_pow N])]; congr 2; group
  · intro b _ hb
    simp only [inducedTameCharacterMatrix, Matrix.of_apply]
    rw [eta_zero N hϖ η, zero_mul]
    rw [reducedNormOrder_pow_inv_mul_mul_pow N]
    exact fun c => hb (fin_dvd (by simpa using dvd_sub hk c))
  · simp
theorem inducedTameCharacterMatrix_pow_mul_pow_inv (i j k : Fin n) : inducedTameCharacterMatrix L ϖ η (L.P ^ j.val * (L.P ^ i.val)⁻¹) k i = if k = j then 1 else 0 := by
  simp only [inducedTameCharacterMatrix, Matrix.of_apply]
  split_ifs with h
  · subst h; simpa using eta_one N hϖ hn η
  · refine eta_zero N hϖ η fun c => h (fin_dvd ?_)
    rw [reducedNormOrder_pow_inv_mul_mul_pow N, reducedNormOrder_mul N, reducedNormOrder_inv N, reducedNormOrder_uniformiser_pow N, reducedNormOrder_uniformiser_pow N] at c
    convert c using 1; ring
noncomputable def rhoH : (LocalAlgebraAt B w)ˣ →* Mat n R where
  toFun := inducedTameCharacterMatrix L ϖ η
  map_one' := by ext k i; simpa [Matrix.one_apply] using inducedTameCharacterMatrix_pow_mul_pow_inv N hϖ hn η i i k
  map_mul' := rho_mul N hϖ hn η
omit hϖ in
theorem conj_red (g : (LocalAlgebraAt B w)ˣ) (x : L.O) (e : (g : LocalAlgebraAt B w) = x) (hx : L.red x ≠ 0) (j : ℕ) :
    ∃ y : L.O, (((L.P ^ j)⁻¹ * g * L.P ^ j : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) = y ∧
      L.red y = L.red x ^ Ideal.absNorm w.asIdeal ^ ((n - 1) * L.s * j) := by
  induction j with
  | zero => exact ⟨x, by simpa using e, by simp⟩
  | succ j ih =>
    obtain ⟨y, a, b⟩ := ih
    have d0 : dv n g = 0 := reducedNormOrder_eq_of_valuation N (by rw [e, (red_ne L).1 hx]; simp)
    have p : (((L.P ^ (j + 1))⁻¹ * g * L.P ^ (j + 1) : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ L.O :=
      (L.mem _).2 (by rw [valuation_reducedNorm_eq_exp_neg_order N, reducedNormOrder_pow_inv_mul_mul_pow N, d0]; simp)
    refine ⟨⟨_, p⟩, rfl, ?_⟩
    have := L.frob ⟨_, p⟩ y (by
      rw [← a, ← Units.val_mul, ← Units.val_mul]; congr 1; rw [pow_succ]; group)
    generalize L.red ⟨_, p⟩ = z at this ⊢
    rw [mul_add, pow_add, pow_mul, ← b, this, ← pow_mul, ← pow_add, mul_one]
    rw [show L.s + (n - 1) * L.s = n * L.s by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; simp; ring,
      pow_mul, ← L.card, FiniteField.pow_card_pow]
theorem rho_diag (g : (LocalAlgebraAt B w)ˣ) (x : L.O) (e : (g : LocalAlgebraAt B w) = x) (hx : L.red x ≠ 0) : inducedTameCharacterMatrix L ϖ η g =
    Matrix.diagonal fun j : Fin n => η (L.red x ^ Ideal.absNorm w.asIdeal ^ ((n - 1) * L.s * j.val)) := by
  ext i j
  simp only [inducedTameCharacterMatrix, Matrix.of_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    obtain ⟨y, a, b⟩ := conj_red N hn g x e hx i
    rw [a, eta_O N hϖ hn η y (by simp [b, hx]), b]
  · refine eta_zero N hϖ η fun c => h (fin_dvd ?_)
    rwa [reducedNormOrder_pow_inv_mul_mul_pow N, reducedNormOrder_eq_of_valuation N (a := 0) (by rw [e, (red_ne L).1 hx]; simp), zero_add] at c
omit hϖ hn in
theorem one_add_P (o : L.O) : ∃ x : L.O, (x : LocalAlgebraAt B w) = 1 + L.P * o ∧ L.red x = 1 := by
  have h : Valued.v (reducedNorm₂ n (Ew E w) (L.P * o : LocalAlgebraAt B w)) < 1 := by
    rw [valuation_reducedNorm_mul N, L.unif]
    have a : WithZero.exp (-1 : ℤ) < 1 := by
      rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((L.mem _).1 o.2)) a
  let y : L.O := ⟨_, (L.mem _).2 h.le⟩
  have hy : L.red y = 0 := (L.ker y).2 h
  exact ⟨1 + y, by rw [Subring.coe_add, Subring.coe_one], by rw [map_add, map_one, hy, add_zero]⟩
omit hϖ hn in
theorem reducedNorm_eq_neg_one_pow_mul_coeff_zero {x : LocalAlgebraAt B w} {q} (h : IsPrd n (Ew E w) x q) : reducedNorm₂ n (Ew E w) x = (-1) ^ n * q.coeff 0 := by
  have e : ∃ q, IsPrd n (Ew E w) x q := ⟨q, h⟩
  rw [reducedNorm₂, dif_pos e, N.uniq _ _ _ _ (Classical.choose_spec e) h]
omit hϖ hn in
theorem isUnit_of_reducedNorm_ne_zero {x : LocalAlgebraAt B w} (h : reducedNorm₂ n (Ew E w) x ≠ 0) : IsUnit x := by
  obtain ⟨q, hq⟩ := N.ex _ x
  have h0 : q.coeff 0 ≠ 0 := fun c => h (by rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero N hq, c, mul_zero])
  have := N.root _ x q hq
  rw [← q.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_neg_eq] at this
  have c : Commute x (-aeval x q.divX) := by
    simpa using ((Commute.all X q.divX).map (aeval x)).neg_right
  exact (c.isUnit_mul_iff.1 (by rw [mul_neg, this]; exact (Ne.isUnit h0).map _)).1
omit hϖ hn in
theorem ex_unit (x : L.O) (h : L.red x ≠ 0) : ∃ g : (LocalAlgebraAt B w)ˣ, (g : LocalAlgebraAt B w) = x :=
  isUnit_of_reducedNorm_ne_zero N fun c => by simpa [c] using (red_ne L).1 h
theorem rho_open : IsOpen {g | inducedTameCharacterMatrix L ϖ η g = 1} := by
  have : IsModuleTopology (Ew E w) (LocalAlgebraAt B w) := ⟨rfl⟩
  have : IsTopologicalRing (LocalAlgebraAt B w) := IsModuleTopology.isTopologicalRing (Ew E w) _
  have : {g | inducedTameCharacterMatrix L ϖ η g = 1} = (rhoH N hϖ hn η).toHomUnits.ker := by
    ext g; simp; rfl
  rw [this]
  have o : IsOpen {g : (LocalAlgebraAt B w)ˣ | ((L.P⁻¹ : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) * (g - 1) ∈ (L.O : Set (LocalAlgebraAt B w))} :=
    L.opn.preimage (by fun_prop)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (o.mem_nhds (by simp)) fun g hg => ?_)
  obtain ⟨x, a, b⟩ := one_add_P N ⟨_, hg⟩
  rw [← this]
  change inducedTameCharacterMatrix L ϖ η g = 1
  rw [rho_diag N hϖ hn η g x (by rw [a]; simp) (by simp [b]), b]; simp
end

theorem per_one {X : Type*} (f : X → X) {x : X} {n c : ℕ} (hc : c.Coprime n) (h : f^[c] x = x)
    (h' : f^[n] x = x) : f x = x := by
  simpa [hc.gcd_eq_one, Function.IsPeriodicPt, Function.IsFixedPt] using Function.IsPeriodicPt.gcd h h'

theorem mono_irr {H K : Type} [Group H] [Field K] {n : ℕ} (hn : 0 < n) (ρ : H →* Mat n K)
    (h1 : ∀ i j, i ≠ j → ∃ g d, ρ g = Matrix.diagonal d ∧ d i ≠ d j)
    (h2 : ∀ i j, ∃ g, ∀ k, ρ g k i = if k = j then 1 else 0) : WeilDeligneTheory.Irred ρ := by
  refine ⟨hn, fun V hV => or_iff_not_imp_left.2 fun h0 => ?_⟩
  obtain ⟨v, hv, v0⟩ := V.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
  have key : ∀ S : Finset (Fin n), ∃ u ∈ V, u i ≠ 0 ∧ ∀ j ∈ S, j ≠ i → u j = 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨v, hv, hi, by simp⟩
    | insert a S _ ih =>
      obtain ⟨u, hu, a1, a2⟩ := ih
      by_cases e : i = a
      · exact ⟨u, hu, a1, by simpa [← e] using a2⟩
      obtain ⟨g, d, b1, b2⟩ := h1 i a e
      refine ⟨_, V.sub_mem (hV g u hu) (V.smul_mem (d a) hu), ?_, fun j hj hi => ?_⟩
      · simpa [b1, Matrix.mulVec_diagonal, ← sub_mul, sub_eq_zero, a1] using b2
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · simp [b1, Matrix.mulVec_diagonal]
        · simp [b1, Matrix.mulVec_diagonal, a2 j hj hi]
  obtain ⟨u, hu, a1, a2⟩ := key Finset.univ
  refine eq_top_iff.2 fun y _ => ?_
  rw [← Finset.univ_sum_single y]
  refine V.sum_mem fun j _ => ?_
  obtain ⟨g, hg⟩ := h2 i j
  convert V.smul_mem (y j / u i) (hV g u hu) using 1
  ext k
  rw [Pi.smul_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single i (fun b _ hb => by simp [a2 b (by simp) hb])
    (by simp), hg]
  by_cases e : k = j
  · subst e; simp [a1]
  · simp [e]

theorem frob_dist {κ K : Type} [Field κ] [Fintype κ] {q n c : ℕ} (hn : n.Prime) (hc : c.Coprime n)
    (card : Fintype.card κ = q ^ n) (ψ : κ → K) (h : ∃ u ≠ 0, ψ (u ^ q) ≠ ψ u) {i j : Fin n} (ne : i ≠ j) :
    ∃ u ≠ 0, ψ (u ^ q ^ (c * i)) ≠ ψ (u ^ q ^ (c * j)) := by
  wlog lt : i < j generalizing i j
  · obtain ⟨u, a, b⟩ := this ne.symm (lt_of_le_of_ne (not_lt.1 lt) ne.symm)
    exact ⟨u, a, b.symm⟩
  by_contra! hc'
  let T : (κˣ → K) → κˣ → K := fun f u => f (u ^ q)
  have hT : ∀ (m : ℕ) f u, T^[m] f u = f (u ^ q ^ m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => intro f u; rw [Function.iterate_succ_apply, ih, pow_succ, pow_mul]
  have pn : ∀ (a : ℕ) (u : κ), u ^ q ^ (n * a) = u := fun a u => by
    rw [pow_mul, ← card, FiniteField.pow_card_pow]
  obtain ⟨u, u0, hu⟩ := h
  refine hu (congrFun (per_one T (x := fun u => ψ u) (c := c * (j - i)) (n := n) ?_ ?_ ?_) (Units.mk0 u u0))
  · exact Nat.Coprime.mul_left hc (Nat.coprime_of_lt_prime (by omega) (by omega) hn).symm
  · funext u
    have := hc' (u ^ q ^ (c * (n - i))) (by simp)
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← mul_add, ← mul_add,
      show n - i + i = n by omega, show n - i + j = j - i + n by omega, mul_add, pow_add, pow_mul _ (q ^ _),
      mul_comm c n, pn, pn] at this
    rw [hT]; simpa using this.symm
  · funext u
    rw [hT]; simpa using congrArg ψ (pn 1 u)

theorem tInd : InducedRepresentationProperties := by
  intro n E _ _ _ B _ _ _ _ _ w L ϖ R _ η hn N hϖ
  refine ⟨⟨rhoH N hϖ hn.pos η, fun _ => rfl⟩, rho_open N hϖ hn.pos η, rho_diag N hϖ hn.pos η,
    fun K _ f ρ hρ h => mono_irr hn.pos ρ (fun i j ne => ?_) fun i j =>
      ⟨L.P ^ j.val * (L.P ^ i.val)⁻¹, fun k => ?_⟩⟩
  · obtain ⟨u, u0, hu⟩ := frob_dist hn (c := (n - 1) * L.s) (Nat.Coprime.mul_left
      (Nat.coprime_of_lt_prime (by have := hn.two_le; omega) (by have := hn.two_le; omega) hn).symm L.cop)
      L.card (fun u => f (η u)) h ne
    obtain ⟨x, rfl⟩ := L.surj u
    obtain ⟨g, hg⟩ := ex_unit N x u0
    exact ⟨g, _, by rw [hρ, rho_diag N hϖ hn.pos η g x hg u0, Matrix.diagonal_map (map_zero f)], hu⟩
  · rw [hρ, Matrix.map_apply, inducedTameCharacterMatrix_pow_mul_pow_inv N hϖ hn.pos η i j k]; simp [apply_ite f]
end DefiniteUnitaryGroup
