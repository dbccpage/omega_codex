import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.MapsOfJetRows
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.SumsOfJets
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.DigitMatrices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.NodeJetData
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical JetModuleSystems.S Rc MumfordTateTateForms.AW Vl
open MvPolynomial hiding funext funext_iff map
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx)
open JetTheory (NameSampleSpace Ren coord iv nm variableMap₂ Loc Indep CoordinateRestriction₂)
open MumfordTateTateForms.AS (hd)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V σ : Type} [Fintype V] [Fintype σ]
  {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {j : ℕ}
open U (Hat IntegerVariableFamily IsUniformHatOf ae_all ae_lev tight_renaming_smul)
open TE
theorem inv_op {b : Base} {F K : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (K j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b K) {ι κ : ExponentialSizeIndexSets b} {θ : Mat K κ ι} (q : IsQuasiIsomorphism₂ θ) :
    ∃ η, IsQuasiIsomorphism₂ η ∧ JetModuleSystems.S.inv S (S.op θ) = S.op η := let ⟨η, r, _, n⟩ := q.inv
  ⟨η, r, funext fun y => (inv_eq S (op_bij S q)).2 (by rw [← S.op_mul _ _ q r, S.op_nr _ _ .one n, S.op_one])⟩
theorem node_le (s y) : |Rc.node v j s y| ≤ c.wt (fun j => (v j).p.1) j := by
  have := s.2
  rw [Fintype.sum_prod_type] at this
  have := (Finset.sum_le_sum fun (i : Fin (2 * k)) _ => (Nat.mul_le_mul_right _ (Nat.div_le_self (s.1 (y, i)) (pw v (2 * k - 1 - i) j))).trans_eq (mul_comm _ _)).trans
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)).trans this)
  refine le_trans (le_of_eq ((congrArg abs ?_).trans (Nat.abs_cast _))) (Int.ofNat_le.2 this)
  unfold Rc.node MumfordTateTateForms.AW.node
  rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Nat.cast_mul, Nat.cast_pow]
theorem form_le (I : c.WindowInRange v) : ∀ᶠ j in c.UU, ∀ s r ω, |Rc.form j (Rc.node v j s) (Pi.single r 1) ω| ≤ c.Q j ^ (2 * k - 1 + 1 + 1 + 4 * c.lam + 1) := by
  filter_upwards [I.wt, I.eventually_windowPower_bounds₂ (2 * k - 1), (c.registerCount_ll_tau.trans (by simpa using c.τ_Q 1)).lt, c.num] with j a b d n s r ω
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((c.Q j : ℤ) ^ (2 * k - 1 + 1 + 1 + 4 * c.lam)) fun y _ => ?_).trans ?_)
  · rw [abs_mul, abs_mul, pow_add, ← one_mul ((c.Q j : ℤ) ^ (2 * k - 1 + 1 + 1))]
    refine mul_le_mul (mul_le_mul (by rw [Pi.single_apply]; split_ifs <;> simp) ((node_le s y).trans ?_) (abs_nonneg _) zero_le_one)
      ((TN.abs_intValue_coord_le (c.μ_pos _ _) ω).trans (by exact_mod_cast (n.2.2.2.2.2 _).2)) (abs_nonneg _) (by positivity)
    rw [a.2, pow_succ]
    exact_mod_cast Nat.mul_le_mul b.2.2 ((Nat.div_le_self _ _).trans n.2.2.1.2)
  · rw [nsmul_eq_mul, pow_succ']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ (by have := c.pos; omega)) d.le) (by positivity)
variable {ρ : ∀ j, TaylorIndex₂ k V σ → c.LevelRowIndex j} {N : c.PartialDegreeName V σ}
variable (ρ) in
def nA (j : ℕ) (u : c.LevelEntryIndex j → ℤ) (ω : NameSampleSpace) (p : σ) : PolynomialsIn V := ∑ β : V → Fin (2 * k), .monomial (mon β) (-Rc.form j u (Pi.single (ρ j (p, β)) 1) ω)
theorem taylorInt_node_eq_neg_form (i : (ρ j).Injective) (u s x ω) : taylorCoeffAt₂ (nA ρ j u) s x ω = -Rc.form j u ((tT ρ j s).a (ρ j x)) ω := by
  have := U.eval_hasseDeriv_eq_sum_box (e := fun _ => 2 * k) (g := nA ρ j u ω x.1) (fun u => MvPolynomial.degreeOf_lt_iff (by have := c.pos; omega) |>.2 fun m h => by
    obtain ⟨α, -, a⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum h)
    exact Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset a) ▸ (α u).2) s (mon x.2)
  refine this.trans ?_
  simp only [taylorShift_row i, nA, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Vl.mon_inj, Finset.sum_ite_eq', Finset.mem_univ, if_true, Rc.form, Finset.sum_apply,
    Finset.sum_mul, neg_mul, Finset.sum_neg_distrib, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [bn, Vl.mon_apply]; ring)
theorem fit_node (I : c.WindowInRange v) (f : c.Fr N.I (cols c)) (r : ∀ j, (WindowMonomialIndex v).ι j) : N.Fit fun j => nA ρ j (Rc.node v j (r j)) := by
  refine ⟨f.mono fun j ⟨_, o, d⟩ => ⟨_, fun _ _ z => funext fun p => by simp only [nA, form_eq (o z)], d⟩, ?_⟩
  convert lo_sum (TE.big N) (R := fun (β : V → Fin (2 * k)) j ω p => .monomial (mon β) (-Rc.form j (Rc.node v j (r j)) (Pi.single (ρ j (p, β)) 1) ω)) fun β n => ?_ using 1
  · exact funext₃ fun _ _ _ => by simp only [nA, Finset.sum_apply]
  filter_upwards [form_le I, (TE.big N).ev ((card V * (2 * k) + (2 * k - 1 + 1 + 1 + 4 * c.lam + 1)) * n)] with j a l ω p
  rw [add_mul] at l
  refine ⟨le_trans (Nat.mul_le_mul_right _ ((MvPolynomial.totalDegree_monomial_le _ _).trans ?_)) (le_self_add.trans l.1), fun α =>
    (pow_le_pow_left₀ (abs_nonneg _) ?_ _).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ (by omega) (le_add_self.trans l.1)))⟩
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact Finset.sum_le_card_nsmul _ _ _ fun u _ => (β u).2.le
  · rw [coeff_monomial]; split_ifs; exacts [(abs_neg _).trans_le (a _ _ _), abs_zero.trans_le (by positivity)]
variable (v) {a a₀ q : BoxSides c.b V} {τ : Type} [Fintype τ] {d : τ → ℕ}
abbrev jq : Mat (c.pl v).K (WindowMonomialIndex v) (WindowMonomialIndex v) := fun j => jet v j _
abbrev jetBlockAux := S.inv _ ((c.pl v).S.op (jq v))
abbrev nodeValuePoint (d : τ → ℕ) (W : ∀ j, (c.LevelEntryIndex j → ℤ) → τ → NameSampleSpace → ℤ) : (c.pl v).S.X (WindowMonomialIndex v) := jetBlockAux v (zp v d fun j u => W j (Rc.node v j u))
abbrev IsPointPieces (y : (c.pl v).S.X ((WindowMonomialIndex v).mul a.ix)) (f : (∀ j, ExponentBox₅ (a₀.e j)) → (c.pl v).S.X ((WindowMonomialIndex v).mul q.ix)) := IsBlockPieces (c.g.r.mZ v) y f
abbrev cu (r : RenamingFamily (WindowMonomialIndex v)) := cop (c.pl v).S (ι := c.O a₀) (κ := (WindowMonomialIndex v).mul a₀.ix) (WindowMonomialIndex v) (fun _ y => (y.2, y.1.2)) r
abbrev fr (a q : BoxSides c.b V) (y : (c.pl v).S.X ((WindowMonomialIndex v).mul a₀.ix)) := (c.pl v).S.op (frM _ (WindowMonomialIndex v) a a₀ q) ((c.pl v).S.cp 1 y)
def vL (V : Type) [Fintype V] : (NodeModuleSystem v).ValLaws V := (valAll _ _ _ _ c.H_top V).some
abbrev BlockPolynomialFamily (V : Type) := ∀ j, c.LevelAffineMap j (Wt v j (MvPolynomial V (v j).k))
variable {v}
abbrev blockInteger (s : ∀ j, ExponentBox₅ (a₀.e j)) (j : ℕ) (u : V) : ℤ := (s j u : ℕ)
abbrev hJ (q : BoxSides c.b V) (h : BlockPolynomialFamily v V) (s : ∀ j, ExponentBox₅ (a₀.e j)) : JetRowMapType v q := fun j => Aff.map (φJ v q j (s j ·)) (h j)
abbrev fw (j : ℕ) : ℕ → AddSubgroup (Wt v j (MvPolynomial V (v j).k)) := fdS _ (2 * k) totalDegreeSubgroup_filtration
def IsSmallDegreeUnit (h : BlockPolynomialFamily v V) : Prop := ∀ᶠ j in c.UU, IsUnit (h j) ∧ ∃ n, n * c.τ j ≤ c.κ j ^ c.E ∧ ∀ x, (∀ z, (h j).a x z ∈ fw j n) ∧ ∀ s, (h j).b x s ∈ fw j n
abbrev k1 (a : BoxSides c.b V) {ι κ : ExponentialSizeIndexSets c.b} (t : Mat (c.pl v).K κ ι) : Mat (c.pl v).K (κ.mul a.ix) (ι.mul a.ix) := fun j => t j ⊗ₖ (1 : Matrix (ExponentBox₅ (a.e j)) (ExponentBox₅ (a.e j)) (v j).k)
theorem mod_op_iff_of_quasiInvertible {ι κ : ExponentialSizeIndexSets c.b} {t : Mat (c.pl v).K κ ι} (p : IsQuasiIsomorphism₂ t) (y) : (NodeModuleSystem v).Mod a ((c.pl v).S.op (k1 a t) y) ↔ (NodeModuleSystem v).Mod a y :=
  ((vL v V).op a _ _ y (sm_const₂ t).1 (fun j => (congrFun (sm_const₂ t).2 j).symm) (p.kron .one)).1
theorem blockPoint_of_tight {F K : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (K j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W c.b K) {M : ExponentialSizeIndexSets c.b} (B : IsQuasiIsomorphism₂ (ev K a₀)) {z x} {r : RenamingFamily M}
    (t : Tight W (ι := M.mul a₀.ix) z) (e : S.cp r (S.op (evG K a₀) x) = S.par (ι := (c.O a₀).mul M) fun j y => z j (y.2, y.1.2)) :
    S.op (kn M (ev K a₀)) (cop S (ι := c.O a₀) (κ := M.mul a₀.ix) M (fun _ y => (y.2, y.1.2)) r x) = S.par z := by
  have b : IsAlmostBijective ((c.O a₀).mul M) (M.mul a₀.ix) fun _ y => (y.2, y.1.2) := .of (fun _ y => (((), y.2), y.1)) (fun _ _ => rfl) fun _ _ => rfl
  have p : IsQuasiIsomorphism₂ (evG K a₀) := ((IsQuasiIsomorphism₂.one (ι := one c.b)).kron B).nr (.of_eq (.of_forall fun j => Matrix.ext fun _ _ => one_mul _))
  rw [op_cop S b r b (θ' := kn M (ev K a₀)) p (IsQuasiIsomorphism₂.one.kron B) (.of_eq (.of_forall fun j => by
    ext y z
    refine Eq.trans ?_ (mul_apply.trans (Finset.sum_eq_single (((), y.2), y.1) (fun _ _ r => mul_eq_zero_of_left (if_neg fun h => r (by rw [h])) _) (by simp))).symm
    rw [JetModuleSystems.S.mul_functionMatrix]
    simp [mx, mul_comm, evG, boxVandermonde])) x, cop, e]
  exact S.par_op _ _ _ b.qi (tight_cmp t _) t (.of_forall fun j y z n => by rw [show y = (z.2, z.1.2) from of_not_not fun h => n (if_neg h)])
theorem mod_apply_of_mod {y} (h : (NodeModuleSystem v).Mod a₀ y) (r) : (NodeModuleSystem v).Mod a₀ (cu v r y) := by
  have p := (IsAlmostBijective.of (ι := (one c.b).mul (WindowMonomialIndex v)) (κ := WindowMonomialIndex v) (f := fun _ y => y.2) (fun _ y => ((), y)) (fun _ _ => rfl) fun _ _ => rfl).qi (k := (c.pl v).K)
  refine Eq.subst (motive := (NodeModuleSystem v).Mod a₀) (((c.pl v).S.op_mul _ _ (p.kron .one) quasiIso_swap₂ _).symm.trans (congrArg ((c.pl v).S.op · _) (funext fun j => ?_)))
    ((mod_op_iff_of_quasiInvertible p _).2 ((vL v V).cp a₀ (ν := a₀.ix) (fun _ => Vl.J _ _) r y h).1)
  rw [swM, S.mul_functionMatrix]; ext y x; simp [mx, one_apply, Prod.ext_iff, ite_and]; split_ifs <;> rfl
structure Bk (v : Win c.F) (a a₀ q : BoxSides c.b V) : Prop where
  I : c.WindowInRange v
  H : IsPowerMultipleOfSide v a a₀ q
  jq : IsQuasiIsomorphism₂ (jq v)
namespace Bk
variable (P : Bk v a a₀ q)
include P
theorem bs : BlockCondition (c.pl v).K a a₀ q := by
  filter_upwards [P.H, P.I.bd, c.τ_pos] with j h p t
  exact ⟨_, _, (v j).p.2, (CharP.charP_iff_prime_eq_zero (v j).p.2).2 ((map_natCast (v j).ρ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (v j).mem)),
    fun u => ⟨(h u).1, (h u).1 ▸ (h u).2.1, ((Nat.le_mul_of_pos_right _ t).trans (h u).2.2.2).trans p.1.1⟩⟩
theorem w : ∀ᶠ j in c.UU, ∀ u, q.e j u = qK v j := P.H.mono fun _ h u => (h u).1
variable {y y' : (c.pl v).S.X ((WindowMonomialIndex v).mul a.ix)} {f f' : (∀ j, ExponentBox₅ (a₀.e j)) → (c.pl v).S.X ((WindowMonomialIndex v).mul q.ix)}
theorem eq (h : IsPointPieces v y f) (h' : IsPointPieces v y' f') (e : ∀ s, f s = f' s) : y = y' := h.eq P.bs (c.g.r.hZ v) h' (.of_forall e)
theorem box (h : IsPointPieces v y f) (h' : IsPointPieces v y' f') : IsPointPieces v (y ⊞₂ y') fun s => f s ⊞₂ f' s := h.box P.bs (c.g.r.hZ v) h'
theorem inv {f : (∀ j, ExponentBox₅ (a₀.e j)) → (c.pl v).S.X (WindowMonomialIndex v)} (h : IsPointPieces v ((c.pl v).S.op (k1 a (NodeJetData.jq v)) y) fun s => cz q (f s)) : IsPointPieces v y fun s => cz q (jetBlockAux v (f s)) := by
  obtain ⟨η, r, n, n'⟩ := P.jq.inv
  have e : ∀ z, jetBlockAux v z = (c.pl v).S.op η z := fun z => (inv_eq _ (op_bij _ P.jq)).2 (by
    rw [← Sys.op_mul _ _ _ P.jq r, Sys.op_nr _ _ _ .one n', Sys.op_one])
  have m : IsNearMatrix (fun _ => 1) fun j => k1 a η j * k1 a (NodeJetData.jq v) j := ((IsNearMatrix.of_eq (.of_forall fun _ => one_kronecker_one.symm)).trans
    (n.kron (ν := a.ix) (.of_eq (θ := fun _ => 1) (.of_forall fun _ => (Matrix.one_mul _).symm)))).trans (.of_eq (.of_forall fun _ => mul_kronecker_mul _ _ _ _))
  have z : (c.pl v).S.op (k1 a η) ((c.pl v).S.op (k1 a (NodeJetData.jq v)) y) = y := by
    rw [← Sys.op_mul _ (k1 a η) (k1 a (NodeJetData.jq v)) (r.kron .one) (P.jq.kron .one), Sys.op_nr _ _ _ .one m, Sys.op_one]
  have := (h.op P.bs (c.g.r.hZ v) r).congr (f' := fun s => cz q (jetBlockAux v (f s))) (.of_forall fun s => by rw [e]; exact (copy_operator_comm (c.pl v).S r 1 _).symm)
  exact z.subst (motive := (IsPointPieces v · _)) this
theorem nb (W) : IsQuasiIsomorphism₂ (jb v a) ∧ IsPointPieces (a₀ := a₀) v (E.nb v a d W) fun s => cz q (nodeValuePoint v d fun j u => W j u (blockInteger s j)) := by
  have B := P.bs
  let E j (y : (BlockAuxType a₀ q (WindowMonomialIndex v)).ι j) : ((WindowMonomialIndex v).mul a.ix).ι j := (y.1.1, lf a a₀ q j y.2 y.1.2)
  let X : Mat (c.pl v).K a.ix a.ix := fun j => .of fun e' e => ∏ y, (((e y : ℕ).choose (e' y % qK v j) * (e' y / qK v j) ^ (e y - e' y % qK v j) : ℕ) : (v j).k)
  have u : ∀ᶠ j in c.UU, ∀ y u, (E j y).2 u % qK v j = y.1.2 u ∧ (E j y).2 u / qK v j = y.2 u := (B.lf.and P.w).mono fun j l y u => l.2 u ▸ (l.1 _ _ u).2
  have n := IsNearMatrix.of_eq (θ := κM (c.pl v).K a a₀ q (WindowMonomialIndex v)) (θ' := fun j => (mx _ (E j))ᵀ * kn (WindowMonomialIndex v) X j) (u.mono fun j u => by
    ext y z
    refine Eq.trans ?_ (mul_apply.trans (Finset.sum_eq_single (E j y) (fun _ _ r => by simp [mx, r]) (by simp))).symm
    simp only [κM, X, mx, transpose_apply, if_true, one_mul, kroneckerMap_apply, one_apply, of_apply, ite_mul, zero_mul, u, bc, Nat.cast_mul, Nat.cast_pow]; rfl)
  have κ := (B.frobenius_quasiInvertible_and_op (ι := WindowMonomialIndex v) (c.pl v).S).1
  have r := (κ.nr n).of_mul (.of_eq (.of_forall fun _ => rfl))
  have t : IsQuasiIsomorphism₂ (k1 a (NodeJetData.jq v)) := P.jq.kron .one
  have e : (fun j => kn (WindowMonomialIndex v) X j * k1 a (NodeJetData.jq v) j) = jb v a := funext fun j => by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]; rfl
  have w : IsQuasiIsomorphism₂ (jb v a) := e ▸ r.2.mul t
  refine ⟨w, P.inv (IsBlockPieces.par (c.g.r.hZ v) (z := fun j y => zq v j d (W j (Rc.node v j y.1) fun u => (y.2 u : ℕ))) (tight_jetPoint_family P.I) ?_)⟩
  refine (congrFun ((c.pl v).S.op_nr _ _ κ n) _).symm.trans (((c.pl v).S.op_mul _ _ r.1 r.2 _).trans ((congrArg _ (((c.pl v).S.op_mul _ _ r.2 t _).symm.trans
    ((congrArg ((c.pl v).S.op · _) e).trans ((inv_eq _ (op_bij (c.pl v).S w)).1 rfl).symm))).trans ?_))
  refine (c.pl v).S.par_op _ _ _ r.1 (tight_jetPoint_family P.I) (tight_jetPoint_family P.I) (u.mono fun j u y z r => ?_)
  rw [show z = E j y from of_not_not fun h => r (if_neg h)]
  simp only [u]; rfl
theorem cp (W) : IsPointPieces (a := a) (a₀ := a₀) v ((c.pl v).S.cp 1 (nodeValuePoint v d W)) fun _ => cz q (nodeValuePoint v d W) := by
  refine P.inv (IsBlockPieces.par (c.g.r.hZ v) (z := fun j y => zq v j d (W j (Rc.node v j y.1))) (tight_jetPoint_family P.I) ?_)
  refine (congrArg _ ((copy_operator_comm (c.pl v).S P.jq 1 _).symm.trans ((congrArg _ ((inv_eq _ (op_bij _ P.jq)).1 rfl).symm).trans (par_cp1 _ (tight_jetPoint_family P.I))))).trans ?_
  exact (c.pl v).S.par_op _ _ _ (P.bs.frobenius_quasiInvertible_and_op (c.pl v).S).1 (tight_jetPoint_family P.I) (tight_jetPoint_family P.I) (.of_forall fun j y z r => by
    rw [show y.1.1 = z.1 from of_not_not fun h => r (if_neg h)])
theorem const (W : ℕ → τ → NameSampleSpace → ℤ) : nodeValuePoint v d (fun j _ => W j) = zp v d fun j _ => W j := by
  have t := tight_jetPoint_family P.I (ι := WindowMonomialIndex v) (D := d) (V := fun j _ => W j)
  exact (inv_eq _ (op_bij _ P.jq)).2 ((c.pl v).S.par_op _ _ _ P.jq t t (.of_forall fun _ _ _ _ => rfl)).symm
theorem cu {x r} (W : ∀ j, (WindowMonomialIndex v).ι j → ExponentBox₅ (a₀.e j) → τ → NameSampleSpace → ℤ) (e : (c.pl v).S.cp r ((c.pl v).S.op (evG _ a₀) x) = zp v (ι := (c.O a₀).mul (WindowMonomialIndex v)) d fun j y => W j y.2 y.1.2) :
    IsPointPieces v (fr v a q (NodeJetData.cu v r x)) fun s => cz q (zp v d fun j u => W j u (s j)) := by
  have t := tight_jetPoint_family P.I (ι := (WindowMonomialIndex v).mul a₀.ix) (D := d) (V := fun j y => W j y.1 y.2)
  have u := (P.bs.frobenius_quasiInvertible_and_op (c.pl v).S).2.2 _ _ t (blockPoint_of_tight (c.pl v).S (x := x) (r := r) P.bs.ev t e)
  have := IsBlockPieces.par (m := c.g.r.mZ v) (q := q) (y := fr v a q (NodeJetData.cu v r x)) (c.g.r.hZ v) t u
  exact this
theorem tp {h : BlockPolynomialFamily v V} (u : IsSmallDegreeUnit h) : (∃ η, IsQuasiIsomorphism₂ η ∧ E.tp v a h = (c.pl v).S.op η) ∧ (∀ y, (NodeModuleSystem v).Mod a y → (NodeModuleSystem v).Mod a (E.tp v a h y)) ∧ (∀ s, IsQuasiIsomorphism₂ (mJ (hJ (a₀ := a₀) q h s))) ∧
    ∀ {y f}, IsPointPieces (a₀ := a₀) v y f → IsPointPieces v (E.tp v a h y) fun s => act (hJ q h s) (f s) := by
  have s : a.HasLittleODegrees (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => tauM v j (h j) := fun ε e => by
    filter_upwards [u, P.H, P.I.wt, c.τ_top.eventually_ge_atTop ⌈ε⁻¹⌉₊, c.κ_pos] with j ⟨_, n, l, D⟩ H w t p y z u
    have m : c.κ j ^ c.E * c.sc 2 j ≤ c.sc 1 j := (Nat.le_div_iff_mul_le (by positivity)).2 (le_of_eq_of_le (by ring) (c.sc_le 2 j))
    have := (degreeOf_le_totalDegree _ u).trans (mem_totalDegreeSubgroup_iff.1 (tauM_fil n totalDegreeSubgroup_filtration D y z))
    have : c.τ j * (tauM v j (h j) y z).degreeOf u ≤ a.e j u := (Nat.mul_le_mul_left _ this).trans (by
      rw [w.2, (H u).2.1]
      exact le_of_eq_of_le (by ring) (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ l).trans (m.trans (H u).2.2.1))))
    exact (inv_mul_le_iff₀ e).1 ((mul_le_mul_of_nonneg_right (Nat.ceil_le.1 t) (Nat.cast_nonneg _)).trans (by exact_mod_cast this))
  have e : ∀ s, am (ν := q.ix) (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) (fun j => ψs a₀ q j (s j)) (fun j => tauM v j (h j)) = mJ (hJ q h s) := fun s => funext fun j =>
    (show _ = thr ((oJ v q).r j) ((tauM v j (h j)).map ((Ideal.Quotient.mk _).comp (auxiliaryTransform fun u => ((s j u : ℕ) : (v j).k)).toRingHom)) from rfl).trans
      (congrArg _ (tauM_map v j _ (h j)))
  have p : ∀ s, IsQuasiIsomorphism₂ (mJ (hJ (a₀ := a₀) q h s)) := fun s => act_unit (u.mono fun _ u => u.1.map _)
  have r : IsQuasiIsomorphism₂ (mc a (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => tauM v j (h j)) := (vL v V).qi a _ _ s ((e fun j u => ⟨0, a₀.pos j u⟩).symm.subst (motive := IsQuasiIsomorphism₂) (p _))
  exact ⟨⟨_, r, rfl⟩, fun y => ((vL v V).op a _ _ y s (fun _ => rfl) r).1.2, p, fun b => (b.mc P.bs (c.g.r.hZ v) s r).congr
    (.of_forall fun s => congrArg ((c.pl v).S.op · _) (e s))⟩
end Bk

end TranscendenceDegreeOne.E.NodeJetData
