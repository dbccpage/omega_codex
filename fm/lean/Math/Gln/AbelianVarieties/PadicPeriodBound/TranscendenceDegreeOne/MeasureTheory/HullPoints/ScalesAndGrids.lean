import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.BandLifts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.TaylorCoefficients
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.GridValues
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.BlocksInterleaving

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc Indep finsetBoxSum variableMap₂ FunOf pair FixX IndepF)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V : Type} [Fintype V]
section
variable {b : Base} {K : ℕ → Type} [∀ j, Field (K j)] {ι κ : ExponentialSizeIndexSets b} {a : BoxSides b V} {ex : ∀ j, ι.ι j → V → ℕ}
def truncatedMonomialMatrix (K : ℕ → Type) [∀ j, CommRing (K j)] (a : BoxSides b V) (ex : ∀ j, ι.ι j → V → ℕ) : Mat K ((one b).mul a.ix) ι :=
  fun j y z => if ∀ u, (y.2 u : ℕ) = ex j z u then 1 else 0
abbrev Out (a : BoxSides b V) (ex : ∀ j, ι.ι j → V → ℕ) : Prop := ι.Lil fun j => card {z // ¬∀ u, ex j z u < a.e j u}
theorem truncatedMonomialMatrix_cast : truncatedMonomialMatrix K a ex = fun j => intCastMatrix₂ (K j) (truncatedMonomialMatrix (fun _ => ℤ) a ex j) := by funext j y z; simp [truncatedMonomialMatrix, intCastMatrix₂]
theorem near_mul_truncatedMonomialMatrix (h : Out a ex) {B : Mat K κ ((one b).mul a.ix)} {B' : Mat K κ ι} (e : ∀ j y z z', (∀ u, (z'.2 u : ℕ) = ex j z u) → B j y z' = B' j y z) :
    IsNearMatrix (fun j => B j * truncatedMonomialMatrix K a ex j) B' := h.of_le (.of_forall fun j => ⟨Nat.cast_nonneg _, rank_col fun z n y => by
  beta_reduce
  rw [mul_apply, Finset.sum_eq_single ((), fun u => ⟨_, not_not.1 n u⟩) (fun t _ r => mul_eq_zero_of_right _ (if_neg fun p => r (Prod.ext rfl (funext fun u => Fin.ext (p u)))))
    (by simp), truncatedMonomialMatrix, if_pos fun _ => rfl, mul_one]
  exact e j y z _ fun _ => rfl⟩)
theorem quasiInvertible_truncatedMonomialMatrix (h : Out a ex) (i : ∀ j, (ex j).Injective) (s : ι.Sim ((one b).mul a.ix)) : IsQuasiIsomorphism₂ (truncatedMonomialMatrix K a ex) :=
  ((IsQuasiIsomorphism₂.one.nr (near_mul_truncatedMonomialMatrix h (B := fun j => (truncatedMonomialMatrix K a ex j)ᵀ) fun j y z z' q => by
    rw [one_apply]; exact if_congr ⟨fun r => i j (funext fun u => (r u).symm.trans (q u)), fun r => r ▸ q⟩ rfl rfl).symm).of_mul s).2
theorem out_of_quasiInvertible_truncatedMonomialMatrix (h : IsQuasiIsomorphism₂ (truncatedMonomialMatrix K a ex)) : Out a ex := (IsQuasiIsomorphism₂.iff.1 h).2.of_le (.of_forall fun j => ⟨Nat.cast_nonneg _, by
  have := rank_col (θ := truncatedMonomialMatrix K a ex j) (θ' := 0) (i := inferInstance) (B := fun z => ∀ u, ex j z u < a.e j u) fun z n y => by
    rw [truncatedMonomialMatrix, if_neg (mt (fun p u => (p u).ge.trans_lt (y.2 u).2 : (∀ u, (y.2 u : ℕ) = _) → _) n)]; rfl
  rw [sub_zero] at this
  rw [card_subtype_compl, Nat.cast_sub (card_subtype_le _)]
  exact sub_le_sub_left (by convert this) _⟩)
theorem upMatrix_block_eq_truncatedMonomialMatrix (e r : BoxSides b V) : upM (one b) a e (blk K e r) = truncatedMonomialMatrix (ι := ((one b).mul e.ix).mul r.ix) K a fun j x u => x.1.2 u + e.e j u * x.2 u := by
  funext j y x
  rw [upM, JetModuleSystems.blk, if_pos rfl, show ∏ v, MvPolynomial.X v ^ (e.e j v * x.2 v) = .monomial (Finsupp.equivFunOnFinite.symm fun v => e.e j v * x.2 v) (1 : K j) by
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial, one_mul]
  exact if_congr (by simp [Finsupp.ext_iff, mon, eq_comm, add_comm]) rfl rfl
theorem up_inj (e r : BoxSides b V) (j) : Function.Injective fun (x : (((one b).mul e.ix).mul r.ix).ι j) u => x.1.2 u + e.e j u * x.2 u := fun x y h => by
  have a := fun u => congrArg (· % e.e j u) (congrFun h u)
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.is_lt _)] at a
  exact Prod.ext (Prod.ext rfl (funext fun u => Fin.ext (a u))) (funext fun u => Fin.ext (Nat.eq_of_mul_eq_mul_left (e.pos j u) (by have := congrFun h u; have := a u; beta_reduce at *; omega)))
theorem shift_eq_truncatedMonomialMatrix (u : V) (i : ℕ → ℕ) : (fun j => truncatedMulMatrix _ _ (diagonal fun _ => MvPolynomial.X u ^ i j)) =
    truncatedMonomialMatrix (ι := (one b).mul a.ix) K a fun j x u' => x.2 u' + if u' = u then i j else 0 := by
  funext j y x
  rw [truncatedMulMatrix, diagonal_apply_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial, one_mul]
  exact if_congr (by simp [Finsupp.ext_iff, mon, eq_comm, add_comm, Finsupp.single_apply]) rfl rfl
theorem out_shift {u : V} {i : ℕ → ℕ} (h : IsSmallAgainst b.U i (a.e · u)) : Out (ι := (one b).mul a.ix) a fun j x u' => x.2 u' + if u' = u then i j else 0 := by
  refine squeeze_zero (fun _ => by positivity) (fun j => ?_) h.lim
  rw [div_le_div_iff₀ (ExponentialSizeIndexSets.pos _ j) (Nat.cast_pos.2 (a.pos j u))]
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  refine le_trans (Nat.mul_le_mul_right _ (card_subtype_mono _ _ fun z n => ?_)) (card_edge u (i j))
  exact not_lt.1 fun l => n fun u' => by beta_reduce; split_ifs with r; exacts [r ▸ l, (z.2 u').2]
end
namespace Rc
variable (c : Rc A 𝕂 k ℛ 𝒞)
theorem H_top : Tendsto c.b.H₀ c.UU atTop := tendsto_atTop_mono' _ c.H₀_ge ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp c.τ_top))
theorem eventually_log_le_tau_sq : ∀ᶠ j in c.UU, c.lg j ≤ c.τ j ^ 2 := by
  filter_upwards [c.tau_le_log_and_log_lt_tau_add_one, c.τ_top.eventually_ge_atTop 2] with j a e
  nlinarith [a.2, show (2 : ℝ) ≤ c.τ j by exact_mod_cast e]
theorem red_sh (v ι) : JetModuleSystems.Sh (c.red v (ι := ι)) := c.g.toGlobalLocalConeSystem.red_lip v ι
theorem apart (M : ℕ) : ∀ᶠ j in c.UU, M ≤ c.τ j ∧ c.τ j ^ M ≤ c.κ j ∧ c.τ j ^ M ≤ c.sc 4 j :=
  (c.τ_top.eventually_ge_atTop M).and (((c.τ_κ M).lt.and (c.τ_sc M (by omega)).lt).mono fun _ a => ⟨a.1.le, a.2.le⟩)
theorem eventually_log_pow_le₂ (M : ℕ) : ∀ᶠ j in c.UU, c.lg j ^ M ≤ c.τ j ^ (2 * M) ∧ c.lg j ^ M ≤ c.κ j := by
  filter_upwards [c.eventually_log_le_tau_sq, c.apart (2 * M)] with j a e
  have := (pow_le_pow_left₀ (Real.log_natCast_nonneg _) a M).trans_eq (pow_mul _ _ _).symm
  exact ⟨this, this.trans (by exact_mod_cast e.2.1)⟩
theorem sc_D' : ∀ᶠ j in c.UU, c.sc 1 j ≤ 1 * c.LevelNaturalBound j := (c.sc_D 0 (r := 0) (i := 1) (by omega) (by simpa using c.E_pos)).lt.mono fun _ a => by simpa using a.le
variable {c} {σ : Type} [Fintype σ] {v : Win c.F} {G : Nam V σ} {a : BoxSides c.b V} {ι κ : ExponentialSizeIndexSets c.b} {H : ℕ → ℕ}
theorem WindowInRange.sc {v} (h : c.WindowInRange v) : U.IsLogPrimeScale c.b (fun j => (v j).p) c.lg := ⟨c.tendsto_logScale_atTop₃, 2, by
  filter_upwards [h.bd, c.Q_top.eventually_ge_atTop 7] with j h a
  have h := h.1
  refine ⟨a.trans h.1, (Real.log_le_log (Nat.cast_pos.2 (v j).p.2.pos) (?_ : _ ≤ (c.Q j : ℝ) ^ 2)).trans_eq (by simp [lg])⟩
  exact_mod_cast h.2.trans (by nlinarith)⟩
section
variable {X 𝒰} (h : c.mo X 𝒰 ≤ Most c.b c.F (c.hb H)) {y y' : c.K.S.X ι}
include h
theorem red_box (a : y ∈ c.BoundedElements₂ H ι) (a' : y' ∈ c.BoundedElements₂ H ι) : ∀ᶠ v in c.mo X 𝒰, c.red v (y ⊞₂ y') = c.red v y ⊞₂ c.red v y' :=
  (red_iso h a a').mono fun v e => map_box (c.red_sh v ι).1 (c.red_sh v ι).2.2 e
theorem red_boxF {σ : Type} (s : Finset σ) {y : σ → c.K.S.X ι} (a : ∀ α, y α ∈ c.BoundedElements₂ H ι) :
    finsetBoxSum s y ∈ c.BoundedElements₂ H ι ∧ ∀ᶠ v in c.mo X 𝒰, c.red v (finsetBoxSum s y) = finsetBoxSum s fun α => c.red v (y α) := by
  have k := c.g.toGlobalLocalConeSystem.cn _ ι (c.heightBound_admissible H)
  unfold finsetBoxSum
  induction s.toList with
  | nil => exact ⟨k.zero, .of_forall fun v => nrm_eq_zero.1 (((c.red_sh v ι).2.1 _).trans nrm_zero)⟩
  | cons α l ih => exact ⟨k.box (a α) ih.1, ((red_box h (a α) ih.1).and ih.2).mono fun _ e => e.1.trans (congrArg _ e.2)⟩
end
theorem pt_low {Γ : ℕ → Type} {Y : ∀ j, NameSampleSpace → Γ j} (a : ∀ j, Loc (Y j)) {C : ℝ} (h : ∀ᶠ j in c.UU, JetTheory.H (Y j) ≤ C * c.lg j) :
    (∀ p : c.Pl, Tight p.W (ι := ι) fun j _ => U.sc (c.lg j) • FZ (p.W j) (Y j)) ∧ c.K.pt ι Y ∈ c.BoundedElements₂ H ι ∧ ∀ v, c.red v (c.K.pt ι Y) = (c.pl v).pt ι Y := by
  have e : ∀ p : c.Pl, ∀ᶠ j in c.UU, nrm (U.sc (c.lg j) • FZ (p.W j) (Y j)) ≤ √C := fun p => by
    filter_upwards [h, c.tendsto_logScale_atTop₃.eventually_gt_atTop 0] with j h o
    rw [nrm_smul, JetModuleSystems.S.Cx.sc_mul o, div_le_iff₀ (Real.sqrt_pos.2 o), ← Real.sqrt_mul' _ o.le]
    exact Real.le_sqrt_of_sq_le ((JetTheory.norm_sq_varFiltration (a j)).trans_le h)
  have t : ∀ p : c.Pl, Tight p.W (ι := ι) fun j _ => U.sc (c.lg j) • FZ (p.W j) (Y j) := fun p =>
    tight_of ((e p).mono fun _ a _ => a) fun j _ => ⟨_, _, JetTheory.plus_F (a j), rfl⟩
  exact ⟨t, c.g.toGlobalLocalConeSystem.par_mem _ _ _ (c.heightBound_admissible _) ⟨_, (e c.K).mono fun j e _ => ⟨⟨_, _, JetTheory.plus_F (a j), rfl⟩, e⟩⟩, fun v =>
    (c.g.toGlobalLocalConeSystem.red_par v _ _ (t c.K)).trans (congrArg _ (funext₂ fun j _ => (Fil.mapVal_smul _ _ _ _ _).trans (congrArg _ (A.reduceFiltration_F _ (JetTheory.plus_F (a j))))))⟩
theorem int_mem (t : Mat (fun _ => ℤ) κ ι) (C : ℕ) (q : IsQuasiIsomorphism₂ (k := c.F.L) fun j => intCastMatrix₂ _ (t j)) (h : ∀ᶠ j in c.UU, ∀ y z, |(t j y z : ℝ)| ≤ Real.exp (C * H j)) (y) :
    c.K.S.op (fun j => intCastMatrix₂ _ (t j)) y ∈ c.BoundedElements₂ H κ ↔ y ∈ c.BoundedElements₂ H ι := by
  simpa only [up_cast] using c.g.toGlobalLocalConeSystem.int_mem _ ι κ (fun j => intCastMatrix₂ _ (t j)) C (c.heightBound_admissible H) (by simpa only [up_cast] using q) (h.mono fun j h y z s =>
    le_trans (by simpa [intCastMatrix₂] using h y z) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)))) y
theorem int_red (t : Mat (fun _ => ℤ) κ ι) (q : IsQuasiIsomorphism₂ (k := (c.pl v).K) fun j => intCastMatrix₂ _ (t j)) (y) :
    c.red v (c.K.S.op (fun j => intCastMatrix₂ _ (t j)) y) = (c.pl v).S.op (fun j => intCastMatrix₂ _ (t j)) (c.red v y) := by
  simpa only [up_cast] using c.g.toGlobalLocalConeSystem.red_int v ι κ (fun j => intCastMatrix₂ _ (t j)) (by simpa only [up_cast] using q) y
theorem ev_cast (K : ℕ → Type) [∀ j, CommRing (K j)] : evG K a = fun j => intCastMatrix₂ (K j) (evG (fun _ => ℤ) a j) := by funext j y z; simp [intCastMatrix₂, evG]
abbrev gridVandermondeMatrix (K : ℕ → Type) [∀ j, CommRing (K j)] (a : BoxSides c.b V) : Mat K a.ix a.ix := fun j => boxVandermonde _ (a.e j)
theorem isUnit_gridEval_of_vandermonde {K : ℕ → Type} [∀ j, Field (K j)] {j} (h : IsUnit (gridVandermondeMatrix K a j)) : IsUnit (evG K a j) :=
  (isUnit_submatrix_equiv (Equiv.uniqueProd _ Unit) (Equiv.uniqueProd _ Unit)).2 h
theorem isUnit_gridVandermondeMatrix (j) : IsUnit (gridVandermondeMatrix c.F.L a j) := isUnit_gridVandermonde fun _ _ _ => Nat.cast_eq_zero.1
theorem admissible_gridEvaluation : IsQuasiIsomorphism₂ (evG c.F.L a) := .unit (.of_forall fun j => isUnit_gridEval_of_vandermonde (isUnit_gridVandermondeMatrix j))
abbrev SideCondition (a : BoxSides c.b V) : Prop := ∀ᶠ j in c.UU, ∀ u, a.e j u ≤ c.Q j
theorem WindowInRange.vd (h : c.WindowInRange v) (s : SideCondition a) : ∀ᶠ j in c.UU, IsUnit (gridVandermondeMatrix (c.pl v).K a j) := (h.bd.and s).mono fun j ⟨h, s⟩ =>
  have := (CharP.charP_iff_prime_eq_zero (R := (v j).k) (v j).p.2).2 ((map_natCast (v j).ρ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (v j).mem))
  isUnit_gridVandermonde fun u r l e => Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff _ _ _).1 e) (l.trans_le ((s u).trans h.1.1))
theorem WindowInRange.admissible_gridEvaluation (h : c.WindowInRange v) (s : SideCondition a) : IsQuasiIsomorphism₂ (evG (c.pl v).K a) := .unit ((h.vd s).mono fun _ => isUnit_gridEval_of_vandermonde)
theorem WindowInRange.red_ev (h : c.WindowInRange v) (s : SideCondition a) (y) : c.red v (c.K.S.op (evG _ a) y) = (c.pl v).S.op (evG _ a) (c.red v y) := by
  rw [ev_cast, ev_cast (c.pl v).K]; exact int_red _ (ev_cast (a := a) (c.pl v).K ▸ h.admissible_gridEvaluation s) y
theorem evG_mem (s : SideCondition a) (h : ∀ᶠ j in c.UU, ∀ u, a.e j u * c.τ j ≤ H j) (y) : c.K.S.op (evG _ a) y ∈ c.BoundedElements₂ H _ ↔ y ∈ c.BoundedElements₂ H _ := by
  rw [ev_cast]
  refine int_mem _ (card V * 2) (ev_cast (a := a) c.F.L ▸ admissible_gridEvaluation) ?_ y
  filter_upwards [s, h, c.eventually_logScale_le₂, c.Q_top.eventually_gt_atTop 0] with j s h g q y z
  rw [evG, Int.cast_prod, Finset.abs_prod, Nat.cast_mul, mul_assoc, Real.exp_nat_mul, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
  rw [Int.cast_pow, Int.cast_natCast, abs_pow, Nat.abs_cast]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.2 ((y.2 u).2.le.trans (s u))).trans (Real.exp_log (Nat.cast_pos.2 q)).ge) _).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _)).trans ?_)
  exact_mod_cast (mul_left_comm _ _ _).trans_le (Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_right _ (z.2 u).2.le).trans (h u)))
theorem truncatedMonomialMatrix_mem {ex} (q : IsQuasiIsomorphism₂ (truncatedMonomialMatrix (ι := ι) c.F.L a ex)) (y) : c.K.S.op (truncatedMonomialMatrix _ a ex) y ∈ c.BoundedElements₂ H _ ↔ y ∈ c.BoundedElements₂ H ι := by
  rw [truncatedMonomialMatrix_cast] at q ⊢; exact int_mem _ 0 q (.of_forall fun j y z => by unfold truncatedMonomialMatrix; split_ifs <;> simp) y
theorem truncatedMonomialMatrix_reduction {ex} (q : IsQuasiIsomorphism₂ (truncatedMonomialMatrix (ι := ι) (c.pl v).K a ex)) (y) : c.red v (c.K.S.op (truncatedMonomialMatrix _ a ex) y) = (c.pl v).S.op (truncatedMonomialMatrix _ a ex) (c.red v y) := by
  rw [truncatedMonomialMatrix_cast] at q ⊢; rw [truncatedMonomialMatrix_cast (K := (c.pl v).K)]; exact int_red _ q y
theorem NameConditionAtPlace.hat (h : c.WindowInRange v) (u : NameConditionAtPlace v G) : ∀ᶠ j in c.UU, ∀ s, ∃ E : _ → _ → ZMod (pw v (2 * k) j), U.Hat (c.lg j) E (taylorCoeffAt₂ (k := k) (G j) s) := by
  obtain ⟨K, u⟩ := u
  filter_upwards [u, h.sc.2.choose_spec] with j ⟨a, _, l, g, E, u, p⟩ q s
  exact (tay_hat c.𝒮 q.1 0 0 (d := 0) (fun _ => Nat.zero_le _) a l g u p s).imp fun _ => And.left
variable (c) in
def Ats : Prop := ∀ r ≤ 2 * k, ∀ β : ℕ → ℕ, (∀ᶠ j in c.UU, c.Q j ^ (8 * k + 4) ≤ β j ∧ Real.log (β j) ≤ c.κ j ^ (2 * c.E + 1)) →
  ∃ y : U.AtomData c.g.toGlobalLocalConeSystem (c.hb (c.sc 1)) c.lg β, U.Shows c.g.toGlobalLocalConeSystem c.𝒮 c.most c.lg (c.a₀ ·) (c.sc 4 ·) r β y.y
abbrev IntegerPointFamily (V : Type) (ι : ExponentialSizeIndexSets c.b) := ∀ j, ι.ι j → V → ℤ
structure Sum (d : TaylorIndex₂ k V σ → ℕ) (G : Nam V σ) where
  β : TaylorIndex₂ k V σ → ℕ → ℕ
  y : ∀ α, U.AtomData c.g.toGlobalLocalConeSystem (c.hb (c.sc 1)) c.lg (β α)
  adm : ∀ᶠ j in c.UU, ∀ α (s : V → ℤ), (∀ u, |s u| ≤ c.Q j) → U.Adm (c.lg j) (β α j) (taylorCoeffAt₂ (G j) s α)
  P : ∀ {ι}, IntegerPointFamily V ι → c.K.S.X ι
  eq : ∀ {ι} (s : IntegerPointFamily V ι), P s = c.K.S.par fun j r => finsetBoxSum Finset.univ fun α => (y α).y j (taylorCoeffAt₂ (G j) (s j r) α)
  mem : ∀ {ι} (s : IntegerPointFamily V ι), P s ∈ c.BoundedElements₂ (c.sc 1) ι
  red : ∀ {ι} (s : IntegerPointFamily V ι), (∀ᶠ j in c.UU, ∀ r u, |s j r u| ≤ c.Q j) → ∀ᶠ v in c.most, c.red v (P s) = (c.pl v).S.par fun j r => nameJetAtPlace v d G j (s j r)
theorem ex_sum {d : TaylorIndex₂ k V σ → ℕ} (hA : c.Ats) (hd : ∀ p, d p ≤ 2 * k) (u : ∀ v, c.WindowInRange v → NameConditionAtPlace v G) (l : c.Lw G) : Nonempty (Sum (c := c) d G) := by
  choose β l using l
  have ad := fun α => (l α).mono fun _ a => a.2.2
  choose y sh using fun α : TaylorIndex₂ k V σ => hA (d α) (hd _) (β α) ((l α).mono fun _ a => ⟨a.1, a.2.1⟩)
  have e := fun ι (s : IntegerPointFamily V ι) => (tight_and_limit_finsetBoxSum c.K.S Finset.univ fun α => (y α).tight ι fun j r => taylorCoeffAt₂ (G j) (s j r) α).2
  have r := fun ι (s : IntegerPointFamily V ι) => red_boxF (most_le 1 c.sc_D') Finset.univ fun α => (y α).mem ι fun j r => taylorCoeffAt₂ (G j) (s j r) α
  refine ⟨⟨β, y, eventually_all.2 ad, _, fun _ => rfl, fun s => e _ s ▸ (r _ s).1, fun {ι} s b => ?_⟩⟩
  filter_upwards [(r _ s).2, eventually_all.2 sh, most_in] with v r sh i
  have p := tight_and_limit_finsetBoxSum (c.pl v).S Finset.univ fun α : TaylorIndex₂ k V σ => tight_jointHat c.𝒮 i.sc (fun _ : Unit => d α) (c.a₀ ·) (c.sc 4 ·) fun j r _ => taylorCoeffAt₂ (G j) (s j r) α
  refine (congrArg _ (e _ s)).trans (r.trans ((JetTheory.finsetBoxSum_congr₃ fun α _ => sh α ι _ (((ad α).and b).mono fun j z r => z.1 _ (z.2 r))).trans
    (p.2.symm.trans (par_nr _ p.1 fun ε o => ?_))))
  filter_upwards [dist_jointHat_le c.𝒮 i.sc d ε o, (u v i).hat i] with j z h r using (z _ _ _ _ (h _).choose_spec).2
abbrev associatedPoint (ι : ExponentialSizeIndexSets c.b) (a : BoxSides c.b V) : IntegerPointFamily V (ι.mul a.ix) := fun _ y u => (y.2 u : ℕ)
theorem SideCondition.associatedPoint (s : SideCondition a) : ∀ᶠ j in c.UU, ∀ r u, |associatedPoint ι a j r u| ≤ c.Q j := s.mono fun _ s r u => (Nat.abs_cast _).trans_le (Nat.cast_le.2 ((r.2 u).2.le.trans (s u)))
end Rc
theorem HullContext.sq {c : Rc A 𝕂 k ℛ 𝒞} (h : HullContext c V) : Rc.SideCondition h.e := (h.e_eq.and c.Q₀_le).mono fun _ e u => (e.1 u).trans_le ((Nat.div_le_self _ _).trans e.2)
theorem auxiliary_statement_holds₇ : AllR fun c => 3 ≤ c.E → c.Ats := fun k A dg 𝒮 𝒮₁ => by
  obtain ⟨C₀, hA⟩ := U.atomStatement_holds dg (2 * k) 𝒮
  filter_upwards [eventually_ge_atTop C₀] with C hC 𝕂 ℛ 𝒞 _ _ _ _ c e₁ e₂ _ e₄ E r hr β s
  subst e₁ e₂ e₄
  obtain ⟨e, t, hA⟩ := hA (3 * c.C)
  obtain ⟨C', pq⟩ := c.prQ
  refine hA _ _ _ _ _ c.Q β _ _ _ _ _ _ r hr ⟨c.Q_top, c.heightBound_admissible _, ?_⟩ ?_
  · filter_upwards [pq, s, c.rpow_le t, c.eventually_logScale_le₂, c.eventually_log_logScale_bounds₂, ((c.sc_Q 1 (r := 2 * c.E + 1 + 2) (i := 4) (by omega) (by omega)).const (C' * 2)).lt,
      (c.sc_Q 0 (r := 2 * c.E + 1 + 2) (i := 4) (by omega) (by omega)).lt, (c.sc_sc 0 (r := 2 * c.E + 1 + 1) (i := 4) (i' := 1) (by omega) (by omega)).lt] with j p s r l g u u' o
    have m := mul_le_mul_of_nonneg_left s.2 (Nat.cast_nonneg (c.sc 4 j))
    refine ⟨p.1, (mul_le_mul m r.2 (by positivity) (by positivity)).trans ?_, (mul_le_mul m r.1 (by positivity) (by positivity)).trans
      (le_max_of_le_right ?_), (mul_comm _ _).trans_le (p.2.2.trans_eq (div_mul_cancel₀ _ g.1.ne').symm)⟩
    · rw [mul_assoc, ← pow_add]
      exact_mod_cast le_min (by simpa using u'.le) (Rc.card_ge (i := 2 * c.τ j) p.2.1 (by exact_mod_cast l) (lt_of_eq_of_lt (by ring) u))
    · rw [mul_assoc, ← pow_succ]; exact_mod_cast (by simpa using o.le)
  · filter_upwards [s, c.eventually_log_pow_le₂ C₀, c.tau_le_log_and_log_lt_tau_add_one, c.apart (3 * c.C)] with j s g t o
    refine ⟨rfl, g.1.trans ?_, ?_, Nat.cast_le.2 o.2.2, by convert s.1 using 2; ring⟩
    · exact_mod_cast Nat.pow_le_pow_right (by have := c.C_pos; omega) (by omega)
    · rw [Rc.a₀, Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) t.1 _

end TranscendenceDegreeOne.E
