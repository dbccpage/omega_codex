import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.NearMatrices
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConesExist
import Gln.AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGradings
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.StepAdditivity
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Polynomial
open MumfordTateTateForms.N (n2)
namespace TruncationEvaluationBound
section
variable {L P : Type} [Field L] [NumberField L] [Fintype P] {σ : P → L →+* ℂ}
theorem approx (h : Places σ) {V W : Type} [AddCommGroup V] [Module L V] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℂ W] (f : P → V →+ W) (hf : ∀ p (α : L) v, f p (α • v) = σ p α • f p v) {t : P → W}
    (ht : ∀ p, t p ∈ Submodule.span ℂ (Set.range (f p))) : t ∈ closure (Set.range fun v p => f p v) := by
  classical
  let D := (Pi.addMonoidHom f).range.topologicalClosure
  have d : DenseRange fun (α : L) p => σ p α := Metric.denseRange_iff.2 fun z ε e =>
    let ⟨α, a, _⟩ := chart_approx σ h z 0 ε e; ⟨α, (dist_pi_lt_iff e).2 fun p => by rw [dist_comm, dist_eq_norm]; exact a p⟩
  have g : ∀ v (c : P → ℂ), (fun p => c p • f p v) ∈ D := fun v c => d.induction_on c
    (isClosed_closure.preimage (f := fun (c : P → ℂ) p => c p • f p v) (by fun_prop)) fun α => subset_closure ⟨α • v, funext fun p => hf p α v⟩
  change t ∈ D
  rw [← Finset.univ_sum_single t]
  refine D.sum_mem fun p _ => ?_
  suffices ∀ z : ℂ, Pi.single p (z • t p) ∈ D by simpa using this 1
  refine Submodule.span_induction (p := fun w _ => ∀ z : ℂ, (Pi.single p (z • w) : P → W) ∈ D) ?_ (fun z => by simp) (fun _ _ _ _ a c z => by
    rw [smul_add, Pi.single_add]; exact D.add_mem (a z) (c z)) (fun c _ _ a z => by rw [smul_smul]; exact a _) (ht p)
  rintro _ ⟨v, rfl⟩ z
  convert g v (Pi.single p z) using 2 with q
  by_cases e : q = p
  · subst e; simp
  · simp [e]
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
theorem up_nhds (t : Matrix κ ι ℂ) (h : ℝ) : ∀ᶠ u in 𝓝 t, Up 0 h (t - u) := by
  have c : Continuous fun u : Matrix κ ι ℂ => ∑ a, ∑ i, ‖(t - u) a i‖ ^ 2 := by simp only [Matrix.sub_apply]; fun_prop
  refine ((c.tendsto t).eventually_le_const (show _ < Real.exp (2 * h) by simp [Real.exp_pos])).mono fun u k => Ga.rel_all fun v => ?_
  rw [one_mulVec]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right k (Ga.n2_nonneg v))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2)
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  simp only [norm_mul]
theorem near_mat (h : Places σ) (U : Submodule L (Matrix κ ι L)) {t : P → Matrix κ ι ℂ}
    (ht : ∀ p, t p ∈ Submodule.span ℂ {s | ∃ θ ∈ U, s = θ.map (σ p)}) (c : ℝ) : ∃ θ ∈ U, ∀ p, Up 0 c (t p - θ.map (σ p)) := by
  have := approx h (V := U) (fun p => (AddMonoidHom.mapMatrix (σ p : L →+ ℂ)).comp U.subtype.toAddMonoidHom)
    (fun p α v => by ext; simp) fun p => Submodule.span_mono (by rintro _ ⟨θ, m, rfl⟩; exact ⟨⟨θ, m⟩, rfl⟩) (ht p)
  obtain ⟨_, a, θ, rfl⟩ := mem_closure_iff_nhds.1 this _
    (eventually_all.2 fun p => ((continuous_apply p).tendsto t).eventually (up_nhds (t p) c))
  exact ⟨θ, θ.2, a⟩
theorem near_pol (h : Places σ) (y : Matrix ι ι L) (B : P → ℂ[X]) (n : ∀ p, (B p).eval 0 ≠ 0) (c : ℝ) : ∃ f : L[X], ∀ p,
    ‖(B p).eval 0‖ / 2 < ‖σ p (f.eval 0)‖ ∧ Up 0 c (aeval (y.map (σ p)) (B p) - (aeval y f).map (σ p)) := by
  have := approx h (V := L[X]) (W := ℂ × Matrix ι ι ℂ) (fun p => ((σ p).comp (evalRingHom 0) : L[X] →+ ℂ).prod
    ((σ p).mapMatrix.comp (aeval y : L[X] →ₐ[L] _).toRingHom : L[X] →+ _)) (fun p α v => by ext <;> simp)
    (t := fun p => ((B p).eval 0, aeval (y.map (σ p)) (B p))) fun p => by
      induction B p using Polynomial.induction_on' with
      | add _ _ a c => rw [eval_add, map_add]; exact Submodule.add_mem _ a c
      | monomial i z =>
        rw [← smul_X_eq_monomial, eval_smul, map_smul, ← Prod.smul_mk]
        exact Submodule.smul_mem _ z (Submodule.subset_span ⟨X ^ i, Prod.ext (by simp) (by simp [← RingHom.mapMatrix_apply])⟩)
  have k : ∀ t : P → ℂ × Matrix ι ι ℂ, (∀ p, (t p).1 ≠ 0) → ∀ᶠ u in 𝓝 t, ∀ p, ‖(t p).1‖ / 2 < ‖(u p).1‖ ∧ Up 0 c ((t p).2 - (u p).2) :=
    fun t n => eventually_all.2 fun p =>
      (((continuous_apply p).fst.norm.tendsto t).eventually_const_lt (half_lt_self (norm_pos_iff.2 (n p)))).and
        (((continuous_apply p).snd.tendsto t).eventually (up_nhds (t p).2 c))
  obtain ⟨_, a, f, rfl⟩ := mem_closure_iff_nhds.1 this _ (k _ n)
  exact ⟨f, a⟩
omit [DecidableEq ι] in
theorem sum_all (h : Places σ) (a : 2 * card P = Module.finrank ℚ L) (f : (L →+* ℂ) → ℝ)
    (hf : ∀ τ, f (ComplexEmbedding.conjugate τ) = f τ) : ∑ τ, f τ = 2 * ∑ p, f (σ p) := by
  have inj : Function.Injective (Sum.elim σ fun p => ComplexEmbedding.conjugate (σ p)) :=
    h.inj.sumElim (fun _ _ e => h.inj ((ComplexEmbedding.involutive_conjugate L).injective e)) fun p q => (h.conj_ne q p).symm
  rw [← (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by rw [card_sum, card_emb, card_B, ← a, two_mul]⟩ |>.sum_comp f]
  simp [hf, two_mul]
omit [DecidableEq ι] in
theorem quadraticForm_eq_two_mul_sum_places (h : Places σ) (a : 2 * card P = Module.finrank ℚ L) (x) : EmbeddingNormSqForm L ι x = 2 * ∑ p, n2 (HeightLimitLattices.ev (σ p) x) :=
  (QL_apply x).trans (sum_all h a _ fun τ => by simp [ev_conj])
omit [DecidableEq ι] in
theorem euclidean_realMatrixOfComplexFamily_mulVec (t : P → Matrix κ ι ℂ) (x) : euc _ ((realMatrixOfComplexFamily t * embM σ ι) *ᵥ x) = ∑ p, n2 (t p *ᵥ HeightLimitLattices.ev (σ p) x) := by
  rw [← mulVec_mulVec, euclideanForm_eq_sum_normSq_complexVector]; simp only [complexVector_realMatrixOfComplexFamily_mulVec, complexVector_embeddingMatrix_mulVec]; rfl
variable {A : Arith} {dg : Degree A} {C : ℝ}
theorem map_unit {u : Matrix ι ι ℚ} (i : IsUnit u) {S : A.M.Sub ι} (h : S.map u ≤ S) : S.map u = S :=
  ValLat.eq_of_le_of_val_le (L := A.M.Sub ι) h (eq_of_map_eq_of_injective_coeff formLaws (mulVec_injective_of_isUnit i) S).ge
theorem tau_mul (T : TauLaws dg) {u v : Matrix ι ι ℚ} (i : IsUnit u) {S : A.M.Sub ι} (w : A.Word S) (h : S.map v = S) :
    tauQ (u * v) S = tauQ u S + tauQ v S := by
  rw [T.mul_inj _ _ S w (by rw [kerQ, comap_bot_of_inj formLaws (mulVec_injective_of_isUnit i), inf_bot_eq]), h]
theorem tau_uni (T : TauLaws dg) {n : Matrix ι ι ℚ} (hn : IsNilpotent n) {S : A.M.Sub ι} (w : A.Word S) (h : S.map (1 + n) ≤ S) :
    0 ≤ tauQ (1 + n) S := by
  have i := hn.isUnit_one_add
  have e := map_unit i h
  obtain ⟨m, hm⟩ := hn
  let φ : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix
  have d0 : (n.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.den_ne_zero
  have nd : (n.den : ℚ) • n = φ n.num := by
    have := congrArg ((n.den : ℚ) • ·) n.inv_denom_smul_num
    simp only [smul_smul, mul_inv_cancel₀ d0, one_smul] at this
    exact this.symm
  have k : ∀ k : ℕ, S.map ((1 + n) ^ k) = S ∧ tauQ ((1 + n) ^ k) S = k * tauQ (1 + n) S ∧ ∀ i, (n.den : ℚ) ^ m • (n ^ i * (1 + n) ^ k) ∈ φ.range := by
    intro k
    induction k with
    | zero =>
      refine ⟨Sub.map_one _, by simpa using tau_mul T isUnit_one w (Sub.map_one S), fun i => ?_⟩
      rw [pow_zero, mul_one]
      rcases le_total m i with l | l
      · rw [pow_eq_zero_of_le l hm, _root_.smul_zero]; exact zero_mem _
      · rw [← Nat.sub_add_cancel l, pow_add, mul_smul, ← _root_.smul_pow, nd, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
        exact nsmul_mem (φ.range.pow_mem (φ.mem_range_self _) _) _
    | succ k ih =>
      refine ⟨by rw [pow_succ', ← Sub.map_map, ih.1, e], by rw [pow_succ', tau_mul T i w ih.1, ih.2.1]; push_cast; ring, fun j => ?_⟩
      rw [pow_succ', ← mul_assoc, mul_add, mul_one, ← pow_succ, add_mul, smul_add]
      exact add_mem (ih.2.2 _) (ih.2.2 _)
  by_contra! l
  obtain ⟨j, hj⟩ := exists_nat_gt (lg S * Real.log |(((n.den : ℚ) ^ m : ℚ) : ℝ)| / -tauQ (1 + n) S)
  obtain ⟨a, c, t, ht⟩ := (k j).imp_right fun a => a.imp_right (· 0)
  have := T.int t S w
  rw [show intCastMatrix₂ ℚ t = _ from ht, pow_zero, one_mul, T.smul _ _ S w (pow_ne_zero _ d0), a, c] at this
  rw [div_lt_iff₀ (by linarith)] at hj
  linarith [this.1, this.2]
theorem ev_len (T : TauLaws dg) (H : HtLaws dg C) (FL : FieldLaws dg C L) (h : Places σ) (al : 2 * card P = Module.finrank ℚ L) {y : Matrix ι ι L}
    (ny : IsNilpotent y) {S : A.M.Sub (ι × B L)} (o : (redL σ S).IsAdmissibleObject) (s : Stable S) (st : ∀ f : L[X], S.map (ratM (aeval y f)) ≤ S) {a : P → Matrix κ ι ℂ} {D : P → ℂ[X]}
    {r c g : ℝ} (r0 : 0 ≤ r) (k : ∀ p, (D p).eval 0 ≠ 0 ∧ -Real.log ‖(D p).eval 0‖ ≤ g ∧ Up 0 0 (a p) ∧ Up 0 c (aeval (y.map (σ p)) (D p)) ∧
      Up 0 (c - r) (a p * aeval (y.map (σ p)) (D p))) : ((redL σ S).map (realMatrixOfComplexFamily a)).len dg r ≤ (g + c + 3) * lg S := by
  classical
  obtain ⟨f, hf⟩ := near_pol h y D (fun p => (k p).1) (c - r)
  have B0 : (0 : ℝ) < card (B L) := Nat.cast_pos.2 card_B_pos
  obtain ⟨p₀⟩ : Nonempty P := card_pos_iff.1 (by have := Module.finrank_pos (R := ℚ) (M := L); omega)
  have pos := fun p => half_pos (norm_pos_iff.2 (k p).1)
  have α0 : f.eval 0 ≠ 0 := fun e => by have := (pos p₀).trans (hf p₀).1; simp [e] at this
  let φ : Matrix ι ι L →+* Matrix (ι × B L) (ι × B L) ℚ :=
    { toFun := ratM, map_one' := (FieldMatrixRepresentation.nf_m _).symm.trans (FieldMatrixRepresentation.m_one _), map_mul' := ratM_mul, map_add' := (chartLaws L).rat_add
      map_zero' := by ext; simp [ratM] }
  let q := Polynomial.C (f.eval 0)⁻¹ * f.divX
  have nn : IsNilpotent (φ (aeval y (q * X))) := by
    refine IsNilpotent.map ?_ φ
    rw [map_mul, aeval_X]
    exact Commute.isNilpotent_mul_left (by simpa using (Commute.all q X).map (aeval y)) ny
  have e₁ : φ (aeval y (1 + q * X)) = 1 + φ (aeval y (q * X)) := by rw [map_add, map_add, map_one, map_one]
  have e₂ : φ (aeval y (Polynomial.C (f.eval 0))) = sc ι (f.eval 0) := congrArg ratM (by
    ext i j; simp [Algebra.algebraMap_eq_smul_one, one_apply, diagonal_apply])
  have e : φ (aeval y f) = sc ι (f.eval 0) * (1 + φ (aeval y (q * X))) := by
    rw [← e₁, ← e₂, ← map_mul, ← map_mul, mul_add, mul_one, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ α0, map_one, one_mul,
      ← coeff_zero_eq_eval_zero, add_comm, divX_mul_X_add]
  have u₁ : IsUnit (sc ι (f.eval 0)) := e₂ ▸ ((isUnit_C.2 α0.isUnit).map _).map φ
  have u : IsUnit (φ (aeval y f)) := e ▸ u₁.mul nn.isUnit_one_add
  have m₁ := e₁ ▸ (show S.map (φ _) ≤ S from st (1 + q * X))
  have t := tau_mul T u₁ (S := S) o.word (map_unit nn.isUnit_one_add m₁)
  rw [← e, FL.index _ S _ o.word s α0, log_norm α0, sum_all h al _ fun τ => by simp] at t
  have t₁ := tau_uni T nn (S := S) o.word m₁
  have t₂ : card P * (-g - 1) ≤ ∑ p, Real.log ‖σ p (f.eval 0)‖ := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p _ => le_trans ?_ (Real.log_le_log (pos p) (hf p).1.le)
    rw [Real.log_div (norm_ne_zero_iff.2 (k p).1) two_ne_zero]
    linarith [(k p).2.1, Real.log_two_lt_d9]
  have t₃ : lg S * (-g - 1) ≤ lg S * (2 * ∑ p, Real.log ‖σ p (f.eval 0)‖) / card (B L) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((le_div_iff₀ B0).2 ?_) (sub_length_nonneg S)
    rw [card_B, ← al]; push_cast; linarith
  have ok := (morLaws formLaws A).ok_map (realMatrixOfComplexFamily a) o
  have pp := posDef_add_smul_normSqForm ok.pos (Real.exp_pos (2 * r)).le ((redL σ S).map (realMatrixOfComplexFamily a)).a
  have i := mulVec_injective_of_isUnit u
  have ch := H.change _ S _ o.word pp i
  rw [map_unit u (st f)] at ch
  have mo := H.mono S _ _ (c + 2) o.word (posDef_pull_of_injective formLaws i pp) ok.pos fun x => by
    have z : ∀ p, n2 ((aeval y f).map (σ p) *ᵥ HeightLimitLattices.ev (σ p) x) ≤ 4 * Real.exp (2 * c) * n2 (HeightLimitLattices.ev (σ p) x) ∧
        n2 (a p *ᵥ ((aeval y f).map (σ p) *ᵥ HeightLimitLattices.ev (σ p) x)) ≤ 4 * Real.exp (2 * (c - r)) * n2 (HeightLimitLattices.ev (σ p) x) := fun p => by
      obtain ⟨-, -, k₁, k₂, k₃⟩ := k p
      have k₄ := Ga.all_rel (hf p).2 (HeightLimitLattices.ev (σ p) x)
      replace k₂ := Ga.all_rel k₂ (HeightLimitLattices.ev (σ p) x)
      replace k₃ := Ga.all_rel k₃ (HeightLimitLattices.ev (σ p) x)
      generalize HeightLimitLattices.ev (σ p) x = w, aeval (y.map (σ p)) (D p) = d, (aeval y f).map (σ p) = θ at *
      have k₅ := Ga.all_rel k₁ ((d - θ) *ᵥ w)
      have l := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (show 2 * (c - r) ≤ 2 * c by linarith)) (Ga.n2_nonneg w)
      have a₁ := Ga.n2_add (d *ᵥ w) (-((d - θ) *ᵥ w))
      have a₂ := Ga.n2_add (a p *ᵥ (d *ᵥ w)) (-(a p *ᵥ ((d - θ) *ᵥ w)))
      rw [Ga.normSq_neg_vector, ← sub_eq_add_neg] at a₁ a₂
      rw [← mulVec_sub] at a₂
      rw [← sub_mulVec, sub_sub_cancel] at a₁ a₂
      simp only [one_mulVec, mul_zero, Real.exp_zero, one_mul, ← mulVec_mulVec] at *
      constructor <;> linarith
    have z₁ := Finset.sum_le_sum (s := Finset.univ) fun p _ => (z p).1
    have z₂ := Finset.sum_le_sum (s := Finset.univ) fun p _ => (z p).2
    rw [← Finset.mul_sum] at z₁ z₂
    change EmbeddingNormSqForm L ι (re (ratM _) *ᵥ x) + euc _ ((_ * _) *ᵥ (re (ratM _) *ᵥ x)) + Real.exp _ * euc _ ((_ * _) *ᵥ (re (ratM _) *ᵥ x)) ≤
      _ * (EmbeddingNormSqForm L ι x + euc _ ((realMatrixOfComplexFamily a * embM σ ι) *ᵥ x))
    erw [euclidean_realMatrixOfComplexFamily_mulVec a (re _ *ᵥ x)]
    simp only [quadraticForm_eq_two_mul_sum_places h al, eval_rationalMatrix_mulVec]
    have w : 0 ≤ ∑ p, n2 (HeightLimitLattices.ev (σ p) x) := Finset.sum_nonneg fun _ _ => Ga.n2_nonneg _
    have x₁ : Real.exp (2 * r) * Real.exp (2 * (c - r)) = Real.exp (2 * c) := by rw [← Real.exp_add]; ring_nf
    have x₂ := mul_le_mul_of_nonneg_left z₂ (Real.exp_pos (2 * r)).le
    have x₃ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (show 2 * (c - r) ≤ 2 * c by linarith)) w
    have x₄ := mul_le_mul_of_nonneg_right (exp_succ₂ c) w
    have x₅ := mul_nonneg (Real.exp_pos (2 * (c + 2))).le (euclideanForm_nonneg ((realMatrixOfComplexFamily a * embM σ ι) *ᵥ x))
    have x₆ := mul_nonneg (Real.exp_pos (2 * c)).le w
    rw [← mul_assoc, mul_left_comm, x₁] at x₂
    linarith
  rw [ch] at mo
  change HeightForForm dg S _ - HeightForForm dg S _ ≤ _
  linarith
end
def UnitMassLattice : Type := Set.Icc (0 : ℝ) 1
instance : RkLat UnitMassLattice :=
  letI : LinearOrder UnitMassLattice := inferInstanceAs (LinearOrder (Set.Icc (0 : ℝ) 1))
  letI : BoundedOrder UnitMassLattice := { top := ⟨1, zero_le_one, le_rfl⟩, le_top := fun x => x.2.2, bot := ⟨0, le_rfl, zero_le_one⟩, bot_le := fun x => x.2.1 }
  letI : ValLat UnitMassLattice :=
    { val := Subtype.val, strict := fun _ _ h => h
      modular := fun a c => by rcases le_total a c with h | h <;> simp [h, add_comm]
      up := fun a h k => ⟨⟨⨆ n, (a n).1, (a 0).2.1.trans (le_ciSup k 0), ciSup_le fun n => (a n).2.2⟩, le_ciSup k, tendsto_atTop_ciSup h k⟩
      down := fun a h k => ⟨⟨⨅ n, (a n).1, le_ciInf fun n => (a n).2.1, (ciInf_le k 0).trans (a 0).2.2⟩, ciInf_le k, tendsto_atTop_ciInf h k⟩ }
  RkLat.ofValLat _ rfl
def toUnitMassLattice {N : Type*} [RkLat N] (m : AbcFoundations.mass N = 1) : LengthPreservingMonotoneMap N UnitMassLattice :=
  ⟨⟨fun x => ⟨val x, RkLat.val_nonneg x, m ▸ RkLat.val_le_mass x⟩, fun _ _ h => ValLat.val_mono (L := N) h⟩, fun _ => rfl, Subtype.ext m⟩
theorem mean_fil {N N' : Type*} [RkLat N] [RkLat N'] (e : LengthPreservingMonotoneMap N N') (x) : (e.fil x).mean = x.mean := Fil.mean_mapVal _ _ _ _
theorem val_eq {N N' : Type*} [RkLat N] [RkLat N'] (m : AbcFoundations.mass N = 1) (m' : AbcFoundations.mass N' = 1) {x : Fil N} {y : Fil N'}
    (h : ∀ c' c, c' < c → val (x.step c) ≤ val (y.step c')) (k : y.mean ≤ x.mean) (c) : val (x.step c) = val (y.step c) :=
  congrArg (fun z : Fil UnitMassLattice => val (z.step c)) (Fil.eq_of_le_of_mean (x := (toUnitMassLattice m).fil x) (y := (toUnitMassLattice m').fil y)
    (fun c => show val (x.step c) ≤ val (y.step c) from ge_of_tendsto (y.tendsto_val_step_left c) (eventually_nhdsWithin_of_forall fun _ => h _ _))
    (by rwa [mean_fil, mean_fil]))
theorem le_sup {N : Type*} [RkLat N] {x y : Fil N} {a c v : ℝ} (h : ∀ a' < a, ∀ c' < c, v ≤ val (x.step a' ⊔ y.step c')) :
    v ≤ val (x.step a ⊔ y.step c) := by
  have k : ∀ {x : Fil N} {a z}, (∀ a' < a, v ≤ val (x.step a' ⊔ z)) → v ≤ val (x.step a ⊔ z) := fun {x a z} h => by
    have := ge_of_tendsto ((x.tendsto_val_step_left a).add_const (val (x.step a ⊔ z) - val (x.step a))) (b := v)
      (eventually_nhdsWithin_of_forall fun a' l => by
        have e := x.anti (le_of_lt l)
        have := ValLat.d1_sup_le (x.step a) (x.step a') z
        rw [ValLat.d1_of_le e, ValLat.d1_of_le (sup_le_sup_right e _)] at this
        linarith [h a' l])
    linarith
  exact k fun a' l => sup_comm (x.step a') _ ▸ k fun c' l' => sup_comm (x.step a') _ ▸ h a' l c' l'
end TruncationEvaluationBound

end JetModuleSystems
