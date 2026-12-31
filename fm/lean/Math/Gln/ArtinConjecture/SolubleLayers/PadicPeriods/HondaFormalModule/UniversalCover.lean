import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Weil
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Tilt
noncomputable section
namespace ArtinSoluble.P.Honda
open Filter Topology Phase Finset
variable {p f : ℕ} [hp : Fact p.Prime] {C κ : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [Field κ] [Fintype κ] [CharP κ p] {B : Boundary p C}
local notation "𝔬" => WittVector p κ

variable (p C) in
def emb : ℚ_[p] →+* C := (algebraMap (PadicAlgCl p) C).comp (algebraMap ℚ_[p] _)
theorem norm_emb_padic (x : ℚ_[p]) : ‖emb p C x‖ = ‖x‖ := (norm_algebraMap' C _).trans (norm_algebraMap' (PadicAlgCl p) x)

variable (B) in
def ch : AddChar ℚ_[p] C := ⟨fun x => algebraMap (PadicAlgCl p) C (B.e (.ofAdd x)), by simp, by simp⟩
theorem character_eq_one_iff_norm_le_one (x : ℚ_[p]) : ch B x = 1 ↔ ‖x‖ ≤ 1 := by simp [ch, ← B.ker]

theorem zeta_norm (B : Boundary p C) {ζ : C} (h : ζ ^ p = 1) (h1 : ζ ≠ 1) :
    ‖ζ - 1‖ < 1 ∧ ‖(p : C)‖ ≤ ‖ζ - 1‖ ^ (p - 1) ∧ ∀ n : ℕ, ‖∑ i ∈ range n, ζ ^ i - n‖ ≤ ‖ζ - 1‖ := by
  have hζ : IsPrimitiveRoot ζ (p - 1 + 1) := by rw [Nat.sub_add_cancel hp.1.pos, ← orderOf_eq_prime h h1]; exact .orderOf ζ
  have hn := (hζ.isOfFinOrder (by omega)).norm_eq_one.le
  have hs (n : ℕ) : ‖ζ ^ n - 1‖ ≤ ‖ζ - 1‖ := by simpa using norm_pow_sub_pow_le₂ hn norm_one.le n
  refine ⟨?_, ?_, fun n => by simpa using norm_sum_le_of_le_ultrametric (s := range n) (norm_nonneg _) fun i _ => hs i⟩
  · obtain ⟨x, hx⟩ := exists_cg B hn
    have := (((hx.sub .one).pow p).le_iff le_rfl).1 (by rw [sub_pow_char, one_pow]; exact (h ▸ hx.pow p).dist .one)
    rw [norm_pow] at this
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 (this.trans_lt (mixed B le_rfl).lt)
  · have := hζ.prod_one_sub_pow_eq_order
    rw [Nat.cast_pred hp.1.pos, sub_add_cancel] at this
    rw [← this, norm_prod]
    exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_sub_rev _ _).trans_le (hs _)).trans (by simp)

variable (B f κ) in
structure Dat where
  hf : 2 ≤ f
  hκ : Fintype.card κ = p ^ f
  τ₀ : κ →+* B.k

namespace Dat
variable (D : Dat f κ B)

def TiltIntegralType : IntegralType p f 𝔬 B.T := ⟨base_witt D.hf D.hκ, (B.jT.comp D.τ₀).comp WittVector.constantCoeff, fun _ => norm_emb_le (B.jT.comp D.τ₀) _⟩
def CompleteFieldIntegralType (j : ℕ) : IntegralType p f 𝔬 C := ⟨base_witt D.hf D.hκ, B.type D.τ₀ j, fun _ => B.norm_j _⟩

theorem type_teich (j : ℕ) (a : κ) : B.type D.τ₀ j (WittVector.teichmuller p a) = B.sharp (B.jT (D.τ₀ a)) ^ p ^ j := by
  simp [Boundary.type, B.sharp_tiltMap_eq_teichmuller, iterateFrobenius_def]

theorem cg_type {j : ℕ} {l : ℤ} (h : (f : ℤ) ∣ l - j) (a : 𝔬) : SharpCongruentModP (frobeniusZPow p l (D.TiltIntegralType.τ a)) ((D.CompleteFieldIntegralType j).τ a) := by
  obtain ⟨i, hi⟩ := h
  have h1 (n : ℕ) : frobeniusZPow p (f * n) (D.TiltIntegralType.τ a) = D.TiltIntegralType.τ a := by
    rw [← Nat.cast_mul, frobeniusIterate_natCast, pow_mul, ← D.hκ]
    exact ((B.jT.comp D.τ₀).map_pow _ _).symm.trans (congrArg (B.jT.comp D.τ₀) (FiniteField.pow_card_pow n (a.coeff 0)))
  have h2 : frobeniusZPow p (f * i) (D.TiltIntegralType.τ a) = D.TiltIntegralType.τ a := by
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · exact h1 n
    · simpa using (congrArg (frobeniusZPow p (f * -n)) (h1 n)).symm
  rw [eq_add_of_sub_eq' hi, ← frobenius_frobenius, h2, frobeniusIterate_natCast]
  obtain ⟨b, hb⟩ := (p_dvd_iff (WittVector.teichmuller p (a.coeff 0) - a)).2 (by rw [map_sub]; simp)
  replace hb := congrArg (B.type D.τ₀ j) hb
  rw [map_sub, type_teich, map_mul, map_natCast] at hb
  exact ((SharpCongruentModP.self (D.TiltIntegralType.le a)).pow _).right ((congrArg norm hb).trans_le (nmul' le_rfl (B.norm_j _)))

def lift (j : ℕ) (l : ℤ) (x : D.TiltIntegralType.Pt) : (D.CompleteFieldIntegralType j).Pt := ⟨_, sharp_lt x.lt l⟩
theorem cg_lift (j : ℕ) (l : ℤ) (x : D.TiltIntegralType.Pt) : SharpCongruentModP (frobeniusZPow p l x.c) (D.lift j l x).c := .self (norm_frobenius_le_one₂ x.lt.le l)

theorem linear (n : ℕ) {j : ℕ} {l : ℤ} (h : (f : ℤ) ∣ l - j) (a : 𝔬) (x y : D.TiltIntegralType.Pt) :
    TwoSidedLogarithm f B n l (a • x + y).c = B.type D.τ₀ j a * TwoSidedLogarithm f B n l x.c + TwoSidedLogarithm f B n l y.c := by
  induction n generalizing j l with
  | zero =>
    have t (x : D.TiltIntegralType.Pt) := tendsto_hondaLog_twoSidedLogarithm (l := l) D.hf x.lt (fun k => (D.lift j (l - f * k) x).lt) fun _ => D.cg_lift ..
    refine tendsto_nhds_unique (tendsto_hondaLog_twoSidedLogarithm D.hf (a • x + y).lt (fun k => (a • D.lift j (l - f * k) x + D.lift j (l - f * k) y).lt)
      fun k => SharpCongruentModP.law (D.cg_type (by rw [sub_right_comm]; exact h.sub (by simp))) a (D.cg_lift ..) (D.cg_lift ..))
      ((((t x).const_mul _).add (t y)).congr fun k => ?_)
    rw [IntegralType.Pt.c_op, (mixed B D.hf).hondaLog_law _ _ (IntegralType.Pt.lt _) (IntegralType.Pt.lt _), show (D.CompleteFieldIntegralType j).τ = B.type D.τ₀ j from rfl]; ring
  | succ n ih =>
    obtain ⟨k, hk⟩ : ∃ k, k + 1 = j + f := ⟨j + f - 1, by have := D.hf; omega⟩
    have : B.ς (B.type D.τ₀ k a) = B.type D.τ₀ j a := (B.ς_j _).trans (congrArg B.j (WittVector.ext fun i => by
      simp only [WittVector.coeff_frobenius_charP, WittVector.map_coeff, RingHom.comp_apply, iterateFrobenius_def]
      rw [← map_pow, ← pow_mul, ← pow_succ, hk, pow_add, pow_mul, ← D.hκ, FiniteField.pow_card]))
    simp only [twoSidedLogarithm_succ]
    rw [ih (j := k) ((h.sub dvd_rfl).trans (dvd_of_eq (by omega))), map_add, map_mul, this]

theorem exists_trace (a : 𝔬) : ∃ x : ℤ_[p], emb p C x = ∑ j ∈ range f, B.type D.τ₀ j a := by
  have M := mixed B D.hf
  have h1 j : B.type D.τ₀ 0 (WittVector.frobenius^[j] a) = B.type D.τ₀ j a :=
    congrArg B.j (WittVector.ext fun i => by simp [WittVector.iterate_frobenius_coeff, iterateFrobenius_def])
  have h2 : WittVector.frobenius^[f] a = a := WittVector.ext fun i => by rw [WittVector.iterate_frobenius_coeff, ← D.hκ, FiniteField.pow_card]
  have h3 : WittVector.frobenius (∑ j ∈ range f, WittVector.frobenius^[j] a) = ∑ j ∈ range f, WittVector.frobenius^[j] a := by
    have := sum_range_succ' (fun j => WittVector.frobenius^[j] a) f
    simp only [sum_range_succ, h2, Function.iterate_succ_apply', Function.iterate_zero_apply, add_left_inj] at this
    rw [map_sum, ← this]
  have hc : IsClosed (Set.range fun x : ℤ_[p] => emb p C x) :=
    (isCompact_range (X := ℤ_[p]) ((AddMonoidHomClass.isometry_of_norm (emb p C) norm_emb_padic).continuous.comp (show Continuous fun x : ℤ_[p] => (x : ℚ_[p]) from continuous_subtype_val))).isClosed
  refine (Metric.mem_of_closed' hc).2 fun δ hδ => ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ M.lt
  obtain ⟨n, c, e⟩ := exists_int m h3
  replace e := congrArg (B.type D.τ₀ 0) e
  simp only [map_sum, h1, map_add, map_intCast, map_mul, map_pow, map_natCast] at e
  refine ⟨n, ⟨n, by simp⟩, lt_of_le_of_lt ?_ hm⟩
  rw [e, dist_self_add_left]; exact nmul' (by simp) (B.norm_j _)

theorem exists_e (t : Tower (D.CompleteFieldIntegralType 0)) : ∃ e : AddChar (D.CompleteFieldIntegralType 0).Pt C, IsIntegralPolynomialLimit {IntegralType.Pt.c} e ∧
    (∀ (a : 𝔬) x m, ∑ j ∈ range f, B.type D.τ₀ j a = emb p C x → e (a • t.ξ m) = ch B (x / (p : ℚ_[p]) ^ m)) ∧
    ∃ c : C, ‖(p : C)‖ ≤ ‖c‖ ^ (p - 1) ∧ ‖c‖ ≤ 1 ∧ ∀ x, ‖e x - 1 - c * x.c‖ ≤ max ‖(p : C)‖ (‖x.c‖ ^ 2) := by
  choose T hT using D.exists_trace
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  obtain ⟨e, he, h⟩ := t.exists_char D.hκ (ψ := fun m a => ch B (T a / (p : ℚ_[p]) ^ m))
    (fun a => (character_eq_one_iff_norm_le_one _).2 (by simpa using (T a).norm_le_one))
    (fun m a b => by rw [show (T (a + b) : ℚ_[p]) = T a + T b from (emb p C).injective (by simp [hT, sum_add_distrib]), add_div, AddChar.map_add_eq_mul])
    fun m a => by rw [show (T (p * a) : ℚ_[p]) = p * T a from (emb p C).injective (by simp [hT, mul_sum]), pow_succ', mul_div_mul_left _ _ p0]
  refine ⟨e, he, fun a x m hx => by rw [h, (emb p C).injective ((hT a).trans hx)], ?_⟩
  have h0 : ch B (p : ℚ_[p])⁻¹ ≠ 1 := by simpa [character_eq_one_iff_norm_le_one] using hp.1.one_lt
  obtain ⟨z1, z2, z3⟩ := zeta_norm B (by rw [← AddChar.map_nsmul_eq_pow, character_eq_one_iff_norm_le_one, nsmul_eq_mul, mul_inv_cancel₀ p0, norm_one]) h0
  obtain ⟨c, c1, c2, c3⟩ := t.period D.hκ he (π := ch B (p : ℚ_[p])⁻¹ - 1) fun a => by
    have e1 : ∑ j ∈ range f, (D.CompleteFieldIntegralType 0).τ (WittVector.teichmuller p a) ^ p ^ j = emb p C (T (WittVector.teichmuller p a)) := by
      simp [hT, CompleteFieldIntegralType, type_teich]
    obtain ⟨n, -, hn⟩ := (T (WittVector.teichmuller p a)).exists_mem_range
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hn
    obtain ⟨y, hy⟩ := hn
    rw [h, e1, eq_add_of_sub_eq' hy]
    push_cast
    rw [pow_one, add_div, mul_div_cancel_left₀ _ p0, AddChar.map_add_eq_mul, (character_eq_one_iff_norm_le_one (y : ℚ_[p])).2 y.2, mul_one, div_eq_mul_inv, ← nsmul_eq_mul n,
      AddChar.map_nsmul_eq_pow, ← mul_geom_sum, ← mul_sub, norm_mul, map_add, map_mul, map_natCast, map_natCast, ← sub_sub]
    exact mul_lt_of_lt_one_right (norm_sub_pos_iff.2 h0)
      ((norm_sub_le_of_le_ultrametric₂ (le_max_of_le_left (z3 n)) (nmul' le_sup_right ((norm_emb_padic _).trans_le y.2))).trans_lt (max_lt z1 t.mixed.lt))
  refine ⟨c, z2.trans ?_, c2, by simpa only [e.map_zero_eq_one] using c3⟩
  gcongr
  exact c1 ▸ mul_le_of_le_one_right (norm_nonneg _) (t.ξ 1).lt.le

theorem exists_E {e : AddChar (D.CompleteFieldIntegralType 0).Pt C} (he : IsIntegralPolynomialLimit {IntegralType.Pt.c} e) :
    ∃ E : AddChar D.TiltIntegralType.Pt B.T, ∀ (n : ℕ) x u, SharpCongruentModP (frobeniusZPow p (-(f * n : ℕ)) x.c) u.c → SharpCongruentModP (frobeniusZPow p (-n) (E x)) (e u) := by
  choose E hE using fun x : D.TiltIntegralType.Pt => exists_tilt B one_pos (u := fun n => e (D.lift 0 (-(f * n : ℕ)) x)) (fun _ => he.le_one _) fun n => by
    rw [pow_one, ← e.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul 𝔬]
    refine (he.lip _ _).trans (norm_sub_le_trans_ultrametric₂ (IntegralType.Pt.c_p _) ?_)
    simp only [lift, ← map_pow B.sharp, frobenius_pow_prime_pow]; simp [mul_add]
  simp only [one_mul] at hE
  have key (n : ℕ) (x : D.TiltIntegralType.Pt) (u : (D.CompleteFieldIntegralType 0).Pt) (h : SharpCongruentModP (frobeniusZPow p (-(f * n : ℕ)) x.c) u.c) := (hE x n).right ((he.lip _ u).trans h.2)
  refine ⟨⟨E, tilt_ext (fun n => key n 0 0 (by simpa using SharpCongruentModP.zero)) (by simpa using SharpCongruentModP.one), fun x y => ?_⟩, key⟩
  refine (tilt_ext (fun n => (map_mul (frobeniusZPow p (-n)) (E x) (E y)).symm ▸ (hE x n).mul (hE y n)) fun n => ?_).symm
  simpa only [one_smul, e.map_add_eq_mul] using key n _ _ (SharpCongruentModP.law (D.cg_type (j := 0) (by simp)) 1 (D.cg_lift 0 _ x) (D.cg_lift 0 _ y))

theorem exists_cover (h7 : 7 ≤ p) : ∃ L : Cover B f κ, L.τ₀ = D.τ₀ := by
  classical
  have := B.algClosed
  have M := mixed B D.hf
  have hf := D.hf
  obtain ⟨t⟩ := M.nonempty_tower (D.CompleteFieldIntegralType 0)
  obtain ⟨e, he, hw, c, c1, c2, c3⟩ := D.exists_e t
  obtain ⟨E, hE⟩ := D.exists_E he
  obtain ⟨ξ, hξ⟩ := exists_tilt B (k := f) (by omega) (fun n => (t.ξ n).lt.le) fun n => by rw [norm_sub_rev, ← t.succ n]; exact IntegralType.Pt.c_p _
  have n1 : ‖ξ‖ = ‖(t.ξ 1).c‖ ^ p ^ f := by rw [← neq ((hξ 1).2.trans_lt t.big), B.norm_sharp, ← norm_pow, frobenius_pow_prime_pow]; simp
  have n0 := M.pos.trans t.big
  have n2 : ‖ξ‖ ≤ ‖(p : C)‖ := by rw [n1, ← t.norm]; exact pow_le_pow_of_le_one n0.le (t.ξ 1).lt.le (Nat.sub_le _ _)
  have hq : 7 ≤ p ^ f := h7.trans (Nat.le_self_pow (by omega) p)
  let Ξ : D.TiltIntegralType.Pt := ⟨ξ, n2.trans_lt M.lt⟩
  refine ⟨{ two_le := hf, card := D.hκ, X := D.TiltIntegralType.Pt, c := IntegralType.Pt.c, pt := fun x => if h : ‖x‖ < 1 then ⟨x, h⟩ else 0
            c_pt := fun x h => by simp [h], c_zero := rfl, norm_sub := IntegralType.Pt.norm_sub, norm_lt := IntegralType.Pt.lt, norm_smul := IntegralType.Pt.smul_le
            honda := fun x y => D.TiltIntegralType.law_honda x.lt y.lt, emb := B.jT.comp D.τ₀
            c_teich := fun a x => x.c_teich _ (by rw [← map_pow, ← D.hκ, FiniteField.pow_card])
            c_p := fun x => eq_of_norm_sub_le_zero (x.c_p.trans (by simp))
            ξ := Ξ, ξ_ne := norm_pos_iff.1 ((pow_pos n0 _).trans_eq n1.symm), E := E, τ₀ := D.τ₀, emb_eq := rfl
            Log_linear := fun n j => D.linear n (l := j) (by simp)
            norm_ξ := by change ‖ξ‖ ^ _ = _; rw [n1, pow_right_comm, t.norm, B.norm_prime_eq_inv₈]
            roots := ?roots, series := ?series, E_series := ?E_series, E_diff := ?E_diff, Log_ξ := ?Log_ξ, weil := ?weil }, rfl⟩
  case roots =>
    intro n hn
    have : NeZero (n : B.k) := ⟨fun h => hn (by simpa using congrArg B.jT h)⟩
    obtain ⟨ω, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot B.k n
    exact ⟨_, h.map_of_injective B.jT.injective⟩
  case series =>
    refine fun a n => ⟨(pol p f a n).map D.TiltIntegralType.τ, fun x y => ?_⟩
    rw [IntegralType.Pt.c_op, MvPolynomial.eval_map]
    exact ((D.TiltIntegralType.law_spec a (max_lt x.lt y.lt) le_sup_left le_sup_right).2 n).trans
      (pow_le_pow_of_le_one (by positivity) (max_lt x.lt y.lt).le (n.le_add_right 2))
  case E_series =>
    intro r hr δ hδ
    obtain ⟨n, hn⟩ := ((small B).eventually_le_const hδ).exists
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one M.pos (max_lt (Real.rpow_lt_one le_sup_right (max_lt hr one_pos)
      (zpow_pos (pR0 (p := p)) (-(f * n : ℕ)))) (t.ξ 1).lt)
    obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial B.T, ∀ x u, SharpCongruentModP x u → SharpCongruentModP (Q.eval x) ((ip (t.G m) e).eval u) := by
      choose a ha using fun i => exists_cg B (he.coeff_le (t.G m) i)
      simp only [Polynomial.eval_eq_sum_range (p := ip (t.G m) e)]
      induction (ip (t.G m) e).natDegree + 1 with
      | zero => exact ⟨0, fun _ _ _ => by simpa using SharpCongruentModP.zero⟩
      | succ k ih =>
        obtain ⟨Q, hQ⟩ := ih
        refine ⟨Q + Polynomial.monomial k (a k), fun x u h => ?_⟩
        rw [sum_range_succ, Polynomial.eval_add, Polynomial.eval_monomial]; exact (hQ x u h).add ((ha k).mul (h.pow k))
    refine ⟨Q ^ p ^ n, -(f * n : ℕ), fun x hx => ((root_le n).1 ?_).trans hn⟩
    rw [Polynomial.eval_pow, ← frobeniusIterate_natCast, frobenius_frobenius, neg_add_cancel, frobeniusIterate_zero]
    refine ((hE n x _ (D.cg_lift ..)).right ((he.approx _ _).trans ((t.prod_le D.hκ (le_max_of_le_left ?_) le_sup_right m).trans hm.le))).dist
      (hQ _ _ (D.cg_lift ..))
    rw [lift, B.norm_sharp, norm_frobeniusIterate]; gcongr; exact le_max_of_le_left hx
  case E_diff =>
    obtain ⟨c, rfl⟩ := sharp_surj B c
    rw [B.norm_sharp] at c1 c2
    have h5 : ‖(p : C)‖ ≤ ‖ξ‖ ^ (4 / 5 : ℝ) := by
      rw [n1, ← t.norm, ← Real.rpow_natCast_mul n0.le, ← Real.rpow_natCast, Nat.cast_pred (by omega)]
      exact Real.rpow_le_rpow_of_exponent_ge n0 (t.ξ 1).lt.le (by have : (7 : ℝ) ≤ (p ^ f : ℕ) := mod_cast hq; linarith)
    refine ⟨c, ?_, c2, fun x => ?_⟩
    · rw [one_div, Real.rpow_inv_le_iff_of_pos (norm_nonneg _) (norm_nonneg _) (by norm_num), Real.rpow_ofNat]
      exact n2.trans (c1.trans (pow_le_pow_of_le_one (norm_nonneg _) c2 (by omega)))
    · have h1 := D.cg_lift 0 0 x
      have h2 := hE 0 x _ h1
      simp only [Nat.cast_zero, neg_zero, frobeniusIterate_zero] at h1 h2
      exact (((h2.sub .one).sub ((SharpCongruentModP.self c2).mul h1)).le_iff (le_max_of_le_left h5)).2
        ((c3 _).trans (max_le_max h5 (by rw [lift, B.norm_sharp, frobeniusIterate_zero]; exact le_rfl)))
  case Log_ξ =>
    intro n
    change TwoSidedLogarithm f B n n ξ = 0
    induction n with
    | succ n ih => simp [twoSidedLogarithm_succ, ih]
    | zero =>
      refine tendsto_nhds_unique (tendsto_hondaLog_twoSidedLogarithm hf Ξ.lt (fun k => (t.ξ k).lt) (by simpa using hξ)) (tendsto_const_nhds.congr fun k => ?_)
      induction k with
      | zero => simp [t.zero]
      | succ k ih => rwa [pow_succ, mul_assoc, ← M.hondaLog_p_smul, t.succ]
  case weil =>
    intro a x n hx
    have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
    obtain ⟨y, hy⟩ := exists_roots B (u := fun n => e (a • t.ξ n)) fun n => by
      rw [← e.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul 𝔬, smul_smul, t.p_smul]
    have h1 : E (a • Ξ) = y := tilt_ext (fun n => hE n _ (a • t.ξ n) (by
      simpa only [add_zero] using SharpCongruentModP.law (D.cg_type (j := 0) (by simp)) a (x := Ξ) (y := 0) (v := 0) (hξ n) (by simpa using SharpCongruentModP.zero)))
      fun n => by rw [← hy]; exact .self (by rw [← B.norm_sharp, hy]; exact he.le_one _)
    have h2 {c : C} (hc : B.ς c = c) (n : ℕ) (y : B.T) (h : B.sharp (frobeniusZPow p (-n) y) = c) : B.tm n y = c := by
      induction n generalizing y with
      | zero => exact h
      | succ n ih => rw [teichmuller_succ_eq_frobenius_inv, ih _ (by simpa [add_comm] using h), hc]
    rw [h1]
    refine (h2 (B.ς_ζ _ n ?_) n y (hy n)).trans (hw a x n hx)
    rw [← e.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul 𝔬, smul_smul, (t.smul_eq_zero _ n).2 (by simp), e.map_zero_eq_one]
end Dat
end ArtinSoluble.P.Honda
