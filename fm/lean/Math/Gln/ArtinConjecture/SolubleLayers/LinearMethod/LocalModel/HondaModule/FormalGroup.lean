import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadratic
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.Curve
noncomputable section
namespace ArtinSoluble.L.Loc.Std
open Filter Topology Function C.Rec C.Rec.Tower₄
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (Mixed exists_lim_pow q_ne IntegralType lg)
variable {p : ℕ} [hp : Fact p.Prime] {x y : TiltCp p}

theorem np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := LF.norm_p p _
theorem p1 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
theorem q1_pos : 0 < p ^ 2 - 1 := by have := (mixed p).four_le; omega
theorem q1_succ : p ^ 2 - 1 + 1 = p ^ 2 := by have := (mixed p).four_le; omega

def zq : Z2 p →+* Q2 p := (Z2 p).subtype.codRestrict (Q2 p) fun a => a.2.1
theorem norm_zq_le_one (a : Z2 p) : ‖zq a‖ ≤ 1 := a.2.2
theorem zq_injective : Injective (zq (p := p)) := fun _ _ h => Subtype.ext (congrArg Subtype.val h :)
theorem exists_zq_eq_of_norm_le_one {k : Q2 p} (h : ‖k‖ ≤ 1) : ∃ a, zq a = k := ⟨⟨k.1, k.2, h⟩, rfl⟩

theorem digit_le {t : Q2 p} (h : t ^ p ^ 2 = t) : ‖t‖ ≤ 1 := LF.norm_le_of_pow_eq (by have := (mixed p).four_le; omega) h

theorem e2_near (s : Bool) {k : Q2 p} (h : ‖k‖ ≤ 1) : ‖e2 s k - unramifiedQuadraticInclusion k ^ p ^ rot s‖ ≤ ‖(p : ℂ_[p])‖ := by
  obtain ⟨t, ht, e⟩ := Q2.exists_digit h
  refine norm_sub_le_trans_ultrametric₂ (b := e2 s t) (by rwa [← map_sub, LF.norm_emb, np]) ?_
  rw [e2_teich s ht]
  refine (norm_pow_sub_pow_le₂ (by rw [LF.norm_emb]; exact digit_le ht) (by rwa [LF.norm_emb]) _).trans ?_
  rwa [← map_sub, LF.norm_emb, np, norm_sub_rev]

variable (p) in
def U2 : Unif p (Q2 p) where
  π := p
  ne := LF.p_ne p _
  lt := LF.norm_p_lt p _
  max a h := by
    by_cases h0 : a = 0
    · rw [h0, norm_zero]; exact norm_nonneg _
    obtain ⟨n, hn⟩ := Q2.exists_norm h0
    rw [hn, zpow_lt_one_iff_right₀ p1] at h
    rw [hn, LF.norm_p p, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ p1.le (by omega)
  f := 2
  norm_pow := by rw [finrank_unramifiedQuadratic, LF.norm_p p, ← mul_pow, inv_mul_cancel₀ pR0.ne', one_pow]
  d τ := rot (invFun e2 τ)
  residue σ τ a h := by
    obtain ⟨s, rfl⟩ := e2_bijective.2 σ
    obtain ⟨t, rfl⟩ := e2_bijective.2 τ
    simp only [leftInverse_invFun e2_bijective.1 _]
    have key (s t) := (norm_pow_sub_pow_le₂ (by rwa [LF.norm_emb]) (npow (by rwa [LF.norm_emb]) _) (p ^ rot t)).trans (e2_near s h)
    exact (norm_sub_le_trans_ultrametric₂ (key s t) (by rw [norm_sub_rev, pow_right_comm]; exact key t s)).trans_lt (mixed p).lt

@[simp] theorem U2_d (s) : (U2 p).d (e2 s) = rot s := congrArg rot (leftInverse_invFun e2_bijective.1 _)
@[simp] theorem U2_f : (U2 p).f = 2 := rfl

variable (p) in
theorem exists_res : ∃ r : Z2 p →+* TiltCp p, ∀ a s (i : ℤ), CongruentModP (frobeniusZPow p (rot s + 2 * i) (r a)) (e2 s (zq a)) ∧
    sharp (frobeniusZPow p (rot s + 2 * i) (r a)) ∈ W2 p ∧ (a ^ p ^ 2 = a → sharp (frobeniusZPow p (rot s + 2 * i) (r a)) = e2 s (zq a)) := by
  have (a : Z2 p) : ∃ ω : TiltCp p, ∀ s (i : ℤ), CongruentModP (frobeniusZPow p (rot s + 2 * i) ω) (e2 s (zq a)) ∧
      sharp (frobeniusZPow p (rot s + 2 * i) ω) ∈ W2 p ∧ (a ^ p ^ 2 = a → sharp (frobeniusZPow p (rot s + 2 * i) ω) = e2 s (zq a)) := by
    obtain ⟨t, ht, e⟩ := Q2.exists_digit (norm_zq_le_one a)
    obtain ⟨ω, h, k⟩ := exists_omega (U2 p) ht
    refine ⟨ω, fun s i => ?_⟩
    have k : sharp (frobeniusZPow p (rot s + 2 * i) ω) = e2 s t := by simpa using k (e2 s) i
    refine ⟨⟨norm_frobenius_le_one (norm_le_one_of_mem_algClosurePrimeField h) _, by rwa [k, ← map_sub, LF.norm_emb, np, norm_sub_rev]⟩, ?_, fun ha => ?_⟩
    · rw [k, e2_teich s ht]; exact pow_mem (show unramifiedQuadraticInclusion t ∈ W2 p from ⟨t.1, ⟨t.2, digit_le ht⟩, rfl⟩) _
    · rw [k, (LF.existsUnique_digit (U2 p) (norm_zq_le_one a)).unique (y₂ := zq a) ⟨ht, e.trans_lt (inv_lt_one_of_one_lt₀ p1)⟩
        ⟨by rw [U2_f, ← map_pow, ha], by simp⟩]
  choose r hr using this
  have ext {a ω} (h : ∀ s (i : ℤ), CongruentModP (frobeniusZPow p (rot s + 2 * i) ω) (e2 s (zq a))) : r a = ω := by
    have (n : ℕ) : ∃ u, CongruentModP (frobeniusZPow p (-n) (r a)) u ∧ CongruentModP (frobeniusZPow p (-n) ω) u := by
      obtain ⟨i, e | e⟩ := Int.even_or_odd' (-n)
      · rw [show (-n : ℤ) = rot true + 2 * i by simp [e]]; exact ⟨_, (hr _ _ _).1, h _ _⟩
      · rw [show (-n : ℤ) = rot false + 2 * i by simp [e, add_comm]]; exact ⟨_, (hr _ _ _).1, h _ _⟩
    choose u h k using this
    exact tilt_ext h k
  exact ⟨⟨⟨⟨r, ext fun _ _ => by simpa using CongruentModP.one⟩, fun a b => ext fun s i => by
    simpa only [map_mul] using (hr a s i).1.mul (hr b s i).1⟩, ext fun _ _ => by simpa using CongruentModP.zero,
    fun a b => ext fun s i => by simpa only [map_add] using (hr a s i).1.add (hr b s i).1⟩, hr⟩

def red : Z2 p →+* TiltCp p := (exists_res p).choose

theorem red_spec (a : Z2 p) (s) (i : ℤ) : CongruentModP (frobeniusZPow p (rot s + 2 * i) (red a)) (e2 s (zq a)) ∧
    sharp (frobeniusZPow p (rot s + 2 * i) (red a)) ∈ W2 p ∧ (a ^ p ^ 2 = a → sharp (frobeniusZPow p (rot s + 2 * i) (red a)) = e2 s (zq a)) :=
  (exists_res p).choose_spec a s i

theorem exists_rot (l : ℤ) : ∃ s i, l = rot s + 2 * i := by
  obtain ⟨i, e | e⟩ := Int.even_or_odd' l
  exacts [⟨true, i, by simp [e]⟩, ⟨false, i, by simp [e, add_comm]⟩]

variable (p) in
theorem base : P.Honda.Base p (Z2 p) 2 := by
  refine ⟨le_rfl, Nat.cast_ne_zero.2 hp.1.ne_zero, fun a => ?_⟩
  obtain ⟨t, ht, e⟩ := Q2.exists_digit (norm_zq_le_one a)
  obtain ⟨b, hb⟩ := exists_zq_eq_of_norm_le_one (k := (zq a ^ p ^ 2 - zq a) / (p : Q2 p)) (by
    rw [norm_div, LF.norm_p p]
    exact div_le_one_of_le₀ (norm_sub_le_trans_ultrametric₂ ((norm_pow_sub_pow_le₂ (norm_zq_le_one a) (digit_le ht) _).trans e) (by rwa [ht, norm_sub_rev])) (by positivity))
  exact ⟨b, zq_injective (by rw [map_mul, hb, map_natCast, mul_div_cancel₀ _ (LF.p_ne p _), map_sub, map_pow])⟩

variable (p) in
def TiltEvaluation : IntegralType p 2 (Z2 p) (TiltCp p) := ⟨base p, red, fun a => by simpa using (red_spec a true 0).1.1⟩
variable (p) in
def PadicComplexEvaluation (s : Bool) : IntegralType p 2 (Z2 p) ℂ_[p] := ⟨base p, (e2 (p := p) s).toRingHom.comp zq, fun a => (LF.norm_emb (e2 (p := p) s) _).trans_le (norm_zq_le_one a)⟩

variable (p) in
abbrev Pt : Type := (TiltEvaluation p).Pt

theorem cg_law {s} {i : ℤ} (a : Z2 p) {x y : Pt p} {u v : (PadicComplexEvaluation p s).Pt} (h : CongruentModP (frobeniusZPow p (rot s + 2 * i) x.c) u.c)
    (k : CongruentModP (frobeniusZPow p (rot s + 2 * i) y.c) v.c) : CongruentModP (frobeniusZPow p (rot s + 2 * i) (a • x + y).c) (a • u + v).c := by
  have key U : CongruentModP (frobeniusZPow p (rot s + 2 * i) ((TiltEvaluation p).ev ![x.c, y.c] U)) ((PadicComplexEvaluation p s).ev ![u.c, v.c] U) := by
    induction U using MvPolynomial.induction_on with
    | C r => simp only [MvPolynomial.eval₂Hom_C]; exact (red_spec r s i).1
    | add U V a b => simpa only [map_add] using a.add b
    | mul_X U i a => simp only [map_mul]; exact a.mul (by fin_cases i <;> simpa)
  have h0 := (mixed p).pos
  obtain ⟨n, h1, h2⟩ := ((((tendsto_iff_norm_sub_tendsto_zero.1 ((TiltEvaluation p).tendsto_law a x.lt y.lt)).rpow_const_nhds_zero
    (zpow_pos (pR0 (p := p)) (rot s + 2 * i))).eventually_le_const h0).and
    ((tendsto_iff_norm_sub_tendsto_zero.1 ((PadicComplexEvaluation p s).tendsto_law a u.lt v.lt)).eventually_le_const h0)).exists
  rw [IntegralType.Pt.c_op, IntegralType.Pt.c_op]
  exact ((key _).right h2).left (by rwa [norm_sub_rev, ← map_sub, norm_frobeniusIterate])

def HondaQuasiLog (y : TiltCp p) : ℂ_[p] := lam (U2 p) p (e2 true) y

theorem hasSum_hondaQuasiLog (h : ‖y‖ < 1) : HasSum (fun i : ℤ => (p : ℂ_[p]) ^ (-i) * sharp (frobeniusZPow p (2 * i) y)) (HondaQuasiLog y) :=
  (hasSum_lam (U2 p) (LF.p_ne p _) (LF.norm_p_lt p _) (e2 true) h).congr_fun fun i => by simp [term]

theorem Lg_frobenius_even (m : ℤ) (y : TiltCp p) : HondaQuasiLog (frobeniusZPow p (2 * m) y) = p ^ m * HondaQuasiLog y := by
  simpa [HondaQuasiLog] using lam_frobenius_mul (U2 p) (LF.p_ne p _) (e2 true) m y

theorem norm_Lg_sub_lg_le {u : ℂ_[p]} (hx : ‖x‖ < 1) (h : CongruentModP x u) : ‖HondaQuasiLog x - lg p 2 u‖ ≤ ‖(p : ℂ_[p])‖ := by
  have M := mixed p
  have hs : ‖sharp x‖ < 1 := by simpa
  refine norm_sub_le_trans_ultrametric₂ ?_ ((M.lipschitz_norm_hondaLog_sub_le hs (M.near_lt hs (norm_sub_rev _ u ▸ h.2)) h.2).trans h.2)
  refine Ser.hasSum_norm_le ((hasSum_hondaQuasiLog hx).nat_add_neg_add_one.sub (M.hasSum hs)) M.pos.le fun n => ?_
  rw [← map_pow, ← pow_mul, ← frobeniusIterate_natCast, zpow_neg, zpow_natCast, div_eq_inv_mul]
  push_cast
  rw [add_sub_cancel_left, neg_neg, zpow_add_one₀ M.ne, zpow_natCast]
  exact nmul' (nmul (npow M.lt.le _) le_rfl) (sharp_lt hx _).le

theorem norm_pow_mul_lg_sub_Lg_le {u : ℂ_[p]} (hx : ‖x‖ < 1) {n : ℕ} (h : CongruentModP (frobeniusZPow p (2 * -n) x) u) :
    ‖p ^ n * lg p 2 u - HondaQuasiLog x‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  rw [show HondaQuasiLog x = p ^ n * HondaQuasiLog (frobeniusZPow p (2 * -n) x) by rw [← zpow_natCast, ← Lg_frobenius_even]; simp, norm_sub_rev, ← mul_sub]
  exact nmul' (norm_pow _ _).le ((norm_Lg_sub_lg_le (norm_frobenius_lt_one hx _) h).trans (mixed p).lt.le)

theorem tendsto_hondaQuasiLog {u : ℕ → ℂ_[p]} (hx : ‖x‖ < 1) (h : ∀ n : ℕ, CongruentModP (frobeniusZPow p (2 * -n) x) (u n)) :
    Tendsto (fun n => p ^ n * lg p 2 (u n)) atTop (𝓝 (HondaQuasiLog x)) :=
  tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => norm_pow_mul_lg_sub_Lg_le hx (h n))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (mixed p).lt))

theorem Lg_smul_add₂ (s) (a : Z2 p) (x y : Pt p) :
    HondaQuasiLog (frobeniusZPow p (rot s) (a • x + y).c) = e2 s (zq a) * HondaQuasiLog (frobeniusZPow p (rot s) x.c) + HondaQuasiLog (frobeniusZPow p (rot s) y.c) := by
  let u (x : Pt p) (n : ℕ) : (PadicComplexEvaluation p s).Pt := ⟨_, sharp_lt x.lt (rot s + 2 * -n)⟩
  have hu x (n : ℕ) : CongruentModP (frobeniusZPow p (rot s + 2 * -n) x.c) (u x n).c := .self (norm_frobenius_lt_one x.lt _).le
  have T (x : Pt p) {v : ℕ → ℂ_[p]} (h : ∀ n : ℕ, CongruentModP (frobeniusZPow p (rot s + 2 * -n) x.c) (v n)) :=
    tendsto_hondaQuasiLog (u := v) (norm_frobenius_lt_one x.lt (rot s)) fun n => by rw [frobenius_frobenius, add_comm]; exact h n
  refine tendsto_nhds_unique (T _ fun n => cg_law a (hu x n) (hu y n)) ((((T x (hu x)).const_mul _).add (T y (hu y))).congr fun n => ?_)
  rw [IntegralType.Pt.c_op, (mixed p).hondaLog_law _ _ (u x n).lt (u y n).lt, show (PadicComplexEvaluation p s).τ a = e2 s (zq a) from rfl]; ring

def ql (s : Bool) : Pt p →+ ℂ_[p] := .mk' (fun x => HondaQuasiLog (frobeniusZPow p (rot s) x.c)) fun x y => by
  simpa only [one_smul, map_one, one_mul] using Lg_smul_add₂ s 1 x y

theorem quasiLog_eq_Lg (s) (x : Pt p) : ql s x = HondaQuasiLog (frobeniusZPow p (rot s) x.c) := rfl

theorem quasiLog_integral_smul (s) (a : Z2 p) (x : Pt p) : ql s (a • x) = e2 s (zq a) * ql s x := by
  simpa only [← quasiLog_eq_Lg, map_zero, add_zero] using Lg_smul_add₂ s a x 0

theorem c_p (x : Pt p) : (p • x).c = x.c ^ p ^ 2 := by
  simpa [sub_eq_zero, Nat.cast_smul_eq_nsmul] using x.c_p

theorem exists_lift {w : ℂ_[p]} (hw : ‖w‖ < 1) : ∃ x : TiltCp p, ‖x‖ < 1 ∧ CongruentModP x w ∧ HondaQuasiLog x = lg p 2 w := by
  have M := mixed p
  have (w : (PadicComplexEvaluation p true).Pt) : ∃ x : (PadicComplexEvaluation p true).Pt, (p : Z2 p) • x = w := by
    open Polynomial in
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ p ^ 2 + (C (p : ℂ_[p]) * X + C (-w.c))) (by
      have := M.four_le
      rw [degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
      · exact_mod_cast q_ne
      · exact degree_linear_le.trans_lt (by exact_mod_cast (by omega : 1 < p ^ 2)))
    have e : y ^ p ^ 2 = w.c - p * y := by simp at hy; linear_combination hy
    refine (M.exists_div w (y := y) ?_ (by rw [e]; ring)).imp fun _ h => h.1
    by_contra! h
    refine (le_self_pow₀ h (q_ne (p := p) (f := 2))).not_gt ?_
    rw [← norm_pow, e]
    exact Ser.sub_lt' (w.lt.trans_le h) (by rw [norm_mul]; exact mul_lt_of_lt_one_left (by linarith) M.lt)
  choose f hf using this
  let u (n : ℕ) := f^[n] ⟨w, hw⟩
  have hu n : (p : Z2 p) • u (n + 1) = u n := by simp only [u, iterate_succ_apply', hf]
  have h n : ‖(u (n + 1)).c ^ p ^ 2 - (u n).c‖ ≤ ‖(p : ℂ_[p])‖ := by rw [← hu n, norm_sub_rev]; exact IntegralType.Pt.c_p _
  choose t ht using fun n => exists_cg (u n).lt.le
  obtain ⟨x, -, hx⟩ := exists_lim_pow (u := fun n => frobeniusZPow p (2 * n : ℕ) (t n)) (e := fun n => p ^ (2 * n)) (norm_nonneg _) M.lt
    ((pow_right_strictMono₀ hp.1.one_lt).comp (strictMono_mul_left_of_pos two_pos)) fun n => by
      rw [← root_le]; simpa [mul_add, ← frobeniusIterate_natCast] using (((ht (n + 1)).pow (p ^ 2)).right (h n)).dist (ht n)
  have c (n : ℕ) : CongruentModP (frobeniusZPow p (2 * -n) x) (u n).c := (ht n).left (by simpa using (root_le _).2 (hx n))
  have c0 : CongruentModP x w := c 0
  have lt : ‖x‖ < 1 := by simpa using M.near_lt hw c0.2
  refine ⟨x, lt, c0, tendsto_nhds_unique (tendsto_hondaQuasiLog lt c) (tendsto_const_nhds.congr fun n => ?_)⟩
  induction n with
  | zero => simp [u]
  | succ n ih => rw [ih, ← hu n, M.hondaLog_p_smul]; ring

variable {ι κ X Y : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y} {ρ ε : ℝ} {s t : X → TiltCp p} {f : X → Y}

variable (D) in
def Hol2 (t : X → TiltCp p) : Prop := ∀ l, (fun x => sharp (frobeniusZPow p l (t x))) ∈ D.holIn (W2 p)

theorem isMor_iff_forall_holomorphic_coordinate : D.IsMor E (W2 p) f ↔ ∀ i, Hol2 D fun x => co E (f x) i := by
  refine ⟨fun h i l => by simpa only [T_eq] using h i (ppow p l), fun h i a => ?_⟩
  obtain ⟨m, n, rfl⟩ := exists_eq_nsmul_ppow_neg a
  simp only [AddChar.map_nsmul_eq_pow, T_eq]
  exact pow_mem (h i _) m

namespace Hol2
theorem hol (h : Hol2 D t) : Hol (Q2 p) D t := fun l => Disc.holIn_mono (unramifiedQuadratic_integers_le le_rfl) (h l)
theorem coord (i) : Hol2 D (co D · i) := isMor_iff_forall_holomorphic_coordinate.1 Disc.isMor_id i
theorem const (a : Z2 p) : Hol2 D fun _ => red a := fun l => by
  obtain ⟨s, i, rfl⟩ := exists_rot l
  exact Disc.const_mem (red_spec a s i).2.1
theorem frob (h : Hol2 D t) (l : ℤ) : Hol2 D fun x => frobeniusZPow p l (t x) := fun m => by simpa only [frobenius_frobenius] using h _
theorem mul (h : Hol2 D s) (k : Hol2 D t) : Hol2 D fun x => s x * t x := fun l => by simp only [map_mul]; exact mul_mem (h l) (k l)

theorem of_cg (h : ∀ l, ∀ ρ < 1, ∃ g ∈ D.holIn (W2 p), ∀ x, D.rad x ≤ ρ → CongruentModP (frobeniusZPow p l (t x)) (g x)) : Hol2 D t :=
  fun l => Disc.Approx.mem fun ρ hρ ε hε => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (mixed p).lt
    obtain ⟨g, hg, e⟩ := h (l - n) ρ hρ
    exact ⟨g ^ p ^ n, pow_mem hg _, fun x hx => (e x hx).root.trans hn.le⟩

theorem add (h : Hol2 D s) (k : Hol2 D t) : Hol2 D fun x => s x + t x := of_cg fun l _ _ =>
  ⟨_, add_mem (h l) (k l), fun x _ => by rw [map_add]; exact (CongruentModP.self (norm_frobenius_le_one (h.hol.le x) l)).add (.self (norm_frobenius_le_one (k.hol.le x) l))⟩

theorem of_approx (h : ∀ ρ < 1, ∀ ε > 0, ∃ s, Hol2 D s ∧ ∀ x, D.rad x ≤ ρ → ‖t x - s x‖ ≤ ε) : Hol2 D t := of_cg fun l ρ hρ => by
  obtain ⟨δ, h0, hδ⟩ := exists_norm_frobenius_sub_le p l (mixed p).pos
  obtain ⟨s, hs, e⟩ := h ρ hρ δ h0
  exact ⟨_, hs l, fun x hx => (CongruentModP.self (norm_frobenius_le_one (hs.hol.le x) l)).left (hδ _ _ (e x hx))⟩

theorem law {u v : X → Pt p} (h : Hol2 D fun x => (u x).c) (k : Hol2 D fun x => (v x).c) (a : Z2 p) :
    Hol2 D fun x => (a • u x + v x).c := of_approx fun ρ hρ ε hε => by
  have key U : Hol2 D fun x => (TiltEvaluation p).ev ![(u x).c, (v x).c] U := by
    induction U using MvPolynomial.induction_on with
    | C r => simp only [MvPolynomial.eval₂Hom_C]; exact const r
    | add U V a b => simpa only [map_add] using a.add b
    | mul_X U i a => simp only [map_mul]; exact a.mul (by fin_cases i <;> simpa)
  obtain ⟨r, -, r1, hr⟩ := h.hol.bound (fun x => (u x).lt) hρ
  obtain ⟨r', -, r1', hr'⟩ := k.hol.bound (fun x => (v x).lt) hρ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (max_lt r1 r1')
  refine ⟨_, key (P.Honda.pol p 2 a n), fun x hx => ?_⟩
  rw [IntegralType.Pt.c_op]
  have := le_max_of_le_left (c := r') (hr x hx)
  exact (((TiltEvaluation p).law_spec a (max_lt r1 r1') this (le_max_of_le_right (hr' x hx))).2 n).trans
    ((pow_le_pow_of_le_one ((norm_nonneg _).trans this) (max_lt r1 r1').le (by omega)).trans hn.le)

end Hol2
end ArtinSoluble.L.Loc.Std
