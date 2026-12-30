import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.WeilPairingDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeilPairingArtinHasse
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Cover
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Action
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] (𝔈 : Curve p) {ι : Type} [Fintype ι] [DecidableEq ι] {ω : Q2 p} {o : ι}
  {γ : ι → Matrix ι ι (Q2 p)} {t : ℝ}

open P.Phase (norm_add_le_of_le_ultrametric₄ norm_sub_le_of_le_ultrametric₂ nle nmul nmul' norm_sub_le_trans_ultrametric₂ norm_mul_sub_mul_le neq pR0)

namespace BoundaryWeilPairing

theorem prod_unit (s : Finset ι) {f : ι → ℂ_[p]} (h : ∀ i, ‖f i - 1‖ < 1) :
    ‖∏ i ∈ s, f i - 1‖ < 1 ∧ P.padicLogarithm (∏ i ∈ s, f i) = ∑ i ∈ s, P.padicLogarithm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [MultiplicativeGroup.padicLog_eq_tail_mul]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, MultiplicativeGroup.padicLog_mul_of_norm_sub_one_lt (h i) ih.1, ih.2]
    exact ⟨by simpa only [mul_one] using
      (norm_mul_sub_mul_le (Tower₄.ArtinHasse₂.unit_norm (h i)).le norm_one.le (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt (h i) ih.1), rfl⟩

def Lead (t : ℝ) (a b : ℂ_[p]) : Prop := ‖a - 1 - b‖ ≤ max (p : ℝ)⁻¹ (t ^ 2) ∧ ‖b‖ ≤ t

theorem Lead.le {a b : ℂ_[p]} (h : Lead t a b) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖a - 1‖ ≤ 1 ∧ ‖a - 1‖ ^ 2 ≤ max (p : ℝ)⁻¹ (t ^ 2) := by
  have i := inv_lt_one_of_one_lt₀ (Std.p1 (p := p))
  have n := norm_nonneg (a - 1)
  rcases le_max_iff.1 (nle (h.1.trans (max_le_max le_rfl (by nlinarith))) (le_max_of_le_right h.2)) with e | e
  exacts [⟨e.trans i.le, le_max_of_le_left (by nlinarith)⟩, ⟨e.trans h1, le_max_of_le_right (by gcongr)⟩]

theorem Lead.prod (h0 : 0 ≤ t) (h1 : t ≤ 1) (s : Finset ι) {a b : ι → ℂ_[p]} (h : ∀ i, Lead t (a i) (b i)) :
    Lead t (∏ i ∈ s, a i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simp [Lead, h0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    refine ⟨le_of_eq_of_le (congrArg _ (by ring)) (norm_add_le_of_le_ultrametric₄ (norm_add_le_of_le_ultrametric₄ (h i).1 ih.1) (b := (a i - 1) * (∏ i ∈ s, a i - 1)) ?_), norm_add_le_of_le_ultrametric₄ (h i).2 ih.2⟩
    rw [norm_mul]
    linarith [((h i).le h0 h1).2, (ih.le h0 h1).2, sq_nonneg (‖a i - 1‖ - ‖∏ i ∈ s, a i - 1‖)]

theorem Lead.pow {a b : ℂ_[p]} (h : Lead t a b) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Lead t (a ^ p) 0 := by
  obtain ⟨c, d⟩ := h.le h0 h1
  refine ⟨nle (b := (a - 1) ^ p) (le_max_of_le_left (le_of_eq_of_le (congrArg _ (by ring)) ((MultiplicativeGroup.frob_near c 1).trans Std.np.le))) ?_, by simpa⟩
  rw [norm_pow]
  exact (pow_le_pow_of_le_one (norm_nonneg _) c (Fact.out : p.Prime).two_le).trans d

def two (x y : 𝔈.X) : ℂ_[p] := 𝔈.D.T x () (ppow p 0) * 𝔈.D.T y () (ppow p 0) + 𝔈.D.T x () (ppow p (-1)) * 𝔈.D.T y () (ppow p 1)

theorem norm_TT (x y : 𝔈.X) (r s : ℤ) :
    ‖𝔈.D.T x () (ppow p r) * 𝔈.D.T y () (ppow p s)‖ = 𝔈.D.rad x ^ (p : ℝ) ^ r * 𝔈.D.rad y ^ (p : ℝ) ^ s := by
  rw [norm_mul]; simp only [Tower₄.T_eq, Tower₄.norm_sharp, P.Phase.norm_frobeniusIterate, Std.rad_unit]

theorem lead_E (h7 : 7 ≤ p) (h0 : 0 < t) (h1 : t < 1) {x y} (hx : 𝔈.D.rad x ≤ t ^ (p / (p + 1) : ℝ)) (hy : 𝔈.D.rad y ≤ t ^ (1 / (p + 1) : ℝ)) :
    Lead t (𝔈.E x y) (two 𝔈 x y) := by
  have p0 := pR0 (p := p)
  have p7 : (7 : ℝ) ≤ p := by exact_mod_cast h7
  have B (r : ℤ) (n : ℕ) (h : n * (p + 1 : ℝ) ≤ p ^ (r + 1) + p ^ (-r)) : ‖𝔈.D.T x () (ppow p r) * 𝔈.D.T y () (ppow p (-r))‖ ≤ t ^ n := by
    have : 0 ≤ 𝔈.D.rad x := norm_nonneg _
    have : 0 ≤ 𝔈.D.rad y := norm_nonneg _
    grw [norm_TT, hx, hy]
    rwa [← Real.rpow_mul h0.le, ← Real.rpow_mul h0.le, ← Real.rpow_add h0, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff_of_base_lt_one h0 h1,
      div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ (by positivity), one_mul, mul_comm (p : ℝ), ← zpow_add_one₀ p0.ne']
  have A r (hr : r ∈ ({0, -1} : Finset ℤ)) := (B r 1 (by simp at hr; rcases hr with rfl | rfl <;> simp [add_comm])).trans (pow_one t).le
  have := 𝔈.norm_E_sub_sum x y {0, -1} A (fun r hr => le_max_of_le_right (B r 2 (by
    push_cast
    have := zpow_pos p0 (r + 1)
    have := zpow_pos p0 (-r)
    rcases (by simp at hr; omega : 2 ≤ r + 1 ∨ 2 ≤ -r) with h | h <;>
      nlinarith [(zpow_two (p : ℝ)).ge.trans (zpow_le_zpow_right₀ (Std.p1 (p := p)).le h)]))) (le_max_left _ _) (le_max_right _ _)
  rw [Finset.sum_pair (by decide)] at this
  exact ⟨this, norm_add_le_of_le_ultrametric₄ (A 0 (by simp)) (A (-1) (by simp))⟩

end BoundaryWeilPairing

theorem norm_E_sub_le (x y : 𝔈.X) {B : ℝ} (h : ∀ r : ℤ, ‖𝔈.D.T x () (ppow p r) * 𝔈.D.T y () (ppow p (-r))‖ ≤ B) :
    ‖𝔈.E x y - 1 - ∑' r : ℤ, 𝔈.D.T x () (ppow p r) * 𝔈.D.T y () (ppow p (-r))‖ ≤ max (p : ℝ)⁻¹ (B ^ 2) := 𝔈.norm_E_sub_tsum x y h

theorem weil_mem (Γ : Matrix ι ι (Q2 p)) : weil 𝔈 Γ ∈ (𝔈.disc (ι ⊕ ι)).holIn (W2 p) := by
  have h i : (𝔈.disc (ι ⊕ ι)).IsMor 𝔈.D (W2 p) (· i) := fun _ => Disc.T_mem i
  unfold weil
  simp only [← Fintype.prod_prod_type']
  rw [← Finset.prod_fn]
  exact prod_mem fun ⟨i, j⟩ _ => (((𝔈.smul_mor (Γ i j)).comp (h (.inl i))).prod (h (.inr j))).comp_mem 𝔈.E_mem
theorem norm_weil_sub_one (Γ : Matrix ι ι (Q2 p)) (x) : ‖weil 𝔈 Γ x - 1‖ < 1 := (BoundaryWeilPairing.prod_unit _ fun _ => (BoundaryWeilPairing.prod_unit _ fun _ => 𝔈.E_unit _ _).1).1
theorem padicLog_weil_eq_sum (Γ : Matrix ι ι (Q2 p)) (x) : P.padicLogarithm (weil 𝔈 Γ x) =
    ∑ s, ∑ i, ∑ j, e2 s (Γ i j) * (𝔈.coord true s (x (.inl i)) * 𝔈.coord false s (x (.inr j))) := by
  rw [weil, (BoundaryWeilPairing.prod_unit _ fun _ => (BoundaryWeilPairing.prod_unit _ fun _ => 𝔈.E_unit _ _).1).2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(BoundaryWeilPairing.prod_unit _ fun _ => 𝔈.E_unit _ _).2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => (𝔈.padicLog_E_eq_sum_coord_mul_coord true _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
  simp only [Curve.coord, 𝔈.q_smul, Bool.not_true]; ring
theorem weil_pt (Γ : Matrix ι ι (Q2 p)) (k k' : ι → Q2 p) :
    weil 𝔈 Γ (Sum.elim (𝔈.pt true k) (𝔈.pt false k')) = psi 𝔈.toRoots (∑ i, ∑ j, Γ i j * (k i * k' j)) := by
  have h (f : ι → Q2 p) (s : Finset ι) : psi 𝔈.toRoots (∑ i ∈ s, f i) = ∏ i ∈ s, psi 𝔈.toRoots (f i) := by
    induction s using Finset.induction_on with
    | empty => exact psi_eq_one (by simp)
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, psi_add, ih]
  simp only [h]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, Curve.pt]
  rw [← 𝔈.E_smul, smul_smul, smul_smul, 𝔈.E_ξ]; congr 1; ring

theorem isRad_radii (h0 : 0 < t) (h1 : t < 1) : IsRad (radii p ι t) := by
  have := pR0 (p := p)
  constructor <;> rintro (i | i)
  exacts [Real.rpow_pos_of_pos h0 _, Real.rpow_pos_of_pos h0 _, Real.rpow_lt_one h0.le h1 (by positivity), Real.rpow_lt_one h0.le h1 (by positivity)]

theorem IsThin.norm_weilPairing_sub_dominant_terms_le (h : IsThin ω o γ) (h0 : 0 < t) (h1 : t < 1) {x} (hx : x ∈ box (𝔈.disc (ι ⊕ ι)) (radii p ι t))
    (l : ι) :
    let m (r : ℤ) := thin o (fun i => 𝔈.D.T (x (.inl i)) () (ppow p (-r))) (fun i => 𝔈.D.T (x (.inr i)) () (ppow p r)) l
    ‖WeilPairingCoordinate 𝔈 ω γ (.inl l) x - 1 - (m 0 + m 1)‖ ≤ max (p : ℝ)⁻¹ (t ^ 2) ∧
    ‖WeilPairingCoordinate 𝔈 ω γ (.inr l) x - 1 - unramifiedQuadraticInclusion ω * (m 0 - m 1)‖ ≤ max (p : ℝ)⁻¹ (t ^ 2) := by
  intro m
  have key (w : Q2 p) (hw : w ^ p ^ 2 = w) : ‖weil 𝔈 (w • γ l) x - 1 - (e2 true w * m 0 + e2 false w * m 1)‖ ≤ max (p : ℝ)⁻¹ (t ^ 2) := by
    have A (k : Q2 p) (hk : ‖k‖ ≤ 1) (i : ι × ι) := BoundaryWeilPairing.lead_E 𝔈 h.seven h0 h1 (x := k • x (.inl i.1)) (y := x (.inr i.2))
      ((𝔈.rad_smul _ _ hk).trans ((𝔈.rad_eq_T _).trans_le (hx (.inl _)))) ((𝔈.rad_eq_T _).trans_le (hx (.inr _)))
    have := BoundaryWeilPairing.Lead.prod h0.le h1.le Finset.univ (a := fun i : ι × ι => 𝔈.E ((w * γ l i.1 i.2) • x (.inl i.1)) (x (.inr i.2)))
      (b := fun i => if i ∈ ({(o, l), (l, o)} : Finset _) then BoundaryWeilPairing.two 𝔈 (w • x (.inl i.1)) (x (.inr i.2)) else 0) fun i => by
        split_ifs with hi <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        · rw [show γ l i.1 i.2 = 1 by rcases hi with rfl | rfl <;> simp [h.left, h.right], mul_one]; exact A _ (Std.digit_le hw) i
        have : ‖γ l i.1 i.2‖ ≤ (p : ℝ)⁻¹ := by
          obtain ⟨i, j⟩ := i
          by_cases a : i = o
          · rw [a, h.left, if_neg (by grind)]; simp
          by_cases b : j = o
          · rw [b, h.right, if_neg (by grind)]; simp
          exact h.small _ _ _ a b
        have e (n : ℕ) a b : 𝔈.E (n • a) b = 𝔈.E a b ^ n := AddChar.map_nsmul_eq_pow ⟨(𝔈.E · b), 𝔈.E_zero _, fun _ _ => 𝔈.E_add _ _ _⟩ n a
        rw [← mul_div_cancel₀ (w * _) (LF.p_ne p (Q2 p)), mul_smul, Nat.cast_smul_eq_nsmul, e]
        exact (A _ (by rw [norm_div, LF.norm_p p]; exact div_le_one_of_le₀ (nmul (Std.digit_le hw) this) (by positivity)) i).pow h0.le h1.le
    rw [Fintype.prod_prod_type, Finset.sum_ite_mem, Finset.univ_inter] at this
    refine le_of_eq_of_le (congrArg (‖weil 𝔈 (w • γ l) x - 1 - ·‖) ?_) this.1
    have a x := 𝔈.T_teich_ppow x hw true 0
    have b x := 𝔈.T_teich_ppow x hw false (-1)
    rw [show (rot true + 2 * 0 : ℤ) = 0 by simp] at a
    rw [show (rot false + 2 * -1 : ℤ) = -1 by simp] at b
    by_cases e : l = o <;> simp [m, thin, BoundaryWeilPairing.two, a, b, e] <;> ring
  have wp : ω ^ p = -ω := by rw [← pow_sub_one_mul (Fact.out : p.Prime).ne_zero, h.pow]; ring
  have wq : ω ^ p ^ 2 = ω := by rw [sq, pow_mul, wp, ((Fact.out : p.Prime).odd_of_ne_two (by have := h.seven; omega)).neg_pow, wp, neg_neg]
  refine ⟨by simpa [WeilPairingCoordinate] using key 1 (one_pow _), ?_⟩
  have := key ω wq
  rwa [show e2 true ω * m 0 + e2 false ω * m 1 = unramifiedQuadraticInclusion ω * (m 0 - m 1) by simp [e2_teich _ wq, ← map_pow, wp]; ring] at this

variable (p) in
def cyc (m : ℕ) : ℝ := (p : ℝ)⁻¹ ^ (p / (p - 1) / p ^ (2 * m) : ℝ)

theorem cyc_pos (m : ℕ) : 0 < cyc p m := Real.rpow_pos_of_pos (inv_pos.2 pR0) _
theorem cyc_lt (m : ℕ) : cyc p m < 1 := Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ Std.p1)
  (div_pos (div_pos pR0 (sub_pos.2 Std.p1)) (pow_pos pR0 _))

theorem BoundaryWeilPairing.radius (s : Bool) (m : ℕ) (e : ℝ) :
    (cyc p m ^ e) ^ ((bif s then (p : ℝ) else 1) / (p + 1) : ℝ) = 𝔈.D.rad (𝔈.ξ s) ^ (e * ((p : ℝ) ^ m)⁻¹ ^ 2) := by
  have p0 := pR0 (p := p)
  have p1 := sub_pos.2 (Std.p1 (p := p))
  rw [cyc, ← Std.np, ← Std.r₁_rpow, 𝔈.rad_ξ_eq, ← Real.rpow_natCast (Std.r₁ p)]
  simp only [← Real.rpow_mul (Std.r₁_pos (p := p)).le]
  congr 1
  cases s <;> simp <;> field_simp <;> ring

theorem BoundaryWeilPairing.rad_le_iff (s : Bool) {a b : ℝ} : 𝔈.D.rad (𝔈.ξ s) ^ a ≤ 𝔈.D.rad (𝔈.ξ s) ^ b ↔ b ≤ a :=
  Real.rpow_le_rpow_left_iff_of_base_lt_one (𝔈.rad_ξ_eq s ▸ pow_pos Std.r₁_pos _) (𝔈.D.rad_lt _)

theorem norm_e_sub_one {m : ℕ} (hm : 1 ≤ m) {a : ℚ_[p]} (ha : ‖a‖ = 1) :
    ‖(((𝔈.e (.ofAdd (a / (p : ℚ_[p]) ^ (2 * m))) : PadicAlgCl p) : ℂ_[p])) - 1‖ = cyc p m := by
  have p0 := pR0 (p := p)
  have p1 := sub_pos.2 (Std.p1 (p := p))
  obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 1 := ⟨2 * m - 1, by omega⟩
  have (l : ℕ) : 𝔈.e (.ofAdd (a / (p : ℚ_[p]) ^ (n + 1))) ^ l = 1 ↔ p ^ (n + 1) ∣ l := by
    rw [← map_pow, ← ofAdd_nsmul, 𝔈.ker, nsmul_eq_mul, norm_mul, norm_div, ha, mul_one_div, Padic.norm_p_pow, div_le_one (by positivity)]
    exact_mod_cast Padic.norm_int_le_pow_iff_dvd (p := p) l (n + 1)
  rw [cyc, hn, ← Std.norm_root_sub_one (IsPrimitiveRoot.coe_units_iff.2 ⟨(this _).2 dvd_rfl, fun l => (this l).1⟩),
    ← Real.rpow_natCast_mul (norm_nonneg _), show ((p ^ n * (p - 1) : ℕ) * _ : ℝ) = 1 by
      push_cast [Nat.cast_sub (Fact.out : p.Prime).one_le]; field_simp; ring, Real.rpow_one, ← norm_algebraMap' (𝕜 := PadicAlgCl p) ℂ_[p], map_sub]
  rfl

theorem pt_mem_box_iff (m : ℕ) {e : ℝ} (h0 : 1 / 2 ≤ e) (h1 : e ≤ 1) (k k' : ι → Q2 p) :
    Sum.elim (𝔈.pt true k) (𝔈.pt false k') ∈ box (𝔈.disc (ι ⊕ ι)) (radii p ι (cyc p m ^ e)) ↔
      (∀ i, ‖k i‖ ≤ p ^ m) ∧ ∀ i, ‖k' i‖ ≤ p ^ m := by
  have p0 := pR0 (p := p)
  have key s (k : Q2 p) : ‖𝔈.D.T (k • 𝔈.ξ s) () 1‖ ≤ (cyc p m ^ e) ^ ((bif s then (p : ℝ) else 1) / (p + 1) : ℝ) ↔ ‖k‖ ≤ p ^ m := by
    rw [← 𝔈.rad_eq_T, BoundaryWeilPairing.radius 𝔈]
    rcases eq_or_ne k 0 with rfl | k0
    · rw [zero_smul, 𝔈.rad_origin]; exact iff_of_true (Real.rpow_nonneg (norm_nonneg _) _) (by simp)
    have := norm_pos_iff.2 k0
    rw [𝔈.rad_smul_rpow k0, BoundaryWeilPairing.rad_le_iff]
    refine ⟨fun h => le_of_not_gt fun g => ?_, fun h => (mul_le_of_le_one_left (sq_nonneg _) h1).trans (by gcongr)⟩
    obtain ⟨n, hn⟩ := Q2.exists_norm k0
    rw [hn, ← zpow_natCast, zpow_lt_zpow_iff_right₀ Std.p1] at g
    have : 2 * (p : ℝ) ^ m ≤ ‖k‖ := le_trans (b := (p : ℝ) ^ (m + 1)) (by rw [pow_succ']; gcongr; exact_mod_cast (Fact.out : p.Prime).two_le)
      (by rw [hn, ← zpow_natCast]; exact zpow_le_zpow_right₀ Std.p1.le g)
    have : ‖k‖⁻¹ ^ 2 ≤ (2 * (p : ℝ) ^ m)⁻¹ ^ 2 := by gcongr
    rw [mul_inv, mul_pow] at this
    nlinarith [show 0 < ((p : ℝ) ^ m)⁻¹ ^ 2 by positivity]
  exact Sum.forall.trans (and_congr (forall_congr' fun _ => key true _) (forall_congr' fun _ => key false _))

theorem IsThin.norm_coord (h : IsThin ω o γ) {m : ℕ} (hm : 1 ≤ m) {T : ℂ_[p]} (hT : ‖T‖ = cyc p m) {x}
    (hx : x ∈ box (𝔈.disc (ι ⊕ ι)) (radii p ι (cyc p m ^ (2 / 3 : ℝ))))
    (hW : ∀ i, ‖WeilPairingCoordinate 𝔈 ω γ i x - centre o T i‖ < ‖T‖) :
    (‖𝔈.coord true false (x (.inl o))‖ = p ^ m ∧ ∀ i, ‖𝔈.coord true false (x (.inl i))‖ ≤ p ^ (m + 1)) ∧
    (‖𝔈.coord false true (x (.inr o))‖ = p ^ m ∧ ∀ i, ‖𝔈.coord false true (x (.inr i))‖ ≤ p ^ (m + 1)) := by
  have p0 := pR0 (p := p)
  have p7 : (7 : ℝ) ≤ p := by exact_mod_cast h.seven
  have c0 := cyc_pos (p := p) m
  have c1 := cyc_lt (p := p) m
  have N s y (n : ℕ) := 𝔈.norm_coord_not y s (zpow_ne_zero (-n) (LF.p_ne p (Q2 p)))
  simp only [𝔈.rad_smul_rpow (zpow_ne_zero _ (LF.p_ne p (Q2 p))), Std.norm_p_zpow, neg_neg, zpow_natCast] at N
  have LE s y (h : ‖𝔈.D.T y () 1‖ ≤ _) := (N s y (m + 1)).1 ((𝔈.rad_eq_T y).trans_le (le_trans h ((BoundaryWeilPairing.radius 𝔈 s m (2 / 3)).trans_le (by
    rw [BoundaryWeilPairing.rad_le_iff, pow_succ' (p : ℝ), mul_inv, mul_pow]; gcongr; exact (show _ ≤ (7 : ℝ)⁻¹ ^ 2 by gcongr).trans (by norm_num)))))
  have EQ s y (h : ‖𝔈.D.T y () 1‖ = _) := (N s y m).2 ((𝔈.rad_eq_T y).trans (Eq.trans h ((BoundaryWeilPairing.radius 𝔈 s m 1).trans (by rw [one_mul]))))
  have small : max (p : ℝ)⁻¹ ((cyc p m ^ (2 / 3 : ℝ)) ^ 2) < ‖T‖ := by
    rw [hT, ← Real.rpow_mul_natCast c0.le]
    refine max_lt (Real.self_lt_rpow_of_lt_one (inv_pos.2 p0) (inv_lt_one_of_one_lt₀ Std.p1) ?_) (Real.rpow_lt_self_of_lt_one c0 c1 (by norm_num))
    rw [div_lt_one (by positivity), div_lt_iff₀ (by linarith)]
    nlinarith [le_self_pow₀ (Std.p1 (p := p)).le (n := 2 * m) (by omega)]
  obtain ⟨a, b⟩ := h.norm_weilPairing_sub_dominant_terms_le 𝔈 (Real.rpow_pos_of_pos c0 _) (Real.rpow_lt_one c0.le c1 (by norm_num)) hx o
  have w1 : ‖ω‖ = 1 := (pow_eq_one_iff_of_nonneg (n := p - 1) (norm_nonneg _) (by have := h.seven; omega)).1 (by rw [← norm_pow, h.pow, norm_neg, norm_one])
  have a := Ser.sub_lt' (hW (.inl o)) (a.trans_lt small)
  have b := Ser.sub_lt' (hW (.inr o)) (b.trans_lt small)
  rw [centre, if_pos rfl, ← sub_sub, sub_sub_sub_cancel_left] at a
  rw [centre, if_neg (by simp), sub_sub_cancel, norm_mul, LF.norm_emb, w1, one_mul] at b
  have half {u v : ℂ_[p]} (a : ‖u + v - T‖ < ‖T‖) (b : ‖u - v‖ < ‖T‖) : ‖u‖ = cyc p m := by
    have two : ‖((2 : ℕ) : ℂ_[p])‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff, Nat.coprime_primes Fact.out Nat.prime_two]
      have := h.seven; omega
    rw [← hT, ← neq (a := (2 : ℕ) * u) (b := T) (lt_of_eq_of_lt (congrArg _ (by push_cast; ring)) (Ser.add_lt' a b)), norm_mul, two, one_mul]
  have A := half a b
  rw [add_comm] at a
  have B := half a (by rwa [norm_sub_rev])
  simp only [thin, if_true, BoundaryWeilPairing.norm_TT] at A B
  have (a b : ℝ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (A : a * b = cyc p m) (B : a ^ (p : ℝ)⁻¹ * b ^ p = cyc p m) :
      a = (cyc p m ^ (1 : ℝ)) ^ (p / (p + 1) : ℝ) ∧ b = (cyc p m ^ (1 : ℝ)) ^ (1 / (p + 1) : ℝ) := by
    obtain ⟨a, rfl⟩ : ∃ u, Real.exp u = a := ⟨_, Real.exp_log (pos_of_mul_pos_left (A ▸ c0) b0)⟩
    obtain ⟨b, rfl⟩ : ∃ u, Real.exp u = b := ⟨_, Real.exp_log (pos_of_mul_pos_right (A ▸ c0) a0)⟩
    simp only [← A, ← Real.exp_add, ← Real.exp_mul, ← Real.exp_nat_mul, Real.exp_eq_exp] at B ⊢
    obtain rfl : a = p * b := mul_left_cancel₀ (a := (p : ℝ) - 1) (by linarith) (by field_simp at B; linarith)
    constructor <;> field_simp
  obtain ⟨A, B⟩ := this ‖𝔈.D.T (x (.inl o)) () 1‖ ‖𝔈.D.T (x (.inr o)) () 1‖ (norm_nonneg _) (norm_nonneg _)
    (by simpa [𝔈.rad_eq_T] using A) (by simpa [𝔈.rad_eq_T] using B)
  exact ⟨⟨EQ true _ A, fun i => LE true _ (hx (.inl i))⟩, EQ false _ B, fun i => LE false _ (hx (.inr i))⟩

end ArtinSoluble.L.Vec
