import WitnessedDifference.DecoderMinimax
import WitnessedDifference.ConstructiveRationalHost
import WitnessedDifference.LocalCalculus

/-! Source transport for C21/C22/C37. Reuse the integer finite-fiber theorem;
the missing rational representation and integer rounding are explicit. -/
namespace LggrMinimaxRecovery
open Lean.Grind Std WitnessedDifference FiniteHermitianization
open ConstructiveOrderedField LocalCalculus
open Preorder OrderedAdd
attribute [local instance] Semiring.natCast Ring.intCast

theorem ofInt_mul (a b : Int) : Q.ofInt (a*b) = Q.ofInt a*Q.ofInt b := by
  rfl

theorem ofInt_le (a b : Int) : Q.ofInt a ≤ Q.ofInt b ↔ a ≤ b := by
  change a*1 ≤ b*1 ↔ a ≤ b
  simp only [Int.mul_one]

theorem ofInt_lt (a b : Int) : Q.ofInt a < Q.ofInt b ↔ a < b := by
  change a*1 < b*1 ↔ a < b
  simp only [Int.mul_one]

/-- Every constructed rational has a positive integer scale, by quotient
induction, without choosing representatives with Classical.choice. -/
theorem rational_scale (q : Q) :
    ∃ d : Int, 0 < d ∧ ∃ n : Int, q*Q.ofInt d = Q.ofInt n := by
  induction q using Quotient.ind
  rename_i a
  refine ⟨a.den,a.den_pos,a.num,?_⟩
  change Q.mk a * Q.ofInt a.den = Q.ofInt a.num
  raw_law

/-- One positive scale and one encoding function work for all listed rational
values. The function is constant on equal values and defaults to zero off the
list. This supplies the finite common-denominator coverage, not an admission. -/
theorem finite_common_scale (qs : List Q) :
    ∃ d : Int, 0 < d ∧ ∃ encode : Q → Int,
      ∀ q, q ∈ qs → q*Q.ofInt d = Q.ofInt (encode q) := by
  induction qs with
  | nil => exact ⟨1,by decide,fun _ => 0,fun _ h => nomatch h⟩
  | cons a qs ih =>
    obtain ⟨d,hd,n,ha⟩ := rational_scale a
    obtain ⟨k,hk,encode,hencode⟩ := ih
    refine ⟨d*k,Int.mul_pos hd hk,fun q => if q=a then n*k else encode q*d,?_⟩
    intro q hq
    by_cases he : q=a
    · simp only [he,if_true]
      rw [ofInt_mul,← Q.mul_assoc,ha,← ofInt_mul]
    · simp only [he,if_false]
      have hmem : q ∈ qs := (List.mem_cons.mp hq).resolve_left he
      calc
        q*Q.ofInt (d*k) = (q*Q.ofInt k)*Q.ofInt d := by
          rw [ofInt_mul]
          rat_ring
        _ = Q.ofInt (encode q)*Q.ofInt d := by rw [hencode q hmem]
        _ = Q.ofInt (encode q*d) := (ofInt_mul _ _).symm

open WitnessedDifference.ComponentReports (qabs)

theorem ofInt_sub (a b : Int) : Q.ofInt (a-b) = Q.ofInt a-Q.ofInt b := by
  rw [Int.sub_eq_add_neg,ConstructiveRationalHost.ofInt_add,
    ConstructiveRationalHost.ofInt_neg,Q.sub_eq_add_neg]

theorem mag_ofInt (n : Int) : mag (Q.ofInt n) = Q.ofInt (qabs n) := by
  by_cases hn : 0 ≤ n
  · have hq : (0:Q) ≤ Q.ofInt n := (ofInt_le 0 n).mpr hn
    rw [mag_of_nonneg hq]
    unfold qabs
    rw [if_neg (by omega)]
  · have hq : ¬ (0:Q) ≤ Q.ofInt n := fun h => hn ((ofInt_le 0 n).mp h)
    simp only [mag,hq,if_false]
    unfold qabs
    rw [if_pos (by omega),ConstructiveRationalHost.ofInt_neg]

def scaled (n d : Int) : Q := Q.ofInt n*(Q.ofInt d)⁻¹

theorem scale_pos {d : Int} (hd : 0 < d) : (0:Q) < (Q.ofInt d)⁻¹ :=
  inv_pos ((ofInt_lt 0 d).mpr hd)

theorem scaled_zero (d : Int) : scaled 0 d = 0 := Q.zero_mul _

theorem scaled_le {a b d : Int} (h : a ≤ b) (hd : 0 < d) :
    scaled a d ≤ scaled b d :=
  mul_le_right ((ofInt_le a b).mpr h) (Preorder.le_of_lt (scale_pos hd))

theorem scaled_add (a b d : Int) : scaled (a+b) d = scaled a d+scaled b d := by
  unfold scaled
  rw [ConstructiveRationalHost.ofInt_add,Q.add_mul]

theorem scaled_sub (a b d : Int) : scaled (a-b) d = scaled a d-scaled b d := by
  unfold scaled
  rw [ofInt_sub,Q.sub_mul]

theorem scaled_mag (n d : Int) (hd : 0 < d) :
    mag (scaled n d) = scaled (qabs n) d := by
  unfold scaled
  rw [mag_mul,mag_ofInt,mag_of_nonneg (Preorder.le_of_lt (scale_pos hd))]

theorem unscale {q : Q} {n d : Int} (hd : 0 < d)
    (h : q*Q.ofInt d = Q.ofInt n) : scaled n d = q := by
  unfold scaled
  rw [← h,Q.mul_assoc,Q.mul_inv_cancel _ (ne_of_gt ((ofInt_lt 0 d).mpr hd)),Q.mul_one]

theorem half_mono {a b : Q} (h : a ≤ b) : half a ≤ half b :=
  mul_le_right h (Preorder.le_of_lt (inv_pos (two_pos (R:=Q))))

theorem half_twice (q : Q) : half (q+q) = q := by
  change (q+q)/(1+1) = q
  rw [← quotient_add]
  exact half_add q

theorem half_nonneg {q : Q} (h : 0 ≤ q) : 0 ≤ half q := by
  have hh := half_mono h
  simpa only [half,Field.div_eq_mul_inv,Q.zero_mul] using hh

theorem midpoint_plus_radius (a b : Q) : half (a+b)+half (b-a) = b := by
  change (a+b)/(1+1)+(b-a)/(1+1)=b
  rw [quotient_add,show (a+b)+(b-a)=b+b by rat_ring]
  exact half_twice b

theorem midpoint_minus_radius (a b : Q) : half (a+b)-half (b-a) = a := by
  unfold half
  rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv,← Q.sub_mul]
  rw [show (a+b)-(b-a)=a+a by rat_ring]
  exact half_twice a

theorem interval_midpoint_bound (a b t : Q) (ha : a ≤ t) (hb : t ≤ b) :
    mag (t-half (a+b)) ≤ half (b-a) := by
  apply mag_le
  · apply (Q.le_iff_sub_nonneg _ _).mpr
    have h : half (b-a)-(t-half (a+b))=b-t := by
      calc
        _ = (half (a+b)+half (b-a))-t := by rat_ring
        _ = b-t := by rw [midpoint_plus_radius]
    rw [h]
    exact (Q.le_iff_sub_nonneg t b).mp hb
  · apply (Q.le_iff_sub_nonneg _ _).mpr
    have h : half (b-a)-(-(t-half (a+b)))=t-a := by
      calc
        _ = t-(half (a+b)-half (b-a)) := by rat_ring
        _ = t-a := by rw [midpoint_minus_radius]
    rw [h]
    exact (Q.le_iff_sub_nonneg a t).mp ha

theorem rational_pair_bound (a b c e : Q)
    (ha : mag (a-c) ≤ e) (hb : mag (b-c) ≤ e) : mag (b-a) ≤ e+e := by
  have h := mag_add (b-c) (c-a)
  rw [sub_add_sub_cancel,mag_sub_swap c a] at h
  exact le_trans h (add_le_add hb ha)

def integerError (a b z : Int) : Int := max (qabs (a-z)) (qabs (b-z))

theorem integer_pair_floor (a b z : Int) (hab : a ≤ b) :
    b-a ≤ 2*integerError a b z := by
  have h := DecoderMinimax.scaled_pair_floor 1
    (fun t : Bool => if t then b else a) (fun _ => z) false true rfl
  simp only [Bool.false_eq_true,if_false,if_true,Int.one_mul] at h
  have he : qabs (a-b) = b-a := by unfold qabs; split <;> omega
  rw [he] at h
  exact h

/-- C37 for all integer endpoints, including negative/odd sums. The cost is
worst absolute error and the comparison class is every integer prediction. -/
theorem integer_optimum_is_ceiling (a b : Int) (hab : a ≤ b) :
    integerError a b ((a+b)/2) = (b-a+1)/2 ∧
      ∀ z : Int, (b-a+1)/2 ≤ integerError a b z := by
  constructor
  · unfold integerError qabs
    split <;> split <;> omega
  · intro z
    have h := integer_pair_floor a b z hab
    omega

/-! The rational result is an attained least uniform error bound. On an empty
list the convention is zero; on a nonempty list the maximal gap has witnesses.
No supremum, real completion, or assumed minimax certificate is used. -/
def ErrorBound {X A : Type} (p : X → A) (f : X → Q) (hs : List X)
    (g : A → Q) (e : Q) : Prop :=
  0 ≤ e ∧ ∀ x, x ∈ hs → mag (f x-g (p x)) ≤ e

theorem odd_sum_integer_gap (a b z : Int) (hab : a ≤ b) (hodd : (a+b)%2=1) :
    b-a < 2*integerError a b z := by
  have h := (integer_optimum_is_ceiling a b hab).2 z
  omega

structure Minimax {X A : Type} (p : X → A) (f : X → Q) (hs : List X)
    (g : A → Q) (w : Q) : Prop where
  width_nonneg : 0 ≤ w
  empty_width : hs = [] → w = 0
  gap_bound : ∀ x y, x ∈ hs → y ∈ hs → p x = p y → mag (f y-f x) ≤ w
  gap_attained : hs ≠ [] → ∃ x y, x ∈ hs ∧ y ∈ hs ∧ p x = p y ∧ f y-f x = w
  fiber_midpoint : ∀ x, x ∈ hs → ∃ l u, l ∈ hs ∧ u ∈ hs ∧
    p l = p x ∧ p u = p x ∧
    (∀ z, z ∈ hs → p z = p x → f l ≤ f z ∧ f z ≤ f u) ∧
    g (p x) = half (f l+f u)
  attains : ErrorBound p f hs g (half w)
  optimal : ∀ g' e, ErrorBound p f hs g' e → half w ≤ e

/-- Transport DER-219's extrema, gap witness and midpoint along a checked
positive common scale. The next theorem constructs the scale for every input. -/
theorem minimax_of_scale {X A : Type} [DecidableEq A]
    (p : X → A) (f : X → Q) (hs : List X) (F : X → Int) (d : Int)
    (hd : 0 < d) (hscale : ∀ x, x ∈ hs → scaled (F x) d = f x) :
    Minimax p f hs
      (fun a => half (scaled (DecoderMinimax.lo p F hs a) d +
        scaled (DecoderMinimax.hi p F hs a) d))
      (scaled (DecoderMinimax.maxWidth p F hs) d) := by
  let W := DecoderMinimax.maxWidth p F hs
  have hw : 0 ≤ scaled W d := by
    have hi : 0 ≤ W := DecoderMinimax.listMax_nonneg _
    have h := scaled_le hi hd
    simpa only [scaled_zero] using h
  have attained : hs ≠ [] → ∃ x y, x ∈ hs ∧ y ∈ hs ∧ p x = p y ∧
      f y-f x = scaled W d := by
    intro hn
    obtain ⟨x,y,hx,hy,hp,hv⟩ := DecoderMinimax.maxWidth_witness p F hs hn
    refine ⟨x,y,hx,hy,hp,?_⟩
    rw [← hscale x hx,← hscale y hy,← scaled_sub,hv]
  refine ⟨hw,?_,?_,attained,?_,?_,?_⟩
  · intro he
    subst hs
    exact scaled_zero d
  · intro x y hx hy hp
    rw [← hscale x hx,← hscale y hy,← scaled_sub,scaled_mag _ _ hd]
    exact scaled_le (DecoderMinimax.pair_le_maxWidth p F hs y x hy hx hp.symm) hd
  · intro x hx
    obtain ⟨l,u,hl,hu,hpl,hpu,hfl,hfu⟩ := DecoderMinimax.bounds_attained p F hs x hx
    refine ⟨l,u,hl,hu,hpl,hpu,?_,?_⟩
    · intro z hz hpz
      have hb := DecoderMinimax.lo_le_hi_bounds p F hs z hz
      rw [hpz,← hfl,← hfu] at hb
      rw [← hscale l hl,← hscale u hu,← hscale z hz]
      exact ⟨scaled_le hb.1 hd,scaled_le hb.2 hd⟩
    · rw [← hscale l hl,← hscale u hu,hfl,hfu]
  · refine ⟨half_nonneg hw,?_⟩
    intro x hx
    have hb := DecoderMinimax.lo_le_hi_bounds p F hs x hx
    have hlo := scaled_le hb.1 hd
    have hhi := scaled_le hb.2 hd
    rw [hscale x hx] at hlo hhi
    have hmid := interval_midpoint_bound _ _ _ hlo hhi
    apply le_trans hmid
    rw [← scaled_sub]
    apply half_mono
    exact scaled_le (DecoderMinimax.le_listMax _ _ (List.mem_map.mpr ⟨x,hx,rfl⟩)) hd
  · intro g e he
    by_cases hn : hs = []
    · subst hs
      simpa only [DecoderMinimax.maxWidth_nil,scaled_zero,half,
        Field.div_eq_mul_inv,Q.zero_mul] using he.1
    · obtain ⟨x,y,hx,hy,hp,hgap⟩ := attained hn
      have h := rational_pair_bound (f x) (f y) (g (p x)) e (he.2 x hx)
        (by rw [hp]; exact he.2 y hy)
      rw [hgap,mag_of_nonneg hw] at h
      have hh := half_mono h
      rw [half_twice] at hh
      exact hh

/-- C22 and O02 minimax for arbitrary finite rational targets and every rational
decoder. Finite common-denominator coverage is derived, not assumed. -/
theorem rational_minimax {X A : Type} [DecidableEq A]
    (p : X → A) (f : X → Q) (hs : List X) :
    ∃ g w, Minimax p f hs g w := by
  obtain ⟨d,hd,encode,hencode⟩ := finite_common_scale (hs.map f)
  refine ⟨_,_,minimax_of_scale p f hs (fun x => encode (f x)) d hd ?_⟩
  intro x hx
  exact unscale hd (hencode (f x) (List.mem_map.mpr ⟨x,hx,rfl⟩))

/-- C22's integer comparison class is included by the existing ofInt embedding. -/
theorem integer_decoder_bound {X A : Type} (p : X → A) (f : X → Q) (hs : List X)
    (g : A → Q) (w : Q) (h : Minimax p f hs g w) (z : A → Int) (e : Q)
    (he : ErrorBound p f hs (fun a => Q.ofInt (z a)) e) : half w ≤ e :=
  h.optimal _ _ he

#check finite_common_scale
#check integer_pair_floor
#check integer_optimum_is_ceiling
#check odd_sum_integer_gap
#check rational_minimax
#check integer_decoder_bound
#print ErrorBound
#print Minimax

#print axioms rational_scale
#print axioms finite_common_scale
#print axioms integer_pair_floor
#print axioms integer_optimum_is_ceiling
#print axioms minimax_of_scale
#print axioms rational_minimax
#print axioms odd_sum_integer_gap
#print axioms integer_decoder_bound
end LggrMinimaxRecovery
