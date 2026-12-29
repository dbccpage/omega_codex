import Aleph.«1.2.0.0.67.StagingBridge»
import WitnessedDifference.ComponentCompletion
import WitnessedDifference.DiscreteFisher

/-! OWE-17. On Z[√2], the parallelogram identity gives square scaling by integers.
Pell approximants bound the defect of √2-homogeneity. Positivity on this specific
ordered pair type has the Archimedean property needed to force that defect to zero. -/
namespace WitnessedDifference.OrderedPairReadout

open OmegaCodex.Bridge
open WitnessedDifference.DiscreteFisher

def scale (k : Int) (x : Rt2) : Rt2 := ⟨k*x.a,k*x.b⟩
def neg (x : Rt2) : Rt2 := ⟨-x.a,-x.b⟩

theorem ext {x y : Rt2} (ha : x.a=y.a) (hb : x.b=y.b) : x=y := by
  cases x
  cases y
  congr

def PairLaw (g : Rt2 → Rt2) := ∀ x y,
  rt2add (g (rt2add x y)) (g (rt2sub x y)) = rt2double (rt2add (g x) (g y))

/-- On every ray, increasing a positive scalar in the ordinary √2 order cannot lower the
readout. Negative x are included without selecting a positive representative of x. -/
def OrderedRays (g : Rt2 → Rt2) := ∀ x a b, rt2pos a → rt2pos b → rt2lt a b →
  ¬ rt2pos (rt2sub (g (rt2mul a x)) (g (rt2mul b x)))

theorem law_zero (g : Rt2 → Rt2) (law : PairLaw g) : g rt2zero = rt2zero := by
  have same := law rt2zero rt2zero
  change rt2add (g rt2zero) (g rt2zero) = rt2double (rt2add (g rt2zero) (g rt2zero)) at same
  apply ext
  · have h := congrArg Rt2.a same
    change (g rt2zero).a+(g rt2zero).a=2*((g rt2zero).a+(g rt2zero).a) at h
    change (g rt2zero).a=0; omega
  · have h := congrArg Rt2.b same
    change (g rt2zero).b+(g rt2zero).b=2*((g rt2zero).b+(g rt2zero).b) at h
    change (g rt2zero).b=0; omega

theorem scale_succ (k : Int) (x : Rt2) : rt2add (scale k x) x = scale (k+1) x := by
  apply ext <;> simp [scale, rt2add, Int.add_mul]
theorem unscale_step (k : Int) (x : Rt2) : rt2sub (scale (k+1) x) x = scale k x := by
  apply ext <;> simp [scale, rt2sub, Int.add_mul]
theorem recurrence_step (k w v : Int)
    (h : v + (k*k)*w = 2*(((k+1)*(k+1))*w + w)) : v = ((k+2)*(k+2))*w := by
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, two_mul_sum, mul_two_sum,
    Int.mul_assoc] at h ⊢
  omega

theorem integer_scaling (g : Rt2 → Rt2) (law : PairLaw g) (x : Rt2) (n : Nat) :
    g (scale n x) = scale ((n:Int)*n) (g x) := by
  have pair : ∀ k : Nat, (g (scale k x) = scale ((k:Int)*k) (g x)) ∧
      g (scale ((k:Int)+1) x) = scale (((k:Int)+1)*((k:Int)+1)) (g x) := by
    intro k
    induction k with
    | zero =>
      have e0 (x : Rt2) : scale 0 x = rt2zero := ext (by simp [scale,rt2zero]) (by simp [scale,rt2zero])
      have e1 (y : Rt2) : scale 1 y = y := ext (by simp [scale]) (by simp [scale])
      constructor
      · change g (scale 0 x) = scale 0 (g x)
        rw [e0,e0,law_zero g law]
      · simp [e1]
    | succ k ih =>
      have eq := law (scale ((k:Int)+1) x) x
      rw [scale_succ, unscale_step, ih.1, ih.2] at eq
      refine ⟨ih.2, ?_⟩
      rw [Int.natCast_succ]
      apply ext
      · exact recurrence_step k (g x).a _ (congrArg Rt2.a eq)
      · exact recurrence_step k (g x).b _ (congrArg Rt2.b eq)
  exact (pair n).1

/-- Positivity of a quadratic polynomial with positive integral leading coefficient,
with a threshold independent of the eventual argument. -/
theorem positive_quadratic (a b c : Int) (ha : 0<a) :
    ∃ K : Int, ∀ k : Int, K < k → 0 < k*k*a+k*b+c := by
  refine ⟨b.natAbs+c.natAbs+1, ?_⟩
  intro k hk
  have hn : 1 ≤ k := by omega
  have hb : 1 ≤ k+b := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left hb (Int.le_trans (by decide : (0:Int) ≤ 1) hn)
  have h2 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a by omega)
    (Int.mul_nonneg (by omega : 0 ≤ k) (by omega : 0 ≤ k))
  rw [Int.mul_one, Int.mul_add] at h1
  rw [Int.mul_one] at h2
  omega

theorem positive_linear (a b : Int) (ha : 0<a) :
    ∃ K : Int, ∀ k : Int, K < k → 0 < k*a-b := by
  refine ⟨b.natAbs,?_⟩
  intro k hk
  have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) (show 0 ≤ k by omega)
  rw [Int.mul_one] at h
  omega

def diffNorm (x : Rt2) := x.a*x.a-2*(x.b*x.b)
def cross (x y : Rt2) := -2*(x.a*y.a)+4*(x.b*y.b)

theorem norm_expand (x y : Rt2) (k : Int) :
    diffNorm (rt2sub (scale k x) y) = k*k*diffNorm x + k*cross x y + diffNorm y := by
  unfold diffNorm rt2sub scale cross
  dsimp
  poly

theorem positive_cases (x : Rt2) (hx : rt2pos x) :
    (0<x.a ∧ 0<x.b) ∨ (0<x.a ∧ 0<diffNorm x) ∨ (0<x.b ∧ diffNorm x<0) := by
  rcases hx with ⟨ha,hb|h⟩ | ⟨hb,ha|h⟩
  · by_cases b : 0 < x.b
    · exact Or.inl ⟨ha,b⟩
    · have eb : x.b=0 := by omega
      exact Or.inr (Or.inl ⟨ha,by simp [diffNorm,eb,Int.mul_pos ha ha]⟩)
  · exact Or.inr (Or.inl ⟨ha, by unfold diffNorm; omega⟩)
  · by_cases a : 0 < x.a
    · exact Or.inl ⟨a,hb⟩
    · have ea : x.a=0 := by omega
      have sq := Int.mul_pos hb hb
      exact Or.inr (Or.inr ⟨hb, by simp only [diffNorm,ea,Int.zero_mul]; omega⟩)
  · exact Or.inr (Or.inr ⟨hb, by unfold diffNorm; omega⟩)

theorem eventually_positive (x y : Rt2) (hx : rt2pos x) :
    ∃ K : Int, ∀ k : Int, K < k → rt2pos (rt2sub (scale k x) y) := by
  rcases positive_cases x hx with ⟨ha,hb⟩ | ⟨ha,hd⟩ | ⟨hb,hd⟩
  · obtain ⟨A,hA⟩ := positive_linear _ y.a ha
    obtain ⟨B,hB⟩ := positive_linear _ y.b hb
    exact ⟨max A B, fun k hk => Or.inl ⟨hA k (Int.lt_of_le_of_lt (Int.le_max_left ..) hk),
      Or.inl (Int.le_of_lt (hB k (Int.lt_of_le_of_lt (Int.le_max_right ..) hk)))⟩⟩
  · obtain ⟨A,hA⟩ := positive_linear _ y.a ha
    obtain ⟨B,hB⟩ := positive_quadratic _ (cross x y) (diffNorm y) hd
    refine ⟨max A B,fun k hk => Or.inl ⟨hA k (by omega),Or.inr ?_⟩⟩
    have pos := hB k (by omega)
    rw [← norm_expand] at pos
    unfold diffNorm at pos
    omega
  · obtain ⟨A,hA⟩ := positive_linear _ y.b hb
    obtain ⟨B,hB⟩ := positive_quadratic (-diffNorm x) (-cross x y) (-diffNorm y) (by omega)
    refine ⟨max A B,fun k hk => Or.inr ⟨hA k (by omega),Or.inr ?_⟩⟩
    have pos := hB k (by omega)
    simp only [Int.mul_neg] at pos
    have norm := norm_expand x y k
    change (rt2sub (scale k x) y).a*(rt2sub (scale k x) y).a <
      2*((rt2sub (scale k x) y).b*(rt2sub (scale k x) y).b)
    change _ = _ at norm
    unfold diffNorm at norm
    unfold diffNorm at pos
    omega

theorem nonzero_sign (x : Rt2) (hne : x ≠ rt2zero) : rt2pos x ∨ rt2pos (neg x) := by
  have distinct (hb : x.b ≠ 0) : x.a*x.a ≠ 2*(x.b*x.b) := by
    intro e
    have ea := congrArg Int.natAbs e
    simp only [Int.natAbs_mul] at ea
    exact WitnessedDifference.ComponentCompletion.no_rational_sqrt_two x.a.natAbs x.b.natAbs
      (by omega) ea
  by_cases b : x.b=0
  · have a : x.a≠0 := fun ha => hne (ext ha b)
    by_cases ap : 0<x.a
    · exact Or.inl (Or.inl ⟨ap,Or.inl (by omega)⟩)
    · exact Or.inr (Or.inl ⟨by change 0 < -x.a; omega, Or.inl (by change 0 ≤ -x.b; omega)⟩)
  · have ne := distinct b
    unfold rt2pos neg
    simp only [Int.neg_mul_neg]
    by_cases az : x.a = 0 <;> by_cases a : 0≤x.a <;> by_cases bp : 0<x.b <;> by_cases e : x.a*x.a < 2*(x.b*x.b)
    all_goals
      first
      | exact Or.inl (Or.inr ⟨by omega,Or.inl (by omega)⟩)
      | exact Or.inl (Or.inl ⟨by omega,Or.inl (by omega)⟩)
      | exact Or.inl (Or.inr ⟨by omega,Or.inr (by omega)⟩)
      | exact Or.inl (Or.inl ⟨by omega,Or.inr (by omega)⟩)
      | exact Or.inr (Or.inr ⟨by omega,Or.inl (by omega)⟩)
      | exact Or.inr (Or.inl ⟨by omega,Or.inl (by omega)⟩)
      | exact Or.inr (Or.inr ⟨by omega,Or.inr (by omega)⟩)
      | exact Or.inr (Or.inl ⟨by omega,Or.inr (by omega)⟩)

def pell (seed : Int × Int) : Nat → Int × Int
  | 0 => seed
  | k+1 => let (p,q) := pell seed k; (3*p+4*q,2*p+3*q)

theorem pell_bounds (p q : Int) (hp : 0<p) (hq : 0<q) (n : Nat) :
    let (u,v) := pell (p,q) n
    0<u ∧ (n:Int)<v ∧ u*u-2*(v*v)=p*p-2*(q*q) := by
  induction n with
  | zero => exact ⟨hp,hq,rfl⟩
  | succ n ih =>
    obtain ⟨u,v,eq⟩ : ∃ u v, pell (p,q) n = (u,v) := ⟨_,_,rfl⟩
    rw [eq] at ih
    obtain ⟨hu,hv,hh⟩ := ih
    simp only [pell,eq,Int.natCast_succ]
    refine ⟨by omega,by omega,?_⟩
    rw [← hh]
    poly

theorem nonneg_scaling (g : Rt2 → Rt2) (law : PairLaw g) (x : Rt2) {a : Int} (h : 0 ≤ a) :
    g (scale a x) = scale (a*a) (g x) := by
  have eq := integer_scaling g law x a.toNat
  rwa [Int.toNat_of_nonneg h] at eq

theorem integer_action (p : Int) (x : Rt2) : rt2mul ⟨p,0⟩ x = scale p x := by
  apply ext <;> simp [rt2mul,scale]
theorem radical_action (q : Int) (x : Rt2) :
    rt2mul ⟨0,q⟩ x = scale q (rt2mul sqrt2 x) := by
  rw [sqrt2_times]
  apply ext <;> simp [rt2mul,scale,Int.mul_comm ,Int.mul_assoc]

def defect (g : Rt2 → Rt2) (x : Rt2) := rt2sub (g (rt2mul sqrt2 x)) (rt2double (g x))

theorem upper_difference (p q : Int) (eq : p*p=2*(q*q)+1) (z w : Rt2) :
    rt2sub (scale (q*q) z) (scale (p*p) w) =
      rt2sub (scale (q*q) (rt2sub z (rt2double w))) w := by
  rw [eq]
  apply ext <;> simp only [scale,rt2sub,rt2double,Int.add_mul,Int.one_mul,
    Int.mul_sub,two_mul_sum,Int.mul_add] <;> omega

theorem lower_difference (p q : Int) (eq : p*p=2*(q*q)-1) (z w : Rt2) :
    rt2sub (scale (p*p) w) (scale (q*q) z) =
      rt2sub (scale (q*q) (neg (rt2sub z (rt2double w)))) w := by
  rw [eq]
  apply ext <;> simp only [scale,rt2sub,rt2double,neg,Int.sub_mul,Int.one_mul,
    Int.mul_sub,Int.mul_neg,two_mul_sum,Int.mul_add,Int.add_mul] <;> omega

theorem squeeze_upper (g : Rt2 → Rt2) (law : PairLaw g) (ord : OrderedRays g) (x : Rt2)
    (p q : Int) (hp : 0<p) (hq : 0<q) (eq : p*p-2*(q*q)=1) :
    ¬rt2pos (rt2sub (scale (q*q) (defect g x)) (g x)) := by
  have h := ord x ⟨0,q⟩ ⟨p,0⟩ (Or.inr ⟨hq,Or.inl (Int.le_refl 0)⟩)
    (Or.inl ⟨hp,Or.inl (Int.le_refl 0)⟩) (Or.inl ⟨by simpa [rt2sub] using hp,
      Or.inr (by simp only [rt2sub, Int.zero_sub, Int.sub_zero, Int.neg_mul_neg]; omega)⟩)
  rwa [integer_action,radical_action,nonneg_scaling g law _ (Int.le_of_lt hp),
    nonneg_scaling g law _ (Int.le_of_lt hq),upper_difference p q (by omega)] at h

theorem squeeze_lower (g : Rt2 → Rt2) (law : PairLaw g) (ord : OrderedRays g) (x : Rt2)
    (p q : Int) (hp : 0<p) (hq : 0<q) (eq : p*p-2*(q*q)= -1) :
    ¬rt2pos (rt2sub (scale (q*q) (neg (defect g x))) (g x)) := by
  have h := ord x ⟨p,0⟩ ⟨0,q⟩ (Or.inl ⟨hp,Or.inl (Int.le_refl 0)⟩)
    (Or.inr ⟨hq,Or.inl (Int.le_refl 0)⟩) (Or.inr ⟨by simpa [rt2sub] using hq,
      Or.inr (by simp only [rt2sub, Int.zero_sub, Int.sub_zero, Int.neg_mul_neg]; omega)⟩)
  rwa [integer_action,radical_action,nonneg_scaling g law _ (Int.le_of_lt hp),
    nonneg_scaling g law _ (Int.le_of_lt hq),lower_difference p q (by omega)] at h

theorem large_approximant (p q : Int) (hp : 0<p) (hq : 0<q) (K : Int) :
    ∃ u v : Int, 0<u ∧ 0<v ∧ K<v*v ∧ u*u-2*(v*v)=p*p-2*(q*q) := by
  obtain ⟨u,v,eq⟩ : ∃ u v, pell (p,q) K.natAbs = (u,v) := ⟨_,_,rfl⟩
  have b := pell_bounds p q hp hq K.natAbs
  rw [eq] at b
  obtain ⟨hu,hv,h⟩ := b
  have hv0 : 0<v := by omega
  have product := Int.mul_le_mul_of_nonneg_left (show 1≤v by omega) (Int.le_of_lt hv0)
  rw [Int.mul_one] at product
  exact ⟨u,v,hu,hv0,by omega,h⟩

/-- The order and law terms concern arbitrary positive scalars and arbitrary pairs of
arguments. The conclusion is the repository's original homogeneity predicate. -/
theorem ordered_law_homogeneous (g : Rt2 → Rt2) (law : PairLaw g) (ord : OrderedRays g) :
    Sqrt2Homogeneous g := by
  intro x
  have zero : defect g x = rt2zero := by
    by_cases hz : defect g x = rt2zero
    · exact hz
    · rcases nonzero_sign _ hz with pos | negPos
      · obtain ⟨K,bound⟩ := eventually_positive _ (g x) pos
        obtain ⟨p,q,hp,hq,gt,eq⟩ := large_approximant 3 2 (by decide) (by decide) K
        exact False.elim (squeeze_upper g law ord x p q hp hq eq (bound _ gt))
      · obtain ⟨K,bound⟩ := eventually_positive _ (g x) negPos
        obtain ⟨p,q,hp,hq,gt,eq⟩ := large_approximant 1 1 (by decide) (by decide) K
        exact False.elim (squeeze_lower g law ord x p q hp hq eq (bound _ gt))
  have a := congrArg Rt2.a zero
  have b := congrArg Rt2.b zero
  simp only [defect,rt2sub,rt2zero] at a b
  exact ext (by omega) (by omega)

def firstSquare (x : Rt2) : Rt2 := ⟨x.a*x.a,0⟩

theorem firstSquare_law : PairLaw firstSquare := by
  intro x y
  apply ext
  · simp only [rt2add,rt2sub,rt2double,firstSquare]
    poly
  · rfl

theorem law_alone_fails : ¬ Sqrt2Homogeneous firstSquare := fun h =>
  (by decide : firstSquare (rt2mul sqrt2 rt2one) ≠ rt2double (firstSquare rt2one)) (h rt2one)

end WitnessedDifference.OrderedPairReadout
