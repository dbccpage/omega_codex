import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneTateIntegral
open NumberField ArtinAllFields.Cx ArtinAllFields.Cx.Lc Filter Topology
open WithZero (exp log)
open ArtinSoluble.Z.K.Ad (val val_alg val_eq ev_idem)
variable {K W R : Type} [Field K] [NumberField K] [CommRing W] [CommRing R] (j : ℕ) [hj : Fact j.Prime] (e : AddChar ℚ W)

def tr : AddChar K W := e.compAddMonoidHom (Algebra.trace ℚ K).toAddMonoidHom
theorem tr_apply (x : K) : tr e x = e (Algebra.trace ℚ K x) := rfl
def Perp (b : K) : Prop := ∀ x : 𝓞 K, tr e (b * x) = 1
def IsWildUnit (z : K) : Prop := ∀ v ∈ wild j K, v.valuation K z = 1
def IsWildMultiple (z : K) : Prop := ∀ v ∈ wild j K, v.valuation K z ≤ v.valuation K j

variable (K) in
abbrev Res : Type := 𝓞 K ⧸ Ideal.span {(j : 𝓞 K)}
scoped instance finWild : Fintype (wild j K) := (finite_wild j K).fintype
scoped instance finRes : Fintype (Res K j) := @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [hj.out.ne_zero]))

variable {j} in
def rep (u : Res K j) : K := (Quotient.out u : 𝓞 K)
def principalIdeleOrOne (x : K) : (Af K)ˣ := if h : x = 0 then 1 else princ (.mk0 x h)
def atJ (x : K) : (Af K)ˣ := part (wild j K) (principalIdeleOrOne x)

def gs (f : W → R) (χ : K → R) (b : K) : R := if Perp e (j * b) then ∑ u : Res K j with IsWildUnit j (rep u), χ (b * rep u) * f (tr e (b * rep u)) else 0

variable (K) in
structure Dat where
  t : wild j K → ℤ
  perp : ∀ b : K, Perp e b ↔ ∀ v : wild j K, v.1.valuation K b ≤ exp (-t v)
  π : wild j K → 𝓞 K
  val_π : ∀ v w : wild j K, w.1.valuation K (π v : K) = if w = v then exp (-1) else 1
  one : ∀ v w : wild j K, w ≠ v → w.1.valuation K ((π v : K) - 1) ≤ w.1.valuation K j

def wt (c : R) (t n : ℤ) : R := if n < t then 1 - c else if n = t then 1 else 0

variable {j e} (D : Dat K j e)
def Dat.pw (n : wild j K → ℤ) : K := ∏ v, (D.π v : K) ^ n v
def Dat.lo (v : wild j K) : ℤ := D.t v + log (v.1.valuation K j)
def Dat.num (f : W → R) (χ : K → R) : R := ∑ n ∈ Finset.Icc D.lo D.t, (∏ v, wt (χ (D.π v)) (D.t v) (n v)) * gs j e f χ (D.pw n)
def Dat.den (χ : K → R) : R := (∏ v, (1 - χ (D.π v))) * j ^ Module.finrank ℤ (𝓞 K)

theorem IsWildUnit.ne {z : K} (h : IsWildUnit j z) : z ≠ 0 := by
  obtain ⟨v, m⟩ := EpsilonCharacter.wild_nonempty j K
  rintro rfl; simpa using h v m

theorem IsWildMultiple.un {z u : K} (h : IsWildMultiple j (z - u)) (k : IsWildUnit j u) : IsWildUnit j z := fun v m =>
  (Valuation.map_eq_of_sub_lt _ (((h v m).trans_lt (mem_wild.1 m)).trans_eq (k v m).symm)).trans (k v m)
theorem IsWildMultiple.symm {z u : K} (h : IsWildMultiple j (z - u)) : IsWildMultiple j (u - z) := fun v m => (Valuation.map_sub_swap ..).trans_le (h v m)

theorem perp_iff {b : K} : Perp e b ↔ ∀ i, tr e (b * integralBasis K i) = 1 := by
  refine ⟨fun h i => by rw [integralBasis_apply]; exact h _, fun h x => ?_⟩
  induction (RingOfIntegers.basis K).mem_span x using Submodule.span_induction with
  | mem _ m => obtain ⟨i, rfl⟩ := m; simpa using h i
  | zero => simp
  | add x y _ _ a c => push_cast; rw [mul_add, AddChar.map_add_eq_mul, a, c, one_mul]
  | smul n x _ a =>
    have := (tr (K := K) e).toAddMonoidHom.ker.zsmul_mem (x := b * x) a n
    rw [show b * ((n • x : 𝓞 K) : K) = n • (b * x) by simp [mul_left_comm]]; exact this

theorem eventually_one (he : ∀ x, e x = 1 ↔ ¬ j ∣ x.den) (t : ℚ) : ∀ᶠ m : ℕ in atTop, e (j ^ m * t) = 1 := by
  obtain ⟨k, n, h, d⟩ := Nat.exists_eq_pow_mul_and_not_dvd t.den_ne_zero j hj.out.ne_one
  have : e (j ^ k * t) = 1 := (he _).2 fun c => h <| c.trans <| by
    rw [show j ^ k * t = Rat.divInt t.num n by
      conv_lhs => rw [← t.num_div_den, d]
      rw [Rat.divInt_eq_div]; push_cast; rw [← mul_div_assoc, mul_div_mul_left _ _ (NeZero.ne _)]]
    exact_mod_cast Rat.den_dvd t.num n
  filter_upwards [eventually_ge_atTop k] with m le
  rw [← pow_sub_mul_pow _ le, mul_assoc, ← Nat.cast_pow, ← nsmul_eq_mul, e.map_nsmul_eq_pow, this, one_pow]

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneTateIntegral
