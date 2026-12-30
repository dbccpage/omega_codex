import Gln.ForMathlib.WittJet.Ball
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet Valuation
open scoped NNReal

noncomputable section

namespace WittVanishing

abbrev baseChange {p : ℕ} [Fact p.Prime] {A K : Type} (S : Type) [CommRing A]
    [CommRing K] [CommRing S]
    [Algebra K S] (σ : A →+* WittVector p K) : A →+* WittVector p S :=
  (WittVector.map (algebraMap K S)).comp σ

variable {p : ℕ} (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S]
  {η η' : Type} (n k : ℕ)

def valuesWeightLE (x : η → WittVector p S) (k : ℕ) : Submodule K S :=
  (totalWeightLE p K (fun _ ↦ n) k).map (eval K _ x).toLinearMap

abbrev valuesDegreeLE (x : η → WittVector p S) : Submodule K S :=
  valuesWeightLE K n x (k * p ^ (n - 1))

variable {K n k} {k' : ℕ} {x : η → WittVector p S} {y : WittVector p S} {G : S}

instance : SetLike.GradedMonoid (valuesWeightLE K n x) := (gradedMonoid_weightLE _).map _

theorem valuesWeightLE_mono : Monotone (valuesWeightLE K n x) :=
  fun _ _ le ↦ Submodule.map_mono (weightLE_mono le)

variable (K n x) in
theorem isIsobaricBelow_valuesWeightLE (l) : (x l).IsIsobaricBelow (valuesWeightLE K n x) n 1 :=
  fun j hj ↦ ⟨_, X_mem_weightLE (σ := WittIndex fun _ ↦ n) ⟨l, j, hj⟩, WittJet.eval_X ..⟩

theorem isIsobaricBelow_eval₂ [Fact p.Prime] {A : Type} [CommRing A] (σ : A →+* WittVector p K)
    (f : η' → η) {P : MvPolynomial η' A} (hP : P.totalDegree ≤ k) :
    (eval₂ (baseChange S σ) (x ∘ f) P).IsIsobaricBelow (valuesWeightLE K n x) n k := by
  simpa using! isIsobaricBelow_eval₂_of_totalDegree_le valuesWeightLE_mono σ zero_le_one
    (fun l ↦ isIsobaricBelow_valuesWeightLE K n x (f l)) hP

theorem valuesWeightLE_le {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    {𝒜 : M → Submodule K S} [SetLike.GradedMonoid 𝒜] (mono : Monotone 𝒜) {c : M} (hc : 0 ≤ c)
    (hx : ∀ l, (x l).IsIsobaricBelow 𝒜 n c) : valuesWeightLE K n x k ≤ 𝒜 (k • c) :=
  Submodule.map_le_iff_le_comap.2 fun _ ↦ eval_mem_nsmul_of_mem_totalWeightLE mono hc hx

theorem pow_mul_mem_of_mem_valuesWeightLE [Fact p.Prime] [CharP S p] {𝒜 : ℝ → Submodule K S}
    [SetLike.GradedMonoid 𝒜] {d : WittVector p S} {c} (hn : 0 < n) (hd : d.IsIsobaricBelow 𝒜 n c)
    (hx : ∀ l, (d * x l).IsIsobaricBelow 𝒜 n c) (hG : G ∈ valuesWeightLE K n x k) :
    (d.coeff 0 ^ n) ^ k * G ∈ 𝒜 (k * (n * c)) := by
  set s := d.coeff 0 ^ n
  have hs : s ∈ 𝒜 (n * c) := by simpa using SetLike.pow_mem_graded n (hd 0 hn)
  let ℬ (i : ℕ) := (𝒜 (i * (n * c))).comap (LinearMap.mulLeft K (s ^ i))
  have : SetLike.GradedMonoid ℬ :=
    { one_mem := by simp [ℬ, SetLike.one_mem_graded]
      mul_mem _ _ _ _ ha hb := by
        simpa [ℬ, pow_add, add_mul, mul_add, mul_assoc, mul_left_comm] using
          SetLike.mul_mem_graded (A := 𝒜) ha hb }
  have mono : Monotone ℬ := monotone_nat_of_le_succ fun i a ha ↦ by
    simpa [ℬ, pow_succ', add_mul, add_comm, mul_assoc] using SetLike.mul_mem_graded hs ha
  have divided (l) : (.teichmuller p s * x l).IsIsobaricBelow 𝒜 n (n * c) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 hn
    have mem := hd.teichmuller_pow_mul (e := 1) hm (by simpa using hx l)
    rwa [add_comm 1, ← succ_nsmul, ← hm, nsmul_eq_mul] at mem
  have isobaric (l) : (x l).IsIsobaricBelow ℬ n 1 := fun j hj ↦ by
    simpa [ℬ, WittVector.coeff_teichmuller_mul] using divided l j hj
  simpa [ℬ] using valuesWeightLE_le mono zero_le_one isobaric hG

theorem valuesDegreeLE_mono (hk : k ≤ k') : valuesDegreeLE K n k x ≤ valuesDegreeLE K n k' x :=
  valuesWeightLE_mono (by gcongr)

theorem valuesDegreeLE_le {y : η' → WittVector p S} {d : ℕ}
    (hy : ∀ l, (y l).IsIsobaricBelow (valuesWeightLE K n x) n d) :
    valuesDegreeLE K n k y ≤ valuesDegreeLE K n (k * d) x := by
  simpa [valuesDegreeLE, mul_right_comm] using
    valuesWeightLE_le (k := k * p ^ (n - 1)) valuesWeightLE_mono bot_le hy

theorem valuesDegreeLE_comp_le (f : η' → η) (hk : k ≤ k') :
    valuesDegreeLE K n k (x ∘ f) ≤ valuesDegreeLE K n k' x :=
  (valuesDegreeLE_le fun l ↦ isIsobaricBelow_valuesWeightLE K n x (f l)).trans
    (valuesDegreeLE_mono (by simpa))

theorem one_mem_valuesDegreeLE : 1 ∈ valuesDegreeLE K n k x :=
  valuesWeightLE_mono bot_le (SetLike.one_mem_graded _)

theorem mul_mem_valuesDegreeLE {G' : S} (hG : G ∈ valuesDegreeLE K n k x)
    (hG' : G' ∈ valuesDegreeLE K n k' x) : G * G' ∈ valuesDegreeLE K n (k + k') x := by
  simpa only [← add_mul] using SetLike.mul_mem_graded (A := valuesWeightLE K n x) hG hG'

theorem coeff_pow_mem_valuesDegreeLE (hy : y.IsIsobaricBelow (valuesWeightLE K n x) n k) {j : ℕ}
    (hj : j < n) : y.coeff j ^ p ^ (n - 1 - j) ∈ valuesDegreeLE K n k x := by
  simpa [valuesDegreeLE, ← mul_assoc, ← pow_add, Nat.le_sub_one_of_lt hj, mul_comm k] using
    SetLike.pow_mem_graded (p ^ (n - 1 - j)) (hy j hj)

variable (K n) in
structure BoundedValuation (x : η → WittVector p S) where
  v : Valuation S ℝ≥0
  [isTrivialOn : v.IsTrivialOn K]
  h : ℝ
  nonneg : 0 ≤ h
  le : ∀ l, v.WittSizeLE K n h (x l)

attribute [instance] BoundedValuation.isTrivialOn

namespace BoundedValuation

variable (g : BoundedValuation K n x)

abbrev decayGE (k : ℕ) : Submodule K S := g.v.ball K (-(k * g.h) * p ^ (n - 1))

theorem wittSizeLE (hy : y.IsIsobaricBelow (valuesWeightLE K n x) n k) :
    g.v.WittSizeLE K n (k * g.h) y :=
  fun j hj ↦ by simpa [mul_assoc] using valuesWeightLE_le ball_mono g.nonneg g.le (hy j hj)

def comap {y : η' → WittVector p S} {d : ℕ}
    (hy : ∀ l, (y l).IsIsobaricBelow (valuesWeightLE K n x) n d) : BoundedValuation K n y where
  v := g.v
  h := d * g.h
  nonneg := by positivity [g.nonneg]
  le l := g.wittSizeLE (hy l)

theorem mem_ball (hG : G ∈ valuesDegreeLE K n k x) : G ∈ g.v.ball K (k * g.h * p ^ (n - 1)) := by
  simpa [mul_right_comm] using valuesWeightLE_le ball_mono g.nonneg g.le hG

end BoundedValuation

end WittVanishing
