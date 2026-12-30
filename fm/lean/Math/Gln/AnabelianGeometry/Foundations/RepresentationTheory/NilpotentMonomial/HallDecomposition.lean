import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Imprimitivity
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.HallDecomposition
def pr {ι : Type} {T : ι → Type} [∀ i, Group (T i)] (S : ι → Prop) : (∀ i, T i) →* ∀ i, T i where
  toFun x i := if S i then x i else 1
  map_one' := by ext i; simp
  map_mul' x y := by ext i; by_cases h : S i <;> simp [h]
theorem piProjection_pow_eq_one {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Group (T i)] (S : ι → Prop) (c : ι → ℕ) (hc : ∀ i (x : T i), x ^ c i = 1) (x : ∀ i, T i) :
    pr S x ^ (∏ i, if S i then c i else 1) = 1 := by
  ext i
  by_cases h : S i
  · obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun i => if S i then c i else 1) (Finset.mem_univ i)
    rw [hm, Pi.pow_apply, if_pos h, pow_mul, hc, one_pow, Pi.one_apply]
  · simp [pr, h]
theorem split (R Q : Type) [CommRing R] [Group Q] [Finite Q] (hQ : Group.IsNilpotent Q) : ∃ (π π' : Q →* Q) (b : ℕ), (∀ x, π x * π' x = x) ∧ (∀ x y, π x * π' y = π' y * π x) ∧
    IsUnit (Nat.card π.range : R) ∧ b ≠ 0 ∧ (∀ q : ℕ, q.Prime → q ∣ b → ¬ IsUnit (q : R)) ∧ ∀ x, π' x ^ b = 1 := by
  obtain ⟨e⟩ := ((Group.isNilpotent_of_finite_tfae (G := Q)).out 1 5 rfl rfl).mp hQ
  let S : (Nat.card Q).primeFactors → Prop := fun p => IsUnit (p.1 : R)
  let c : (Nat.card Q).primeFactors → ℕ := fun p => p.1 ^ (Nat.card Q).factorization p.1
  have hc : ∀ (p : (Nat.card Q).primeFactors) (x : ∀ P : Sylow p Q, (P : Subgroup Q)), x ^ c p = 1 := fun p x => by
    have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    funext P
    show x P ^ (p.1 ^ _) = 1
    rw [← P.card_eq_multiplicity, pow_card_eq_one']
  have hd : ∀ (S : (Nat.card Q).primeFactors → Prop) (q : ℕ), q.Prime → q ∣ (∏ i, if S i then c i else 1) → ∃ i, S i ∧ q = i.1 := fun S q hq h => by
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
    split_ifs at hi with h
    · exact ⟨i, h, (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors i.2)).1 (hq.dvd_of_dvd_pow hi)⟩
    · exact absurd hi hq.not_dvd_one
  let π : _ → Q →* Q := fun S => e.toMonoidHom.comp ((pr S).comp e.symm.toMonoidHom)
  have hπ : ∀ S x, π S x = e (pr S (e.symm x)) := fun _ _ => rfl
  have hp : ∀ S x, π S x ^ (∏ i, if S i then c i else 1) = 1 := fun S x => by rw [hπ, ← map_pow, piProjection_pow_eq_one S c hc, map_one]
  refine ⟨π S, π fun p => ¬ S p, _, fun x => ?_, fun x y => ?_, ?_, ?_, fun q hq h => ?_, hp _⟩
  · rw [hπ, hπ, ← map_mul, ← e.eq_symm_apply]
    funext i; by_cases h : S i <;> simp [pr, h]
  · rw [hπ, hπ, ← map_mul, ← map_mul]
    congr 1; funext i; by_cases h : S i <;> simp [pr, h]
  · rw [← Nat.prod_primeFactorsList (Nat.card_pos (α := (π S).range)).ne', Nat.cast_list_prod]
    refine List.prod_isUnit fun z hz => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactorsList hq⟩
    obtain ⟨⟨_, x, rfl⟩, hx⟩ := exists_prime_orderOf_dvd_card' q (Nat.dvd_of_mem_primeFactorsList hq)
    obtain ⟨i, hi, rfl⟩ := hd S q this.out (hx ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext (hp S x)))
    exact hi
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors i.2).ne_zero
  · obtain ⟨i, hi, rfl⟩ := hd _ q hq h
    exact hi
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.HallDecomposition
