import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.FiniteAlgebra.Defs
open Matrix
noncomputable section
namespace MumfordTateTateForms.LU

section core1
variable {Λ β : Type} [CommRing Λ] [Fintype β] [DecidableEq β]

def AssociatedMatrixFamily (a : Option β → Matrix β β Λ) (c : Option β) : Matrix β β Λ := c.elim 1 (fun c => a (some c))

def MatrixSubmoduleOne (a : Option β → Matrix β β Λ) : Submodule Λ (Matrix β β Λ) :=
  Submodule.span Λ (Set.range fun i => a (some i))

def MatrixSubmoduleZero (a : Option β → Matrix β β Λ) : Submodule Λ (Matrix β β Λ) :=
  Submodule.span Λ (Set.range (AssociatedMatrixFamily a))

variable (a : Option β → Matrix β β Λ)

theorem generator_mul_mem_basisSpan (ha : FAlg a) (c : Option β) {y : Matrix β β Λ} (hy : y ∈ MatrixSubmoduleOne a) :
    a c * y ∈ MatrixSubmoduleOne a := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [ha.mul c i]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem unitalSpan_mul_mem_basisSpan (ha : FAlg a) {x y : Matrix β β Λ} (hx : x ∈ MatrixSubmoduleZero a) (hy : y ∈ MatrixSubmoduleOne a) :
    x * y ∈ MatrixSubmoduleOne a := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    cases c with
    | none => simpa [AssociatedMatrixFamily] using hy
    | some c => exact generator_mul_mem_basisSpan a ha _ hy
  | zero => simp
  | add x x' _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul r x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

theorem basisSpan_le_unitalSpan : MatrixSubmoduleOne a ≤ MatrixSubmoduleZero a :=
  Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨some i, rfl⟩)

theorem one_mem_unitalSpan : (1 : Matrix β β Λ) ∈ MatrixSubmoduleZero a := Submodule.subset_span ⟨none, rfl⟩

theorem mul_mem_unitalSpan (ha : FAlg a) {x y : Matrix β β Λ} (hx : x ∈ MatrixSubmoduleZero a) (hy : y ∈ MatrixSubmoduleZero a) :
    x * y ∈ MatrixSubmoduleZero a := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    cases c with
    | none => simpa [AssociatedMatrixFamily] using hx
    | some c => exact basisSpan_le_unitalSpan a (unitalSpan_mul_mem_basisSpan a ha hx (Submodule.subset_span ⟨c, rfl⟩))
  | zero => simp
  | add y y' _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
  | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

theorem pow_mem_unitalSpan (ha : FAlg a) {x : Matrix β β Λ} (hx : x ∈ MatrixSubmoduleZero a) (m : ℕ) :
    x ^ m ∈ MatrixSubmoduleZero a := by
  induction m with
  | zero => simpa using one_mem_unitalSpan a
  | succ m ih => rw [pow_succ]; exact mul_mem_unitalSpan a ha ih hx

theorem pow_mem_basisSpan (ha : FAlg a) {x : Matrix β β Λ} (hx : x ∈ MatrixSubmoduleOne a) {m : ℕ} (hm : 1 ≤ m) :
    x ^ m ∈ MatrixSubmoduleOne a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_succ]
  exact unitalSpan_mul_mem_basisSpan a ha (pow_mem_unitalSpan a ha (basisSpan_le_unitalSpan a hx) m) hx

theorem commute_unital_generators (ha : FAlg a) (c d : Option β) : Commute (AssociatedMatrixFamily a c) (AssociatedMatrixFamily a d) := by
  cases c <;> cases d <;> simp only [AssociatedMatrixFamily, Option.elim_none, Option.elim_some]
  · exact Commute.one_left _
  · exact Commute.one_left _
  · exact Commute.one_right _
  · exact ha.comm _ _

theorem commute_of_mem_unitalSpan (ha : FAlg a) {x y : Matrix β β Λ} (hx : x ∈ MatrixSubmoduleZero a) (hy : y ∈ MatrixSubmoduleZero a) :
    Commute x y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨d, rfl⟩ := hy; exact commute_unital_generators a ha c d
    | zero => exact Commute.zero_right _
    | add y y' _ _ h1 h2 => exact h1.add_right h2
    | smul r y _ h => exact h.smul_right r
  | zero => exact Commute.zero_left _
  | add x x' _ _ h1 h2 => exact h1.add_left h2
  | smul r x _ h => exact h.smul_left r

theorem exists_pow_pow_idempotent_of_finite_monoid {M : Type*} [Monoid M] [Finite M] (K q : ℕ) :
    ∃ N, K < N ∧ ∀ x : M, (x ^ q ^ N) ^ q ^ N = x ^ q ^ N := by
  obtain ⟨s, t, hst, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun j : ℕ => fun x : M => x ^ q ^ j)
  wlog hlt : s < t generalizing s t
  · exact this t s hst.symm h.symm (lt_of_le_of_ne (not_lt.mp hlt) hst.symm)
  have per : ∀ j, s ≤ j → ∀ x : M, x ^ q ^ (j + (t - s)) = x ^ q ^ j := by
    intro j hj x
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have e1 : s + i + (t - s) = t + i := by omega
    have hx : x ^ q ^ s = x ^ q ^ t := congrFun h x
    rw [e1, pow_add, pow_mul, pow_add q s i, pow_mul, hx]
  have periodic_ch_LL : ∀ c j, s ≤ j → ∀ x : M, x ^ q ^ (j + (t - s) * c) = x ^ q ^ j := by
    intro c
    induction c with
    | zero => intro j _ x; simp
    | succ c ih =>
      intro j hj x
      rw [show j + (t - s) * (c + 1) = (j + (t - s) * c) + (t - s) by ring, per _ (by omega) x, ih j hj x]
  have hd : 1 ≤ t - s := by omega
  have hN : s + K + 1 ≤ (t - s) * (s + K + 1) := Nat.le_mul_of_pos_left _ hd
  refine ⟨(t - s) * (s + K + 1), by omega, fun x => ?_⟩
  rw [← pow_mul, ← pow_add]
  exact periodic_ch_LL (s + K + 1) _ (by omega) x

end core1

section core2
variable {k Λ β : Type} [Field k] [Fintype k] [CommRing Λ] [Algebra k Λ] [Fintype β] [DecidableEq β]
variable (a : Option β → Matrix β β Λ)

theorem frobenius_add_of_mem_unitalSpan [Nonempty β] {p n : ℕ} [Fact p.Prime] [CharP Λ p] (hq : Fintype.card k = p ^ n)
    (ha : FAlg a) (j : ℕ) {x y : Matrix β β Λ} (hx : x ∈ MatrixSubmoduleZero a) (hy : y ∈ MatrixSubmoduleZero a) :
    (x + y) ^ Fintype.card k ^ j = x ^ Fintype.card k ^ j + y ^ Fintype.card k ^ j := by
  rw [hq, ← pow_mul]
  exact add_pow_char_pow_of_commute p (n * j) (commute_of_mem_unitalSpan a ha hx hy)

def MatrixSubalgebraCharP [Nonempty β] {p n : ℕ} [Fact p.Prime] [CharP Λ p] (hq : Fintype.card k = p ^ n)
    (ha : FAlg a) (N : ℕ) : Subalgebra k (Matrix β β Λ) where
  carrier := {y | ∃ x ∈ MatrixSubmoduleZero a, x ^ Fintype.card k ^ N = y}
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, mul_mem_unitalSpan a ha hx hy, (commute_of_mem_unitalSpan a ha hx hy).mul_pow _⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, Submodule.add_mem _ hx hy, frobenius_add_of_mem_unitalSpan a hq ha N hx hy⟩
  algebraMap_mem' := by
    intro c
    refine ⟨algebraMap k _ c, ?_, ?_⟩
    · rw [IsScalarTower.algebraMap_apply k Λ (Matrix β β Λ), Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (one_mem_unitalSpan a)
    · rw [← map_pow, FiniteField.pow_card_pow]

section
variable [Nonempty β] {p n : ℕ} [Fact p.Prime] [CharP Λ p] (hq : Fintype.card k = p ^ n) (ha : FAlg a) (N : ℕ)

theorem mem_unitalSpan_of_mem_frobeniusImage {y : Matrix β β Λ} (hy : y ∈ MatrixSubalgebraCharP a hq ha N) : y ∈ MatrixSubmoduleZero a := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact pow_mem_unitalSpan a ha hx _

theorem pow_card_pow_mem_frobeniusImage {x : Matrix β β Λ} (hx : x ∈ MatrixSubmoduleZero a) : x ^ Fintype.card k ^ N ∈ MatrixSubalgebraCharP a hq ha N :=
  ⟨x, hx, rfl⟩

abbrev MatrixSubringCommRing : CommRing (MatrixSubalgebraCharP a hq ha N) :=
  { (MatrixSubalgebraCharP a hq ha N).toRing with
    mul_comm := fun x y => Subtype.ext
      ((commute_of_mem_unitalSpan a ha (mem_unitalSpan_of_mem_frobeniusImage a hq ha N x.2) (mem_unitalSpan_of_mem_frobeniusImage a hq ha N y.2)).eq) }

theorem eq_zero_of_isNilpotent_frobeniusImage (hN : ∀ x : Matrix β β Λ, (x ^ Fintype.card k ^ N) ^ Fintype.card k ^ N = x ^ Fintype.card k ^ N)
    (hN1 : 1 ≤ N) {y : Matrix β β Λ} (hy : y ∈ MatrixSubalgebraCharP a hq ha N) (hnil : IsNilpotent y) : y = 0 := by
  obtain ⟨m, hm⟩ := hnil
  obtain ⟨x, _, rfl⟩ := hy
  have hpow : ∀ j, (x ^ Fintype.card k ^ N) ^ (Fintype.card k ^ N) ^ j = x ^ Fintype.card k ^ N := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, hN x]
  have h1 : 1 < Fintype.card k ^ N := Nat.one_lt_pow (by omega) Fintype.one_lt_card
  rw [← hpow m]
  exact pow_eq_zero_of_le (Nat.lt_pow_self h1).le hm

theorem isReduced_frobeniusImage (hN : ∀ x : Matrix β β Λ, (x ^ Fintype.card k ^ N) ^ Fintype.card k ^ N = x ^ Fintype.card k ^ N)
    (hN1 : 1 ≤ N) : IsReduced (MatrixSubalgebraCharP a hq ha N) :=
  ⟨fun y hy => Subtype.ext (eq_zero_of_isNilpotent_frobeniusImage a hq ha N hN hN1 y.2 (hy.map (MatrixSubalgebraCharP a hq ha N).val))⟩

end

def IndexedMatrixSet (q N : ℕ) : Set (Matrix β β Λ) := (fun v => v ^ q ^ N) '' (MatrixSubmoduleOne a : Set (Matrix β β Λ))

theorem powerSet_subset_basisSpan (ha : FAlg a) {q : ℕ} (hq : 1 ≤ q) (N : ℕ) : IndexedMatrixSet a q N ⊆ MatrixSubmoduleOne a := by
  rintro _ ⟨v, hv, rfl⟩
  exact pow_mem_basisSpan a ha hv (Nat.one_le_pow _ _ hq)

section
variable [Nonempty β] {p n : ℕ} [Fact p.Prime] [CharP Λ p] (hq : Fintype.card k = p ^ n) (ha : FAlg a) (N : ℕ)

theorem powerSet_subset_frobeniusImage : IndexedMatrixSet a (Fintype.card k) N ⊆ MatrixSubalgebraCharP a hq ha N := by
  rintro _ ⟨v, hv, rfl⟩
  exact pow_card_pow_mem_frobeniusImage a hq ha N (basisSpan_le_unitalSpan a hv)

theorem frobeniusImage_mul_mem_span_powers {y : Matrix β β Λ} (hy : y ∈ MatrixSubalgebraCharP a hq ha N) {z : Matrix β β Λ}
    (hz : z ∈ Submodule.span Λ (IndexedMatrixSet a (Fintype.card k) N)) :
    y * z ∈ Submodule.span Λ (IndexedMatrixSet a (Fintype.card k) N) := by
  obtain ⟨x, hx, rfl⟩ := hy
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, hv, rfl⟩ := hz
    rw [← (commute_of_mem_unitalSpan a ha hx (basisSpan_le_unitalSpan a hv)).mul_pow]
    exact Submodule.subset_span ⟨x * v, unitalSpan_mul_mem_basisSpan a ha hx hv, rfl⟩
  | zero => simp
  | add z z' _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
  | smul r z _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

theorem frobeniusImage_mul_mem_smul_sup_span_powers (I : Ideal Λ) {y : Matrix β β Λ} (hy : y ∈ MatrixSubalgebraCharP a hq ha N) {z : Matrix β β Λ}
    (hz : z ∈ I • MatrixSubmoduleOne a ⊔ Submodule.span Λ (IndexedMatrixSet a (Fintype.card k) N)) :
    y * z ∈ I • MatrixSubmoduleOne a ⊔ Submodule.span Λ (IndexedMatrixSet a (Fintype.card k) N) := by
  obtain ⟨z1, h1, z2, h2, rfl⟩ := Submodule.mem_sup.mp hz
  rw [mul_add]
  refine Submodule.add_mem_sup ?_ (frobeniusImage_mul_mem_span_powers a hq ha N hy h2)
  refine Submodule.smul_induction_on h1 (fun r hr v hv => ?_) (fun u w hu hw => ?_)
  · rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr (unitalSpan_mul_mem_basisSpan a ha (mem_unitalSpan_of_mem_frobeniusImage a hq ha N hy) hv)
  · rw [mul_add]; exact Submodule.add_mem _ hu hw

include hq ha in
theorem pow_card_pow_mem_span_generator_powers (K : ℕ) {y : Matrix β β Λ} (hy : y ∈ MatrixSubmoduleZero a) :
    y ^ Fintype.card k ^ K ∈ Submodule.span Λ (Set.range fun c => AssociatedMatrixFamily a c ^ Fintype.card k ^ K) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    exact Submodule.subset_span ⟨c, rfl⟩
  | zero => rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]; exact Submodule.zero_mem _
  | add y y' hy hy' h1 h2 => rw [frobenius_add_of_mem_unitalSpan a hq ha K hy hy']; exact Submodule.add_mem _ h1 h2
  | smul r y _ h => rw [smul_pow]; exact Submodule.smul_mem _ _ h

theorem frobeniusImage_mem_span_generator_powers {K : ℕ} (hK : K ≤ N) {y : Matrix β β Λ} (hy : y ∈ MatrixSubalgebraCharP a hq ha N) :
    y ∈ Submodule.span Λ (Set.range fun c => AssociatedMatrixFamily a c ^ Fintype.card k ^ K) := by
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [pow_add, pow_mul]
  exact pow_card_pow_mem_span_generator_powers a hq ha K (pow_mem_unitalSpan a ha hx _)

end
end core2

theorem nakayama_idempotent_mul_mem {Λ M : Type*} [CommRing Λ] [Ring M] [Algebra Λ M] (I : Ideal Λ) (hI : ∀ r ∈ I, IsNilpotent r)
    (V L : Submodule Λ M) (hV : V.FG) (e : M) (he : e * e = e) (hL : ∀ z ∈ L, e * z ∈ L)
    (hQ : ∀ v ∈ V, e * v ∈ I • V ⊔ L) : ∀ v ∈ V, e * v ∈ L := by
  let μ := LinearMap.mulLeft Λ e
  have key : V.map μ ≤ L := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (hV.map μ)
    · intro r hr
      rw [Ideal.mem_jacobson_bot]
      intro y
      exact ((Commute.all r y).isNilpotent_mul_right (hI r hr)).isUnit_add_one
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hQ v hv)
      have h1 : μ v = e * z + e * y := by
        show e * v = _
        calc e * v = (e * e) * v := by rw [he]
          _ = e * (y + z) := by rw [mul_assoc, hyz]
          _ = e * z + e * y := by rw [mul_add, add_comm]
      rw [h1]
      refine Submodule.add_mem_sup (hL z hz) ?_
      refine Submodule.smul_induction_on hy (fun r hr w hw => ?_) (fun u w hu hw => ?_)
      · rw [mul_smul_comm]
        exact Submodule.smul_mem_smul hr ⟨w, hw, rfl⟩
      · rw [mul_add]; exact Submodule.add_mem _ hu hw
  intro v hv
  exact key ⟨v, hv, rfl⟩

end MumfordTateTateForms.LU
