import Gln.ForMathlib.CommutativeAlgebra.Localization.Specialization
import Gln.ForMathlib.Elimination.Polynomial.Combination
import Gln.ForMathlib.Growth.Scale
import Gln.ForMathlib.Polynomial.Multivariate.TotalDegree
later_mathlib

open MvPolynomial Set

namespace Size

variable {R R' ι τ : Type*} [CommRing R] [CommRing R']

def PolySizeLE (g : ℕ) (P : MvPolynomial ι ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) (t : ι → R) : Prop :=
  ∃ H : MvPolynomial ι ℤ, H ≠ 0 ∧ PolySizeLE e H ∧ aeval t H = 0

def IsAlgebraicOfSize (g : ℕ) (y : ι → R) (x : R) : Prop :=
  Exceptional g fun o : Option ι => o.elim x y

def smallPolyValues (g : ℕ) (S : Set R) : Set R :=
  {a | IsSignedMonomialSum S (2 ^ g) g a}

noncomputable def smallPolysOver (g : ℕ) (S : Set R) (τ : Type*) : Set (MvPolynomial τ R) :=
  smallPolyValues g (C '' S ∪ range X)

def HasSmallRelation (g : ℕ) (S : Set R) (t : τ → R) : Prop :=
  ∃ P ∈ smallPolysOver g S τ, P ≠ 0 ∧ eval t P = 0

def smallRoots (g : ℕ) (S : Set R) : Set R :=
  {a | ∃ P ∈ smallPolyValues g (insert Polynomial.X (Polynomial.C '' S)), P ≠ 0 ∧ P.IsRoot a}

def boundedFractions (g : ℕ) (S : Set R) : Set R :=
  {a | ∃ p ∈ smallPolyValues g S, ∃ q ∈ smallPolyValues g S, q ≠ 0 ∧ q * a = p}

variable {σ : GrowthScale} {s t g g' : ℕ} {S T : Set R} {a b : R}

theorem PolySizeLE.natAbs_coeff_le {P : MvPolynomial ι ℤ} (hP : PolySizeLE g P) (m : ι →₀ ℕ) :
    (P.coeff m).natAbs ≤ 2 ^ g := by
  simpa using (Finset.sum_le_sum_of_ne_zero (s := {m}) (by simp)).trans hP.2

theorem IsSignedMonomialSum.mem_smallPolyValues {N d : ℕ} (ha : IsSignedMonomialSum S N d a)
    (hN : N ≤ 2 ^ g) (hd : d ≤ g) : a ∈ smallPolyValues g S :=
  ha.mono hN hd

theorem map_mem_smallPolyValues {F : Type*} [FunLike F R R'] [RingHomClass F R R'] (φ : F)
    {S' : Set R'}
    (hS : MapsTo φ S S') (ha : a ∈ smallPolyValues g S) : φ a ∈ smallPolyValues g S' :=
  ha.map_of_degree_one φ fun _ hx => .of_mem (hS hx)

theorem smallPolyValues_mono (hg : g ≤ g') (hS : S ⊆ T) :
    smallPolyValues g S ⊆ smallPolyValues g' T := fun _ ha =>
  map_mem_smallPolyValues (RingHom.id R) hS (ha.mem_smallPolyValues (by gcongr) hg)

theorem mem_smallPolyValues_range_X {P : MvPolynomial ι ℤ} :
    P ∈ smallPolyValues g (range X) ↔ PolySizeLE g P :=
  isSignedMonomialSum_range_X

theorem image_smallPolyValues (φ : R →+* R') :
    φ '' smallPolyValues g S = smallPolyValues g (φ '' S) :=
  Subset.antisymm (image_subset_iff.2 fun _ => map_mem_smallPolyValues φ (mapsTo_image φ S))
    fun _ ha => ha.exists_map_eq φ

theorem mem_smallPolyValues_range {x : ι → R} :
    a ∈ smallPolyValues g (range x) ↔ ∃ P : MvPolynomial ι ℤ, PolySizeLE g P ∧ aeval x P = a :=
  isSignedMonomialSum_range

theorem smallPolyValues_subset_subring {A : Type*} [SetLike A R] [SubringClass A R] {B : A}
    (h : S ⊆ B) : smallPolyValues g S ⊆ B := fun _ ha => ha.mem_of_subset h

theorem mem_smallPolyValues_self (hg : 1 ≤ g) (ha : a ∈ S) : a ∈ smallPolyValues g S :=
  (IsSignedMonomialSum.of_mem ha).mem_smallPolyValues Nat.one_le_two_pow hg

theorem intCast_mem_smallPolyValues {n : ℤ} (hn : n.natAbs ≤ 2 ^ g) :
    (n : R) ∈ smallPolyValues g S :=
  (IsSignedMonomialSum.intCast n).mem_smallPolyValues hn g.zero_le

theorem zero_mem_smallPolyValues : (0 : R) ∈ smallPolyValues g S :=
  IsSignedMonomialSum.zero_of_le

theorem one_mem_smallPolyValues : (1 : R) ∈ smallPolyValues g S :=
  IsSignedMonomialSum.one.mem_smallPolyValues Nat.one_le_two_pow g.zero_le

theorem natCast_mem_smallPolyValues_of_le_two_pow {n : ℕ} (hn : n ≤ 2 ^ g) :
    (n : R) ∈ smallPolyValues g S := by
  simpa using intCast_mem_smallPolyValues (n := n) hn

theorem natCast_mem_smallPolyValues {n : ℕ} (hn : n ≤ g) : (n : R) ∈ smallPolyValues g S :=
  natCast_mem_smallPolyValues_of_le_two_pow (hn.trans Nat.lt_two_pow_self.le)

theorem mem_smallPolyValues_empty :
    a ∈ smallPolyValues g ∅ ↔ ∃ n : ℤ, n.natAbs ≤ 2 ^ g ∧ (n : R) = a := by
  refine ⟨fun ha => ?_, fun ⟨n, hn, eq⟩ => eq ▸ intCast_mem_smallPolyValues hn⟩
  rw [← range_eq_empty (Empty.elim : Empty → R), mem_smallPolyValues_range] at ha
  obtain ⟨P, hP, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := C_surjective Empty P
  exact ⟨n, by simpa only [coeff_zero_C] using hP.natAbs_coeff_le 0, by simp⟩

theorem exists_natCast_of_mem_smallPolyValues_empty (ha : a ∈ smallPolyValues g ∅)
    (ne_zero : a ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ g ∧ (a = N ∨ a = -N) := by
  obtain ⟨n, hn, rfl⟩ := mem_smallPolyValues_empty.1 ha
  refine ⟨n.natAbs, Int.natAbs_pos.2 fun zero => ne_zero (by simp [zero]), hn, ?_⟩
  obtain ⟨N, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

theorem ofNat_mem_smallPolyValues {n : ℕ} [n.AtLeastTwo] (hn : n ≤ g) :
    (ofNat(n) : R) ∈ smallPolyValues g S :=
  natCast_mem_smallPolyValues hn

theorem neg_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) : -a ∈ smallPolyValues g S :=
  ha.neg

theorem add_mem_smallPolyValues_succ (ha : a ∈ smallPolyValues g S)
    (hb : b ∈ smallPolyValues g S) : a + b ∈ smallPolyValues (g + 1) S :=
  (ha.add hb).mem_smallPolyValues (by omega) g.le_succ

theorem sub_mem_smallPolyValues_succ (ha : a ∈ smallPolyValues g S)
    (hb : b ∈ smallPolyValues g S) : a - b ∈ smallPolyValues (g + 1) S :=
  (ha.sub hb).mem_smallPolyValues (by omega) g.le_succ

theorem mul_mem_smallPolyValues_add (ha : a ∈ smallPolyValues g S)
    (hb : b ∈ smallPolyValues g' S) : a * b ∈ smallPolyValues (g + g') S :=
  (ha.mul hb).mem_smallPolyValues (pow_add 2 g g').ge le_rfl

theorem sum_mem_smallPolyValues_add {I : Finset ι} {u : ι → R} (hI : I.card ≤ 2 ^ g')
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues g S) : ∑ i ∈ I, u i ∈ smallPolyValues (g' + g) S :=
  (IsSignedMonomialSum.sum hu).mem_smallPolyValues (by simpa [pow_add] using hI) le_add_self

theorem prod_mem_smallPolyValues_mul {I : Finset ι} {u : ι → R}
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues g S) :
    ∏ i ∈ I, u i ∈ smallPolyValues (I.card * g) S := by
  induction I using Finset.cons_induction with
  | empty => exact one_mem_smallPolyValues
  | cons i I hi ih =>
    rw [Finset.forall_mem_cons] at hu
    rw [Finset.prod_cons, Finset.card_cons, add_one_mul, add_comm]
    exact mul_mem_smallPolyValues_add hu.1 (ih hu.2)

theorem prod_pow_mem_smallPolyValues [Fintype ι] {u : ι → R} {n : ι → ℕ} (hu : ∀ i, u i ∈ S)
    (hn : ∀ i, n i ≤ g) : ∏ i, u i ^ n i ∈ smallPolyValues (Fintype.card ι * g) S :=
  prod_mem_smallPolyValues_mul fun i _ ↦
    (IsSignedMonomialSum.pow_of_mem (hu i) _).mem_smallPolyValues Nat.one_le_two_pow (hn i)

theorem exists_mem_smallPolyValues_of_mem_closure (ha : a ∈ Subring.closure S) :
    ∃ g, a ∈ smallPolyValues g S := by
  obtain ⟨P, rfl⟩ : a ∈ (aeval (R := ℤ) (Subtype.val : S → R)).range := by
    rwa [← Algebra.adjoin_eq_range, Algebra.adjoin_int]
  let g := P.totalDegree + ∑ m ∈ P.support, (P.coeff m).natAbs
  have size : PolySizeLE g P := ⟨le_self_add, le_add_self.trans g.lt_two_pow_self.le⟩
  exact ⟨g, smallPolyValues_mono le_rfl Subtype.range_coe.subset
    (mem_smallPolyValues_range.2 ⟨P, size, rfl⟩)⟩

theorem pow_mem_smallPolyValues_mul (ha : a ∈ smallPolyValues g S) (n : ℕ) :
    a ^ n ∈ smallPolyValues (n * g) S := by
  simpa using prod_mem_smallPolyValues_mul (I := Finset.range n) fun _ _ => ha

theorem sub_mem_smallPolyValues_one (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ smallPolyValues 1 S :=
  IsSignedMonomialSum.sub (.of_mem ha) (.of_mem hb)

theorem one_sub_mem_smallPolyValues_one (ha : a ∈ S) : 1 - a ∈ smallPolyValues 1 S :=
  IsSignedMonomialSum.sub (.mono .one le_rfl zero_le_one) (.of_mem ha)

theorem smallPolyValues_insert_zero : smallPolyValues g (insert 0 S) = smallPolyValues g S :=
  Subset.antisymm
    (fun _ ha => ha.map_of_degree_one (RingHom.id R)
      (forall_mem_insert.2 ⟨.zero_of_le, fun _ => .of_mem⟩))
    (smallPolyValues_mono le_rfl (subset_insert 0 S))

theorem smallPolyValues_smallPolyValues_subset :
    smallPolyValues g (smallPolyValues g' S) ⊆ smallPolyValues (g * (g' + 1)) S := fun _ ha =>
  (ha.map (RingHom.id R) (by positivity) fun _ => id).mem_smallPolyValues
    (le_of_eq (by ring)) (Nat.mul_le_mul_left g g'.le_succ)

theorem pow_mul_mem_smallPolyValues_of_mul_mem {U T : Set R} {δ a : R} (hδ : δ ∈ T)
    (hU : ∀ u ∈ U, δ * u ∈ T) (ha : a ∈ smallPolyValues g U) :
    δ ^ g * a ∈ smallPolyValues g T := by
  simpa [smallPolyValues] using
    ha.pow_mul_map (RingHom.id R) (.of_mem hδ) fun u hu => .of_mem (hU u hu)

theorem ncard_isSignedMonomialSum_le (hS : S.Finite) {d : ℕ} (hd : d ≤ g) :
    {a | IsSignedMonomialSum S (2 ^ g) d a}.Finite ∧
    {a | IsSignedMonomialSum S (2 ^ g) d a}.ncard ≤ 2 ^ ((g + 2) * (d + 1) ^ S.ncard) := by
  classical
  have := hS.fintype
  obtain ⟨T, card_le, mem⟩ :=
    exists_finset_card_le_of_totalDegree_le (σ := S) (Finset.Icc (-2 ^ g : ℤ) (2 ^ g)) d
  have subset :
      {a | IsSignedMonomialSum S (2 ^ g) d a} ⊆ T.image (aeval Subtype.val) := fun a ha => by
    obtain ⟨P, ⟨degree_le, norm_le⟩, rfl⟩ :=
      (isSignedMonomialSum_range (x := ((↑) : S → R))).1 (by simpa using ha)
    refine Finset.mem_image_of_mem _ (mem P degree_le fun m => ?_)
    rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
    exact_mod_cast PolySizeLE.natAbs_coeff_le ⟨degree_le.trans hd, norm_le⟩ m
  have card_Icc : (Finset.Icc (-2 ^ g : ℤ) (2 ^ g)).card ≤ 2 ^ (g + 2) := by
    have : (1 : ℤ) ≤ 2 ^ g := one_le_pow₀ one_le_two
    rw [Int.card_Icc, Int.toNat_le]
    push_cast
    linarith [pow_add (2 : ℤ) g 2]
  refine ⟨(Finset.finite_toSet _).subset subset, (ncard_le_ncard subset).trans ?_⟩
  calc _ ≤ T.card := by grw [ncard_coe_finset, Finset.card_image_le]
    _ ≤ (2 ^ (g + 2)) ^ (d + 1) ^ Fintype.card S := by grw [card_le, card_Icc]
    _ = _ := by rw [pow_mul, ncard_eq_toFinset_card', toFinset_card]

theorem ncard_smallPolyValues_le (hS : S.Finite) :
    (smallPolyValues g S).Finite ∧
      (smallPolyValues g S).ncard ≤ 2 ^ ((g + 2) * (g + 1) ^ S.ncard) :=
  ncard_isSignedMonomialSum_le hS g.le_refl

theorem ncard_smallPolyValues_le_two_pow (hS : S.Finite) (card : S.ncard ≤ σ.dim (s + 1)) :
    (smallPolyValues (σ s) S).ncard ≤ 2 ^ σ (s + 3) :=
  (ncard_smallPolyValues_le hS).2.trans <| Nat.pow_le_pow_right two_pos <| GrowthScale.mul_le
    (GrowthScale.add_le (σ.mono s.le_succ) (σ.two_le _))
    (GrowthScale.pow_le_size_succ_of_le_dim (GrowthScale.add_le le_rfl (σ.one_le s)) card)

theorem mem_smallPolyValues_of_le (ha : a ∈ smallPolyValues (σ s) S) (hst : s ≤ t) :
    a ∈ smallPolyValues (σ t) S :=
  smallPolyValues_mono (σ.mono hst) Subset.rfl ha

theorem mem_smallPolyValues_of_mem (ha : a ∈ S) :
    a ∈ smallPolyValues (σ s) S := mem_smallPolyValues_self (σ.one_le s) ha

theorem add_mem_smallPolyValues (ha : a ∈ smallPolyValues (σ s) S)
    (hb : b ∈ smallPolyValues (σ s) S) :
    a + b ∈ smallPolyValues (σ (s + 1)) S :=
  smallPolyValues_mono (GrowthScale.add_le le_rfl (σ.one_le s)) Subset.rfl
    (add_mem_smallPolyValues_succ ha hb)

theorem sub_mem_smallPolyValues (ha : a ∈ smallPolyValues (σ s) S)
    (hb : b ∈ smallPolyValues (σ s) S) :
    a - b ∈ smallPolyValues (σ (s + 1)) S :=
  sub_eq_add_neg a b ▸ add_mem_smallPolyValues ha (neg_mem_smallPolyValues hb)

theorem mul_mem_smallPolyValues (ha : a ∈ smallPolyValues (σ s) S)
    (hb : b ∈ smallPolyValues (σ s) S) :
    a * b ∈ smallPolyValues (σ (s + 1)) S :=
  smallPolyValues_mono (GrowthScale.add_le le_rfl le_rfl) Subset.rfl
    (mul_mem_smallPolyValues_add ha hb)

theorem pow_mem_smallPolyValues {n : ℕ} (ha : a ∈ smallPolyValues (σ s) S) (hn : n ≤ σ s) :
    a ^ n ∈ smallPolyValues (σ (s + 1)) S :=
  smallPolyValues_mono (GrowthScale.mul_le hn le_rfl) Subset.rfl
    (pow_mem_smallPolyValues_mul ha n)

theorem sum_mem_smallPolyValues {I : Finset ι} {u : ι → R} (hI : I.card ≤ 2 ^ σ s)
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues (σ s) S) :
    ∑ i ∈ I, u i ∈ smallPolyValues (σ (s + 1)) S :=
  smallPolyValues_mono (GrowthScale.add_le le_rfl le_rfl) Subset.rfl
    (sum_mem_smallPolyValues_add hI hu)

theorem prod_mem_smallPolyValues {I : Finset ι} {u : ι → R} (hI : I.card ≤ σ s)
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues (σ s) S) :
    ∏ i ∈ I, u i ∈ smallPolyValues (σ (s + 1)) S :=
  smallPolyValues_mono (GrowthScale.mul_le hI le_rfl) Subset.rfl
    (prod_mem_smallPolyValues_mul hu)

theorem det_mem_smallPolyValues_card_mul [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R}
    (hM : ∀ i j, M i j ∈ smallPolyValues g S) :
    M.det ∈ smallPolyValues (Fintype.card ι * (g + Fintype.card ι)) S := by
  rw [Matrix.det_apply, mul_add, add_comm]
  refine sum_mem_smallPolyValues_add ?_ fun π _ => ?_
  · grw [Finset.card_univ, Fintype.card_perm, Nat.factorial_le_pow, pow_mul, ← Nat.lt_two_pow_self]
  · have prod := prod_mem_smallPolyValues_mul (I := Finset.univ) fun i _ => hM (π i) i
    rcases Int.units_eq_one_or π.sign with sign | sign
    · simpa [sign] using prod
    · simpa [sign] using neg_mem_smallPolyValues prod

theorem det_mem_smallPolyValues_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : ∀ i j, M i j ∈ smallPolyValues g S) :
    M.det ∈ smallPolyValues (n * (g + n)) S := by
  simpa using det_mem_smallPolyValues_card_mul hM

theorem det_mem_smallPolyValues [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R}
    (hι : Fintype.card ι ≤ σ s)
    (hM : ∀ i j, M i j ∈ smallPolyValues (σ s) S) : M.det ∈ smallPolyValues (σ (s + 2)) S :=
  smallPolyValues_mono (GrowthScale.mul_le (GrowthScale.le_size_of_level_le hι s.le_succ)
    (GrowthScale.add_le le_rfl hι)) Subset.rfl
    (det_mem_smallPolyValues_card_mul hM)

theorem adjugate_mem_smallPolyValues_card_mul [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R}
    (hM : ∀ i j, M i j ∈ smallPolyValues g S) (i j : ι) :
    M.adjugate i j ∈ smallPolyValues (Fintype.card ι * (g + Fintype.card ι)) S := by
  rw [Matrix.adjugate_apply]
  refine det_mem_smallPolyValues_card_mul fun k l => ?_
  rw [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [one_mem_smallPolyValues, zero_mem_smallPolyValues, hM k l]

theorem sum_mem_smallPolyValues_add_card {I : Finset ι} {u : ι → R}
    (hu : ∀ i ∈ I, u i ∈ smallPolyValues g S) :
    ∑ i ∈ I, u i ∈ smallPolyValues (g + I.card) S :=
  add_comm g _ ▸ sum_mem_smallPolyValues_add Nat.lt_two_pow_self.le hu

theorem mul_apply_mem_smallPolyValues_add [Fintype ι] {κ : Type*} {M : Matrix κ ι R}
    {N : Matrix ι τ R}
    (hM : ∀ i j, M i j ∈ smallPolyValues g S) (hN : ∀ i j, N i j ∈ smallPolyValues g' S) (i : κ)
    (j : τ) : (M * N) i j ∈ smallPolyValues (g + g' + Fintype.card ι) S :=
  sum_mem_smallPolyValues_add_card fun k _ => mul_mem_smallPolyValues_add (hM i k) (hN k j)

theorem resultant_mem_smallPolyValues {p q : Polynomial R}
    (hp : ∀ i, p.coeff i ∈ smallPolyValues g S)
    (hq : ∀ i, q.coeff i ∈ smallPolyValues g S) (m n : ℕ) :
    p.resultant q m n ∈ smallPolyValues ((m + n) * (g + (m + n))) S := by
  refine det_mem_smallPolyValues_mul fun i j ↦ ?_
  induction j using Fin.addCases <;>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp only [hp, hq, zero_mem_smallPolyValues]

theorem mem_smallPolyValues_trans (ha : a ∈ smallPolyValues (σ s) T)
    (hT : T ⊆ smallPolyValues (σ s) S) :
    a ∈ smallPolyValues (σ (s + 2)) S :=
  smallPolyValues_mono
    (GrowthScale.mul_le (σ.mono s.le_succ) (GrowthScale.add_le le_rfl (σ.one_le s))) Subset.rfl
    (smallPolyValues_smallPolyValues_subset (smallPolyValues_mono le_rfl hT ha))

theorem map_mem_smallPolyValues_of_leibniz {A : Type*} [CommRing A] (φ : A →+* R) (δ : A →+ R)
    (leibniz : ∀ p q, δ (p * q) = φ p * δ q + φ q * δ p) {G : Set A} {p : A} {g' l : ℕ}
    (hφ : MapsTo φ G S) (hδ : MapsTo δ G (smallPolyValues g' S)) (hp : p ∈ smallPolyValues g G)
    (hl : g ≤ 2 ^ l) :
    δ p ∈ smallPolyValues (g + g' + l) S := by
  have key {N d : ℕ} {p : A} (hp : IsSignedMonomialSum G N d p) :
      IsSignedMonomialSum S (N * 2 ^ g' * d) (d + g') (δ p) := by
    induction hp with
    | zero => simpa using .zero_of_le
    | one => simpa [show δ 1 = 0 by simpa using leibniz 1 1] using .zero_of_le
    | neg _ ih => simpa using ih.neg
    | add _ _ ih ih' => simpa [add_mul] using ih.add ih'
    | mono _ hN hd ih => exact ih.mono (by gcongr) (by gcongr)
    | @mul_left N d x q hx hq ih =>
      have image : IsSignedMonomialSum S N d (φ q) :=
        hq.map_of_degree_one φ fun _ hy => .of_mem (hφ hy)
      rw [leibniz, mul_add_one]
      exact ((ih.mul_left (hφ hx)).mono le_rfl (by omega)).add
        ((image.mul (hδ hx)).mono le_rfl (by omega))
  exact (key hp).mem_smallPolyValues (by grw [pow_add, pow_add, ← hl]) le_self_add

theorem derivation_mem_smallPolyValues_add {k : Type*} [CommRing k] [Algebra k R]
    (D : Derivation k R R)
    {g' l : ℕ} (ha : a ∈ smallPolyValues g S) (hD : MapsTo D S (smallPolyValues g' S))
    (hl : g ≤ 2 ^ l) :
    D a ∈ smallPolyValues (g + g' + l) S :=
  map_mem_smallPolyValues_of_leibniz (.id R) D D.leibniz (mapsTo_id S) hD ha hl

end Size
