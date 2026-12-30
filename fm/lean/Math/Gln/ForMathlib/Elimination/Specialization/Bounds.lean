import Gln.ForMathlib.Elimination.Ideal.Cramer
import Gln.ForMathlib.Elimination.Polynomial.BoundedMultiple
import Gln.ForMathlib.Elimination.Quotient
import Gln.ForMathlib.Elimination.Root.Bound
import Gln.ForMathlib.LinearAlgebra.Determinant.MaximalDeterminantBasis
later_mathlib

open Set Polynomial Pointwise

theorem Polynomial.eval_prodMk {R R' : Type*} [Semiring R] [Semiring R'] (P : (R × R')[X]) (x y) :
    P.eval (x, y) = (P.eval₂ (.fst R R') x, P.eval₂ (.snd R R') y) := by
  induction P using Polynomial.induction_on' <;> simp [Prod.ext_iff, *]

open Classical in
theorem Polynomial.exists_sum_add_sum_eq_prod {K : Type*} [Field K] [IsAlgClosed K] {f : K[X]}
    (ne : f ≠ 0) {p q : f.roots → K[X]} {b : f.roots → K} {n : ℕ}
    (degree : ∀ β, (b β • p β + q β).natDegree ≤ n) (root : ∀ β, (b β • p β + q β).IsRoot β) :
    ∃ a : Fin (f.natDegree * n + 1) → K,
      ∑ I : {I // I ≠ ∅}, (-∏ β ∈ I.1, b β) • ((∏ β ∈ I.1, p β) * ∏ β ∈ I.1ᶜ, q β) +
        ∑ l, a l • (f * X ^ l.1) = ∏ β, q β := by
  obtain ⟨u, eq⟩ : f ∣ ∏ β, (b β • p β + q β) := by
    conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots, ← Multiset.map_univ]
    rw [C_mul_dvd (by simpa)]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun β _ ↦ dvd_iff_isRoot.2 (root β)
  have lt : u.natDegree < f.natDegree * n + 1 := by
    grw [natDegree_le_natDegree (degree_le_mul_left u ne), mul_comm u, ← eq, natDegree_prod_le,
      degree, ← card_roots']
    simp
  have multiples : ∑ l : Fin (f.natDegree * n + 1), u.coeff l • (f * X ^ l.1) = f * u := by
    conv_rhs => rw [u.as_sum_range_C_mul_X_pow' lt, Finset.sum_range, Finset.mul_sum]
    simp only [mul_left_comm f, smul_eq_C_mul]
  refine ⟨(u.coeff ·), ?_⟩
  rw [multiples, ← eq, Fintype.prod_add, Fintype.sum_eq_add_sum_subtype_ne _ (∅ : Finset _)]
  simp [Finset.prod_smul]

namespace Size

variable {K K' Γ Γ' ι κ : Type*} [Field K] [Field K'] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] [Fintype ι] {σ : GrowthScale} {s t g g' k m n N : ℕ}
  {G H : Set (K × K')}

local notation "𝒫" g:max S:max => Size.smallPolyValues g (insert X (C '' S))

theorem taylor_coeff_mem_smallPolyValues {A : Type*} [CommRing A] {S : Set A} {P : A[X]}
    (small : P ∈ 𝒫 (σ s) S) (α : A) (k : ℕ) :
    (taylor α P).coeff k ∈ smallPolyValues (σ (s + 3)) (insert α S) := by
  refine polynomial_coeff_mem_smallPolyValues (mem_smallPolyValues_trans
    (map_mem_smallPolyValues (taylorAlgHom α) (mapsTo_image ..) (by small)) ?_) k
  rintro _ ⟨_, rfl | ⟨b, hb, rfl⟩, rfl⟩ <;> simp [-image_insert_eq] <;> small

local notation "ψ" => map (RingHom.snd K K')

theorem SameRelations.eq_zero_of_map_snd (alike : SameRelations g G) {P : (K × K')[X]}
    (small : P ∈ 𝒫 g G) (zero : ψ P = 0) : P = 0 := by
  ext j : 1
  have second : (P.coeff j).2 = 0 := by simpa using congr(($zero).coeff j)
  exact show P.coeff j = 0 from Prod.ext ((alike _ (polynomial_coeff_mem_smallPolyValues small j)).2 second) second

theorem SameRelations.cramer (alike : SameRelations (σ (s + 5)) G) (few : n ≤ σ s)
    {u : Fin n → (K × K')[X]} (hu : ∀ l, u l ∈ 𝒫 (σ s) G) {w : (K × K')[X]} (hw : w ∈ 𝒫 (σ s) G)
    (independent : LinearIndependent K' fun l ↦ ψ (u l)) {y : Fin n → K'}
    (eq : ∑ l, y l • ψ (u l) = ψ w) :
    ∃ q ∈ Size.smallPolyValues (σ (s + 2)) G, q.2 ≠ 0 ∧ ∃ e : Fin n → K × K',
      (∀ l, e l ∈ Size.smallPolyValues (σ (s + 2)) G ∧ (e l).2 = q.2 * y l) ∧
        ∑ l, C (e l) * u l = C q * w := by
  have injective : Function.Injective (LinearMap.pi (lcoeff K')) := fun _ _ eq ↦ by
    ext j
    exact congrFun eq j
  have rule : HasSmallLinearRelations (σ s)
      (RingHom.snd K K' '' Size.smallPolyValues (σ (s + 2)) G) (ψ '' 𝒫 (σ s) G) := by
    rw [image_smallPolyValues, image_polynomialMap_smallPolyValues]
    exact ((hasSmallLinearRelations_pi ℕ (σ.two_mul_sq_le s)).preimage _ injective).mono le_rfl
      fun _ ↦ polynomial_coeff_mem_smallPolyValues
  obtain ⟨_, ⟨q, hq, rfl⟩, ne,
      multiple : ∀ l, ∃ e ∈ Size.smallPolyValues (σ (s + 2)) G, e.2 = q.2 * y l⟩ :=
    rule.exists_mul_mem n few _ (fun l ↦ ⟨_, hu l, rfl⟩) independent y
      ⟨-w, neg_mem_smallPolyValues hw, by simp [eq]⟩
  choose e he partner using multiple
  have second : ψ (∑ l, C (e l) * u l - C q * w) = 0 := by
    simp [partner, ← eq, Finset.mul_sum, smul_eq_C_mul, mul_assoc, Polynomial.map_sum]
  exact ⟨q, hq, ne, e, fun l ↦ ⟨he l, partner l⟩,
    sub_eq_zero.1 (alike.eq_zero_of_map_snd (by small) second)⟩

variable (K K' Γ Γ' N) in
structure PartnerBounds where
  abs : K →*₀ Γ
  abs' : K' →*₀ Γ'
  bounds : Set (K × K')
  finite : bounds.Finite
  ne_zero : ∀ u ∈ bounds, u.2 ≠ 0
  tolerance : Γ'
  one_le : 1 ≤ tolerance
  exists_le : ∃ θ ∈ insert 1 bounds, (∀ u ∈ boundedElements abs N, abs u ≤ abs θ.1) ∧
    ∀ u ∈ boundedElements abs' N, abs' (θ.2 * u) ≤ 1

namespace PartnerBounds

variable {ℬ : PartnerBounds K K' Γ Γ' N} {a a₁ z : K} {b b₁ : K'} {u : K × K'}

local notation "v" => ℬ.abs
local notation "v'" => ℬ.abs'
local notation "V" => ℬ.bounds
local notation "E" => ℬ.tolerance

variable (ℬ g G) in
@[mk_iff respectsBounds_def]
structure RespectsBounds : Prop where
  sameRelations : SameRelations g G
  le : ∀ x ∈ boundedFractions g G, ∀ k ≤ g, ∀ u ∈ V ^ k, v x.1 ≤ v u.1 → v' x.2 ≤ E * v' u.2

variable (ℬ m a b) in
def Forbids : Prop := a = 0 ∨ b = 0 ∨ ∃ k ≤ m, ∃ u ∈ V ^ k, v a ≤ v u.1 ∧ E * v' (u.2 * b) < 1

theorem snd_ne_zero (hu : u ∈ V ^ k) : u.2 ≠ 0 := by
  obtain ⟨f, hf, rfl⟩ := mem_pow_iff_prod.1 hu
  simp [Prod.snd_prod, Finset.prod_eq_zero_iff, ℬ.ne_zero _ (hf _)]

theorem Forbids.mul_of_mem_pow (h : ℬ.Forbids m a b) (hu : u ∈ V ^ k) (ha : v a₁ ≤ v u.1)
    (hb : v' (u.2 * b₁) ≤ 1) (le : k + m ≤ n) : ℬ.Forbids n (a₁ * a) (b₁ * b) := by
  obtain rfl | rfl | ⟨j, hj, w, hw, a_le, lt⟩ := h
  · exact .inl (mul_zero _)
  · exact .inr (.inl (mul_zero _))
  refine .inr (.inr ⟨k + j, by omega, u * w, ?_, ?_, ?_⟩)
  · simpa only [pow_add] using mul_mem_mul hu hw
  · simpa using mul_le_mul' ha a_le
  · grw [Prod.snd_mul, mul_mul_mul_comm, map_mul, hb, one_mul, lt]

theorem Forbids.of_isBoundedMultiple (h : ℬ.Forbids m a b) (ha : IsBoundedMultiple v N a₁ a)
    (hb : IsBoundedMultiple v' N b₁ b) (lt : m < n) : ℬ.Forbids n a₁ b₁ := by
  obtain ⟨⟨u, hu, rfl⟩, u', hu', rfl⟩ := And.intro ha hb
  obtain ⟨θ, rfl | mem, le, le'⟩ := ℬ.exists_le
  · exact h.mul_of_mem_pow (k := 0) rfl (le u hu) (le' u' hu') (by omega)
  · exact h.mul_of_mem_pow (k := 1) (by simpa) (le u hu) (le' u' hu') (by omega)

theorem Forbids.neg (h : ℬ.Forbids m a b) (le : m ≤ n) : ℬ.Forbids n a (-b) := by
  have unit : v' (-1) = 1 := ℬ.abs'.toMonoidHom.map_neg_one
  simpa using h.mul_of_mem_pow (k := 0) (b₁ := -1) rfl le_rfl (by simp [unit]) (by simpa)

theorem Forbids.prod {I : Finset κ} (nonempty : I.Nonempty) {a : κ → K} {b : κ → K'}
    (h : ∀ i, ℬ.Forbids m (a i) (b i)) : ℬ.Forbids (I.card * m) (∏ i ∈ I, a i) (∏ i ∈ I, b i) := by
  induction nonempty using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i
  | cons i I _ _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    obtain zero | zero | ⟨k, hk, u, hu, le, lt⟩ := h i
    · simp [Forbids, zero]
    · simp [Forbids, zero]
    have le' : v' (u.2 * b i) ≤ 1 := by grw [← lt, ← ℬ.one_le, one_mul]
    exact ih.mul_of_mem_pow hu le le' (by simpa [add_mul, add_comm])

theorem not_forbids_inv_iff (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ ℬ.Forbids m a b⁻¹ ↔ ∀ k ≤ m, ∀ u ∈ V ^ k, v a ≤ v u.1 → v' b ≤ E * v' u.2 := by
  simp [Forbids, ha, hb, ← mul_assoc, le_mul_inv_iff₀, zero_lt_iff]

theorem respectsBounds_iff : ℬ.RespectsBounds g G ↔ ∀ p ∈ smallPolyValues g G, ∀ q ∈ smallPolyValues g G,
    q.1 ≠ 0 → p.2 ≠ 0 → ¬ ℬ.Forbids g (p.1 / q.1) (p.2 / q.2)⁻¹ := by
  constructor
  · intro h p hp q hq q_ne p_ne
    have first_ne : p.1 / q.1 ≠ 0 := div_ne_zero ((h.sameRelations p hp).not.2 p_ne) q_ne
    have second_ne : p.2 / q.2 ≠ 0 := div_ne_zero p_ne ((h.sameRelations q hq).not.1 q_ne)
    have fraction : p / q ∈ boundedFractions g G :=
      h.sameRelations.smallFractions_eq_image2_div.ge (mem_image2_of_mem hp hq)
    exact (not_forbids_inv_iff first_ne second_ne).2 (h.le (p / q) fraction)
  intro allowed
  have alike : SameRelations g G := fun p hp ↦ by
    constructor <;> intro zero <;> by_contra ne
    ·
      exact allowed p hp 1 one_mem_smallPolyValues one_ne_zero ne (by simp [Forbids, zero])
    ·
      exact allowed 1 one_mem_smallPolyValues p hp ne one_ne_zero (by simp [Forbids, zero])
  refine ⟨alike, fun x hx ↦ ?_⟩
  obtain ⟨p, hp, q, hq, rfl⟩ := alike.smallFractions_eq_image2_div.le hx
  show ∀ k ≤ g, ∀ u ∈ V ^ k, v (p.1 / q.1) ≤ v u.1 → v' (p.2 / q.2) ≤ E * v' u.2
  obtain zero | second_ne := eq_or_ne (p.2 / q.2) 0
  ·
    simp [zero]
  have ⟨p_ne, q_ne'⟩ : p.2 ≠ 0 ∧ q.2 ≠ 0 := div_ne_zero_iff.1 second_ne
  have q_ne : q.1 ≠ 0 := (alike q hq).not.2 q_ne'
  have first_ne : p.1 / q.1 ≠ 0 := div_ne_zero ((alike p hp).not.2 p_ne) q_ne
  exact (not_forbids_inv_iff first_ne second_ne).1 (allowed p hp q hq q_ne p_ne)

theorem respectsBounds_insert_iff {x : K × K'} : ℬ.RespectsBounds g (insert x G) ↔
    ∀ P ∈ 𝒫 g G, ∀ Q ∈ 𝒫 g G, (Q.eval x).1 ≠ 0 → (P.eval x).2 ≠ 0 →
      ¬ ℬ.Forbids g ((P.eval x).1 / (Q.eval x).1) ((P.eval x).2 / (Q.eval x).2)⁻¹ := by
  have values : eval x '' 𝒫 g G = smallPolyValues g (insert x G) := by
    simpa [image_insert_eq, image_image] using
      image_smallPolyValues (S := insert X (C '' G)) (evalRingHom x)
  simp only [respectsBounds_iff, ← values, forall_mem_image]

theorem RespectsBounds.mono (h : ℬ.RespectsBounds g' H) (hg : g ≤ g') (sub : G ⊆ H) : ℬ.RespectsBounds g G :=
  ⟨h.sameRelations.mono hg sub, fun x hx k hk ↦
    h.le x (boundedFractions_mono hg sub hx) k (hk.trans hg)⟩

local notation "φ" => eval₂ (RingHom.fst K K') z

theorem RespectsBounds.exists_not_forbids (h : ℬ.RespectsBounds (σ (s + 6)) G) (large : σ (s + 2) ≤ N)
    (card : Fintype.card ι ≤ 2 ^ σ (s + 1)) {u : ι → (K × K')[X]} {w : (K × K')[X]}
    (hu : ∀ i, u i ∈ 𝒫 (σ s) G) (hw : w ∈ 𝒫 (σ s) G) {x : ι → K'}
    (eq : ∑ i, x i • ψ (u i) = ψ w) (ne : φ w ≠ 0) :
    ∃ i, ¬ ℬ.Forbids (σ s) (φ (u i) / φ w) (x i) := by
  let t (i) := x i • ψ (u i)
  obtain ⟨n, ξ, p, best, expand⟩ : ∃ (n : ℕ) (ξ : Fin n → Module.Dual K' K'[X]) (p : Fin n → ι),
      LinearIndependent K' (t ∘ p) ∧
        ∀ i, (∀ l, v' (ξ l (t i)) ≤ 1) ∧ t i = ∑ l, ξ l (t i) • t (p l) :=
    ⟨_, by simpa using Module.exists_linearIndependent_weighted_coeff_le v' t (w := 1) (by simp)⟩
  let y (l) := (∑ i, ξ l (t i)) * x (p l)
  have bounded (l) : IsBoundedMultiple v' (σ (s + 2)) (y l) (x (p l)) :=
    ⟨_, sum_mem_smallPolyValues card fun i _ ↦ mem_smallPolyValues_of_mem ((expand i).1 l), rfl⟩
  have short : ∑ l, y l • ψ (u (p l)) = ψ w := by
    rw [← eq, Finset.sum_congr rfl fun i _ ↦ (expand i).2, Finset.sum_comm]
    simp only [y, t, mul_smul, Finset.sum_smul]
  have independent : LinearIndependent K' fun l ↦ ψ (u (p l)) :=
    (LinearIndependent.units_smul_iff _ fun l ↦
      .mk0 _ (left_ne_zero_of_smul (best.ne_zero l))).1 best
  have degree (l) : ψ (u (p l)) ∈ degreeLT K' (σ (s + 1)) := by
    grw [mem_degreeLT, degree_map_le, degree_le_natDegree,
      natDegree_le_of_mem_smallPolyValues (hu _), Nat.cast_lt, σ.strictMono s.lt_succ_self]
  have few : n ≤ σ (s + 1) := by
    simpa [(degreeLTEquiv ..).finrank_eq] using (finrank_span_eq_card independent).ge.trans
      (Submodule.finrank_mono (Submodule.span_le.2 (range_subset_iff.2 degree)))
  obtain ⟨q, hq, q_ne, e, he, relation⟩ :=
    h.sameRelations.cramer few (by small) (by small) independent short
  have at_z : ∑ l, (e l).1 * φ (u (p l)) = q.1 * φ w := by
    simpa [eval₂_finsetSum] using congr(φ $relation)
  have product_ne : q.1 * φ w ≠ 0 := mul_ne_zero ((h.sameRelations q (by small)).not.2 q_ne) ne
  obtain ⟨l, largest⟩ :
      ∃ l, IsBoundedMultiple v (σ (s + 1) + 1) (q.1 * φ w) ((e l).1 * φ (u (p l))) := by
    simpa [← at_z] using exists_isBoundedMultiple_sum v
      (Finset.nonempty_of_sum_ne_zero (at_z.trans_ne product_ne)) (by small) _
  have e_ne : (e l).1 ≠ 0 := left_ne_zero_of_mul (largest.ne_zero product_ne)
  have first : IsBoundedMultiple v N (q.1 / (e l).1) (φ (u (p l)) / φ w) :=
    (largest.mono (large.trans' (by small))).imp (by grind)
  have second : IsBoundedMultiple v' N (q.2 / (e l).2)⁻¹ (x (p l)) := by
    simpa [he, q_ne] using (bounded l).mono large
  exact ⟨p l, fun forbids ↦ respectsBounds_iff.1 h q (by small) (e l) (by small [(he l).1]) e_ne q_ne
    (forbids.of_isBoundedMultiple first second (by small))⟩

theorem RespectsBounds.exists_insert_of_mem_smallRoots [IsAlgClosed K']
    (h : ℬ.RespectsBounds (σ (s + 9)) G) (large : σ (s + 5) ≤ N)
    (root : z ∈ smallRoots (σ s) (Prod.fst '' G)) :
    ∃ z', ℬ.RespectsBounds (σ s) (insert (z, z') G) := by
  classical
  obtain ⟨_, small, ne, root⟩ := root
  obtain ⟨f, hf, rfl⟩ := (image_polynomialMap_smallPolyValues (.fst K K')).ge small
  replace ne : ψ f ≠ 0 := fun zero ↦ by
    simp [h.sameRelations.eq_zero_of_map_snd (by small) zero] at ne
  by_contra! none
  have violates (β : (ψ f).roots) : ∃ p ∈ 𝒫 (σ s) G, ∃ q ∈ 𝒫 (σ s) G, φ q ≠ 0 ∧
      ∃ b : K', (b • ψ p + ψ q).IsRoot β.1 ∧ ℬ.Forbids (σ s) (φ p / φ q) b := by
    simp only [respectsBounds_insert_iff, eval_prodMk, not_forall, not_not] at none
    obtain ⟨p, hp, q, hq, q_ne, p_ne, forbids⟩ := none β
    exact ⟨p, hp, q, hq, q_ne, _, by simp [eval_map, p_ne], forbids.neg le_rfl⟩
  choose p hp q hq q_ne b zero forbids using violates
  have degree {P} (hP : P ∈ 𝒫 (σ s) G) : (ψ P).natDegree ≤ σ s :=
    natDegree_map_le.trans (natDegree_le_of_mem_smallPolyValues hP)
  have few (I : Finset (ψ f).roots) : I.card ≤ σ s := by
    grw [I.card_le_univ, Multiset.card_coe, card_roots', degree hf]
  obtain ⟨a, expansion⟩ := exists_sum_add_sum_eq_prod ne (fun β ↦ natDegree_add_le_of_degree_le
    ((natDegree_smul_le ..).trans (degree (hp β))) (degree (hq β))) zero
  let J := {I : Finset (ψ f).roots // I ≠ ∅} ⊕ Fin ((ψ f).natDegree * σ s + 1)
  let u : J → (K × K')[X] :=
    Sum.elim (fun I ↦ (∏ β ∈ I.1, p β) * ∏ β ∈ I.1ᶜ, q β) fun l ↦ f * X ^ l.1
  let x : J → K' := Sum.elim (fun I ↦ -∏ β ∈ I.1, b β) a
  have u_small : ∀ i, u i ∈ 𝒫 (σ (s + 3)) G := by
    rintro (I | l) <;> simp only [u, Sum.elim_inl, Sum.elim_inr]
    · small
    · small [l.is_le.trans (σ.mul_le (degree hf) le_rfl)]
  have count : Fintype.card J ≤ 2 ^ σ (s + 4) := by
    grw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_le, Fintype.card_finset,
      ← Finset.card_univ, few]
    small [degree hf]
  obtain ⟨⟨I, nonempty⟩ | l, allowed⟩ :
      ∃ i, ¬ ℬ.Forbids (σ (s + 3)) (φ (u i) / φ (∏ β, q β)) (x i) :=
    h.exists_not_forbids large count u_small (by small)
      (by simpa [J, u, x, Polynomial.map_prod] using expansion)
      (by simp [eval₂_finsetProd, Finset.prod_eq_zero_iff, q_ne])
  · have quotient : φ (u (.inl ⟨I, nonempty⟩)) / φ (∏ β, q β) = ∏ β ∈ I, φ (p β) / φ (q β) := by
      simp [u, eval₂_finsetProd, ← I.prod_mul_prod_compl, mul_div_mul_right, q_ne,
        Finset.prod_eq_zero_iff]
    rw [quotient] at allowed
    exact allowed (.neg (.prod (I.nonempty_of_ne_empty nonempty) forbids) (by small))
  · have vanishes : φ (u (.inr l)) = 0 := by simp [u, ← eval_map, root.eq_zero]
    exact allowed (.inl (by simp [vanishes]))

variable {r : K} {ρ : K'} {α d : K × K'}

variable (ℬ g G d) in
def AllowsPowers : Prop := ∀ p ∈ smallPolyValues g G, ∀ q ∈ smallPolyValues g G, q.1 ≠ 0 →
  p.2 ≠ 0 → ∀ k ≤ g, ¬ ℬ.Forbids g (p.1 / q.1 * d.1 ^ k) (p.2 / q.2 * d.2 ^ k)⁻¹

theorem RespectsBounds.allowsPowers_of_pow_eq (h : ℬ.RespectsBounds (σ (s + 2)) G) {p₀ q₀ : K × K'}
    (hp₀ : p₀ ∈ smallPolyValues (σ s) G) (hq₀ : q₀ ∈ smallPolyValues (σ s) G) (q₀_ne : q₀.1 ≠ 0)
    (hm : m ≤ σ s) (hu : u ∈ V ^ m) {l : ℕ} (pos : 0 < l) (hl : l ≤ σ s) (r_ne : r ≠ 0)
    (ρ_ne : ρ ≠ 0) (le : v (p₀.1 / q₀.1 * r⁻¹ ^ l) ≤ v u.1) (eq : ρ ^ l = p₀.2 / q₀.2 / u.2) :
    ℬ.AllowsPowers (σ s) G (r, ρ) := by
  intro p hp q hq q_ne p_ne k hk forbids
  have power : ℬ.Forbids (l * σ s) ((p.1 / q.1 * r ^ k) ^ l) ((p.2 / q.2 * ρ ^ k)⁻¹ ^ l) := by
    simpa using Forbids.prod (Finset.nonempty_range_iff.2 pos.ne') fun _ ↦ forbids
  have u_ne : u.2 ≠ 0 := snd_ne_zero hu
  have bound : u ^ k ∈ V ^ (m * k) := by simpa only [pow_mul] using pow_mem_pow hu
  have product : ℬ.Forbids (σ (s + 2)) ((p₀.1 / q₀.1 * r⁻¹ ^ l) ^ k * (p.1 / q.1 * r ^ k) ^ l)
      ((u.2 ^ k)⁻¹ * (p.2 / q.2 * ρ ^ k)⁻¹ ^ l) :=
    power.mul_of_mem_pow bound (by simpa only [map_pow, Prod.pow_fst] using pow_le_pow_left' le k)
      (by simp [u_ne]) (by small)
  have p₀_ne : p₀.2 ≠ 0 := fun zero ↦ by simp [zero, ρ_ne] at eq
  refine respectsBounds_iff.1 h (p₀ ^ k * p ^ l) (by small) (q₀ ^ k * q ^ l) (by small)
    (by simp [q₀_ne, q_ne]) (by simp [p₀_ne, p_ne]) ?_
  convert product using 1 <;> simp [mul_pow, div_pow, pow_right_comm _ k, eq, field]

variable [IsAlgClosed K']

theorem RespectsBounds.exists_allowsPowers (h : ℬ.RespectsBounds (σ (s + 2)) G) (finite : G.Finite)
    (r_ne : r ≠ 0) : ∃ ρ ≠ 0, {ρ, ρ⁻¹} ⊆ smallRoots (σ (s + 17)) (Prod.snd '' (G ∪ V)) ∧
      ℬ.AllowsPowers (σ s) G (r, ρ) ∧ ℬ.AllowsPowers (σ s) G (r, ρ)⁻¹ := by
  wlog one_le : v r⁻¹ ≤ 1 generalizing r
  · have le_one : v r⁻¹⁻¹ ≤ 1 := by
      simpa [one_le_inv₀, zero_lt_iff, r_ne] using le_of_not_ge one_le
    obtain ⟨ρ, ρ_ne, small, upper_inv, lower_inv⟩ := this (inv_ne_zero r_ne) le_one
    have upper : ℬ.AllowsPowers (σ s) G (r, ρ⁻¹) := by simpa using lower_inv
    have lower : ℬ.AllowsPowers (σ s) G (r, ρ⁻¹)⁻¹ := by simpa using upper_inv
    exact ⟨ρ⁻¹, inv_ne_zero ρ_ne, by rwa [inv_inv, pair_comm], upper, lower⟩
  have one : ℬ.AllowsPowers (σ s) G (r, 1) :=
    h.allowsPowers_of_pow_eq one_mem_smallPolyValues one_mem_smallPolyValues one_ne_zero zero_le
      rfl one_pos (σ.one_le s) r_ne one_ne_zero (le := by simpa using one_le) (eq := by simp)
  let T := smallRoots (σ (s + 15)) (Prod.snd '' (G ∪ V))
  obtain ⟨ρ, ⟨small, upper⟩, largest⟩ :=
    exists_max_image {θ ∈ T | ℬ.AllowsPowers (σ s) G (r, θ)} v'
      ((finite_smallRoots ((finite.union ℬ.finite).image _)).sep _) ⟨1, one_mem_smallRoots, one⟩
  have ρ_ne : ρ ≠ 0 := fun zero ↦ by simpa [zero] using largest 1 ⟨one_mem_smallRoots, one⟩
  refine ⟨ρ, ρ_ne, pair_subset (by small) (by small), upper, fun p hp q hq q_ne p_ne l hl ↦ ?_⟩
  show ¬ ℬ.Forbids (σ s) (p.1 / q.1 * r⁻¹ ^ l) (p.2 / q.2 * ρ⁻¹ ^ l)⁻¹
  obtain rfl | pos := l.eq_zero_or_pos
  · simpa using upper p hp q hq q_ne p_ne 0
  have p_ne' : p.1 ≠ 0 := (h.sameRelations p (by small)).not.2 p_ne
  have q_ne' : q.2 ≠ 0 := (h.sameRelations q (by small)).not.1 q_ne
  rintro (zero | zero | ⟨m, hm, u, hu, le : v (p.1 / q.1 * r⁻¹ ^ l) ≤ v u.1,
    lt : E * v' (u.2 * (p.2 / q.2 * ρ⁻¹ ^ l)⁻¹) < 1⟩)
  · simp [p_ne', q_ne, r_ne] at zero
  · simp [p_ne, q_ne', ρ_ne] at zero
  have u_ne : u.2 ≠ 0 := snd_ne_zero hu
  obtain ⟨θ, eq⟩ := IsAlgClosed.exists_pow_nat_eq (p.2 / q.2 / u.2) pos
  have fraction : θ ^ l ∈ boundedFractions (σ (s + 2)) (RingHom.snd K K' '' (G ∪ V)) := by
    obtain ⟨f, hf, rfl⟩ := mem_pow_iff_prod.1 hu
    rw [boundedFractions_eq_div, ← image_smallPolyValues, eq, div_div]
    exact ⟨_, ⟨p, by small, rfl⟩, _, ⟨q * ∏ i, f i, by small, rfl⟩, rfl⟩
  have θ_small : θ ∈ T := mem_smallRoots_of_pow_mem_smallRoots
    (mem_smallRoots_of_mem_boundedFractions fraction) pos (by small)
  have θ_ne : θ ≠ 0 := ne_zero_pow pos.ne' (by simp [eq, p_ne, q_ne', u_ne])
  have θ_le : v' θ ≤ v' ρ :=
    largest θ ⟨θ_small, h.allowsPowers_of_pow_eq hp hq q_ne hm hu pos hl r_ne θ_ne le eq⟩
  refine lt.not_ge ?_
  calc 1 = 1 * (v' (u.2 / (p.2 / q.2)) * v' θ ^ l) := by simp [← map_pow, eq, p_ne, q_ne', u_ne]
    _ ≤ E * (v' (u.2 / (p.2 / q.2)) * v' ρ ^ l) := by grw [θ_le, ℬ.one_le]
    _ = E * v' (u.2 * (p.2 / q.2 * ρ⁻¹ ^ l)⁻¹) := by simp [field]

variable [IsAlgClosed K]

theorem respectsBounds_insert_add (large : σ s * (n + 2) + (σ s + 1) ≤ N)
    (far : ∀ y ∈ smallRoots (σ s) (Prod.fst '' G), IsBoundedMultiple v n d.1 (d.1 + α.1 - y))
    (far' : ∀ y ∈ smallRoots (σ s) (Prod.snd '' G), IsBoundedMultiple v' n d.2 (d.2 + α.2 - y))
    (ne : d.1 ≠ 0) (ne' : d.2 ≠ 0) (upper : ℬ.AllowsPowers (σ (s + 3)) (insert α G) d)
    (lower : ℬ.AllowsPowers (σ (s + 3)) (insert α G) d⁻¹) :
    ℬ.RespectsBounds (σ s) (insert (d + α) G) := by
  refine respectsBounds_insert_iff.2 fun P hP Q hQ Q_ne P_ne forbids ↦ ?_
  let term (P : (K × K')[X]) (k : ℕ) := (taylor α P).coeff k * d ^ k
  obtain ⟨l, hl, Q_le⟩ :
      ∃ l ≤ σ s, IsBoundedMultiple v (σ s + 1) (Q.eval (d + α)).1 (term Q l).1 :=
    exists_isBoundedMultiple_eval_taylor v (.fst K K') hQ
  obtain ⟨k, hk, P_le⟩ :
      ∃ k ≤ σ s, IsBoundedMultiple v' (σ s + 1) (P.eval (d + α)).2 (term P k).2 :=
    exists_isBoundedMultiple_eval_taylor v' (.snd K K') hP
  have first : IsBoundedMultiple v N ((term P k).1 / (term Q l).1)
      ((P.eval (d + α)).1 / (Q.eval (d + α)).1) :=
    ((isBoundedMultiple_taylor_eval (.fst K K') hP far k).div Q_le Q_ne).mono large
  have second : IsBoundedMultiple v' N ((term Q l).2 / (term P k).2)
      ((Q.eval (d + α)).2 / (P.eval (d + α)).2) :=
    ((isBoundedMultiple_taylor_eval (.snd K K') hQ far' l).div P_le P_ne).mono large
  have terms : ℬ.Forbids (σ (s + 3)) ((term P k).1 / (term Q l).1) ((term Q l).2 / (term P k).2) :=
    forbids.of_isBoundedMultiple first (by rwa [inv_div]) (by small)
  have hp := taylor_coeff_mem_smallPolyValues hP α k
  have hq := taylor_coeff_mem_smallPolyValues hQ α l
  have p_ne : ((taylor α P).coeff k).2 ≠ 0 := left_ne_zero_of_mul (P_le.ne_zero P_ne)
  have q_ne : ((taylor α Q).coeff l).1 ≠ 0 := left_ne_zero_of_mul (Q_le.ne_zero Q_ne)
  obtain le | le := le_total l k
  · refine upper _ hp _ hq q_ne p_ne (k - l) (by small) ?_
    convert terms using 1 <;> simp [term, pow_sub₀, le, ne, ne', field]
  · refine lower _ hp _ hq q_ne p_ne (l - k) (by small) ?_
    convert terms using 1 <;> simp [term, pow_sub₀, le, ne, ne', field]

theorem RespectsBounds.exists_insert (h : ℬ.RespectsBounds (σ (s + 14)) G) (finite : G.Finite)
    (hg : σ (s + 10) ≤ g) (large : g * ((smallRoots g (Prod.snd '' G)).ncard + 9) ≤ N) (z : K) :
    ∃ z' ∈ smallRoots (σ (s + 50)) (Prod.snd '' (G ∪ V) ∪ smallRoots N ∅),
      ℬ.RespectsBounds (σ s) (insert (z, z') G) := by
  obtain ⟨a, root, nearest⟩ := exists_min_image _ (v <| z - ·)
    (finite_smallRoots (g := σ s) (finite.image Prod.fst)) ⟨0, zero_mem_smallRoots⟩
  obtain ⟨r, rfl⟩ : ∃ r, z = r + a := ⟨z - a, by simp⟩
  obtain ⟨a', obeys⟩ : ∃ a', ℬ.RespectsBounds (σ (s + 5)) (insert (a, a') G) :=
    h.exists_insert_of_mem_smallRoots (by nlinarith) (by small)
  have a'_small : a' ∈ smallRoots (σ (s + 5)) (Prod.snd '' (G ∪ V)) := smallRoots_mono le_rfl
    (image_mono subset_union_left) (obeys.sameRelations.mem_smallRoots (by small))
  obtain rfl | r_ne := eq_or_ne r 0
  · exact ⟨a', by small, by simpa using obeys.mono (by small) le_rfl⟩
  let H := insert (a, a') G
  obtain ⟨ρ, ρ_ne, over_H, upper : ℬ.AllowsPowers (σ (s + 3)) H (r, ρ),
      lower : ℬ.AllowsPowers (σ (s + 3)) H (r, ρ)⁻¹⟩ :=
    obeys.exists_allowsPowers (finite.insert _) r_ne
  have ρ_small : ρ ∈ smallRoots (σ (s + 30)) (Prod.snd '' (G ∪ V)) := by
    have over_a' : ρ ∈ smallRoots (σ (s + 20)) (insert a' (Prod.snd '' (G ∪ V))) := by
      simpa only [insert_union, image_insert_eq] using over_H (mem_insert ..)
    exact mem_smallRoots_insert_trans over_a' (by small)
  set n := (smallRoots g (Prod.snd '' G)).ncard
  obtain ⟨ζ, ζ_small, unit, away⟩ : ∃ ζ ∈ smallRoots (n + 3) ∅, v' ζ = 1 ∧
      ∀ y ∈ smallRoots g (Prod.snd '' G), IsBoundedMultiple v' (n + 6) (ρ * ζ) (ρ * ζ + a' - y) :=
    exists_forall_isBoundedMultiple_add_sub v' (finite_smallRoots (finite.image _)) a' ρ
  have lt : σ s < g := hg.trans_lt' (by small)
  replace ζ_small : ζ ∈ smallRoots N ∅ := smallRoots_mono (by nlinarith) le_rfl ζ_small
  have ζ_ne : ζ ≠ 0 := fun zero ↦ by simp [zero] at unit
  have upper_turned : ℬ.AllowsPowers (σ (s + 3)) H (r, ρ * ζ) := by
    simpa [AllowsPowers, Forbids, unit, ζ_ne] using upper
  have lower_turned : ℬ.AllowsPowers (σ (s + 3)) H (r, ρ * ζ)⁻¹ := by
    simpa [AllowsPowers, Forbids, unit, ζ_ne] using lower
  have far (y) (hy : y ∈ smallRoots (σ s) (Prod.fst '' G)) :
      IsBoundedMultiple v (n + 6) r (r + a - y) :=
    .mono (.of_le (by simpa using nearest y hy)) le_add_self
  have far' (y) (hy : y ∈ smallRoots (σ s) (Prod.snd '' G)) :
      IsBoundedMultiple v' (n + 6) (ρ * ζ) (ρ * ζ + a' - y) :=
    away y (smallRoots_mono lt.le le_rfl hy)
  have budget : σ s * (n + 6 + 2) + (σ s + 1) ≤ N := by nlinarith
  have partners : ℬ.RespectsBounds (σ s) (insert ((r, ρ * ζ) + (a, a')) G) :=
    respectsBounds_insert_add budget far far' r_ne (mul_ne_zero ρ_ne ζ_ne) upper_turned lower_turned
  exact ⟨ρ * ζ + a', by small, partners⟩

theorem RespectsBounds.exists_superset_forall_mem (z : κ → K) {I : Finset κ}
    (large : ∀ S : Set K', S.Finite → S.ncard ≤ m → g * ((smallRoots g S).ncard + 9) ≤ N)
    (h : ℬ.RespectsBounds (σ (14 * I.card)) G) (hg : σ (14 * I.card) ≤ g) (finite : G.Finite)
    (few : G.ncard + I.card ≤ m) : ∃ H ⊇ G, ℬ.RespectsBounds (σ 0) H ∧ ∀ i ∈ I,
      ∃ z' ∈ smallRoots (σ (14 * I.card + 50)) (Prod.snd '' (G ∪ V) ∪ smallRoots N ∅),
        (z i, z') ∈ H := by
  induction I using Finset.cons_induction generalizing G with
  | empty => exact ⟨G, le_rfl, h, by simp⟩
  | cons j I _ ih =>
    rw [Finset.card_cons] at h hg few ⊢
    obtain ⟨b, b_small, first : ℬ.RespectsBounds (σ (14 * I.card)) (insert (z j, b) G)⟩ :=
      h.exists_insert (s := 14 * I.card) finite (hg.trans' (by small))
        (large _ (finite.image _) (by grind [ncard_image_le])) (z j)
    obtain ⟨H, subset, obeys, partners⟩ :=
      ih first (hg.trans' (by small)) (finite.insert _) (by grind [ncard_insert_le])
    refine ⟨H, (subset_insert ..).trans subset, obeys,
      (Finset.forall_mem_cons ..).2 ⟨⟨b, by small, subset (mem_insert ..)⟩, fun i hi ↦ ?_⟩⟩
    obtain ⟨z', root, mem⟩ := partners i hi
    rw [insert_union, image_insert_eq, insert_union] at root
    exact ⟨z', by small [mem_smallRoots_insert_trans root b_small], mem⟩

theorem RespectsBounds.exists_union_pairs {ℬ : PartnerBounds K K' Γ Γ' (σ (s + 9))}
    (h : ℬ.RespectsBounds (σ (t + 11)) G) (hσ : σ.Absorbs id) (finite : G.Finite)
    (card : Fintype.card ι ≤ σ t) (le : t + 10 ≤ s) (few : G.ncard + Fintype.card ι ≤ σ s)
    (z : ι → K) : ∃ z', ℬ.RespectsBounds (σ t) (G ∪ pairs z z') ∧
      range z' ⊆ smallRoots (σ (s + 21)) (Prod.snd '' (G ∪ ℬ.bounds)) := by
  obtain ⟨τ, start, top⟩ :
      ∃ τ : GrowthScale, σ t ≤ τ 0 ∧ τ (14 * Fintype.card ι + 50) ≤ σ (t + 11) := by
    refine ⟨.slowest 0 (σ t), GrowthScale.le_slowest .., ?_⟩
    grw [GrowthScale.slowest_le_pow (m := 14 * (Fintype.card ι + 4)) (by omega)]
    exact hσ.pow_two_pow_sq_le (s := t + 6) (by small) (by small)
  have level : τ (14 * Fintype.card ι) ≤ σ (t + 11) := top.trans' (by small)
  have large (S : Set K') (finite : S.Finite) (few : S.ncard ≤ σ s) :
      σ (s + 1) * ((smallRoots (σ (s + 1)) S).ncard + 9) ≤ σ (s + 9) := by
    small [hσ.le_of_le_two_pow (ncard_smallRoots_le finite (hσ.le_dim_succ_of_le_size few)).2]
  obtain ⟨H, subset, obeys, partners⟩ :=
    (h.mono level le_rfl).exists_superset_forall_mem z large (level.trans (by small)) finite few
  choose z' roots mem using fun i ↦ partners i (Finset.mem_univ i)
  refine ⟨z', obeys.mono start (union_subset subset (range_subset_iff.2 mem)), ?_⟩
  rintro _ ⟨i, rfl⟩
  exact mem_smallRoots_of_subset_smallRoots hσ (smallRoots_mono top le_rfl (roots i))
    (r := s + 9) (by small)

end PartnerBounds

end Size
