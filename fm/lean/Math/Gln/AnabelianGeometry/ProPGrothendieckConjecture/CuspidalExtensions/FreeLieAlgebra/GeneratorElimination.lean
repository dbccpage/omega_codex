import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.Shuffles

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Polynomial Classical
theorem mem_adjoin_of_derivation_eq_zero {R A : Type} [CommRing R] [Ring A] [Algebra R A] [IsDomain A] [CharZero A] (I J : Set A) (z : A) (c : R)
    (D : A →ₗ[R] A) (G : Subalgebra R A) (hG : ∀ a ∈ G, ∀ b ∈ G, D (a * b) = a * D b + D a * b) (hIG : ∀ a ∈ I, a ∈ G) (hzG : z ∈ G)
    (hI : ∀ a ∈ I, D a = 0) (hz : D z = algebraMap R A c) (hc : algebraMap R A c ≠ 0) (hzI : ∀ a ∈ I, z * a - a * z ∈ I)
    (hJ : ∀ a ∈ J, ∃ b ∈ I, ∃ r : R, a = b + r • z) (x : A) (hx : x ∈ Algebra.adjoin R J) (h0 : D x = 0) : x ∈ Algebra.adjoin R I := by
  set B := Algebra.adjoin R I with hB
  have hBG : B ≤ G := Algebra.adjoin_le hIG
  have h1 : D 1 = 0 := by
    have := hG 1 G.one_mem 1 G.one_mem
    simpa using this
  have hDB : ∀ a ∈ B, D a = 0 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact hI a ha
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | mul a b ha' hb' ha hb => rw [hG a (hBG ha') b (hBG hb'), ha, hb]; simp
  have hzB : ∀ a ∈ B, z * a - a * z ∈ B := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact Algebra.subset_adjoin (hzI a ha)
    | algebraMap r => rw [Algebra.commutes, sub_self]; exact B.zero_mem
    | add a b _ _ ha hb =>
      have : z * (a + b) - (a + b) * z = (z * a - a * z) + (z * b - b * z) := by noncomm_ring
      rw [this]; exact B.add_mem ha hb
    | mul a b ha' hb' ha hb =>
      have : z * (a * b) - (a * b) * z = (z * a - a * z) * b + a * (z * b - b * z) := by noncomm_ring
      rw [this]; exact B.add_mem (B.mul_mem ha hb') (B.mul_mem ha' hb)
  have hpw : ∀ k : ℕ, D (z ^ (k + 1)) = c • (((k + 1 : ℕ) : A) * z ^ k) := by
    intro k
    induction k with
    | zero => simp [hz, Algebra.algebraMap_eq_smul_one]
    | succ k ih =>
      rw [pow_succ, hG _ (G.pow_mem hzG _) _ hzG, ih, hz, Algebra.algebraMap_eq_smul_one]
      simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_one, mul_assoc, ← pow_succ]
      congr 1
      push_cast
      noncomm_ring
  let e : B[X] → A := fun q => q.eval₂ B.val.toRingHom z
  have eadd : ∀ q q', e (q + q') = e q + e q' := fun q q' => eval₂_add _ _
  have emon : ∀ k (b : B), e (monomial k b) = b * z ^ k := fun k b => eval₂_monomial _ _
  have hD : ∀ q, D (e q) = c • e (derivative q) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q q' h h' => rw [eadd, map_add, map_add, eadd, h, h', smul_add]
    | monomial k b =>
      rw [derivative_monomial, emon, emon, hG _ (hBG b.2) _ (G.pow_mem hzG _), hDB _ b.2]
      cases k with
      | zero => simp [h1]
      | succ k => rw [hpw]; simp [mul_assoc]
  have hcan : ∀ a : A, c • a = 0 → a = 0 := fun a h => by
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.1 h).resolve_left hc
  have hC : ∀ b : B, e (C b) = b := fun b => by
    rw [← monomial_zero_left, emon]; simp
  have : CharZero B := ⟨fun a b h => by
    have := congrArg Subtype.val h
    simpa using this⟩
  have hinj : ∀ (k : ℕ) (q : B[X]), q.natDegree = k → e q = 0 → q = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro q hk hq
      have hd : q = C (q.coeff 0) := by
        by_cases h : q.natDegree = 0
        · exact eq_C_of_natDegree_eq_zero h
        · apply eq_C_of_derivative_eq_zero
          refine ih _ (hk ▸ natDegree_derivative_lt h) _ rfl (hcan _ ?_)
          rw [← hD, hq, map_zero]
      rw [hd, hC] at hq
      rw [hd, show q.coeff 0 = 0 from Subtype.ext hq, map_zero]
  have hl : ∀ a : A, (∀ k (b : B), ∃ q, a * (b * z ^ k) = e q) → ∀ q, ∃ q', a * e q = e q' := by
    intro a ha q
    induction q using Polynomial.induction_on' with
    | add q q' h h' =>
      obtain ⟨s, hs⟩ := h
      obtain ⟨s', hs'⟩ := h'
      exact ⟨s + s', by rw [eadd, eadd, mul_add, hs, hs']⟩
    | monomial k b => rw [emon]; exact ha k b
  have hb : ∀ a ∈ B, ∀ q, ∃ q', a * e q = e q' := fun a ha => hl a fun k b =>
    ⟨monomial k (⟨a, ha⟩ * b), by rw [emon]; simp [mul_assoc]⟩
  have hzz : ∀ q, ∃ q', z * e q = e q' := hl z fun k b =>
    ⟨monomial k ⟨_, hzB b b.2⟩ + monomial (k + 1) b, by rw [eadd, emon, emon, pow_succ']; noncomm_ring⟩
  have hall : ∀ q, ∃ q', x * e q = e q' := by
    clear h0
    induction hx using Algebra.adjoin_induction with
    | mem a ha =>
      intro q
      obtain ⟨b, hb', r, rfl⟩ := hJ a ha
      obtain ⟨s, hs⟩ := hb b (Algebra.subset_adjoin hb') q
      obtain ⟨s', hs'⟩ := hzz q
      obtain ⟨s'', hs''⟩ := hb _ (B.algebraMap_mem r) s'
      exact ⟨s + s'', by rw [eadd, add_mul, hs, ← hs'', ← hs', Algebra.smul_def, mul_assoc]⟩
    | algebraMap r => exact hb _ (B.algebraMap_mem r)
    | add a b _ _ ha hb =>
      intro q
      obtain ⟨s, hs⟩ := ha q
      obtain ⟨s', hs'⟩ := hb q
      exact ⟨s + s', by rw [eadd, add_mul, hs, hs']⟩
    | mul a b _ _ ha hb =>
      intro q
      obtain ⟨s, hs⟩ := hb q
      obtain ⟨s', hs'⟩ := ha s
      exact ⟨s', by rw [mul_assoc, hs, hs']⟩
  obtain ⟨q, hq⟩ := hall (C 1)
  rw [hC] at hq
  simp only [OneMemClass.coe_one, mul_one] at hq
  have : derivative q = 0 := hinj _ _ rfl (hcan _ (by rw [← hD, ← hq, h0]))
  rw [eq_C_of_derivative_eq_zero this, hC] at hq
  rw [hq]
  exact (q.coeff 0).2

theorem prod_ofFn_add_eq_sum_bool {A : Type} [Semiring A] (n : ℕ) (f g : Fin n → A) :
    (List.ofFn fun i => f i + g i).prod = ∑ S : Fin n → Bool, (List.ofFn fun i => if S i then f i else g i).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    simp [List.ofFn_succ, ih, Fin.consEquiv, add_mul, Finset.mul_sum, Finset.sum_add_distrib]

theorem mem_Sh_iff_pairwise_lt {n a : ℕ} (π : Equiv.Perm (Fin n)) :
    π ∈ BlockShuffles n a ↔ ((List.ofFn π).take a).Pairwise (· < ·) ∧ ((List.ofFn π).drop a).Pairwise (· < ·) := by
  simp only [BlockShuffles, Finset.mem_filter, Finset.mem_univ, true_and, List.pairwise_iff_getElem, List.length_take, List.length_drop,
    List.length_ofFn, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  constructor
  · intro h
    exact ⟨fun i j hi hj hij => h _ _ hij (Or.inl (by simp; omega)), fun i j hi hj hij => h _ _ (by simp [Fin.lt_def]; omega) (Or.inr (by simp))⟩
  · rintro ⟨h, h'⟩ i j hij (hj | hi)
    · exact h i j (by have := i.2; have : i.1 < j.1 := hij; omega) (by have := j.2; omega) hij
    · have hij' : i.1 < j.1 := hij
      have := h' (i - a) (j - a) (by have := i.2; omega) (by have := j.2; omega) (by omega)
      convert this <;> omega

theorem sum_eq_sum_filter_finRange {n a : ℕ} (ha : a ≤ n) {M : Type} [AddCommMonoid M] (f : List (Fin n) → List (Fin n) → M) :
    ∑ π ∈ BlockShuffles n a, f ((List.ofFn π).take a) ((List.ofFn π).drop a) =
      ∑ S ∈ Finset.univ.filter (fun S : Fin n → Bool => ((List.finRange n).filter S).length = a),
        f ((List.finRange n).filter S) ((List.finRange n).filter fun i => !S i) := by
  have hfr : (List.finRange n).Pairwise (· < ·) := List.pairwise_lt_finRange n
  have key : ∀ π ∈ BlockShuffles n a, (List.ofFn π).take a = (List.finRange n).filter (fun i => decide (i ∈ (List.ofFn π).take a)) ∧
      (List.ofFn π).drop a = (List.finRange n).filter (fun i => !decide (i ∈ (List.ofFn π).take a)) := by
    intro π hπ
    rw [mem_Sh_iff_pairwise_lt] at hπ
    refine ⟨hπ.1.eq_of_mem_iff (hfr.filter _) (by simp), hπ.2.eq_of_mem_iff (hfr.filter _) fun i => ?_⟩
    have hnd : (List.ofFn π).Nodup := List.nodup_ofFn.2 π.injective
    have hm : i ∈ List.ofFn π := by simp [List.mem_ofFn, π.surjective i]
    rw [← List.take_append_drop a (List.ofFn π)] at hnd hm
    have hdj := List.disjoint_of_nodup_append hnd
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun h h' => hdj h' h, fun h => (List.mem_append.1 hm).resolve_left h⟩
  refine Finset.sum_bij (fun π _ => fun i => decide (i ∈ (List.ofFn π).take a)) ?_ ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_filter, ← (key π hπ).1]
    simp [ha]
  · intro π hπ σ hσ h
    have : List.ofFn π = List.ofFn σ := by
      rw [← List.take_append_drop a (List.ofFn π), ← List.take_append_drop a (List.ofFn σ), (key π hπ).2, (key σ hσ).2]
      nth_rw 1 [(key π hπ).1, (key σ hσ).1]
      have h' := congrFun h
      simp only [h']
    exact Equiv.ext (congrFun (List.ofFn_injective this))
  · intro S hS
    rw [Finset.mem_filter] at hS
    have hS := hS.2
    set l := (List.finRange n).filter S ++ (List.finRange n).filter fun i => !S i with hl
    have hp : l.Perm (List.finRange n) := List.filter_append_perm _ _
    have hlen : l.length = n := by rw [hp.length_eq, List.length_finRange]
    have hnd : l.Nodup := hp.nodup_iff.2 (List.nodup_finRange n)
    let g : Fin n → Fin n := fun i => l[i.1]'(by rw [hlen]; exact i.2)
    have hg : List.ofFn g = l := List.ext_getElem (by simp [hlen]) (by intro i _ _; simp [g])
    have hinj : Function.Injective g := List.nodup_ofFn.1 (hg ▸ hnd)
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj)
    have hπ : List.ofFn π = l := hg
    have h1 : (List.ofFn π).take a = (List.finRange n).filter S := by rw [hπ, hl, ← hS, List.take_left]
    have h2 : (List.ofFn π).drop a = (List.finRange n).filter fun i => !S i := by rw [hπ, hl, ← hS, List.drop_left]
    refine ⟨π, ?_, ?_⟩
    · rw [mem_Sh_iff_pairwise_lt, h1, h2]; exact ⟨hfr.filter _, hfr.filter _⟩
    · funext i
      simp [h1]
  · intro π hπ
    rw [← (key π hπ).1, ← (key π hπ).2]
end ProPGrothendieck.CuspidalExtension
