import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Specialization
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.AlternatingRigidity

namespace ArtinSoluble.Charts
open Matrix Function Finset
open scoped symmDiff

variable {P O 𝔬 : Type} [DecidableEq P] [CommRing O] [CommRing 𝔬]

lemma IsSkew.chart [Fintype P] {G A : Matrix P P 𝔬} (h : IsSkew id G) {J : Finset P}
    (hA : graph ∅ G = graph J A) (i j : P) : A j i = -A i j := by
  have := h.form_eq_zero (fun _ => rfl) (hA ▸ frame_mulVec_mem J A (Pi.single i 1))
    (hA ▸ frame_mulVec_mem J A (Pi.single j 1))
  have e (v v' : P ⊕ P → 𝔬) : form id v v' =
      ∑ k, (v (sel J k) * v' (complementCoordinate J k) + v (complementCoordinate J k) * v' (sel J k)) :=
    sum_congr rfl fun k _ => by by_cases hk : k ∈ J <;> simp [sel, complementCoordinate, hk, add_comm]
  simp [e, sum_add_distrib, Matrix.one_apply] at this
  linear_combination this

structure Exchange (ok base : Finset P → Prop) : Prop where
  start : ∀ Q, ok Q → ∃ Q', Q ⊆ Q' ∧ ok Q' ∧ ∃ J ⊆ Q', base J
  step : ∀ Q, ok Q → ∃ q ∉ Q, ok (insert q Q) ∧
    ∀ I ⊆ Q, ∀ i ∈ Q, base I → ¬ base (I ∆ {i}) → base (insert q (I ∆ {i}))

theorem Exchange.of_dim {ok base : Finset P → Prop} (n : Finset P → ℕ)
    (zero : ∀ Q, ok Q → ∀ I ⊆ Q, (base I ↔ n I = 0))
    (lip : ∀ Q, ok Q → ∀ I ⊆ Q, ∀ i ∈ Q, n (I ∆ {i}) ≤ n I + 1)
    (low : ∀ Q, ok Q → ∃ q ∉ Q, ok (insert q Q) ∧ ∀ I ⊆ Q, n I ≠ 0 → n (insert q I) < n I) :
    Exchange ok base where
  start Q hQ := by
    suffices H : ∀ m, ∀ Q, ok Q → ∀ I ⊆ Q, n I = m → ∃ Q', Q ⊆ Q' ∧ ok Q' ∧ ∃ J ⊆ Q', base J from
      H _ Q hQ Q subset_rfl rfl
    intro m
    induction m using Nat.strong_induction_on with | _ m ih => ?_
    rintro Q hQ I hI rfl
    by_cases h : n I = 0
    · exact ⟨Q, subset_rfl, hQ, I, hI, (zero Q hQ I hI).2 h⟩
    obtain ⟨q, -, hq, hl⟩ := low Q hQ
    obtain ⟨Q', h1, h2⟩ := ih _ (hl I hI h) _ hq _ (insert_subset_insert q hI) rfl
    exact ⟨Q', (subset_insert _ _).trans h1, h2⟩
  step Q hQ := by
    obtain ⟨q, hn, hq, hl⟩ := low Q hQ
    refine ⟨q, hn, hq, fun I hI i hi h1 h2 => ?_⟩
    have hs : I ∆ {i} ⊆ Q := symmDiff_subset_union.trans (union_subset hI (by simpa))
    rw [zero _ hq _ (insert_subset_insert q hs)]
    rw [zero Q hQ _ ‹_›] at h1 h2
    have := hl _ hs h2
    have := lip Q hQ I hI i hi
    omega

variable [IsDomain 𝔬] {e : O →+* 𝔬} {ok : Finset P → Prop} {G : Matrix P P 𝔬} {D : Finset P → O}
  (h2 : (2 : 𝔬) ≠ 0) (alt : ∀ Q, ok Q → ∀ a ∈ Q, ∀ b ∈ Q, G b a = -G a b)
  (hD : ∀ Q, ok Q → ∀ I ⊆ Q, e (D I) = e (D ∅) * pminor G I)

include h2 alt hD

lemma exists_alt_chart {Q J : Finset P} (hQ : ok Q) (hJ : J ⊆ Q) (hu : IsUnit (D J)) :
    ∃ A : Matrix Q Q 𝔬, graph ∅ (G.submatrix (↑) (↑)) = graph (J.subtype (· ∈ Q)) A ∧
      (∀ a b, A b a = -A a b) ∧ (∀ a, A a a = 0) ∧
      ∀ (m : ℕ) (t : Fin m → Q) (I : Finset P), Injective t → (∀ x, x ∈ J ∆ I ↔ ∃ k, (t k).1 = x) →
        e (D I) = e (D J) * (A.submatrix t t).det := by
  have hm (I) (hI : I ⊆ Q) :
      e (D I) = e (D ∅) * pminor (G.submatrix (↑) (↑) : Matrix Q Q 𝔬) (I.subtype (· ∈ Q)) := by
    rw [hD Q hQ I hI]
    congr 1
    refine Eq.trans ?_ (principalMinor_submatrix G (Embedding.subtype _) _).symm
    rw [subtype_map_of_mem hI]
  have hb (X : Finset Q) : ∅ ∆ X = X := bot_symmDiff X
  obtain ⟨A, hA⟩ := (exists_chart_iff_isUnit_principalMinor (J' := ∅) (J := J.subtype (· ∈ Q))
    (A' := G.submatrix (↑) (↑))).2 (by
      rw [hb]; exact isUnit_of_mul_isUnit_right (hm J hJ ▸ hu.map e))
  have hs := IsSkew.chart (P := Q) (G := G.submatrix Subtype.val Subtype.val) (fun a b : Q => alt Q hQ a a.2 b b.2) hA
  refine ⟨A, hA, hs, fun a => mul_left_cancel₀ h2 (by linear_combination hs a a), fun m t I ht hI => ?_⟩
  have hIQ : I ⊆ Q := fun x hx => by
    by_cases h : x ∈ J
    · exact hJ h
    · obtain ⟨k, rfl⟩ := (hI x).1 (mem_symmDiff.2 (.inr ⟨hx, h⟩)); exact (t k).2
  rw [hm I hIQ, hm J hJ, mul_assoc, ← principalMinor_eq_det_submatrix A (J := J.subtype (· ∈ Q) ∆ I.subtype (· ∈ Q)) t ht]
  · have := principalMinor_eq_mul_of_graph_le hA.le (I.subtype (· ∈ Q))
    rw [hb, hb] at this
    rw [this]
  · intro i; simpa [mem_symmDiff] using hI i

theorem mul_entry_mem_range (ex : Exchange ok fun I => IsUnit (D I)) (he : Injective e)
    (hensel : ∀ z d, IsUnit d → z ^ 2 = e d → z ∈ e.range)
    {Q : Finset P} (hQ : ok Q) {a b : P} (ha : a ∈ Q) (hb : b ∈ Q) : e (D ∅) * G a b ∈ e.range := by
  have step (Q) (hQ : ok Q) : ∃ q ∉ Q, ok (insert q Q) ∧
      ∀ I ⊆ Q, ∀ i ∈ Q, IsUnit (D I) → IsUnit (D (insert q (I ∆ {i}))) := by
    obtain ⟨q, h1, h3, h4⟩ := ex.step Q hQ
    refine ⟨q, h1, h3, fun I hI i hi hu => h4 I hI i hi hu fun h => (h.map e).ne_zero ?_⟩
    obtain ⟨A, -, -, h0, hA⟩ := exists_alt_chart h2 alt hD hQ hI hu
    simp [hA 1 (fun _ => ⟨i, hi⟩) (I ∆ {i}) (injective_of_subsingleton _) (by simp [eq_comm]), h0]
  obtain ⟨Q₁, hQ₁, ok₁, J, hJ, hu⟩ := ex.start Q hQ
  obtain ⟨A₁, hA₁, -, h0₁, -⟩ := exists_alt_chart h2 alt hD ok₁ hJ hu
  suffices H : ∀ i j, A₁ i j ∈ e.range by
    have := congrFun (pluckerVector₂_eq_of_le ((colSpan_frame _ _).trans hA₁).le)
      (update (sel ∅) ⟨b, hQ₁ hb⟩ (complementCoordinate ∅ ⟨a, hQ₁ ha⟩))
    have hp := principalMinor_submatrix G (Embedding.subtype (· ∈ Q₁)) (J.subtype _)
    rw [subtype_map_of_mem hJ, Embedding.coe_subtype] at hp
    rw [pluckerVector₂_frame_update, pluckerVector₂_frame_empty, hp] at this
    rw [show G a b = _ from this, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← hD Q₁ ok₁ J hJ]
    exact mul_mem ⟨_, rfl⟩ (pluckerVector₂_frame_mem _ _ H _)
  clear ha hb hQ₁ hQ Q a b
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain rfl | hab := eq_or_ne a b
  · rw [h0₁]; exact zero_mem _
  obtain ⟨c, hc, ok₂, sc⟩ := step Q₁ ok₁
  obtain ⟨d, hd, ok₃, sd⟩ := step _ ok₂
  have s1 := subset_insert c Q₁
  have s2 := s1.trans (subset_insert d _)
  obtain ⟨A, hA, hs, h0, hdet⟩ := exists_alt_chart h2 alt hD ok₃ (hJ.trans s2) hu
  let φ : Q₁ ↪ ↥(insert d (insert c Q₁)) := Subtype.impEmbedding _ _ s2
  obtain rfl : A₁ = A.submatrix φ φ := graph_injective _ <| hA₁.symm.trans <|
    graph_submatrix φ (I := ∅) (G := G.submatrix (↑) (↑)) (hA.trans (by
      congr 1; ext x
      simp only [mem_subtype, Finset.mem_map]
      exact ⟨fun h => ⟨⟨x, hJ h⟩, h, rfl⟩, by rintro ⟨y, h, rfl⟩; exact h⟩))
  have sq {z I} (hI : IsUnit (D I)) (h : e (D I) = e (D J) * z ^ 2) : ∃ t, IsUnit t ∧ e t = z := by
    obtain ⟨k, hk⟩ := hu.dvd (a := D I)
    rw [hk] at hI h
    rw [map_mul] at h
    replace h := (hu.map e).mul_left_cancel h
    obtain ⟨t, rfl⟩ := hensel z k (isUnit_of_mul_isUnit_right hI) h.symm
    rw [← map_pow] at h
    exact ⟨t, (isUnit_pow_iff two_ne_zero).1 (he h ▸ isUnit_of_mul_isUnit_right hI), rfl⟩
  have two (x y : ↥(insert d (insert c Q₁))) {X : Finset P} (hX : J ⊆ X) (hx : x.1 ∈ X) (hy : y.1 ∉ X)
      (h : IsUnit (D (insert y.1 (J ∆ {x.1})))) : ∃ t, IsUnit t ∧ e t = A x y := by
    refine sq h ((hdet 2 ![x, y] _ ?_ ?_).trans ?_)
    · rw [← List.nodup_ofFn]; simp; rintro rfl; exact hy hx
    · clear * - hX hx hy
      intro z; simp [mem_symmDiff, Fin.exists_fin_succ]; grind
    · rw [AltRigid.det_two (A.submatrix ![x, y] ![x, y]) (fun _ _ => hs _ _) fun _ => h0 _]; rfl
  let a' := φ ⟨a, ha⟩
  let b' := φ ⟨b, hb⟩
  let c' : ↥(insert d (insert c Q₁)) := ⟨c, by simp⟩
  let d' : ↥(insert d (insert c Q₁)) := ⟨d, by simp⟩
  have hJ' := hJ.trans s1
  obtain ⟨ac, -, hac⟩ := two a' c' hJ ha hc (sc J hJ a ha hu)
  obtain ⟨bc, -, hbc⟩ := two b' c' hJ hb hc (sc J hJ b hb hu)
  obtain ⟨ad, -, had⟩ := two a' d' hJ' (s1 ha) hd (sd J hJ' a (s1 ha) hu)
  obtain ⟨bd, -, hbd⟩ := two b' d' hJ' (s1 hb) hd (sd J hJ' b (s1 hb) hu)
  obtain ⟨cd, ucd, hcd⟩ := two c' d' hJ' (mem_insert_self _ _) hd (sd J hJ' c (mem_insert_self _ _) hu)
  obtain ⟨pf, -, hpf⟩ := sq (z := A a' b' * A c' d' - A a' c' * A b' d' + A a' d' * A b' c')
    (sd _ (insert_subset_insert c (symmDiff_subset_union.trans (union_subset hJ (by simpa))))
      b (s1 hb) (sc J hJ a ha hu)) (by
    refine (hdet 4 ![⟨a, s2 ha⟩, ⟨b, s2 hb⟩, c', d'] _ ?_ ?_).trans ?_
    · rw [← List.nodup_ofFn]; simp [c', d']
      clear * - ha hb hc hd hab; grind
    · intro z; simp [mem_symmDiff, Fin.exists_fin_succ, c', d']
      clear * - ha hb hc hd hab hJ; grind
    · exact congrArg _ (AltRigid.det_four (A.submatrix ![a', b', c', d'] ![a', b', c', d'])
        (fun _ _ => hs _ _) fun _ => h0 _))
  obtain ⟨k, hk⟩ := ucd.dvd (a := pf + ac * bd - ad * bc)
  refine ⟨k, (ucd.map e).mul_left_cancel ?_⟩
  change _ = _ * A a' b'
  rw [← map_mul, ← hk]
  simp only [map_sub, map_add, map_mul, hpf, hac, hbc, had, hbd, hcd]; ring

end ArtinSoluble.Charts
