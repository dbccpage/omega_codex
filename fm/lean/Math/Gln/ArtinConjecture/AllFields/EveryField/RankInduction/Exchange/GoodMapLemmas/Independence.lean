import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GoodMapsDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
namespace ArtinAllFields.EF.RankInduction₂.Ex
open IsLocalRing Set
open Ideal (span)
variable {B : Type} [CommRing B] {I I' J J' : Ideal B} {n c : ℕ} {t : B}

theorem GoodMapLemmas.mem_sup {x : B} : x ∈ J ⊔ span {t} ↔ ∃ b, x - b * t ∈ J := by
  rw [sup_comm, Ideal.mem_span_singleton_sup]
  exact exists_congr fun b => ⟨by rintro ⟨y, h, rfl⟩; simpa, fun h => ⟨_, h, by ring⟩⟩

theorem GoodMapLemmas.mem_sup_range {y : B} {x : Fin n → B} : y ∈ J ⊔ span (range x) ↔ ∃ b : Fin n → B, y - ∑ i, b i * x i ∈ J := by
  simp only [Submodule.mem_sup, Ideal.mem_span_range_iff_exists_fun]
  exact ⟨by rintro ⟨y, h, _, ⟨b, rfl⟩, rfl⟩; exact ⟨b, by simpa⟩, fun ⟨b, h⟩ => ⟨_, h, _, ⟨b, rfl⟩, by ring⟩⟩

theorem GoodMapLemmas.span_succ (x : Fin (n + 1) → B) : span (range x) = span {x 0} ⊔ span (range (Fin.tail x)) := by
  rw [Fin.range_fin_succ, Ideal.span_insert]

theorem GoodMapLemmas.span_le {ι : Type} {x : ι → B} (h : ∀ i, x i ∈ I) : span (range x) ≤ I := Ideal.span_le.2 (range_subset_iff.2 h)

variable [IsLocalRing B]
local notation "𝔪" => maximalIdeal B

theorem GoodMapLemmas.sq {a b : B} (ha : a ∈ 𝔪) (hb : b ∈ 𝔪) : a * b ∈ J ⊔ 𝔪 ^ 2 := Ideal.mem_sup_right (pow_two 𝔪 ▸ Ideal.mul_mem_mul ha hb)

theorem GoodMapLemmas.cancel {a b : B} (ha : a ∉ 𝔪) (h : a * b ∈ J) : b ∈ J := (J.unit_mul_mem_iff_mem (notMem_maximalIdeal.1 ha)).1 h

open GoodMapLemmas

theorem Indep.anti {ι : Type} [Fintype ι] {x : ι → B} (h : Indep J x) (le : J' ≤ J ⊔ 𝔪 ^ 2) : Indep J' x :=
  ⟨h.mem, fun a m => h.indep a (sup_le le le_sup_right m)⟩

theorem Indep.tail {x : Fin (n + 1) → B} (h : Indep J x) : Indep (J ⊔ span {x 0}) (Fin.tail x) := by
  refine ⟨fun _ => h.mem _, fun a m i => ?_⟩
  rw [sup_right_comm, GoodMapLemmas.mem_sup] at m
  obtain ⟨b, m⟩ := m
  exact h.indep (Fin.cons (-b) a) (by simpa [Fin.sum_univ_succ, neg_add_eq_sub, Fin.tail] using m) i.succ

theorem Indep.head {x : Fin (n + 1) → B} (h : Indep J x) : x 0 ∉ J ⊔ span (range (Fin.tail x)) ⊔ 𝔪 ^ 2 := by
  rw [sup_right_comm, mem_sup_range]
  rintro ⟨b, m⟩
  simpa using h.indep (Fin.cons 1 (-b)) (by simpa [Fin.sum_univ_succ, sub_eq_add_neg, Fin.tail] using m) 0

theorem Indep.head' {x : Fin (n + 1) → B} (h : Indep J x) : x 0 ∉ J ⊔ 𝔪 ^ 2 := fun m => h.head (by
  rw [sup_right_comm]; exact Ideal.mem_sup_left m)

theorem Indep.cons {x : Fin n → B} (h : Indep J x) (m : t ∈ 𝔪) (ht : t ∉ J ⊔ span (range x) ⊔ 𝔪 ^ 2) : Indep J (Fin.cons t x : Fin (n + 1) → B) := by
  refine ⟨Fin.cases m h.mem, fun a ha => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at ha
  have : a 0 ∈ 𝔪 := by
    by_contra u
    refine ht (cancel u ?_)
    rw [sup_right_comm, mem_sup_range]
    exact ⟨fun i => -a i.succ, by simpa using ha⟩
  exact Fin.cases this (h.indep _ ((Submodule.add_mem_iff_right _ (GoodMapLemmas.sq this m)).1 ha))

theorem Indep.nil (x : Fin 0 → B) : Indep J x := ⟨finZeroElim, fun _ _ => finZeroElim⟩

theorem Indep.notMem {x : Fin n → B} (h : Indep (J ⊔ span {t}) x) (ht : t ∉ J ⊔ 𝔪 ^ 2) : t ∉ J ⊔ span (range x) ⊔ 𝔪 ^ 2 := by
  rw [sup_right_comm, mem_sup_range]
  rintro ⟨b, m⟩
  refine ht ((Submodule.sub_mem_iff_left _ (sum_mem fun i _ => GoodMapLemmas.sq (h.indep b ?_ i) (h.mem i))).1 m)
  rw [sup_right_comm, GoodMapLemmas.mem_sup]
  exact ⟨1, by simpa using neg_mem m⟩

theorem Indep.regular {ι : Type} [Fintype ι] {x : ι → B} (h : Indep J x) [IsRegularLocalRing (B ⧸ J)] :
    IsRegularLocalRing (B ⧸ J ⊔ span (range x)) := by
  have s := Ideal.Quotient.mk_surjective (I := J)
  have e := map_maximalIdeal_of_surjective _ s
  have : RegularLocalRings.Indep (Ideal.Quotient.mk J ∘ x) := by
    refine ⟨fun i => e ▸ Ideal.mem_map_of_mem _ (h.mem i), fun a m i => ?_⟩
    obtain ⟨a, rfl⟩ := s.comp_left a
    refine e ▸ Ideal.mem_map_of_mem _ (h.indep a ?_ i)
    rw [sup_comm, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_pow, e]
    simpa using m
  have := this.quotient
  rw [range_comp, ← Ideal.map_span] at this
  exact .of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup _ _)

theorem GoodMapLemmas.regular_sup [IsRegularLocalRing (B ⧸ J)] (m : t ∈ 𝔪) (ht : t ∉ J ⊔ 𝔪 ^ 2) : IsRegularLocalRing (B ⧸ J ⊔ span {t}) := by
  have : Indep J fun _ : Unit => t := ⟨fun _ => m, fun a h _ => by_contra fun u => ht (cancel u (by simpa using h))⟩
  have := this.regular
  rwa [range_const] at this

theorem Apart.anti (h : Apart I J c) (le : J' ≤ J ⊔ 𝔪 ^ 2) : Apart I J' c := h.imp fun _ h => ⟨h.1, h.2.anti le⟩

theorem Apart.mono (h : Apart I J c) (le : I ≤ I' ⊔ J) (ne : I' ≤ 𝔪) : Apart I' J c := by
  obtain ⟨x, m, h⟩ := h
  choose y hy z hz e using fun i => Submodule.mem_sup.1 (le (m i))
  refine ⟨y, hy, fun i => ne (hy i), fun a m => h.indep a ?_⟩
  simp only [← e, mul_add, Finset.sum_add_distrib]
  exact add_mem m (Ideal.mem_sup_left (sum_mem fun i _ => J.mul_mem_left _ (hz i)))

theorem Apart.sup (h : Apart I J (c + 1)) (ht : t ∈ 𝔪) : Apart I (J ⊔ span {t}) c := by
  obtain ⟨x, m, h⟩ := h
  have key : ∀ (k : Fin (c + 1)), (∀ (a : Fin (c + 1) → B) b, a k = 0 → ∑ i, a i * x i - b * t ∈ J ⊔ 𝔪 ^ 2 → ∀ i, a i ∈ 𝔪) →
      Apart I (J ⊔ span {t}) c := fun k H => by
    refine ⟨x ∘ k.succAbove, fun _ => m _, fun _ => h.mem _, fun a ha i => ?_⟩
    rw [sup_right_comm, GoodMapLemmas.mem_sup] at ha
    obtain ⟨b, hb⟩ := ha
    simpa using H (k.insertNth 0 a) b (by simp) (by simpa [Fin.sum_univ_succAbove _ k] using hb) (k.succAbove i)
  by_contra no
  refine no (key 0 fun a b _ hb k => by_contra fun u => no (key k fun a' b' z hb' => h.indep _ ?_))
  refine (Submodule.sub_mem_iff_left _ (GoodMapLemmas.sq (cancel u ?_) ht)).1 hb'
  have := h.indep (fun i => b' * a i - b * a' i) (by
    convert sub_mem (Ideal.mul_mem_left _ b' hb) (Ideal.mul_mem_left _ b hb') using 1
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring) k
  rwa [z, mul_zero, sub_zero, mul_comm] at this

theorem Apart.sup_range (h : Apart I J (c + n)) {x : Fin n → B} (m : ∀ i, x i ∈ 𝔪) : Apart I (J ⊔ span (range x)) c := by
  induction n generalizing J with
  | zero => simpa using h
  | succ n ih => rw [span_succ, ← sup_assoc]; exact ih (Apart.sup h (m 0)) fun _ => m _

theorem GoodMapLemmas.of_not_apart (le : I ≤ 𝔪) (h : ¬ Apart I J (c + 1)) : ∃ x : Fin c → B, (∀ i, x i ∈ I) ∧ I ≤ J ⊔ span (range x) ⊔ 𝔪 ^ 2 := by
  have key : ∀ c, Apart I J c → ¬ Apart I J (c + 1) → ∃ x : Fin c → B, (∀ i, x i ∈ I) ∧ I ≤ J ⊔ span (range x) ⊔ 𝔪 ^ 2 :=
    fun c ⟨x, m, i⟩ h => ⟨x, m, fun t ht => by_contra fun n => h ⟨Fin.cons t x, Fin.cases ht m, i.cons (le ht) n⟩⟩
  induction c with
  | zero => exact key 0 ⟨0, finZeroElim, .nil _⟩ h
  | succ c ih =>
    by_cases a : Apart I J (c + 1)
    · exact key _ a h
    obtain ⟨x, m, l⟩ := ih a
    exact ⟨Fin.cons 0 x, Fin.cases I.zero_mem m, by simpa using l⟩

theorem Apart.triangle (h : Apart I J (c + n)) (le : I' ≤ 𝔪) (no : ¬ Apart I' J (n + 1)) : Apart I I' c :=
  let ⟨_, m, l⟩ := of_not_apart le no
  (h.sup_range fun i => le (m i)).anti l

theorem GoodMapLemmas.derivations {K : Type} [Field K] [Algebra B K] [IsLocalHom (algebraMap B K)] (ne : I ≠ ⊤) (D : Fin c → Derivation ℤ B K)
    (kill : ∀ k, ∀ x ∈ I', D k x = 0) (ind : ∀ a : Fin c → K, (∀ x ∈ I, ∑ k, a k * D k x = 0) → a = 0) : Apart I I' c := by
  rcases c with _ | c
  · exact ⟨0, finZeroElim, .nil _⟩
  by_contra no
  obtain ⟨x, m, l⟩ := of_not_apart (le_maximalIdeal ne) no
  have z : ∀ b ∈ 𝔪, ∀ y : K, b • y = 0 := fun b hb y => by
    have : algebraMap B K b = 0 := by_contra fun h => hb (.of_map (algebraMap B K) _ (Ne.isUnit h))
    simp [Algebra.smul_def, this]
  suffices LinearIndependent K fun k i => D k (x i) by simpa using this.fintype_card_le_finrank
  refine Fintype.linearIndependent_iff.2 fun a ha => congrFun (ind a fun y hy => ?_)
  have hx : ∀ i, ∑ k, a k * D k (x i) = 0 := fun i => by simpa using congrFun ha i
  obtain ⟨_, h, q, hq, rfl⟩ := Submodule.mem_sup.1 (l hy)
  obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨b, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hs
  have : ∀ k, D k q = 0 := fun k => by
    rw [pow_two] at hq
    exact Submodule.mul_induction_on hq (fun a ha b hb => by simp [z a ha, z b hb]) fun _ _ a b => by simp [a, b]
  simp only [map_add, this, kill _ r hr, map_sum, Derivation.leibniz, z _ (le_maximalIdeal ne (m _)), add_zero, zero_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [← Finset.smul_sum, hx]

end ArtinAllFields.EF.RankInduction₂.Ex
