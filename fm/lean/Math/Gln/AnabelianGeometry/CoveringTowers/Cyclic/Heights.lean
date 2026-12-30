import Gln.AnabelianGeometry.CoveringTowers.Algebra.CohenMacaulay
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Defs
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Rings

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open Iwasawa Cyclic

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {T T₀ : Type} [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] {j : T →ₜ* T₀} {σ : T →ₜ* T} {q I : Ideal (Iwasawa p T)}

theorem Cyclic.IsGoodPrime.isPrime (h : IsGoodPrime j q) : q.IsPrime := by
  obtain ⟨q₀, _, -, -, rfl⟩ := h
  infer_instance

theorem Cyclic.IsGoodPrime.natCast_mem (h : IsGoodPrime j q) : (p : Iwasawa p T) ∈ q := by
  obtain ⟨q₀, -, h, -, rfl⟩ := h
  simpa using h

theorem Cyclic.IsGoodPrime.ker_le (h : IsGoodPrime j q) : RingHom.ker (map p j) ≤ q := by
  obtain ⟨q₀, -, -, -, rfl⟩ := h
  exact Ideal.ker_le_comap _

namespace CyclicCover

variable (c : CyclicCover p r j σ)

include c

omit c in
theorem exists_isPrime_height_le {R : Type*} [CommRing R] {I : Ideal R} {n : ℕ} (h : I.height ≤ n) :
    ∃ q : Ideal R, q.IsPrime ∧ I ≤ q ∧ q.height ≤ n := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by simp) h)
  obtain ⟨q, hq, hI, e⟩ := Ideal.exists_isPrime_height_eq hm.symm
  exact ⟨q, hq, hI, by rwa [e, hm]⟩

theorem height_ker : (RingHom.ker (map p j)).height = (r * (p - 1) : ℕ) := by
  have := c.isFree_up
  rw [← c.span_normal, c.isRegularFamily_normal.height_span (c.span_normal ▸ c.isPrime_ker.ne_top),
    card_normalIndex]

theorem height_comap (q₀ : Ideal (Iwasawa p T₀)) [q₀.IsPrime] :
    (q₀.comap (map p j)).height = q₀.height + (r * (p - 1) : ℕ) := by
  have := c.isFree_up
  have := c.isFree_down
  let Y := Iwasawa p T ⧸ RingHom.ker (map p j).toRingHom
  let : Algebra Y (Iwasawa p T₀) := (map p j).toRingHom.kerLift.toAlgebra
  obtain ⟨b, -⟩ := c.exists_basis (Y := Y) (RingHom.kerLift_injective _)
    (Ideal.Quotient.mk_surjective.range_comp _).symm
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have e : (q₀.under Y).height = q₀.height := by
    apply le_antisymm
    · rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (q₀.under Y) q₀]
      exact le_self_add
    · have h := Order.height_le_height_apply_of_strictMono
        (PrimeSpectrum.comap (algebraMap Y (Iwasawa p T₀)))
        (fun a b h => Ideal.IsIntegral.under_lt_under (R := Y) (I := a.1) (J := b.1) h) ⟨q₀, ‹_›⟩
      rwa [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h
  rw [← e, ← card_normalIndex]
  exact c.isRegularFamily_normal.height_comap Ideal.Quotient.mk_surjective
    (Ideal.mk_ker.trans c.span_normal.symm) (q₀.under Y)

theorem exists_comap_eq [q.IsPrime] (h : RingHom.ker (map p j) ≤ q) :
    ∃ q₀ : Ideal (Iwasawa p T₀), q₀.IsPrime ∧ q₀.comap (map p j) = q := by
  let := (map p j).toRingHom.toAlgebra
  have : Module.Finite (Iwasawa p T) (Iwasawa p T₀) := c.finite
  obtain ⟨Q, -, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q (⊥ : Ideal (Iwasawa p T₀)) h
  exact ⟨Q, hQ⟩

theorem exists_isGoodPrime_of_height_sup (hp : (p : Iwasawa p T) ∈ I) (hJ : RingHom.ker (map p j) ≤ I)
    (h : I.height ≤ (r * (p - 1) + 4 : ℕ)) : ∃ q, IsGoodPrime j q ∧ I ≤ q := by
  obtain ⟨q, _, hI, hq⟩ := exists_isPrime_height_le h
  obtain ⟨q₀, _, rfl⟩ := c.exists_comap_eq (hJ.trans hI)
  rw [c.height_comap, Nat.cast_add, add_comm] at hq
  exact ⟨_, ⟨q₀, ‹_›, by simpa using hI hp, (ENat.add_le_add_iff_left (ENat.natCast_ne_top _)).1 hq, rfl⟩,
    hI⟩

theorem exists_isGoodPrime_ge (hp : (p : Iwasawa p T) ∈ I) (h : I.height ≤ 4) :
    ∃ q, IsGoodPrime j q ∧ I ≤ q := by
  have := c.isFree_up
  have h' := (IsCohenMacaulay.of_isRegularLocalRing _).height_sup_span_le (x := c.normal) I
    fun i => c.isRegularSystem.mem (some (.inl i))
  rw [c.span_normal, card_normalIndex, add_comm] at h'
  obtain ⟨q, hq, hI⟩ := c.exists_isGoodPrime_of_height_sup (Ideal.mem_sup_left hp) le_sup_right
    (h'.trans (add_le_add le_rfl h))
  exact ⟨q, hq, le_sup_left.trans hI⟩

theorem exists_isGoodPrime_comap_le {I₀ : Ideal (Iwasawa p T₀)} (h : I₀.height ≤ 3) :
    ∃ q, IsGoodPrime j q ∧ I₀.comap (map p j) ≤ q := by
  have := c.isFree_down
  obtain ⟨q₀, _, hI, hq⟩ := exists_isPrime_height_le (n := 4)
    (((IsCohenMacaulay.of_isRegularLocalRing _).height_sup_span_singleton_le I₀
      (p_mem_maximalIdeal p T₀)).trans (add_le_add h le_rfl))
  exact ⟨_, ⟨q₀, ‹_›, hI (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)), hq, rfl⟩,
    Ideal.comap_mono (le_sup_left.trans hI)⟩

theorem exists_isGoodPrime : ∃ q : Ideal (Iwasawa p T), IsGoodPrime j q :=
  (c.exists_isGoodPrime_comap_le (I₀ := ⊥) (by simp [Ideal.height_bot])).imp fun _ h => h.1

theorem not_ker_le (hp : 7 ≤ p) (hr : 2 ≤ r) (h : I.height ≤ 4) : ¬ RingHom.ker (map p j) ≤ I := fun hJ => by
  have h' : r * (p - 1) ≤ 4 := Nat.cast_le.1 (c.height_ker.ge.trans ((Ideal.height_mono hJ).trans h))
  have := Nat.mul_le_mul hr (Nat.sub_le_sub_right hp 1)
  omega

theorem not_augmentationIdeal_le (hr : 2 ≤ r) (h : IsGoodPrime j q) : ¬ augmentationIdeal p T ≤ q := fun hI => by
  have := c.isFree_up
  have h' := c.isRegularSystem.isRegularFamily.card_le_height (I := q) (by
    rintro (_ | i)
    exacts [h.natCast_mem, hI (c.span_normal_tangent.le (Ideal.subset_span ⟨i, rfl⟩))])
  obtain ⟨q₀, _, -, hq, rfl⟩ := h
  rw [c.height_comap, Fintype.card_option, Fintype.card_sum, card_normalIndex] at h'
  have h' := (Nat.cast_le (α := ℕ∞) (n := 4 + r * (p - 1))).1 (h'.trans (add_le_add hq le_rfl))
  simp only [Fintype.card_sum, Fintype.card_fin] at h'
  omega

theorem five_le_height (h : ∀ q, IsGoodPrime j q → ¬ I ≤ q) :
    5 ≤ (I.map (map p j) ⊔ Ideal.span {(p : Iwasawa p T₀)}).height := by
  have := c.isFree_down
  refine Height.le_height_iff.2 fun q₀ _ hI =>
    Order.add_one_le_of_lt (x := (4 : ℕ∞)) (not_le.1 fun hq => ?_)
  exact h _ ⟨q₀, ‹_›, hI (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)), hq, rfl⟩
    (Ideal.map_le_iff_le_comap.1 (le_sup_left.trans hI))

theorem exists_isRegularFamily (h : ∀ q, IsGoodPrime j q → ¬ I ≤ q) :
    ∃ f : Fin 4 → Iwasawa p T, (∀ i, f i ∈ I) ∧ IsRegularFamily (Iwasawa p T)
      (Sum.elim (fun o : Option _ => o.elim (p : Iwasawa p T) c.normal) f) := by
  have := c.isFree_up
  have hS := IsCohenMacaulay.of_isRegularLocalRing (Iwasawa p T)
  by_cases hI : I = ⊤
  · exact hS.exists_extension c.isRegularFamily_option (by simp [hI])
  set x := fun o : Option _ => o.elim (p : Iwasawa p T) c.normal
  obtain ⟨y, hy, hreg⟩ := hS.exists_extension (I := I ⊔ Ideal.span (Set.range x)) (n := 4)
    c.isRegularFamily_option (by
      rw [Fintype.card_option, card_normalIndex, add_right_comm, Nat.cast_succ]
      refine Order.add_one_le_of_lt (not_le.1 fun hq => ?_)
      obtain ⟨q, hq, hle⟩ := c.exists_isGoodPrime_of_height_sup (I := I ⊔ Ideal.span (Set.range x))
        (Ideal.mem_sup_right (Ideal.subset_span ⟨none, rfl⟩))
        (le_sup_of_le_right (c.span_normal.ge.trans
          (Ideal.span_mono (Set.range_comp_subset_range some x)))) hq
      exact h q hq (le_sup_left.trans hle))
  choose f hf z hz e using fun i => Submodule.mem_sup.1 (hy i)
  refine ⟨f, hf, hS.isRegularFamily_of_height ?_ (hreg.card_le_height ?_)⟩
  · rintro ((_ | i) | i)
    exacts [p_mem_maximalIdeal p T, c.isRegularSystem.mem (some (.inl i)),
      IsLocalRing.le_maximalIdeal hI (hf i)]
  · rw [Set.Sum.elim_range, Ideal.span_union, sup_comm]
    rintro (i | i)
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Sum.elim_inr, ← e]
      exact Submodule.add_mem_sup (Ideal.subset_span ⟨i, rfl⟩) (hz i)

theorem exists_isRegularFamily_quotient (h : ∀ q, IsGoodPrime j q → ¬ I ≤ q) :
    ∃ f : Fin 4 → Iwasawa p T, (∀ i, f i ∈ I) ∧ IsRegularFamily (Iwasawa p T ⧸ RingHom.ker (map p j))
      fun o : Option _ => o.elim (p : Iwasawa p T) f := by
  classical
  obtain ⟨f, hf, hreg⟩ := c.exists_isRegularFamily h
  refine ⟨f, hf, ?_⟩
  convert hreg.of_surjective (Finset.univ.image fun a => .inl (some a))
    (Submodule.mkQ (RingHom.ker (map p j))) (Submodule.mkQ_surjective _) ?_
    (f := fun o : Option (Fin 4) => o.elim (.inl none) .inr) ?_ ?_ with o
  · cases o <;> rfl
  · rw [Submodule.ker_mkQ, smul_eq_mul, Ideal.mul_top, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, ← Set.range_comp]
    exact c.span_normal.symm
  · rintro (_ | a) (_ | b) <;> simp
  · rintro (_ | a) <;> simp

end CyclicCover

end MainClauses.AnabelianReciprocity.Tower
