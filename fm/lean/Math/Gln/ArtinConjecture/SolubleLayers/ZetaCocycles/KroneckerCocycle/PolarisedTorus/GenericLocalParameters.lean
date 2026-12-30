import Mathlib
open Polynomial
namespace ArtinSoluble.Z.K.Variety
variable {k R S ι : Type*} [Field k] [CommRing R] [CommRing S] [Algebra k R]

structure IsPar (e : R →ₐ[k] k) (t : ι → R) : Prop where
  zero : ∀ i, e (t i) = 0
  gen : ∀ g, e g = 0 → ∃ u, e u ≠ 0 ∧ u * g ∈ Ideal.span (Set.range t)

theorem exists_simple [CharZero k] [IsDomain R] (A : Subalgebra k R) {g : R} (hg : IsAlgebraic A g) :
    ∃ P : A[X], aeval g P = 0 ∧ aeval g (derivative P) ≠ 0 := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  obtain ⟨P, h0, hP⟩ := hg
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with | _ n ih =>
  have hd := (natDegree_pos_of_aeval_root h0 hP fun x hx => Subtype.ext hx).ne'
  by_cases h : aeval g (derivative P) = 0
  · exact ih _ (hn ▸ natDegree_derivative_lt hd) _ (by simpa using hd) h rfl
  · exact ⟨P, hP, h⟩

theorem generic_par [CharZero k] [IsDomain R] [Algebra.FiniteType k R] (t : ι → R)
    (ht : ∀ g : R, IsAlgebraic (Algebra.adjoin k (Set.range t)) g) :
    ∃ h : R, h ≠ 0 ∧ ∀ e : R →ₐ[k] k, e h ≠ 0 → IsPar e fun i => t i - algebraMap k R (e (t i)) := by
  choose P h0 h1 using fun g => exists_simple _ (ht g)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := R)
  refine ⟨∏ g ∈ s, aeval g (derivative (P g)), Finset.prod_ne_zero_iff.2 fun g _ => h1 g, fun e he => ⟨by simp, ?_⟩⟩
  set I := Ideal.span (Set.range fun i => t i - algebraMap k R (e (t i)))
  have key : ∀ g, ∃ u, e u ≠ 0 ∧ u * (g - algebraMap k R (e g)) ∈ I := fun g => by
    induction (hs.ge trivial : g ∈ Algebra.adjoin k (s : Set R)) using Algebra.adjoin_induction with
    | algebraMap c => exact ⟨1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨⟨u, hu, a⟩, v, hv, b⟩ := And.intro a b
      refine ⟨u * v, by simp [hu, hv], ?_⟩
      convert add_mem (I.mul_mem_left v a) (I.mul_mem_left u b) using 1; simp only [map_add]; ring
    | mul x y _ _ a b =>
      obtain ⟨⟨u, hu, a⟩, v, hv, b⟩ := And.intro a b
      refine ⟨u * v, by simp [hu, hv], ?_⟩
      convert add_mem (I.mul_mem_left (v * y) a) (I.mul_mem_left (u * algebraMap k R (e x)) b) using 1
      simp only [map_mul]; ring
    | mem g hg =>
      have hA : ∀ a ∈ Algebra.adjoin k (Set.range t), e a = 0 → a ∈ I := fun a ha h => by
        have := AlgHom.adjoin_le_equalizer (Ideal.Quotient.mkₐ k I) ((Algebra.ofId k _).comp e) (s := Set.range t)
          (by rintro _ ⟨i, rfl⟩; exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)) ha
        simpa [h, Ideal.Quotient.eq_zero_iff_mem] using this
      obtain ⟨q, hq⟩ := ((P g).map (algebraMap _ R)).binomExpansion g (algebraMap k R (e g) - g)
      rw [derivative_map] at hq
      simp only [eval_map_algebraMap, add_sub_cancel, h0, zero_add] at hq
      rw [map_prod, Finset.prod_ne_zero_iff] at he
      refine ⟨-(aeval g (derivative (P g)) + q * (algebraMap k R (e g) - g)), by simpa using he g hg, ?_⟩
      convert hA (aeval (algebraMap k R (e g)) (P g)) ?_ (by rw [hq]; simp) using 1
      · rw [hq]; ring
      · rw [IsScalarTower.algebraMap_apply k (Algebra.adjoin k (Set.range t)) R, aeval_algebraMap_apply]
        exact Subtype.prop _
  exact fun g hg => by simpa [hg] using key g

theorem IsPar.transport {e e' : R →ₐ[k] k} {t : ι → R} (h : IsPar e t) (φ ψ : R →+* S) (v : S →+* k)
    (hφ : ∀ g, v (φ g) = e g) (hψ : ∀ g, v (ψ g) = e' g) (hi : Function.Injective ψ)
    (h1 : ∀ g, ∃ a b, e' a ≠ 0 ∧ ψ a * φ g = ψ b) (h2 : ∀ g, ∃ a b, e a ≠ 0 ∧ φ a * ψ g = φ b) :
    ∃ t' : ι → R, IsPar e' t' := by
  choose a b ha hab using h1
  have hb : ∀ g, e' (b g) = e' (a g) * e g := fun g => by rw [← hψ, ← hab, map_mul, hφ, hψ]
  refine ⟨b ∘ t, fun i => by simp [hb, h.zero], fun g hg => ?_⟩
  have key : ∀ f ∈ Ideal.span (Set.range t), ∃ x, ∃ y ∈ Ideal.span (Set.range (b ∘ t)), e' x ≠ 0 ∧ ψ x * φ f = ψ y := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨i, rfl⟩ := hf; exact ⟨_, _, Ideal.subset_span ⟨i, rfl⟩, ha _, hab _⟩
    | zero => exact ⟨1, 0, by simp⟩
    | add f f' _ _ p q =>
      obtain ⟨⟨x, y, hy, hx, p⟩, x', y', hy', hx', q⟩ := And.intro p q
      refine ⟨x * x', _, add_mem (Ideal.mul_mem_left _ x' hy) (Ideal.mul_mem_left _ x hy'), by simp [hx, hx'], ?_⟩
      simp only [map_add, map_mul, ← p, ← q]; ring
    | smul c f _ p =>
      obtain ⟨x, y, hy, hx, p⟩ := p
      refine ⟨a c * x, _, Ideal.mul_mem_left _ (b c) hy, by simp [hx, ha], ?_⟩
      simp only [smul_eq_mul, map_mul, ← p, ← hab]; ring
  obtain ⟨c, d, hc, hcd⟩ := h2 g
  obtain ⟨u, hu, hd⟩ := h.gen d (by rw [← hφ, ← hcd, map_mul, hψ, hg, mul_zero])
  obtain ⟨x, y, hy, hx, p⟩ := key _ hd
  refine ⟨x * b (u * c), by simp [hx, hb, ha, hu, hc], ?_⟩
  convert Ideal.mul_mem_left _ (a (u * c)) hy using 1
  apply hi
  simp only [map_mul, ← p, ← hab, ← hcd]; ring

theorem IsPar.linear [Fintype ι] {e : R →ₐ[k] k} {t : ι → R} (h : IsPar e t) {g : R} (hg : e g = 0) :
    ∃ c : ι → k, g - ∑ i, c i • t i ∈ RingHom.ker e * RingHom.ker e := by
  obtain ⟨u, hu, hd⟩ := h.gen g hg
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.mul_mem_left _ (algebraMap k R (e u)⁻¹) hd)
  refine ⟨fun i => e (c i), ?_⟩
  have : g - ∑ i, e (c i) • t i = (1 - algebraMap k R (e u)⁻¹ * u) * g + ∑ i, (c i - algebraMap k R (e (c i))) * t i := by
    simp only [sub_mul, Finset.sum_sub_distrib, hc, Algebra.smul_def]; ring
  rw [this]
  exact add_mem (Ideal.mul_mem_mul (by simp [hu]) hg) (sum_mem fun i _ => Ideal.mul_mem_mul (by simp) (h.zero i))

theorem exists_algebraic [IsDomain R] [Fintype ι]
    (h : ∀ s : Finset R, AlgebraicIndependent k (fun x : s => x.1) → s.card ≤ Fintype.card ι) :
    ∃ t : ι → R, ∀ g : R, IsAlgebraic (Algebra.adjoin k (Set.range t)) g := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k R
  have : s.Finite := by
    by_contra hn
    obtain ⟨u, hu, e⟩ := Set.Infinite.exists_subset_card_eq hn (Fintype.card ι + 1)
    have := h u (hs.1.mono hu); omega
  lift s to Finset R using this
  obtain ⟨f⟩ : Nonempty (s ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using h s hs.1)
  refine ⟨Function.extend f Subtype.val 0, fun g => (hs.isAlgebraic.1 g).tower_top_of_subalgebra_le (Algebra.adjoin_mono ?_)⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, f.injective.extend_apply _ _ _⟩

end ArtinSoluble.Z.K.Variety
