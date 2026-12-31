import Mathlib
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f42
section gel
variable {G M : Type} [Group G] [AddCommMonoid M] {U : Subgroup G}

def MemDoubleCoset₄ (U : Subgroup G) (a g : G) : Prop := ∃ k ∈ U, ∃ k' ∈ U, g = k * a * k'

theorem doubleCoset_mul_left_iff {a g u : G} (hu : u ∈ U) : MemDoubleCoset₄ U a (u * g) ↔ MemDoubleCoset₄ U a g := by
  constructor
  · rintro ⟨k, hk, k', hk', e⟩
    exact ⟨u⁻¹ * k, mul_mem (inv_mem hu) hk, k', hk', by rw [mul_assoc u⁻¹, mul_assoc, ← e]; group⟩
  · rintro ⟨k, hk, k', hk', e⟩
    exact ⟨u * k, mul_mem hu hk, k', hk', by rw [e]; group⟩

theorem doubleCoset_mul_right_iff {a g u : G} (hu : u ∈ U) : MemDoubleCoset₄ U a (g * u) ↔ MemDoubleCoset₄ U a g := by
  constructor
  · rintro ⟨k, hk, k', hk', e⟩
    exact ⟨k, hk, k' * u⁻¹, mul_mem hk' (inv_mem hu), by rw [← mul_assoc, ← e]; group⟩
  · rintro ⟨k, hk, k', hk', e⟩
    exact ⟨k, hk, k' * u, mul_mem hk' hu, by rw [e]; group⟩

theorem out_mk (g : G) : ∃ u ∈ U, (Quotient.out (g : G ⧸ U)) = g * u := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U g
  exact ⟨u, u.2, hu⟩

theorem doubleCoset_out_iff {a g : G} : MemDoubleCoset₄ U a (Quotient.out (g : G ⧸ U)) ↔ MemDoubleCoset₄ U a g := by
  obtain ⟨u, hu, e⟩ := out_mk (U := U) g
  rw [e, doubleCoset_mul_right_iff hu]

theorem mem_orb {a : G} {δ : G ⧸ U} : δ ∈ MulAction.orbit U (a : G ⧸ U) ↔ MemDoubleCoset₄ U a δ.out := by
  constructor
  · rintro ⟨k, rfl⟩
    exact doubleCoset_out_iff.2 ⟨k, k.2, 1, one_mem _, by simp⟩
  · rintro ⟨k, hk, k', hk', e⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    show ((k * a : G) : G ⧸ U) = δ
    rw [← QuotientGroup.out_eq' δ, e, QuotientGroup.mk_mul_of_mem _ hk']

def Fib (U : Subgroup G) (a b g : G) : Type :=
  {h : G ⧸ U // MemDoubleCoset₄ U a h.out ∧ MemDoubleCoset₄ U b (h.out⁻¹ * g)}

variable (τ : G → G)

theorem card_fib_comm (H : Subgroup G) (hUH : U ≤ H) (hm : ∀ x y, τ (x * y) = τ y * τ x) (hi : ∀ x, τ (τ x) = x)
    (hU : ∀ k ∈ U, τ k ∈ U) (hd : ∀ g ∈ H, ∃ k ∈ U, ∃ k' ∈ U, τ g = k * g * k') {a b : G} (ha : a ∈ H) (hb : b ∈ H)
    (g : G) : Nat.card (Fib U a b g) = Nat.card (Fib U b a g) := by
  by_cases hg : g ∈ H
  swap
  · have e : ∀ a b : G, a ∈ H → b ∈ H → IsEmpty (Fib U a b g) := fun a b ha hb => ⟨fun ⟨h, ⟨k, hk, k', hk', e1⟩,
      ⟨l, hl, l', hl', e2⟩⟩ => hg (by
        have : g = h.out * (h.out⁻¹ * g) := by group
        rw [this, e2, e1]
        exact mul_mem (mul_mem (mul_mem (hUH hk) ha) (hUH hk')) (mul_mem (mul_mem (hUH hl) hb) (hUH hl')))⟩
    have := e a b ha hb
    have := e b a hb ha
    simp
  have h1 : τ 1 = 1 := by
    have := hm 1 1
    rw [mul_one] at this
    exact mul_left_cancel (a := τ 1) (by rw [mul_one]; exact this.symm)
  have hinv : ∀ x, τ x⁻¹ = (τ x)⁻¹ := fun x => eq_inv_of_mul_eq_one_left (by rw [← hm, mul_inv_cancel, h1])
  have sym : ∀ c ∈ H, ∀ x, MemDoubleCoset₄ U c x → MemDoubleCoset₄ U c (τ x) := by
    rintro c hc x ⟨k, hk, k', hk', rfl⟩
    obtain ⟨l, hl, l', hl', e⟩ := hd c hc
    rw [hm, hm, e]
    exact (doubleCoset_mul_left_iff (hU _ hk')).2 ((doubleCoset_mul_right_iff (hU _ hk)).2 ⟨l, hl, l', hl', rfl⟩)
  obtain ⟨k, hk, k', hk', eg⟩ := hd g hg
  have c1 : Nat.card (Fib U a b g) = Nat.card (Fib U a b (τ g)) := by
    refine Nat.card_congr ((MulAction.toPerm k).subtypeEquiv fun h => ?_)
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective h
    show _ ↔ MemDoubleCoset₄ U a (Quotient.out ((k * h : G) : G ⧸ U)) ∧ MemDoubleCoset₄ U b ((Quotient.out ((k * h : G) : G ⧸ U))⁻¹ * τ g)
    obtain ⟨u, hu, e⟩ := out_mk (U := U) h
    obtain ⟨u', hu', e'⟩ := out_mk (U := U) (k * h)
    rw [e, e', eg, doubleCoset_mul_right_iff hu, doubleCoset_mul_right_iff hu', doubleCoset_mul_left_iff hk, mul_inv_rev, mul_inv_rev]
    refine and_congr_right fun _ => ?_
    have : u'⁻¹ * (k * h)⁻¹ * (k * g * k') = u'⁻¹ * (h⁻¹ * g) * k' := by group
    rw [this, doubleCoset_mul_right_iff hk', doubleCoset_mul_left_iff (inv_mem hu'), mul_assoc, doubleCoset_mul_left_iff (inv_mem hu)]
  have mv : ∀ (c d g : G), c ∈ H → d ∈ H → ∀ h : G, MemDoubleCoset₄ U c h → MemDoubleCoset₄ U d (h⁻¹ * τ g) →
      MemDoubleCoset₄ U d (g * (τ h)⁻¹) ∧ MemDoubleCoset₄ U c ((g * (τ h)⁻¹)⁻¹ * g) := fun c d g hc hd' h p q =>
    ⟨by have := sym d hd' _ q; rwa [hm, hi, hinv] at this,
     by have := sym c hc _ p; rwa [show (g * (τ h)⁻¹)⁻¹ * g = τ h by group]⟩
  rw [c1]
  refine Nat.card_congr ⟨fun h => ⟨((g * (τ h.1.out)⁻¹ : G) : G ⧸ U), ?_⟩,
    fun h => ⟨((τ g * (τ h.1.out)⁻¹ : G) : G ⧸ U), ?_⟩, fun h => Subtype.ext ?_, fun h => Subtype.ext ?_⟩
  · obtain ⟨p, q⟩ := mv a b g ha hb _ h.2.1 h.2.2
    obtain ⟨u, hu, e⟩ := out_mk (U := U) (g * (τ h.1.out)⁻¹)
    rw [e, doubleCoset_mul_right_iff hu, mul_inv_rev, mul_assoc, doubleCoset_mul_left_iff (inv_mem hu)]
    exact ⟨p, q⟩
  · obtain ⟨p, q⟩ := mv b a (τ g) hb ha _ h.2.1 (by rw [hi]; exact h.2.2)
    obtain ⟨u, hu, e⟩ := out_mk (U := U) (τ g * (τ h.1.out)⁻¹)
    rw [e, doubleCoset_mul_right_iff hu, mul_inv_rev, mul_assoc, doubleCoset_mul_left_iff (inv_mem hu)]
    exact ⟨p, q⟩
  · obtain ⟨u, hu, e⟩ := out_mk (U := U) (g * (τ h.1.out)⁻¹)
    show ((τ g * (τ (Quotient.out _))⁻¹ : G) : G ⧸ U) = h.1
    rw [e, hm, hm, hinv, hi,
      show τ g * (τ u * (h.1.out⁻¹ * τ g))⁻¹ = h.1.out * (τ u)⁻¹ by group,
      QuotientGroup.mk_mul_of_mem _ (inv_mem (hU _ hu)), QuotientGroup.out_eq']
  · obtain ⟨u, hu, e⟩ := out_mk (U := U) (τ g * (τ h.1.out)⁻¹)
    show ((g * (τ (Quotient.out _))⁻¹ : G) : G ⧸ U) = h.1
    rw [e, hm, hm, hinv, hi, hi,
      show g * (τ u * (h.1.out⁻¹ * g))⁻¹ = h.1.out * (τ u)⁻¹ by group,
      QuotientGroup.mk_mul_of_mem _ (inv_mem (hU _ hu)), QuotientGroup.out_eq']

theorem orb_comm (H : Subgroup G) (hUH : U ≤ H) (hm : ∀ x y, τ (x * y) = τ y * τ x) (hi : ∀ x, τ (τ x) = x)
    (hU : ∀ k ∈ U, τ k ∈ U) (hd : ∀ g ∈ H, ∃ k ∈ U, ∃ k' ∈ U, τ g = k * g * k') {a b : G} (ha : a ∈ H) (hb : b ∈ H)
    {F : G → M} (hF : ∀ g, ∀ k ∈ U, F (g * k) = F g) {A B : Finset (G ⧸ U)}
    (hA : ∀ δ, δ ∈ A ↔ MemDoubleCoset₄ U a δ.out) (hB : ∀ δ, δ ∈ B ↔ MemDoubleCoset₄ U b δ.out) :
    ∑ h ∈ A, ∑ h' ∈ B, F (h.out * h'.out) = ∑ h ∈ B, ∑ h' ∈ A, F (h.out * h'.out) := by
  let π : (G ⧸ U) × (G ⧸ U) → G ⧸ U := fun p => ((p.1.out * p.2.out : G) : G ⧸ U)
  have key : ∀ (c d : G) (C D : Finset (G ⧸ U)), (∀ δ, δ ∈ C ↔ MemDoubleCoset₄ U c δ.out) → (∀ δ, δ ∈ D ↔ MemDoubleCoset₄ U d δ.out) →
      ∀ γ, ((C ×ˢ D).filter (fun p => π p = γ)).card = Nat.card (Fib U c d γ.out) := by
    intro c d C D hC hD γ
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr ⟨fun p => ⟨p.1.1, ?_⟩, fun h => ⟨(h.1, ((h.1.out⁻¹ * γ.out : G) : G ⧸ U)), ?_⟩,
      fun p => Subtype.ext ?_, fun h => rfl⟩
    · obtain ⟨p1, p2⟩ := Finset.mem_filter.1 p.2
      obtain ⟨q1, q2⟩ := Finset.mem_product.1 p1
      refine ⟨(hC _).1 q1, ?_⟩
      obtain ⟨u, hu, e⟩ := out_mk (U := U) (p.1.1.out * p.1.2.out)
      have hγ : γ.out = p.1.1.out * p.1.2.out * u := (congrArg Quotient.out p2.symm).trans e
      rw [hγ, ← mul_assoc, inv_mul_cancel_left, doubleCoset_mul_right_iff hu]
      exact (hD _).1 q2
    · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(hC _).2 h.2.1, (hD _).2 (doubleCoset_out_iff.2 h.2.2)⟩, by
        obtain ⟨u, hu, e⟩ := out_mk (U := U) (h.1.out⁻¹ * γ.out)
        simp only [π]
        rw [e, ← mul_assoc, mul_inv_cancel_left, QuotientGroup.mk_mul_of_mem _ hu, QuotientGroup.out_eq']⟩
    · obtain ⟨-, p2⟩ := Finset.mem_filter.1 p.2
      refine Prod.ext rfl ?_
      rw [← QuotientGroup.out_eq' p.1.2, QuotientGroup.eq]
      have := QuotientGroup.eq.1 ((QuotientGroup.out_eq' γ).trans p2.symm)
      simpa [mul_assoc] using this
  have Fm : ∀ p, F (p.1.out * p.2.out) = F (π p).out := fun p => by
    obtain ⟨u, hu, e⟩ := out_mk (U := U) (p.1.out * p.2.out)
    simp only [π]
    rw [e, hF _ _ hu]
  have step : ∀ (C D : Finset (G ⧸ U)) (T : Finset (G ⧸ U)), (C ×ˢ D).image π ⊆ T →
      ∑ h ∈ C, ∑ h' ∈ D, F (h.out * h'.out) = ∑ γ ∈ T, ((C ×ˢ D).filter (fun p => π p = γ)).card • F γ.out := by
    intro C D T hT
    rw [← Finset.sum_product' (f := fun h h' : G ⧸ U => F (h.out * h'.out)),
      ← Finset.sum_fiberwise_of_maps_to (g := π) (t := T) (fun p hp => hT (Finset.mem_image_of_mem _ hp))]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun p hp => by rw [Fm, (Finset.mem_filter.1 hp).2]
  rw [step A B ((A ×ˢ B).image π ∪ (B ×ˢ A).image π) Finset.subset_union_left,
    step B A ((A ×ˢ B).image π ∪ (B ×ˢ A).image π) Finset.subset_union_right]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [key a b A B hA hB, key b a B A hB hA, card_fib_comm τ H hUH hm hi hU hd ha hb]
end gel

section st
variable {G M : Type} [Group G] [AddCommMonoid M] (N : Subgroup G)
abbrev ConjugateSubgroupQuotient (a : G) : Type := ↥N ⧸ ((N.map (MulAut.conj a).toMonoidHom).subgroupOf N)
def ConjugateQuotientSum (a : G) (F : G → M) : M := ∑ᶠ u : ConjugateSubgroupQuotient N a, F ((Quotient.out u : ↥N) * a)

theorem mem_map_conj_iff₂ {a n : G} : n ∈ N.map (MulAut.conj a).toMonoidHom ↔ a⁻¹ * n * a ∈ N := by
  rw [Subgroup.mem_map_equiv]; simp [MulAut.conj_symm_apply]

theorem exists_out_conjugateSubgroupQuotient (a : G) (n : N) : ∃ r ∈ N, ((Quotient.out (n : ConjugateSubgroupQuotient N a) : N) : G) = n * (a * r * a⁻¹) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul ((N.map (MulAut.conj a).toMonoidHom).subgroupOf N) n
  refine ⟨a⁻¹ * (u : N) * a, (mem_map_conj_iff₂ N).1 (Subgroup.mem_subgroupOf.1 u.2), ?_⟩
  rw [hu, Subgroup.coe_mul]; group

variable {N}
def comb {a b : G} (ha : ∀ n ∈ N, a * n * a⁻¹ ∈ N) (p : ConjugateSubgroupQuotient N a × ConjugateSubgroupQuotient N b) : ConjugateSubgroupQuotient N (a * b) :=
  ((p.1.out * ⟨a * (p.2.out : N) * a⁻¹, ha _ (p.2.out : N).2⟩ : N) : ConjugateSubgroupQuotient N (a * b))

theorem comb_bij {a b : G} (ha : ∀ n ∈ N, a * n * a⁻¹ ∈ N) (hb : ∀ n ∈ N, b * n * b⁻¹ ∈ N) :
    Function.Bijective (comb (b := b) ha) := by
  constructor
  · rintro ⟨u, w⟩ ⟨u', w'⟩ e
    have e1 := (mem_map_conj_iff₂ N).1 (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e))
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at e1
    have hu : u = u' := by
      rw [← QuotientGroup.out_eq' u, ← QuotientGroup.out_eq' u', QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_map_conj_iff₂]
      have := mul_mem (mul_mem (w.out : N).2 (hb _ e1)) (inv_mem (w'.out : N).2)
      convert this using 1
      push_cast; group
    subst hu
    refine Prod.ext rfl ?_
    rw [← QuotientGroup.out_eq' w, ← QuotientGroup.out_eq' w', QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_map_conj_iff₂]
    convert e1 using 1
    push_cast; group
  · intro q
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨r, hr, e⟩ := exists_out_conjugateSubgroupQuotient N a n
    obtain ⟨s, hs, e'⟩ := exists_out_conjugateSubgroupQuotient N b (⟨r⁻¹, inv_mem hr⟩ : N)
    refine ⟨((n : ConjugateSubgroupQuotient N a), ((⟨r⁻¹, inv_mem hr⟩ : N) : ConjugateSubgroupQuotient N b)), QuotientGroup.eq.2 ?_⟩
    rw [Subgroup.mem_subgroupOf, mem_map_conj_iff₂]
    convert inv_mem hs using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, e, e']
    group

theorem cosetSum_comp_eq_cosetSum_mul {a b : G} (ha : ∀ n ∈ N, a * n * a⁻¹ ∈ N) (hb : ∀ n ∈ N, b * n * b⁻¹ ∈ N)
    [Finite (ConjugateSubgroupQuotient N a)] [Finite (ConjugateSubgroupQuotient N b)] {F : G → M} (hF : ∀ g, ∀ k ∈ N, F (g * k) = F g) :
    ConjugateQuotientSum N a (fun g => ConjugateQuotientSum N b (fun g' => F (g * g'))) = ConjugateQuotientSum N (a * b) F := by
  let e := Equiv.ofBijective _ (comb_bij ha hb)
  have : Finite (ConjugateSubgroupQuotient N (a * b)) := Finite.of_equiv _ e
  have := Fintype.ofFinite (ConjugateSubgroupQuotient N a)
  have := Fintype.ofFinite (ConjugateSubgroupQuotient N b)
  have := Fintype.ofFinite (ConjugateSubgroupQuotient N (a * b))
  simp only [ConjugateQuotientSum, finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun p => ?_
  obtain ⟨r, hr, h⟩ := exists_out_conjugateSubgroupQuotient N (a * b) (p.1.out * ⟨a * (p.2.out : N) * a⁻¹, ha _ (p.2.out : N).2⟩)
  show F _ = F (((Quotient.out (comb ha p) : N) : G) * (a * b))
  rw [comb, h]
  refine (hF _ r hr).symm.trans (congrArg F ?_)
  push_cast; group
end st
end ArtinGaloisProofs.f42
