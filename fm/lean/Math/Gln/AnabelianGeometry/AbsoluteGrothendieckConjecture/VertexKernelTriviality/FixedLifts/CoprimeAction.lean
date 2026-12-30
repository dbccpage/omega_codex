import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.OrbitFixedPoints

namespace AbsoluteGrothendieck.VertexKernelTriviality.CoprimeFixedLifts
open AbsoluteGrothendieck.VertexKernelTriviality
variable {F : Type} [Group F] {p : ℕ} [Fact p.Prime]

theorem commutator_mem_commutatorWithElement {K : Subgroup F} {y k : F} (hk : k ∈ K) : k * y * k⁻¹ * y⁻¹ ∈ CommutatorWithElement K y :=
  Subgroup.subset_closure ⟨k, hk, rfl⟩

theorem commutatorWithElement_le {K L : Subgroup F} {y : F} (h : ∀ k ∈ K, k * y * k⁻¹ * y⁻¹ ∈ L) : CommutatorWithElement K y ≤ L := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨k, hk, rfl⟩
  exact h k hk

theorem commutatorWithElement_sup_le_of_coprime (N K1 K2 : Subgroup F) (y : F) (a : ℕ) (hq : y ^ p ^ a ∈ N)
    (hy : y ∈ Subgroup.normalizer (N : Set F)) (h1 : N ≤ K1) (h2 : N ≤ K2)
    (hK : K1 ≤ Subgroup.normalizer (N : Set F)) (hcm : ∀ k ∈ K1, k * y * k⁻¹ * y⁻¹ ∈ K1 ⊓ K2)
    (hc : Nat.Coprime p (N.relIndex K1)) : CommutatorWithElement K1 y ⊔ N ≤ CommutatorWithElement K2 y ⊔ N := by
  refine sup_le (commutatorWithElement_le fun k hk => ?_) le_sup_right
  have hC : CommutatorWithElement K1 y ⊔ N ≤ K1 ⊓ K2 := sup_le (commutatorWithElement_le hcm) (le_inf h1 h2)
  let τ : F ⧸ N → F ⧸ N := Quotient.map' (fun g : F => y * g * y⁻¹) (by
    intro g h hgh
    rw [QuotientGroup.leftRel_apply] at hgh ⊢
    have := (Subgroup.mem_normalizer_iff.1 hy _).1 hgh
    convert this using 1
    group)
  have hτ : ∀ g : F, τ (g : F ⧸ N) = ((y * g * y⁻¹ : F) : F ⧸ N) := fun _ => rfl
  have hit : ∀ (i : ℕ) (g : F), τ^[i] (g : F ⧸ N) = ((y ^ i * g * (y ^ i)⁻¹ : F) : F ⧸ N) := by
    intro i
    induction i with
    | zero => intro g; simp
    | succ i ih =>
      intro g
      rw [Function.iterate_succ_apply, hτ, ih]
      congr 1
      group
  have hfix : ∀ u ∈ N, ∀ g ∈ K1, ((u * g : F) : F ⧸ N) = (g : F ⧸ N) := by
    intro u hu g hg
    rw [QuotientGroup.eq]
    have := (Subgroup.mem_normalizer_iff''.1 (hK hg) _).1 (N.inv_mem hu)
    convert this using 1
    group
  obtain ⟨c, hcC, hf⟩ := exists_fixedPoint_in_orbit_of_iterate (p := p) N (CommutatorWithElement K1 y ⊔ N) (fun (g : F) (s : F ⧸ N) => g • s) τ a (k : F ⧸ N)
    (fun s => one_smul F s) (fun g _ h _ s => mul_smul g h s) (fun u hu _ => hfix u hu k hk)
    (coprime_relIndex_of_le N _ K1 le_sup_right (hC.trans inf_le_left) hc)
    (fun m hm => ⟨(m * k * y * (m * k)⁻¹ * y⁻¹)⁻¹ * m,
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_sup_left (commutator_mem_commutatorWithElement (K1.mul_mem (hC hm).1 hk)))) hm, by
        change τ ((m * k : F) : F ⧸ N) = (((m * k * y * (m * k)⁻¹ * y⁻¹)⁻¹ * m * k : F) : F ⧸ N)
        rw [hτ]
        congr 1
        group⟩)
    (fun m hm => by
      change τ^[p ^ a] ((m * k : F) : F ⧸ N) = ((m * k : F) : F ⧸ N)
      rw [hit, QuotientGroup.mk_mul_of_mem _ (N.inv_mem hq)]
      exact hfix _ hq _ (K1.mul_mem (hC hm).1 hk))
  change τ ((c * k : F) : F ⧸ N) = ((c * k : F) : F ⧸ N) at hf
  rw [hτ, QuotientGroup.eq] at hf
  have hn := (Subgroup.mem_normalizer_iff.1 (hK hk) _).1 hf
  have hm : c⁻¹ * y * c⁻¹⁻¹ * y⁻¹ ∈ CommutatorWithElement K2 y := commutator_mem_commutatorWithElement (K2.inv_mem (hC hcC).2)
  have he : k * y * k⁻¹ * y⁻¹ = k * ((y * (c * k) * y⁻¹)⁻¹ * (c * k)) * k⁻¹ * (c⁻¹ * y * c⁻¹⁻¹ * y⁻¹) := by
    group
  rw [he]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hn) (Subgroup.mem_sup_left hm)

theorem coprimeAction_of_prime (p : ℕ) [Fact p.Prime] : CoprimeAction p := by
  intro Q _ _ R K1 K2 y a hq hy h1 h2 hR hc1 hc2
  have key : ∀ L1 L2 : Subgroup Q, L1 ≤ R → (∀ s ∈ R, ∀ t ∈ R, s * t * s⁻¹ * t⁻¹ ∈ L1 ⊓ L2) →
      Nat.Coprime p (Nat.card L1) → CommutatorWithElement L1 y ≤ CommutatorWithElement L2 y := by
    intro L1 L2 hL hR hc
    have hn : Subgroup.normalizer ((⊥ : Subgroup Q) : Set Q) = ⊤ := Subgroup.normalizer_eq_top _
    have := commutatorWithElement_sup_le_of_coprime (p := p) ⊥ L1 L2 y a (by rw [hq]; exact Subgroup.one_mem _) (by rw [hn]; trivial) bot_le bot_le
      (by rw [hn]; exact le_top) (fun k hk => hR k (hL hk) y hy) (by rw [Subgroup.relIndex_bot_left]; exact hc)
    simpa using this
  exact le_antisymm (key K1 K2 h1 hR hc1) (key K2 K1 h2 (fun s hs t ht => ⟨(hR s hs t ht).2, (hR s hs t ht).1⟩) hc2)

end AbsoluteGrothendieck.VertexKernelTriviality.CoprimeFixedLifts
