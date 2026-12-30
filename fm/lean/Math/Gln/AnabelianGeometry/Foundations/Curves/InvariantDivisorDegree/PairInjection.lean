import Gln.AnabelianGeometry.Foundations.Curves.InvariantDivisorDegree.Filter

noncomputable section

namespace PadicSections
namespace G
namespace SchmidtFilterCount

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.G.SchmidtDivisorFilter

variable {X : Type} {τ : Equiv.Perm X} {δ : ℕ} {φ : X → ZMod δ}

theorem filt_deg [NeZero δ] (hφ : ∀ x, φ (τ x) = φ x + 1) {D : X →₀ ℤ} (hD : Inv τ D) (c : ZMod δ)
    {a : ℕ} (hd : dg D = ((δ * a : ℕ) : ℤ)) : dg (D.filter fun x => φ x = c) = a := by
  have h1 := degree_eq_mul_degree_filter hφ hD c
  rw [hd] at h1
  push_cast at h1
  have hδ : (δ : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne δ
  exact (mul_left_cancel₀ hδ h1).symm

theorem count [NeZero δ] (hφ : ∀ x, φ (τ x) = φ x + 1) (h01 : (0 : ZMod δ) ≠ 1) (n M : ℕ)
    (hM : 2 * M ≤ n) (g : ℕ → Finset (X →₀ ℤ))
    (hg : ∀ a ∈ Finset.Icc M (n - M), (g a : Set (X →₀ ℤ)) = Eff τ (δ * a))
    (hfin : (Eff (τ ^ δ) n).Finite) :
    ∑ a ∈ Finset.Icc M (n - M), (g a).card * (g (n - a)).card ≤ (Eff (τ ^ δ) n).ncard := by
  classical
  have mem : ∀ a ∈ Finset.Icc M (n - M), ∀ D, D ∈ g a ↔ D ∈ Eff τ (δ * a) := fun a ha D => by
    rw [← Finset.mem_coe, hg a ha]
  have hna : ∀ a ∈ Finset.Icc M (n - M), n - a ∈ Finset.Icc M (n - M) := fun a ha => by
    rw [Finset.mem_Icc] at ha ⊢; omega
  let T := (Finset.Icc M (n - M)).biUnion fun a => g a ×ˢ g (n - a)
  have hT : T.card = ∑ a ∈ Finset.Icc M (n - M), (g a).card * (g (n - a)).card := by
    rw [Finset.card_biUnion]
    · simp only [Finset.card_product]
    · intro a ha b hb hab
      refine Finset.disjoint_left.2 fun p hpa hpb => hab ?_
      have h1 := ((mem a ha p.1).1 (Finset.mem_product.1 hpa).1).2.2
      have h2 := ((mem b hb p.1).1 (Finset.mem_product.1 hpb).1).2.2
      rw [h1] at h2
      have h3 : δ * a = δ * b := by exact_mod_cast h2
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne δ)) h3
  let Φ : (X →₀ ℤ) × (X →₀ ℤ) → X →₀ ℤ := fun p =>
    (p.1.filter fun x => φ x = 0) + p.2.filter fun x => φ x = 1
  have memT : ∀ p ∈ T, ∃ a, a ≤ n ∧ p.1 ∈ Eff τ (δ * a) ∧ p.2 ∈ Eff τ (δ * (n - a)) := fun p hp => by
    obtain ⟨a, ha, hp⟩ := Finset.mem_biUnion.1 hp
    rw [Finset.mem_product] at hp
    refine ⟨a, by rw [Finset.mem_Icc] at ha; omega, (mem a ha _).1 hp.1, (mem _ (hna a ha) _).1 hp.2⟩
  rw [← hT, Set.ncard_eq_toFinset_card _ hfin]
  refine Finset.card_le_card_of_injOn Φ (fun p hp => ?_) (fun p hp p' hp' he => ?_)
  · obtain ⟨a, han, ⟨h1, i1, d1⟩, ⟨h2, i2, d2⟩⟩ := memT p hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    refine ⟨add_nonneg (filt_nonneg h1 0) (filt_nonneg h2 1), fun x => ?_, ?_⟩
    · simp only [Φ, Finsupp.add_apply]
      rw [filt_inv hφ i1 0 x, filt_inv hφ i2 1 x]
    · simp only [Φ]
      rw [zetaNorm_degree_add, filt_deg hφ i1 0 d1, filt_deg hφ i2 1 d2]
      push_cast [han]
      ring
  · obtain ⟨-, -, ⟨-, i1, -⟩, ⟨-, i2, -⟩⟩ := memT p hp
    obtain ⟨-, -, ⟨-, i1', -⟩, ⟨-, i2', -⟩⟩ := memT p' hp'
    have e0 := congrArg (fun D : X →₀ ℤ => D.filter fun x => φ x = 0) he
    have e1 := congrArg (fun D : X →₀ ℤ => D.filter fun x => φ x = 1) he
    simp only [Φ] at e0 e1
    rw [filt_two _ _ h01, filt_two _ _ h01] at e0
    rw [add_comm, filt_two _ _ h01.symm, add_comm, filt_two _ _ h01.symm] at e1
    exact Prod.ext (filt_inj hφ i1 i1' 0 e0) (filt_inj hφ i2 i2' 1 e1)

end SchmidtFilterCount
end G
end PadicSections
