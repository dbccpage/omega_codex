import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopesInExtensions.HodgeTateFiniteness
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Matrix TensorProduct
open PadicHodge

noncomputable section
namespace ArtinGaloisProofs.SlopesInExtensions
variable {p : ℕ} [Fact p.Prime]

section mv
variable {R : Type} [CommRing R] {k n : ℕ}
theorem bd_mulVec_inl (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) (C : Matrix (Fin n) (Fin k) R)
    (D : Matrix (Fin n) (Fin n) R) (v : Fin (k + n) → R) (l : Fin k) :
    (bd A B C D *ᵥ v) (finSumFinEquiv (Sum.inl l)) =
      (A *ᵥ (fun j => v (finSumFinEquiv (Sum.inl j))) + B *ᵥ fun j => v (finSumFinEquiv (Sum.inr j))) l := by
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp [bd, Matrix.reindex_apply]
theorem bd_mulVec_inr (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) (C : Matrix (Fin n) (Fin k) R)
    (D : Matrix (Fin n) (Fin n) R) (v : Fin (k + n) → R) (l : Fin n) :
    (bd A B C D *ᵥ v) (finSumFinEquiv (Sum.inr l)) =
      (C *ᵥ (fun j => v (finSumFinEquiv (Sum.inl j))) + D *ᵥ fun j => v (finSumFinEquiv (Sum.inr j))) l := by
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp [bd, Matrix.reindex_apply]
end mv

abbrev E (p : ℕ) [Fact p.Prime] := Qp p ⊗[ℚ_[p]] ℂ_[p]

theorem ht_le {k n : ℕ} {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {V : LRep p (k + n)} {U₁ : LRep p k}
    {U₂ : LRep p n} (hV : ∀ g ∈ H, ∃ c, (V g).val = bd (U₁ g).val c 0 (U₂ g).val) (γ : Γ p) (i : ℤ) :
    Module.finrank (Qp p) (HodgeTateSpace H V γ i) ≤
      Module.finrank (Qp p) (HodgeTateSpace H U₁ γ i) + Module.finrank (Qp p) (HodgeTateSpace H U₂ γ i) := by
  have := fd_ht ho V γ i
  have := fd_ht ho U₁ γ i
  have := fd_ht ho U₂ γ i
  let e := finSumFinEquiv (m := k) (n := n)
  let π : HodgeTateSpace H V γ i →ₗ[Qp p] HodgeTateSpace H U₂ γ i :=
    (LinearMap.funLeft (Qp p) (E p) (fun l : Fin n => e (Sum.inr l)) ∘ₗ (HodgeTateSpace H V γ i).subtype).codRestrict _
      fun x => by
        refine ⟨fun g hg => funext fun l => ?_, fun a ha l => x.2.2 a ha _⟩
        obtain ⟨c, hc⟩ := hV g hg
        have := congrFun (x.2.1 g hg) (e (Sum.inr l))
        rw [Pi.smul_apply, hc, bd_map, bd_mulVec_inr, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec,
          zero_add] at this
        exact this
  let κ : LinearMap.ker π →ₗ[Qp p] HodgeTateSpace H U₁ γ i :=
    (LinearMap.funLeft (Qp p) (E p) (fun l : Fin k => e (Sum.inl l)) ∘ₗ (HodgeTateSpace H V γ i).subtype ∘ₗ
      (LinearMap.ker π).subtype).codRestrict _ fun x => by
        have h0 : (fun l => x.1.1 (e (Sum.inr l))) = 0 := congrArg Subtype.val x.2
        refine ⟨fun g hg => funext fun l => ?_, fun a ha l => x.1.2.2 a ha _⟩
        obtain ⟨c, hc⟩ := hV g hg
        have := congrFun (x.1.2.1 g hg) (e (Sum.inl l))
        rw [Pi.smul_apply, hc, bd_map, bd_mulVec_inl] at this
        have h1 : (fun j => (algClosureTensorMap (σCa g)) (x.1.1 (e (Sum.inr j)))) = 0 := funext fun j => by
          rw [show x.1.1 (e (Sum.inr j)) = 0 from congrFun h0 j, map_zero]; rfl
        rw [h1, Matrix.mulVec_zero, add_zero] at this
        exact this
  have hκ : Function.Injective κ := by
    intro x y hxy
    have h0 : (fun l => x.1.1 (e (Sum.inr l))) = 0 := congrArg Subtype.val x.2
    have h0' : (fun l => y.1.1 (e (Sum.inr l))) = 0 := congrArg Subtype.val y.2
    have h1 : (fun l => x.1.1 (e (Sum.inl l))) = fun l => y.1.1 (e (Sum.inl l)) := congrArg Subtype.val hxy
    refine Subtype.ext (Subtype.ext (funext fun j => ?_))
    obtain ⟨s, rfl⟩ := e.surjective j
    rcases s with l | l
    · exact congrFun h1 l
    · exact (congrFun h0 l).trans (congrFun h0' l).symm
  have h1 := LinearMap.finrank_range_add_finrank_ker π
  have h2 := LinearMap.finrank_le_finrank_of_injective hκ
  have h3 := (LinearMap.range π).finrank_le
  omega

end ArtinGaloisProofs.SlopesInExtensions
