import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.FactorThroughMultiplication

noncomputable section

namespace PadicSections
namespace G

theorem pruferDualContragredient_invApp {J : Type} [AddCommGroup J] (u : (AddMonoid.End J)ˣ) (x : J) :
    (↑u⁻¹ : AddMonoid.End J) ((↑u : AddMonoid.End J) x) = x :=
  DFunLike.congr_fun (Units.inv_mul u) x

theorem pruferDualContragredient_appInv {J : Type} [AddCommGroup J] (u : (AddMonoid.End J)ˣ) (x : J) :
    (↑u : AddMonoid.End J) ((↑u⁻¹ : AddMonoid.End J) x) = x :=
  DFunLike.congr_fun (Units.mul_inv u) x

theorem pruferDualContragredient_mulApp {J : Type} [AddCommGroup J] (u v : (AddMonoid.End J)ˣ) (x : J) :
    (↑(u * v) : AddMonoid.End J) x = (↑u : AddMonoid.End J) ((↑v : AddMonoid.End J) x) := rfl

def pruferDualContragredient (l : ℕ) [Fact l.Prime] (J : Type) [AddCommGroup J] :
    (AddMonoid.End J)ˣ →* ((J →+ PadicQuotientInt l) ≃ₗ[ℤ_[l]] (J →+ PadicQuotientInt l)) where
  toFun u :=
    { PruferDualPrecomp l (↑u⁻¹ : AddMonoid.End J) with
      invFun := PruferDualPrecomp l (↑u : AddMonoid.End J)
      left_inv := fun φ => by
        ext x
        show φ ((↑u⁻¹ : AddMonoid.End J) ((↑u : AddMonoid.End J) x)) = φ x
        rw [pruferDualContragredient_invApp]
      right_inv := fun φ => by
        ext x
        show φ ((↑u : AddMonoid.End J) ((↑u⁻¹ : AddMonoid.End J) x)) = φ x
        rw [pruferDualContragredient_appInv] }
  map_one' := by
    ext φ x
    rfl
  map_mul' u v := by
    ext φ x
    show φ ((↑(u * v)⁻¹ : AddMonoid.End J) x) =
      φ ((↑v⁻¹ : AddMonoid.End J) ((↑u⁻¹ : AddMonoid.End J) x))
    rw [mul_inv_rev]
    rfl

theorem pruferDualContragredient_apply (l : ℕ) [Fact l.Prime] {J : Type} [AddCommGroup J]
    (u : (AddMonoid.End J)ˣ) (φ : J →+ PadicQuotientInt l) (x : J) :
    pruferDualContragredient l J u φ x = φ ((↑u⁻¹ : AddMonoid.End J) x) := rfl

theorem pruferDualContragredient_fin {J : Type} [AddCommGroup J] (l : ℕ) (hfin : {x : J | l • x = 0}.Finite) :
    ∀ c : ℕ, {x : J | (l ^ c) • x = 0}.Finite := by
  have exists_place_above₆ : ∀ y : J, {x : J | l • x = y}.Finite := by
    intro y
    by_cases h : ∃ x0, l • x0 = y
    · obtain ⟨x0, hx0⟩ := h
      apply (hfin.image (fun z => x0 + z)).subset
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      refine ⟨x - x0, ?_, by abel⟩
      show l • (x - x0) = 0
      rw [nsmul_sub, hx, hx0, sub_self]
    · convert Set.finite_empty
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => h ⟨x, hx⟩
  intro c
  induction c with
  | zero =>
    apply (Set.finite_singleton (0 : J)).subset
    intro x hx
    simp only [Set.mem_setOf_eq, pow_zero, one_smul] at hx
    simp [hx]
  | succ c ih =>
    apply (ih.biUnion (fun y _ => exists_place_above₆ y)).subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨l • x, ?_, rfl⟩
    rw [smul_smul, ← pow_succ]
    exact hx

theorem pruferDualContragredient_open {G : Type} [Group G] [TopologicalSpace G] {J : Type} [AddCommGroup J]
    (ρ : G →* (AddMonoid.End J)ˣ) (hρ : ∀ x : J, IsOpen {g : G | (ρ g : AddMonoid.End J) x = x})
    (S : Set J) (hS : S.Finite) : IsOpen {g : G | ∀ x ∈ S, (ρ g : AddMonoid.End J) x = x} := by
  have e : {g : G | ∀ x ∈ S, (ρ g : AddMonoid.End J) x = x} =
      ⋂ x ∈ S, {g : G | (ρ g : AddMonoid.End J) x = x} := by
    ext g
    simp
  rw [e]
  exact hS.isOpen_biInter (fun x _ => hρ x)

theorem pruferDualContragredient_cont (l : ℕ) [Fact l.Prime] {J : Type} [AddCommGroup J] (c : ℕ) (B : J →+ J)
    (hdiv : ∀ x : J, ∃ y : J, l • y = x) (hB : ∀ x : J, (l ^ c) • x = 0 → B x = x)
    (φ : J →+ PadicQuotientInt l) : ∃ ψ : J →+ PadicQuotientInt l, PruferDualPrecomp l B φ - φ = ((l : ℤ_[l]) ^ c) • ψ := by
  obtain ⟨C, hC⟩ := exists_factor_nsmul_of_vanishing_on_torsion (l ^ c) (exists_pow_nsmul_eq_of_divisible hdiv c) (B - AddMonoidHom.id J)
    (fun x hx => by simp [hB x hx])
  refine ⟨φ.comp C, ?_⟩
  ext x
  have h1 : B x - x = C ((l ^ c) • x) := hC x
  show φ (B x) - φ x = ((l : ℤ_[l]) ^ c) • φ (C x)
  rw [← map_sub, h1, map_nsmul, map_nsmul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

end G
end PadicSections
