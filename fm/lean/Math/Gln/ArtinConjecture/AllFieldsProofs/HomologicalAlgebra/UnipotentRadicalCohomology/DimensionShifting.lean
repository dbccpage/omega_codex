import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.ResolutionStatements
open CategoryTheory groupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFieldsLemmas.ResolutionCohomologyShift
variable {T Γ : Type} [CommRing T] [Group Γ] (N : Subgroup Γ) [N.Normal]

abbrev IZ (R : ℕ → Rep T Γ) (d : ∀ j, EquivariantRepMap (MonoidHom.id Γ) (R j) (R (j + 1))) (i : ℕ) : Submodule T (R i).V :=
  Representation.invariants ((R i).ρ.comp N.subtype) ⊓ LinearMap.ker (d i).l

theorem degZero (C : Rep T Γ) (R : ℕ → Rep T Γ) (ε : EquivariantRepMap (MonoidHom.id Γ) C (R 0))
    (d : ∀ j, EquivariantRepMap (MonoidHom.id Γ) (R j) (R (j + 1))) (h0 : Function.Injective ε.l)
    (h1 : ∀ y, (d 0).l y = 0 ↔ ∃ x, ε.l x = y) :
    ∃ ψ : ↥(IZ N R d 0) →ₗ[T] groupCohomology (Rep.res N.subtype C) 0,
      Function.Surjective ψ ∧ (∀ w, ε.l (cohomologyZeroIncl (Rep.res N.subtype C) (ψ w)) = w.1) ∧
      ∀ (γ : Γ) w w', w'.1 = (R 0).ρ γ w.1 → ψ w' = conjRho N C 0 γ (ψ w) := by
  let L : groupCohomology (Rep.res N.subtype C) 0 →ₗ[T] (R 0).V := ε.l ∘ₗ cohomologyZeroIncl (Rep.res N.subtype C)
  have hinj : Function.Injective L := h0.comp (cohomologyZeroIncl_injective _)
  have hle : IZ N R d 0 ≤ LinearMap.range L := by
    intro w hw
    obtain ⟨x, hx⟩ := (h1 w).1 hw.2
    have hinv : ∀ g : N, (Rep.res N.subtype C).ρ g x = x := fun g => h0 ((ε.h (g : Γ) x).trans (by
      rw [hx]
      exact hw.1 g))
    obtain ⟨y, hy⟩ := exists_cohomologyZeroIncl_eq_of_invariant (Rep.res N.subtype C) x hinv
    exact ⟨y, (congrArg ε.l hy).trans hx⟩
  let ψ : ↥(IZ N R d 0) →ₗ[T] groupCohomology (Rep.res N.subtype C) 0 :=
    (LinearEquiv.ofInjective L hinj).symm.toLinearMap ∘ₗ Submodule.inclusion hle
  have hψ : ∀ w, L (ψ w) = w.1 := fun w =>
    congrArg Subtype.val ((LinearEquiv.ofInjective L hinj).apply_symm_apply (Submodule.inclusion hle w))
  refine ⟨ψ, fun y => ?_, hψ, fun γ w w' h => hinj ?_⟩
  · have hy : L y ∈ IZ N R d 0 :=
      ⟨fun g => (ε.h (g : Γ) _).symm.trans (congrArg ε.l (rho_cohomologyZeroIncl (Rep.res N.subtype C) y g)),
        (h1 _).2 ⟨_, rfl⟩⟩
    exact ⟨⟨L y, hy⟩, hinj (hψ _)⟩
  · rw [hψ, h, ← hψ w]
    exact (ε.h γ _).symm.trans (congrArg ε.l (cohomologyZeroIncl_coh (conjRepMap N C γ) (ψ w)).symm)

def kernelRepInclusion {A B : Rep T Γ} (φ : EquivariantRepMap (MonoidHom.id Γ) A B) : EquivariantRepMap (MonoidHom.id Γ) (kernelRep₃ φ) A :=
  ⟨(LinearMap.ker φ.l).subtype, fun _ _ => rfl⟩

theorem shift {A B C : Rep T Γ} (E : RepShortExact A B C)
    (hB : ∀ b (x : groupCohomology (Rep.res N.subtype B) (b + 1)), x = 0)
    {V : Type} [AddCommGroup V] [Module T V] (b : ℕ) (φ : V →ₗ[T] groupCohomology (Rep.res N.subtype C) b)
    (hφ : Function.Surjective φ) :
    ∃ ψ : V →ₗ[T] groupCohomology (Rep.res N.subtype A) (b + 1),
      Function.Surjective ψ ∧ (∀ w, ψ w = 0 ↔ ∃ y, (E.res N.subtype).p.coh b y = φ w) ∧
      ∀ (γ : Γ) w w', φ w' = conjRho N C b γ (φ w) → ψ w' = conjRho N A (b + 1) γ (ψ w) := by
  refine ⟨(E.res N.subtype).dl b ∘ₗ φ, fun y => ?_, fun w => (E.res N.subtype).ex3 b (φ w), fun γ w w' h => ?_⟩
  · obtain ⟨z, hz⟩ := ((E.res N.subtype).ex1 b y).1 (hB b _)
    obtain ⟨w, rfl⟩ := hφ z
    exact ⟨w, hz⟩
  · show (E.res N.subtype).dl b (φ w') = conjRho N A (b + 1) γ ((E.res N.subtype).dl b (φ w))
    rw [conjRho_connecting N E, h]

theorem main (i : ℕ) : ∀ (C : Rep T Γ) (R : ℕ → Rep T Γ) (ε : EquivariantRepMap (MonoidHom.id Γ) C (R 0))
    (d : ∀ j, EquivariantRepMap (MonoidHom.id Γ) (R j) (R (j + 1))),
    Function.Injective ε.l →
    (∀ y, (d 0).l y = 0 ↔ ∃ x, ε.l x = y) →
    (∀ j y, (d (j + 1)).l y = 0 ↔ ∃ x, (d j).l x = y) →
    (∀ j b (x : groupCohomology (Rep.res N.subtype (R j)) (b + 1)), x = 0) →
    ∃ ψ : ↥(IZ N R d i) →ₗ[T] groupCohomology (Rep.res N.subtype C) i,
      Function.Surjective ψ ∧ (∀ w, ψ w = 0 ↔ ArtinAllFieldsProofs.P3_11.ResBd N R d i w.1) ∧
      ∀ (γ : Γ) w w', w'.1 = (R i).ρ γ w.1 → ψ w' = conjRho N C i γ (ψ w) := by
  induction i with
  | zero =>
    intro C R ε d h0 h1 _ _
    obtain ⟨ψ, hs, hv, he⟩ := degZero N C R ε d h0 h1
    refine ⟨ψ, hs, fun w => ⟨fun h => ?_, fun h => ?_⟩, he⟩
    · show w.1 = 0
      rw [← hv w, h, map_zero, map_zero]
    · have hw : w = 0 := Subtype.ext h
      rw [hw, map_zero]
  | succ b ih =>
    intro C R ε d h0 h1 h2 hR
    let E : RepShortExact C (R 0) (kernelRep₃ (d 1)) :=
      toKerShortExact ε (d 0) (d 1) h0 (fun y => h1 y) (fun y => h2 0 y)
    have hk : ∀ y, (d 1).l y = 0 ↔ ∃ x, (kernelRepInclusion (d 1)).l x = y :=
      fun y => ⟨fun h => ⟨⟨y, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩
    cases b with
    | zero =>
      obtain ⟨φ, hs, hv, he⟩ := degZero N (kernelRep₃ (d 1)) (fun j => R (j + 1)) (kernelRepInclusion (d 1)) (fun j => d (j + 1))
        Subtype.val_injective hk
      obtain ⟨ψ, ps, pk, pe⟩ := shift N E (hR 0) 0 φ hs
      refine ⟨ψ, ps, fun w => (pk w).trans ⟨?_, ?_⟩, fun γ w w' h => pe γ w w' (he γ w w' h)⟩
      · rintro ⟨y, hy⟩
        refine ⟨cohomologyZeroIncl (Rep.res N.subtype (R 0)) y, fun n => rho_cohomologyZeroIncl (Rep.res N.subtype (R 0)) y n, ?_⟩
        rw [← hv w, ← hy, cohomologyZeroIncl_coh]
        rfl
      · rintro ⟨w0, hi, hd⟩
        obtain ⟨y, hy⟩ := exists_cohomologyZeroIncl_eq_of_invariant (Rep.res N.subtype (R 0)) w0 hi
        refine ⟨y, cohomologyZeroIncl_injective _ (Subtype.ext ?_)⟩
        rw [cohomologyZeroIncl_coh, hy]
        exact hd.trans (hv w).symm
    | succ c =>
      obtain ⟨φ, hs, hb, he⟩ := ih (kernelRep₃ (d 1)) (fun j => R (j + 1)) (kernelRepInclusion (d 1)) (fun j => d (j + 1))
        Subtype.val_injective hk (fun j => h2 (j + 1)) (fun j => hR (j + 1))
      obtain ⟨ψ, ps, pk, pe⟩ := shift N E (hR 0) (c + 1) φ hs
      refine ⟨ψ, ps, fun w => (pk w).trans ⟨?_, fun h => ⟨0, ?_⟩⟩, fun γ w w' h => pe γ w w' (he γ w w' h)⟩
      · rintro ⟨y, hy⟩
        rw [show y = 0 from hR 0 c y, map_zero] at hy
        exact (hb w).1 hy.symm
      · rw [map_zero]
        exact ((hb w).2 h).symm

end ArtinAllFieldsLemmas.ResolutionCohomologyShift

theorem ArtinAllFieldsProofs.P3_11.resCoh_holds : ArtinAllFieldsProofs.P3_11.ResCoh := by
  unfold ArtinAllFieldsProofs.P3_11.ResCoh
  intro T Γ _ _ N _ C R ε d h0 h1 h2 hR i
  exact ArtinAllFieldsLemmas.ResolutionCohomologyShift.main N i C R ε d h0 h1 h2 hR
