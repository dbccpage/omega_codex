import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsInduction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx

variable {p N : ℕ} [Fact p.Prime] {K k : Type} [Field K] [NumberField K] [Field k] [CharP k p] [Algebra ℤ_[p] k] (X : Side p K)
  {A : Set (Pos K)} (hA : A = ∅ ∨ A = .univ)
include hA

theorem finite_ord_of
    (hpar : ∀ {J : Subgroup (GA K 0)}, IsCompactOpenSubgroupAt (∅ : Set (Pl K)) J → ∀ i, Module.Finite k
      (((chains X (wild p K) (parRel X (wild p K) 1 (Par.noBlk N K)) A).obj ((compactInductionFunctor k (∅ : Set (Pl K)) J).obj (.trivial k J k))).homology i))
    (i : ℤ) : Module.Finite k ((functionChainComplex X (wild p K) (X.principalSeriesAt k (wild p K) (1 : Fin N → _ →* kˣ)) A).homology i) := by
  have : Subsingleton (GA K 0) := ⟨fun _ _ => Units.ext (Subsingleton.elim _ _)⟩
  have co : IsCompactOpenSubgroupAt (∅ : Set (Pl K)) (⊤ : Subgroup (GA K 0)) :=
    ⟨Set.subsingleton_of_subsingleton.finite.isCompact, by simp, fun _ _ => Subsingleton.elim _ _⟩
  let J : Subgroup (GA K 0) := ⊤
  let V := (compactInductionFunctor k (∅ : Set (Pl K)) J).obj (.trivial k J k)
  have mem (c : k) : (fun _ => c) ∈ indSub {b : GA K 0 × J × k | part (∅ : Set (Pl K)) b.1 = b.2.1 ∧ b.2.2 = 1} (.trivial k J k) :=
    ⟨fun b m g => by simp [m.2], .of_forall fun _ _ => rfl, Set.univ, Set.finite_univ.isCompact,
      fun g h => (h (1, 1, 1) ⟨by simp, rfl⟩ (Set.mem_univ _)).elim⟩
  let φ : V →ₗ[k] k := ⟨⟨fun f => f.1 1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let ψ : k →ₗ[k] V := ⟨⟨fun c => ⟨fun _ => c, mem c⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let e : V ≅ Rep.trivial k (GA K 0) k :=
    { hom := Rep.ofHom ⟨φ, fun g => LinearMap.ext fun f => by
        obtain rfl := Subsingleton.elim g 1
        simp⟩
      inv := Rep.ofHom ⟨ψ, fun g => LinearMap.ext fun c => by
        obtain rfl := Subsingleton.elim g 1
        simp⟩
      hom_inv_id := by ext f g; exact congrArg f.1 (Subsingleton.elim _ _)
      inv_hom_id := by ext; rfl }
  obtain ⟨e₂, -⟩ := chains_ps k X (S := wild p K) (A := A) (1 : Fin N → _ →* kˣ)
  have := hpar co i
  have h : Module.Finite k (((chains X (wild p K) (psRel X (wild p K) (1 : Fin N → _ →* kˣ)) A).obj (.trivial k Unit k)).homology i) := by
    have q := Module.Finite.equiv (HomologicalComplex.homologyMapIso ((chains X (wild p K) (parRel X (wild p K) 1 (Par.noBlk N K)) A).mapIso e) i).toLinearEquiv
    have key : ∀ π π' : Submodule k (GA K N → k), π = π' → Module.Finite k ((functionChainComplex X (wild p K) π A).homology i) →
        Module.Finite k ((functionChainComplex X (wild p K) π' A).homology i) := by rintro π _ rfl h; exact h
    exact key _ _ (Par.ps_eq (X := X) (T := wild p K) (δ := (1 : Fin N → _ →* kˣ))).symm q
  exact Module.Finite.equiv (HomologicalComplex.homologyMapIso e₂ i).toLinearEquiv

end ArtinAllFieldsProofs.NeatLevelResolution
