import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.CochainLiftSurjective
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B)

theorem lift_eq_zero {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    (ω : ComplexLieAlgebraCoordinates D [⋀^Fin m]→ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V))
    (h0 : ∀ X : Fin m → ComplexLieAlgebraCoordinates D, (∃ i, ∀ ι, X i (cj D ι) = X i ι) → ω X = 0) :
    ∀ y ∈ Kid D m, exteriorPower.alternatingMapLinearEquiv ω y = 0 := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨X, hX, rfl⟩ := hy
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact h0 X hX
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

theorem lift_ind {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    (ω : ComplexLieAlgebraCoordinates D [⋀^Fin m]→ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V)) (W : Submodule ℂ (RamanujanSelberg.G D.K D.N → V))
    (hW : ∀ X, ω X ∈ W) (y : ⋀[ℂ]^m (ComplexLieAlgebraCoordinates D)) : exteriorPower.alternatingMapLinearEquiv ω y ∈ W := by
  have hy : y ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ m (M := ComplexLieAlgebraCoordinates D))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨X, rfl⟩ := hy
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact hW X
  | zero => simp
  | add a b _ _ ha hb => simpa using W.add_mem ha hb
  | smul c a _ ha => simpa using W.smul_mem c ha

theorem comp_mem_coch (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D)) (φ : RamanujanSelberg.G D.K D.N → ℂ)
    {a b : ℕ} (ω : ComplexLieAlgebraCoordinates D [⋀^Fin b]→ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V)) (hω : ω ∈ Coch D j ρi U φ b)
    (L : ⋀[ℂ]^a (ComplexLieAlgebraCoordinates D) →ₗ[ℂ] ⋀[ℂ]^b (ComplexLieAlgebraCoordinates D))
    (hL : ∀ k, InUnitaryCompactSubgroup D k → L ∘ₗ exteriorPower.map a (adL D k) = exteriorPower.map b (adL D k) ∘ₗ L)
    (hK : ∀ y ∈ Kid D a, L y ∈ Kid D b) :
    ((exteriorPower.alternatingMapLinearEquiv ω) ∘ₗ L).compAlternatingMap (exteriorPower.ιMulti ℂ a)
      ∈ Coch D j ρi U φ a := by
  obtain ⟨h1, h2, h3, h4⟩ := hω
  refine ⟨fun X hX => ?_, fun X ℓ => ?_, fun X u hu h x hh => ?_, fun k hk h hh X x => ?_⟩
  · exact lift_eq_zero D ω h1 _ (hK _ (Submodule.subset_span ⟨X, hX, rfl⟩))
  · exact lift_ind D ω
      ((SatakeSpan φ).comap (LinearMap.pi fun x : RamanujanSelberg.G D.K D.N => ℓ ∘ₗ LinearMap.proj (R := ℂ) (φ := fun _ => V) x))
      (fun Y => h2 Y ℓ) (L (exteriorPower.ιMulti ℂ a X))
  · have := lift_ind D ω
      (LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : RamanujanSelberg.G D.K D.N => V) (x * h) -
        LinearMap.proj (R := ℂ) (φ := fun _ : RamanujanSelberg.G D.K D.N => V) x))
      (fun Y => by simp [h3 Y u hu h x hh]) (L (exteriorPower.ιMulti ℂ a X))
    simpa [sub_eq_zero] using this
  · have key : ∀ y, exteriorPower.alternatingMapLinearEquiv ω (exteriorPower.map b (adL D k) y) x =
        ρi k (exteriorPower.alternatingMapLinearEquiv ω y (x * h)) := by
      intro y
      have hy : y ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ b (M := ComplexLieAlgebraCoordinates D))) := by
        rw [exteriorPower.ιMulti_span]; trivial
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨Y, rfl⟩ := hy
        rw [exteriorPower.map_apply_ιMulti, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
          exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
        exact h4 k hk h hh Y x
      | zero => simp
      | add c d _ _ hc hd => simp [hc, hd]
      | smul c d _ hd => simp [hd]
    have e : (fun m => ad D k (X m)) = (adL D k) ∘ X := rfl
    show exteriorPower.alternatingMapLinearEquiv ω (L (exteriorPower.ιMulti ℂ a (fun m => ad D k (X m)))) x = _
    rw [e, ← exteriorPower.map_apply_ιMulti]
    have := LinearMap.congr_fun (hL k hk) (exteriorPower.ιMulti ℂ a X)
    simp only [LinearMap.comp_apply] at this
    rw [this, key]
    rfl

end ArtinGaloisProofs.CochainLiftSurjective

open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs in
theorem ArtinGalois.HarmonicFormComparison.kTypeSurjectiveOfWedge_holds : ArtinGalois.HarmonicFormComparison.KTypeSurjectiveOfWedge := by
  unfold ArtinGalois.HarmonicFormComparison.KTypeSurjectiveOfWedge ArtinGalois.HarmonicFormComparison.CochainMapSurjective
  intro hHw _ B D j wt V _ _ σ ρi _ _ U Uw S f A hn _ _ _ _ _ ω hω t
  obtain ⟨L, hLn, hL, hK⟩ := hHw D j t
  refine ⟨_, ArtinGaloisProofs.CochainLiftSurjective.comp_mem_coch D j ρi U _ ω hω L hL hK, ?_⟩
  have e : Fin.append (positiveRootVector D j) (fun m => dg D (Fin.elim0 m : T0 D)) = positiveRootVector D j := by
    funext i
    exact Fin.append_left _ _ i
  show exteriorPower.alternatingMapLinearEquiv ω (L (exteriorPower.ιMulti ℂ D.β
    (Fin.append (positiveRootVector D j) (fun m => dg D (Fin.elim0 m : T0 D))))) = _
  rw [e, hLn, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl
