import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalTypes.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical DefiniteUnitaryGroup UnitaryBaseChange
open NumberField

noncomputable section
namespace ArtinGaloisProofs.TypeAtPrimesAbove
section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {B : Type} [DivisionRing B] [Algebra E B] [StarRing B]
  [StarModule E B] [FiniteDimensional E B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {S : Finset (AutomorphyLiftingStatement.Pl E)}
  {A : UnitaryTraceComparison.Arch N (E := E) B} {F : DefiniteUnitaryGroup.Frame N B C S}

theorem core (hU : UnitaryLift.Unr E) (hO : Odd N) (h1 : 1 < N) (hD : DefiniteUnitaryGroup.Datum B N C S) (l : UnitaryBaseChange.HighestWeightDatum A)
    {π₀ : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)} {σ₀ : ∀ w : AutomorphyLiftingStatement.Pl E, AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)}
    (hC : ArtinGalois.UnitaryFormCount.Cst F l π₀ σ₀) (hSph : ∀ w ∉ S, AutomorphyLiftingStatement.conjPlace E w ≠ w → (σ₀ w).Sph) :
    ∃ (d : ℕ) (Λ : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ), (∀ g, (∀ w ∈ S, DefiniteUnitaryGroup.prG C w g = 1) → Λ g = 1) ∧
    IsOpen {u : F.K | Λ u = 1} ∧ (Λ '' (F.K : Set (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C))).Finite ∧
    (∃ φ₀ : (Fin d → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), φ₀ ≠ 0 ∧ (∀ v, φ₀ v ∈ π₀) ∧
      ∀ u ∈ F.K, ∀ v, DefiniteUnitaryGroup.act UnitaryBaseChange.t1 u (φ₀ v) = φ₀ (Λ u *ᵥ v)) ∧
    ∀ π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), UnitaryBaseChange.ConstA l π →
      ∀ φ : (Fin d → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), φ ≠ 0 → (∀ v, φ v ∈ π) →
      (∀ u ∈ F.K, (∀ w ∉ S, DefiniteUnitaryGroup.prG C w u = 1) → ∀ v, DefiniteUnitaryGroup.act UnitaryBaseChange.t1 u (φ v) = φ (Λ u *ᵥ v)) →
      ∀ w ∈ S, ∃ σ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w), UnitaryBaseChange.LocalJacquetLanglandsComponent π w σ' ∧ DefiniteUnitaryGroup.IsUnramifiedTwist σ' (σ₀ w) := by
  have FF : DefiniteUnitaryGroup.FrameFacts F := DefiniteUnitaryGroup.tFacts _ _ _ _ _ F
  have hloc : ∀ w, ∃ (d : ℕ) (r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d ℂ), w ∈ S →
      (SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r ∧ SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) (σ₀ w) ∧
      ∃ j : (Fin d → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π₀) ∧
        ∀ g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w, ∀ y, j (r (DefiniteUnitaryGroup.prG C w g) *ᵥ y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 g (j y)) := fun w => by
    by_cases hw : w ∈ S
    · obtain ⟨-, d, r, hr, hJ, hj⟩ := hC.2.2.2 w hw
      exact ⟨d, r, fun _ => ⟨hr, hJ, hj⟩⟩
    · exact ⟨0, 1, fun h => absurd h hw⟩
  choose dd rr hrr using hloc
  have hjx : ∀ w, ∃ j : (Fin (dd w) → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), w ∈ S → (j ≠ 0 ∧ (∀ y, j y ∈ π₀) ∧
      ∀ g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w, ∀ y, j (rr w (DefiniteUnitaryGroup.prG C w g) *ᵥ y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 g (j y)) := fun w => by
    by_cases hw : w ∈ S
    · obtain ⟨j, hj⟩ := (hrr w hw).2.2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose jj hjj using hjx
  obtain ⟨Q, hQS, hQ2, hQ3⟩ := exQ S hD.spl
  let I := ∀ t : Q, Fin (dd t.1)
  let Λ₀ : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix I I ℂ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.ρ0 C (fun t : Q => t.1) (fun t => dd t.1) (fun t => rr t.1)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let R := Matrix.reindexAlgEquiv ℂ ℂ e
  let Λ : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat (Fintype.card I) ℂ := R.toMonoidHom.comp Λ₀
  have hΛ : ∀ g, Λ g = R (Λ₀ g) := fun g => rfl
  have hΛv : ∀ g y, (Λ g *ᵥ y) ∘ e = Λ₀ g *ᵥ (y ∘ e) := fun g y => reindex_mulVec e _ y
  have hopen : ∀ t : Q, IsOpen {x | rr t.1 x = 1} := fun t => (hrr t.1 (hQS t.2)).1.1
  have hnc : ∀ w ∈ Q, ∀ w' ∈ Q, w' = AutomorphyLiftingStatement.conjPlace E w → w' = w := fun w hw w' hw' h =>
    absurd (h ▸ hw') (hQ2 w hw)
  obtain ⟨j, j0, jπ, jK⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.globT2 E B N C S A hU hO h1 hD F FF l π₀ hC.1 Q hnc
    (fun w => F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w) dd (fun w => ((rr w).comp (DefiniteUnitaryGroup.prG C w)).comp (Subgroup.subtype _))
    (fun w hw => ⟨le_rfl, FF.cptV w,
      ((hrr w (hQS hw)).1.1.preimage (FF.projectionContinuous₂ w)).preimage continuous_subtype_val⟩)
    (fun w hw => ⟨jj w, (hjj w (hQS hw)).1, (hjj w (hQS hw)).2.1, fun k y => (hjj w (hQS hw)).2.2 k.1 k.2.2 y⟩)
    (fun w hw hcw => by
      have hwS : w ∉ S := fun hs => hcw (hQ3 w hs hw)
      by_cases hc : AutomorphyLiftingStatement.conjPlace E w = w
      · exact hC.2.1 w hc
      · exact fixedVector_of_spherical_split FF hwS hc (hC.2.2.1 w hwS hc) (hSph w hwS hc))
  refine ⟨Fintype.card I, Λ, fun g hg => ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : Λ₀ g = 1 := DefiniteUnitaryGroup.piHom_one _ fun t => by
      show rr t.1 (DefiniteUnitaryGroup.prG C t.1 g) = 1
      rw [hg t.1 (hQS t.2), map_one]
    rw [hΛ, h0, map_one]
  · have ho := TameTaylorWilesSystems.UnitaryDatumConstruction₂.ρ0_open FF (fun t : Q => t.1) (fun t => dd t.1) (fun t => rr t.1) hopen
    have : {u : F.K | Λ u = 1} = Subtype.val ⁻¹' (Λ₀.ker : Set (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker]
      rw [hΛ, ← map_one R]
      exact R.injective.eq_iff
    rw [this]; exact ho.preimage continuous_subtype_val
  · have hf := TameTaylorWilesSystems.UnitaryDatumConstruction₂.ρ0_fin FF (fun t : Q => t.1) (fun t => dd t.1) (fun t => rr t.1) hopen
    rw [show (⇑Λ) = ⇑R ∘ ⇑Λ₀ from rfl, Set.image_comp]
    exact hf.image _
  · refine ⟨j ∘ₗ (LinearEquiv.funCongrLeft ℂ ℂ e).toLinearMap, fun h0 => j0 ?_, fun v => jπ _,
      fun u hu v => ?_⟩
    · refine LinearMap.ext fun z => ?_
      have := LinearMap.congr_fun h0 (z ∘ e.symm)
      have hz : (LinearEquiv.funCongrLeft ℂ ℂ e) (z ∘ e.symm) = z := by
        funext b; simp [LinearEquiv.funCongrLeft_apply]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply] at this
      rw [hz] at this
      exact this
    · choose a ha hpa using fun w => ex_loc FF hu w
      have h2 := jK u hu (fun t => ⟨a t.1, ha t.1⟩) (fun t => hpa t.1) (v ∘ e)
      have hm : (Matrix.of fun x y => ∏ t : Q, ((((rr t.1).comp (DefiniteUnitaryGroup.prG C t.1)).comp (Subgroup.subtype _))
          (⟨a t.1, ha t.1⟩ : (F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C t.1 : Subgroup (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)))) (x t) (y t)) = Λ₀ u := by
        ext x y
        show (∏ t : Q, rr t.1 (DefiniteUnitaryGroup.prG C t.1 (a t.1)) (x t) (y t)) = ∏ t : Q, rr t.1 (DefiniteUnitaryGroup.prG C t.1 u) (x t) (y t)
        exact Finset.prod_congr rfl fun t _ => by rw [hpa t.1]
      rw [hm] at h2
      show DefiniteUnitaryGroup.act UnitaryBaseChange.t1 u (j (v ∘ e)) = j ((Λ u *ᵥ v) ∘ e)
      rw [hΛv, h2]
  · intro π hπ φ hφ0 hφπ hφK w hw
    let ψ := φ ∘ₗ (LinearEquiv.funCongrLeft ℂ ℂ e).symm.toLinearMap
    have hψ : ∀ z, ψ (z ∘ e) = φ z := fun z => by
      show φ ((LinearEquiv.funCongrLeft ℂ ℂ e).symm (z ∘ e)) = φ z
      congr 1
      apply (LinearEquiv.funCongrLeft ℂ ℂ e).injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    have hx : ∀ x : I → ℂ, x = (x ∘ e.symm) ∘ e := fun x => by funext b; simp
    refine last hU hO h1 hD FF l hC.1 (fun w hw => (hC.2.2.2 w hw).1) hQS hQ2 hQ3 dd rr
      (fun w hw => ⟨(hrr w hw).1, (hrr w hw).2.1⟩) jj hjj hπ ψ (fun h0 => hφ0 ?_) (fun x => hφπ _)
      (fun u hu hu1 x => ?_) hw
    · refine LinearMap.ext fun z => ?_
      rw [← hψ z, h0, LinearMap.zero_apply, LinearMap.zero_apply]
    · rw [hx x, hψ, ← hΛv, hψ]
      exact hφK u hu hu1 _

end
end ArtinGaloisProofs.TypeAtPrimesAbove

theorem ArtinGalois.DC.typeP_holds : ArtinGalois.DC.LocalTypeProperties := by
  unfold ArtinGalois.DC.LocalTypeProperties ArtinGalois.UnitaryFormCount.ForallHyperspecialFrames
  intro k _ _ B _ _ _ _ _ N C S A F l hU hO h1 hD _ π₀ σ₀ hC hSph
  exact ArtinGaloisProofs.TypeAtPrimesAbove.core hU hO h1 hD l hC hSph
