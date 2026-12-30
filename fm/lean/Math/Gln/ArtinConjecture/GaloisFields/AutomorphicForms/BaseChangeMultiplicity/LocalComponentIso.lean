import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeMultiplicity.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeMultiplicity.DescentOfConstituents
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.HyperspecialSubgroup
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.FiniteComponents
set_option autoImplicit false
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V cP Split)
open AutomorphicComparison (Rp GLv)
open DefiniteUnitaryGroup (act)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.MultiplicityBound
open UnitaryBaseChange UnitaryBaseChange.DefiniteUnitaryForms₃
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {n : ℕ}
  {κ : Type} [Fintype κ] [DecidableEq κ]
  {M : Rp (FiniteAdelicUnitaryGroup₃ E B)} {Φ : M.Y →ₗ[ℂ] (GG E B → κ → ℂ)} {N : Submodule ℂ M.Y} {w : Pl E}
theorem localComponent_of_splitComponent (h : IsFormRealisation M Φ) (Z : Fr E n B) (hw : w ∉ Z.SB) {σ : Rp (GLv (Fin (2 * n + 1)) w)}
    (g : (Z.pull hw σ).Good) (ψ : DefiniteUnitaryGroup.Spl B (2 * n + 1) w) (hc : DefiniteUnitaryGroup.Comp (C := UnitaryLift.cA E) t1 (N.map Φ) ψ σ) :
    IsSplitLocalComponent₂ M N w (Z.pull hw σ) := by
  obtain ⟨-, φ, φ0, h1, h2⟩ := hc
  obtain ⟨x, hx⟩ := SimpleTraceFormula.DivisionAlgebraAdeles.skolemNoether_localSplitting (E := E) (B := B) w (n := 2 * n + 1) (by omega) (Z.ψ w hw) ψ
  have mem : ∀ y, φ (σ.π x y) ∈ LinearMap.range Φ := fun y => by
    obtain ⟨m, -, e⟩ := h1 (σ.π x y); exact ⟨m, e⟩
  let j : σ.Y →ₗ[ℂ] M.Y := (LinearEquiv.ofInjective Φ h.inj).symm.toLinearMap ∘ₗ
    (φ ∘ₗ σ.π x).codRestrict (LinearMap.range Φ) mem
  have hj : ∀ y, Φ (j y) = φ (σ.π x y) := fun y => by
    have := LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective Φ h.inj) ⟨φ (σ.π x y), mem y⟩
    exact congrArg Subtype.val this
  refine ⟨g.1, g.2, j, fun e => φ0 (LinearMap.ext fun y => ?_), fun y => ?_, fun a ha y => h.inj ?_⟩
  · have := hj (σ.π x⁻¹ y)
    rw [e, LinearMap.zero_apply, map_zero, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply] at this
    exact this.symm
  · obtain ⟨m, hm, e⟩ := h1 (σ.π x y)
    rw [← hj] at e
    rwa [← h.inj e]
  · rw [h.eqv, hj, hj]
    have h3 := h2 (finAdelicUnitaryEquiv a) ((DefiniteUnitaryForms₃.finAdelicUnitaryEquiv_mem_local_iff w a).2 ha) (σ.π x y)
    rw [← h3]
    congr 1
    have h4 : DefiniteUnitaryGroup.splitPlaceProjection (UnitaryLift.cA E) ψ (finAdelicUnitaryEquiv a) = x * Z.gl hw (prW w a.1) * x⁻¹ := hx _
    rw [h4]
    change σ.π x (σ.π (Z.gl hw (prW w a.1)) y) = σ.π (x * Z.gl hw (prW w a.1) * x⁻¹) (σ.π x y)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    congr 2
    group
theorem indep_comap {ι : Type} {π : ι → Submodule ℂ (GG E B → κ → ℂ)} (h : Function.Injective Φ)
    (hπ : iSupIndep π) : iSupIndep (fun i => (π i).comap Φ) := by
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  apply h
  rw [map_zero]
  have h1 : Φ x ∈ π i := hx
  have h2 : Φ x ∈ ⨆ j, ⨆ (_ : j ≠ i), π j := by
    have le : (⨆ j, ⨆ (_ : j ≠ i), (π j).comap Φ).map Φ ≤ ⨆ j, ⨆ (_ : j ≠ i), π j := by
      rw [Submodule.map_iSup]
      refine iSup_mono fun j => ?_
      rw [Submodule.map_iSup]
      exact iSup_mono fun _ => Submodule.map_comap_le _ _
    exact le ⟨x, hx', rfl⟩
  exact Submodule.disjoint_def.1 (hπ i) _ h1 h2
theorem comp_iso' {K : CharactersWithLocalConditions.Fld} [NumberField K] [IsCMField K] {a : ℕ} {B' : Type} [DivisionRing B'] [Algebra K B']
    [StarRing B'] [StarModule K B'] [FiniteDimensional K B'] {C : AutomorphyLiftingStatement.AdConj K} {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B' C → κ → ℂ)}
    {w : Pl K} {ψ : DefiniteUnitaryGroup.Spl B' a w} {σ σ' : Rp (GLv (Fin a) w)} (h : DefiniteUnitaryGroup.Comp t1 π ψ σ) (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ')
    (g : σ'.Good) : DefiniteUnitaryGroup.Comp t1 π ψ σ' := by
  obtain ⟨-, φ, φ0, h1, h2⟩ := h
  obtain ⟨e, he⟩ := e
  refine ⟨g, φ ∘ₗ e.symm.toLinearMap, ?_, fun y => h1 _, fun x hx y => ?_⟩
  · intro h0
    apply φ0
    refine LinearMap.ext fun y => ?_
    simpa using LinearMap.congr_fun h0 (e y)
  · have : e.symm (σ'.π (DefiniteUnitaryGroup.splitPlaceProjection C ψ x) y) = σ.π (DefiniteUnitaryGroup.splitPlaceProjection C ψ x) (e.symm y) := by
      apply e.injective; simp [he]
    simp [this, h2 x hx]
end ArtinGaloisProofs.MultiplicityBound
