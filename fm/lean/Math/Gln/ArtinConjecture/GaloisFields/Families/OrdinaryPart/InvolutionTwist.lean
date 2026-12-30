import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryPart.DoubleCosetSum
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryPart.SelectedEigenspaces
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.HeckeCohomology
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountGenericTwist
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.HeckeModuleForm
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrdinaryPartLine
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs
open ArtinGalois.CyclicBaseChangeInputs (lp)
open ArtinGalois.CohomologicalHeckeSystems renaming Fix → FixU

theorem mem_Fix {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (U : Subgroup (GL (Fin n) x.K)) {v : σ.V} :
    v ∈ ArtinGalois.CohomologicalHeckeSystems.Fix σ U ↔ ∀ g ∈ U, σ.π g v = v := by
  simp only [ArtinGalois.CohomologicalHeckeSystems.Fix, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

set_option maxHeartbeats 800000 in
theorem local_main {x : LocalCorrespondence.LF} {N : ℕ} (hN : 1 ≤ N) (σ σ' : LocalCorrespondence.Irr x N) (τ : x.G N →* x.G N) (hτ : ∀ g, τ (τ g) = g)
    (e : σ'.V ≃ₗ[ℂ] σ.V) (he : ∀ g v, e (σ'.π g v) = σ.π (τ g) (e v)) {c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}
    (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) (U : Subgroup (x.G N))
    (hU : ∀ g, τ g ∈ U ↔ g ∈ ParahoricCongruenceSubgroup (x := x) (n := N) (N - 1) c ϖ ∧ χ (secondBlockDet (N - 1) g) = 1)
    (T : FixU σ U →ₗ[ℂ] FixU σ U) (t : x.G N) (ht : τ t = lp (N - 1) ϖ) (hT : ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ U t T)
    (W : Submodule ℂ (FixU σ U))
    (hW : ∀ v : FixU σ U, v ∈ W ↔ ∀ g ∈ ParahoricCongruenceSubgroup (x := x) (n := N) (N - 1) c ϖ,
      σ.π (τ g) (v : σ.V) = χ (secondBlockDet (N - 1) g) • (v : σ.V))
    (val' : ℂ → ℝ) (v0 : ℝ) (P : Set ℂ) (h0 : (0 : ℂ) ∉ P) (hP : ∀ a : ℂ, a ≠ 0 → (a ∈ P ↔ val' a = v0)) :
    let Sel : Submodule ℂ σ'.V := Submodule.span ℂ
      {v | v ∈ InvertiblePartEigenspace σ' (N - 1) c ϖ χ ∧ ∃ cz, val' cz = v0 ∧ GEv (centralBlockOperator σ' (N - 1) ϖ) cz v}
    (Module.finrank ℂ ↥(W ⊓ ⨆ a ∈ P, Module.End.maxGenEigenspace T a) = Module.finrank ℂ Sel) ∧
      (Sel = ⊥ → W ⊓ ⨆ a ∈ P, Module.End.maxGenEigenspace T a = ⊥) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos hN).symm⟩
  simp only [Nat.add_sub_cancel] at hU ht hW
  dsimp only
  rw [show m + 1 - 1 = m from rfl]
  let H : Subgroup (x.G (m + 1)) := U.comap τ
  have hH : ∀ g, g ∈ H ↔ ArtinGaloisProofs.f42.HasSmallLastRow m c ϖ g ∧ χ (g.val (ArtinGaloisProofs.f42.LastIndex₄ m) (ArtinGaloisProofs.f42.LastIndex₄ m)) = 1 := fun g => by
    rw [Subgroup.mem_comap, hU, ArtinGaloisProofs.f42.mem_parahoricCongruence_succ_iff hχ.1 hc, ArtinGaloisProofs.f42.secondBlockDet_eq_last_entry]
  let φ : FixU σ U →ₗ[ℂ] σ'.V := e.symm.toLinearMap.comp (FixU σ U).subtype
  have hφ : Function.Injective φ := fun a b h => Subtype.ext (e.symm.injective h)
  have he' : ∀ g v, e.symm (σ.π (τ g) v) = σ'.π g (e.symm v) := fun g v =>
    e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])
  have hWE : W.map φ = ArtinGaloisProofs.f42.TwistedFixedSubmodule σ' c ϖ χ := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      intro g hg
      show σ'.π g (e.symm (w : σ.V)) = χ (secondBlockDet m g) • e.symm (w : σ.V)
      rw [← he', (hW w).1 hw g hg, map_smul]
    · intro hu
      have hu' : u ∈ ParahoricEigenvectors σ' m c ϖ χ := hu
      have hf : e u ∈ FixU σ U := (mem_Fix σ U).2 fun g hg => by
        have h := (hU (τ g)).1 (by rwa [hτ])
        have h' := he (τ g) u
        rw [hτ] at h'
        rw [← h', hu' _ h.1, h.2, one_smul]
      refine ⟨⟨e u, hf⟩, (hW _).2 fun g hg => ?_, e.symm_apply_apply u⟩
      show σ.π (τ g) (e u) = χ (secondBlockDet m g) • e u
      rw [← he, hu' g hg, map_smul]
  have hTZ : ∀ w ∈ W, φ (T w) = centralBlockOperator σ' m ϖ (φ w) := fun w hw => by
    have hw' : φ w ∈ ParahoricEigenvectors σ' m c ϖ χ := show φ w ∈ ArtinGaloisProofs.f42.TwistedFixedSubmodule σ' c ϖ χ from hWE ▸ Submodule.mem_map_of_mem hw
    have hsum := sum_transport τ hτ U H (fun g => Subgroup.mem_comap) e.toAddEquiv
      (fun h => σ.π h (w : σ.V)) (fun h => σ'.π h (e.symm (w : σ.V)))
      (fun g u hu => by
        show σ.π (g * u) (w : σ.V) = _
        rw [map_mul, Module.End.mul_apply, (mem_Fix σ U).1 w.2 u hu])
      (fun g => (he g _).trans (by rw [e.apply_symm_apply])) t
    show e.symm (T w : σ.V) = _
    rw [hT w, hsum, ht]
    exact (e.symm_apply_apply _).trans (orbit_sum_eq hχ hc H hH hw')
  have key := map_eigenspaces_eq_valuationSelectedSpan hχ hc φ hφ W hWE T hTZ val' v0 P h0 hP
  rw [ValuationSelectedSpan] at key
  refine ⟨?_, fun hS => ?_⟩
  · rw [← key]; exact (Submodule.equivMapOfInjective φ hφ _).finrank_eq
  · exact Submodule.map_injective_of_injective hφ (by rw [key, hS, Submodule.map_bot])

open ArtinGalois.Fam (inverseTransposeHom₄)

theorem th_mul {n : ℕ} {R : Type} [CommRing R] (g h : GL (Fin n) R) : inverseTransposeHom₄ (g * h) = inverseTransposeHom₄ g * inverseTransposeHom₄ h := by
  apply Units.ext
  show (((g * h)⁻¹ : GL (Fin n) R).val)ᵀ = (g⁻¹.val)ᵀ * (h⁻¹.val)ᵀ
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

theorem th_th' {n : ℕ} {R : Type} [CommRing R] (g : GL (Fin n) R) : inverseTransposeHom₄ (inverseTransposeHom₄ g) = g :=
  Units.ext (Matrix.transpose_transpose _)

def thHom (n : ℕ) (R : Type) [CommRing R] : GL (Fin n) R →* GL (Fin n) R := MonoidHom.mk' inverseTransposeHom₄ th_mul

theorem th_cont {x : LocalCorrespondence.LF} {n : ℕ} : Continuous (inverseTransposeHom₄ : x.G n → x.G n) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Units.continuous_coe_inv.matrix_transpose
  · exact Units.continuous_val.matrix_transpose

def thIrr {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : LocalCorrespondence.Irr x n where
  V := σ.V
  π := σ.π.comp (thHom n x.K)
  smooth a := (σ.smooth a).preimage th_cont
  irr := by
    let F : Subrepresentation (σ.π.comp (thHom n x.K)) ≃o Subrepresentation σ.π :=
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by
            have := S.apply_mem_toSubmodule (thHom n x.K g) hv
            simpa [thHom, th_th'] using this⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (thHom n x.K g) hv⟩
        left_inv := fun S => rfl
        right_inv := fun S => rfl
        map_rel_iff' := Iff.rfl }
    exact (OrderIso.isSimpleOrder_iff F).2 σ.irr

theorem thIrr_tw {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : ArtinGalois.Fam.IsThTw σ (thIrr σ) :=
  ⟨LinearEquiv.refl ℂ σ.V, fun _ _ => rfl⟩

end ArtinGaloisProofs.OrdinaryPartLine
