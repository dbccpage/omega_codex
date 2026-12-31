import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.ImageInSpan
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open PadicSections.G.EigenspaceIntertwinerData

theorem eigenspaceIntertwinerStatement_holds : LA := by
  intro l _ Ω F F' _ _ _ _ _ k τ τ' T T' φ φ' θ N d A B ρ g g' hθ hN hA0 hAP hSp hσ hR hR' hFu
  set ι := {σ : Au l // IsIsometryFixingField k σ}
  set Pm : Matrix (Fin T.w) (Fin T.w) ℚ_[l] := epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] =>
    ∀ v, φ (T.b v) = T.b (M *ᵥ v) with hPm
  set Mm : ι → Matrix (Fin T.w) (Fin T.w) ℚ_[l] := fun σ => epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] =>
    ∀ v, Pic.push (τ σ.1) (T.b v) = T.b (M *ᵥ v) with hMm
  set Pm' : Matrix (Fin T'.w) (Fin T'.w) ℚ_[l] := epsilon fun M : Matrix (Fin T'.w) (Fin T'.w) ℚ_[l] =>
    ∀ v, φ' (T'.b v) = T'.b (M *ᵥ v) with hPm'
  set Mm' : ι → Matrix (Fin T'.w) (Fin T'.w) ℚ_[l] := fun σ => epsilon fun M : Matrix (Fin T'.w) (Fin T'.w) ℚ_[l] =>
    ∀ v, Pic.push (τ' σ.1) (T'.b v) = T'.b (M *ᵥ v) with hMm'
  have eP : T.mt φ = Pm.map (algebraMap ℚ_[l] ℂ_[l]) := rfl
  have eM : ∀ σ : ι, T.m (τ σ.1) = (Mm σ).map (algebraMap ℚ_[l] ℂ_[l]) := fun σ => rfl
  have eP' : T'.mt φ' = Pm'.map (algebraMap ℚ_[l] ℂ_[l]) := rfl
  have eM' : ∀ σ : ι, T'.m (τ' σ.1) = (Mm' σ).map (algebraMap ℚ_[l] ℂ_[l]) := fun σ => rfl
  have hinj : Function.Injective (fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => M.map (algebraMap ℚ_[l] ℂ_[l])) :=
    Matrix.map_injective (algebraMap ℚ_[l] ℂ_[l]).injective
  have hset : Set.range (fun o : Option ι => g (o.map Subtype.val)) =
      insert (g none) {x | ∃ σ, IsIsometryFixingField k σ ∧ x = g (some σ)} := by
    ext x
    constructor
    · rintro ⟨o, rfl⟩
      cases o with
      | none => exact Set.mem_insert _ _
      | some σ => exact Set.mem_insert_of_mem _ ⟨σ.1, σ.2, rfl⟩
    · rintro (rfl | ⟨σ, hs, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨σ, hs⟩, rfl⟩
  let D : PadicSections.G.EigenspaceIntertwinerData.D2 ℚ_[l] ℂ_[l] :=
    { θ := θ, hθ := hθ, ι := ι, w := T.w, P := Pm, M := Mm
      cm := fun σ => hinj (by
        simp only [Matrix.map_mul]
        rw [← eP, ← eM]
        exact ((hσ σ.1 σ.2).2.2.1))
      g := fun o => g (o.map Subtype.val)
      gn := fun v => (hR v).1
      gs := fun σ v => (hR v).2 σ.1 σ.2
      hW := hFu.1
      hA := by have h := hFu.2; rw [← hset] at h; exact h
      A := A, A0 := hA0, EigenvectorEquation := hAP, ρ := fun σ => ρ σ.1
      IntertwiningEquation := fun σ => (hσ σ.1 σ.2).2.1
      w' := T'.w, P' := Pm', M' := Mm', N := N
      NF := by exact_mod_cast hN
      nB := d, B := B
      ScaledEigenvectorEquation := hSp.1
      Bsp := hSp.2.2
      BM := fun σ n => (hσ σ.1 σ.2).2.2.2 n
      g' := fun o => g' (o.map Subtype.val)
      gn' := fun v => (hR' v).1
      gs' := fun σ v => (hR' v).2 σ.1 σ.2 }
  refine ⟨fun σ hs => ?_, ?_, fun ψ Ψ hψ hΨ h1 h2 => ?_⟩
  · have := D.det_clause ⟨σ, hs⟩ (PadicInt.Coe.ringHom ((cyclotomicCharacter ℂ_[l] l σ : ℤ_[l]ˣ) : ℤ_[l]))
      ((hσ σ hs).1.symm ▸ rfl)
    rw [(hσ σ hs).1] at this
    exact this
  · obtain ⟨n, ψ, h1, h2⟩ := D.clause2
    exact ⟨n, ψ, h1, fun i => ⟨(h2 i).1, fun σ hs => (h2 i).2 ⟨σ, hs⟩⟩⟩
  · have h2' : ∀ j : D.ι, ψ ∘ₗ D.g (some j) = D.g' (some j) ∘ₗ ψ := fun j => h2 j.1 j.2
    exact ⟨D.clause3a ψ Ψ hΨ h1 h2', fun v hv h0 => D.clause3b ψ Ψ hψ hΨ h2' v hv h0⟩

end PadicSections.G.LocalCurveModels
