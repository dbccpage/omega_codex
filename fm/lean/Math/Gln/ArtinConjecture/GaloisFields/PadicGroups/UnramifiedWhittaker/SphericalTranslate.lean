import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.LocalFamily
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx
noncomputable section
namespace ArtinGaloisProofs.UnramifiedFamily
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem irr_zero {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (ha : a ≠ 0)
    (h : ∀ g, Λ (σ.π g a) = 0) : Λ = 0 := by
  have := σ.irr
  let M : Submodule ℂ σ.V :=
    { carrier := {b | ∀ g, Λ (σ.π g b) = 0}
      add_mem' := by
        intro b c hb hc g
        simp only [Set.mem_ofPred_eq] at hb hc
        rw [map_add, map_add, hb g, hc g, add_zero]
      zero_mem' := by
        intro g
        simp only [map_zero]
      smul_mem' := by
        intro r b hb g
        simp only [Set.mem_ofPred_eq] at hb
        rw [map_smul, map_smul, hb g, smul_zero] }
  let S : Subrepresentation σ.π :=
    { toSubmodule := M
      apply_mem_toSubmodule := by
        intro g b hb g'
        have := hb (g' * g)
        rw [map_mul, Module.End.mul_apply] at this
        exact this }
  have haS : a ∈ S.toSubmodule := h
  rcases IsSimpleOrder.eq_bot_or_eq_top S with hS | hS
  · exfalso
    have h2 : S.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hS
    rw [h2, Submodule.mem_bot] at haS
    exact ha haS
  · have h2 : S.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule hS
    apply LinearMap.ext
    intro b
    have hb : b ∈ S.toSubmodule := by rw [h2]; exact Submodule.mem_top
    have := hb 1
    rw [map_one, Module.End.one_apply] at this
    simpa using this

theorem inv_cancel_apply {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (t : x.G n) (b : σ.V) :
    σ.π t⁻¹ (σ.π t b) = b := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem sphT_whittaker_translate {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) {N : ℕ} (ψ : AddChar (LocalCorrespondence.lf w).K Circle)
    (t : GL (Fin N) (LocalCorrespondence.lf w).K) (e : Fin N → ℂ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (v : σ.V) (hv : IsSphericalHeckeEigenvector₃ w σ e v)
    (Λ : σ.V →ₗ[ℂ] ℂ)
    (hΛ : ∀ u : (LocalCorrespondence.lf w).G N, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b : σ.V,
      Λ (σ.π u b) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b) :
    IsTranslatedSphericalWhittaker w ψ t e (fun g => Λ (σ.π g (σ.π t v))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u g hu hd
    show Λ (σ.π (u * g) (σ.π t v)) = _ * Λ (σ.π g (σ.π t v))
    rw [map_mul, Module.End.mul_apply]
    exact hΛ u hu hd _
  · intro g h hh
    show Λ (σ.π (g * (t * h * t⁻¹)) (σ.π t v)) = Λ (σ.π g (σ.π t v))
    simp only [map_mul, Module.End.mul_apply, inv_cancel_apply, hv.2.1 h hh]
  · intro g y
    have hf : (fun x => (fun g => Λ (σ.π g (σ.π t v))) (x * t⁻¹)) = fun x => Λ (σ.π x v) := by
      funext x
      simp only [map_mul, Module.End.mul_apply, inv_cancel_apply]
    rw [hf]
    show _ = sphericalHeckeEigenvalue₂ w e g * Λ (σ.π (y * t⁻¹) (σ.π t v))
    simp only [map_mul, Module.End.mul_apply, inv_cancel_apply]
    exact hv.2.2 Λ g y

theorem inv_apply_eq_one {K : Type} [AddCommGroup K] (ψ : AddChar K Circle) (y : K) :
    (ψ⁻¹) y = 1 ↔ ψ y = 1 := by
  simp only [AddChar.inv_apply, AddChar.map_neg_eq_inv, inv_eq_one]

theorem normT_addChar_inv {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) {N : ℕ} (ψ : AddChar (LocalCorrespondence.lf w).K Circle)
    (t : GL (Fin N) (LocalCorrespondence.lf w).K) (ht : IsDiagonalNormalizingAddChar w ψ t) : IsDiagonalNormalizingAddChar w ψ⁻¹ t := by
  refine ⟨ht.1, fun a b hab => ⟨fun y hy => ?_, ?_⟩⟩
  · rw [inv_apply_eq_one]; exact (ht.2 a b hab).1 y hy
  · obtain ⟨y, hy, hne⟩ := (ht.2 a b hab).2
    exact ⟨y, hy, fun h => hne ((inv_apply_eq_one ψ _).1 h)⟩

theorem cont_inv {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    (ψ : AddChar K Circle) (hc : Continuous ψ) : Continuous (ψ⁻¹ : AddChar K Circle) := by
  have : (ψ⁻¹ : AddChar K Circle) = fun y => ψ (-y) := by
    funext y; simp only [AddChar.inv_apply]
  rw [this]
  exact hc.comp continuous_neg

end ArtinGaloisProofs.UnramifiedFamily
