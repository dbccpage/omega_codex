import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.VanishingComponents
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalUniquenessLemmas
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.LocalFactorShift
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SupercuspidalWeights.KirillovProducts
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WhittakerKirillovProducts
open DworkFamily.St

section rep
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem whittakerModel_subset_of_equivariant_equiv {σ τ : LocalCorrespondence.Irr x n} (e : σ.V ≃ₗ[ℂ] τ.V) (he : ∀ g a, τ.π g (e a) = e (σ.π g a))
    (ψ : AddChar x.K Circle) : σ.Wh ψ ⊆ τ.Wh ψ := by
  rintro W ⟨Λ, a, hΛ, rfl⟩
  refine ⟨Λ ∘ₗ e.symm.toLinearMap, e a, fun u hu h1 b => ?_, funext fun g => ?_⟩
  · obtain ⟨b, rfl⟩ := e.surjective b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearEquiv.symm_apply_apply]
    exact hΛ u hu h1 b
  · simp [he]

theorem iso_eq {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) : ∃ e : σ.V ≃ₗ[ℂ] τ.V, ∀ g a, τ.π g (e a) = e (σ.π g a) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun g a => by simpa using he g a⟩

theorem whittakerModel_congr_iso {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) (ψ : AddChar x.K Circle) : σ.Wh ψ = τ.Wh ψ := by
  obtain ⟨e, he⟩ := iso_eq h
  refine Set.Subset.antisymm (whittakerModel_subset_of_equivariant_equiv e he ψ) (whittakerModel_subset_of_equivariant_equiv e.symm (fun g b => ?_) ψ)
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, ← he, LinearEquiv.apply_symm_apply]

theorem dual_of_iso {σ σ' τ : LocalCorrespondence.Irr x n} (h : σ.Iso σ') (hd : σ'.IsDual τ) : σ.IsDual τ := by
  obtain ⟨e, he⟩ := iso_eq h
  obtain ⟨B, hB0, hB⟩ := hd
  refine ⟨B ∘ₗ e.toLinearMap, fun h0 => hB0 (LinearMap.ext fun a => LinearMap.ext fun b => ?_), fun g a b => ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    simpa using LinearMap.congr_fun (LinearMap.congr_fun h0 a) b
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← he, hB]

theorem dual_uniq {σ τ τ' : LocalCorrespondence.Irr x n} (h : σ.IsDual τ) (h' : σ.IsDual τ') : τ.Iso τ' := by
  obtain ⟨-, -, ⟨a, ε, r, hL⟩, -⟩ := AutomorphicRepMainTheorems.localLanglands.1
  exact ArtinGaloisProofs.DualTwistLFactor.iso_of_dual ⟨a, ε, r, hL⟩ h h'

end rep

theorem loc_same {F : Type} [Field F] [NumberField F] {N : ℕ} {v : RamanujanSelberg.Pl F} {φ φ' : RamanujanSelberg.G F N → ℂ}
    {σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf v) N} (hN : 0 < N) (hs : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u φ' a)
    (h : ArtinGalois.Aut.Loc v φ σ) (h' : ArtinGalois.Aut.Loc v φ' σ') : σ.Iso σ' := by
  refine ArtinGaloisProofs.LocalComponentUniqueness.localComponent_unique hN h ⟨h.1, ?_⟩
  obtain ⟨-, T, hT0, hTe, hTy⟩ := h'
  exact ⟨T, hT0, hTe, fun y hy => ⟨(hTy y hy).1,
    (hs.and (hTy y hy).2).mono fun u hu a ha => hu.2 a (hu.1 a ha)⟩⟩

theorem mem_sat {k : Fld} [NumberField k] [IsCMField k] {Tw : ArtinGalois.FieldTowers.Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw}
    {τ : ArtinGalois.PW.Mem Tw i} {φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ} (h : ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces.IsFormOfMember τ φ)
    (h' : ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces.IsFormOfMember τ φ') : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u φ' a := by
  obtain ⟨hφ, hm⟩ := h
  obtain ⟨hφ', hm'⟩ := h'
  filter_upwards [Tw.S.finite_toSet.compl_mem_cofinite] with u hu a ha
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hφ.ne ha (hm.2.2.1 ⟨u, hu⟩)]
  exact hm'.2.2.1 ⟨u, hu⟩

section place
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k}

theorem split_uniq (Q : ArtinGalois.EllipticWhittakerLocal.QS G) {m : ℕ} (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ)
    {σ₁ σ₂ σ₁' σ₂' : LocalCorrespondence.Irr Q.x (m + 1)} {b b' : ℂ} (h1 : σ₁.Iso σ₁') (h2 : σ₂.Iso σ₂')
    (hb : Q.Bv Φ σ₁ σ₂ b) (hb' : Q.Bv Φ σ₁' σ₂' b') : b = b' := by
  obtain ⟨X₁, hX₁, X₂, hX₂, hX, rfl⟩ := hb
  obtain ⟨Y₁, hY₁, Y₂, hY₂, hY, rfl⟩ := hb'
  rw [← whittakerModel_congr_iso h1, ← whittakerModel_congr_iso h2] at hY
  rw [← whittakerModel_congr_iso h1] at hY₁
  rw [← whittakerModel_congr_iso h2] at hY₂
  have hc2 : Continuous ⇑(Q.D.ψ⁻¹) := by
    have e : ⇑(Q.D.ψ⁻¹) = ⇑Q.D.ψ ∘ Neg.neg := funext fun a => by simp [AddChar.inv_apply]
    rw [e]
    exact Q.D.cont.comp continuous_neg
  have hne2 : Q.D.ψ⁻¹ ≠ 1 := fun h => Q.D.ne (inv_eq_one.1 h)
  obtain ⟨W₁, hW₁, c₁, c₁0, e₁, e₁'⟩ := core Q.D Q.D.cont Q.D.ne hX₁ hY₁
  obtain ⟨W₂, hW₂, c₂, c₂0, e₂, e₂'⟩ := core Q.D hc2 hne2 hX₂ hY₂
  have := (hX W₁ hW₁ W₂ hW₂).trans (hY W₁ hW₁ W₂ hW₂).symm
  rw [e₁, e₂, e₁', e₂'] at this
  apply mul_left_cancel₀ (mul_ne_zero c₁0 c₂0)
  linear_combination this

theorem inert_uniq (Q : ArtinGalois.EllipticWhittakerLocal.QL G) {m : ℕ} (μ : MeasureTheory.Measure (Q.BorelMatrixSpace (m + 1)))
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) {σ σ' : LocalCorrespondence.Irr Q.x (m + 1)} {b b' : ℂ} (h : σ.Iso σ')
    (hb : Q.IsInertWhittakerValue μ Φ σ b) (hb' : Q.IsInertWhittakerValue μ Φ σ' b') : b = b' := by
  obtain ⟨X, hX, hXe, rfl⟩ := hb
  obtain ⟨Y, hY, hYe, rfl⟩ := hb'
  rw [← whittakerModel_congr_iso h] at hY hYe
  obtain ⟨W, hW, c, c0, e, e'⟩ := core Q.Dx Q.Dx.cont Q.Dx.ne hX hY
  have := (hXe W hW).trans (hYe W hW).symm
  change ArtinGalois.EllipticWhittakerLocal.kirD Q.Dx X W = ArtinGalois.EllipticWhittakerLocal.kirD Q.Dx Y W at this
  rw [e, e'] at this
  exact mul_left_cancel₀ c0 this

end place

end ArtinGaloisProofs.WhittakerKirillovProducts
