import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Constants

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

open Markings Curves

variable [RiemannLine] {K : Type} [Field K] [CharZero K] (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure K)

theorem Curves.exists_descent {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (j : k →+* ℂ) :
    ∃ μ : AnabelianReciprocityLaw.GaloisGroup (RatFunc k) →ₜ* Tripod, Surjective μ ∧
      ∀ (σ : k ≃+* k) τ φ, ActsOnTripod τ φ → (∀ x, j (σ x) = τ (j x)) → ActsBy μ σ (outer φ) := by
  obtain ⟨ν, hν, marking, -⟩ := Line.exists_isStandardMarking
  obtain ⟨J, hJ⟩ := exists_semilinear (AlgebraicClosure (RatFunc k)) Functions j
  have points : withInfinity ![(0 : ℂ), 1] = Option.map j ∘ withInfinity ![0, 1] := by
    simp [funext_iff, Fin.forall_fin_succ, withInfinity]
  obtain ⟨μ₀, hμ₀, eq⟩ := (points ▸ marking).descend le_rfl (injective_withInfinity (by simp)) hJ
  let μ := (hatAut Line.rotate)⁻¹.hom.comp μ₀
  obtain rfl : μ.comp hJ.restrict = ν := DFunLike.ext _ _ fun γ =>
    congr((hatAut Line.rotate)⁻¹ ($eq γ)).trans (Aut.inv_apply_self ..)
  refine ⟨μ, (EquivLike.surjective (hatAut Line.rotate)⁻¹).comp hμ₀.surjective, ?_⟩
  rintro σ τ φ ⟨ν', e, hν', he, hφ⟩ hσ
  obtain ⟨d, hd⟩ := Line.isStandardMarking_conj hν hν'
  obtain ⟨e₀, he₀, same⟩ := exists_restriction hJ (e' := e) he hσ μ
  simpa using ((same ((inn d)⁻¹ * φ * inn d)).1 fun γ γ' h => by
    rw [Aut.mul_apply, Aut.mul_apply, innerAut_apply, ← hd, hφ γ γ' h, hd]
    exact Aut.inv_apply_self (inn d) _).actsBy he₀

theorem exists_iharaValue (σ : AnabelianReciprocityLaw.GaloisGroup K) :
    ∃ (s : ℕ) (α : Aut (ProSurface 0 s)) (φ : _), 3 ≤ s ∧ Extends α φ ∧ IharaValue θ σ (outer φ) := by
  let Ω := AlgebraicClosure (RatFunc (AlgebraicClosure K))
  obtain ⟨s, -, μ, hs, -, -, H⟩ := exists_marking_line Ω θ (Set.toFinite {0, 1}) (by simp) (by simp)
  obtain ⟨e, he⟩ := exists_semilinear_equiv Ω σ.toRingEquiv
  obtain ⟨α, φ, τ, h, -, hφ, hτ⟩ := H _ e he (by simp [Set.MapsTo])
  exact ⟨s, α, φ, hs, h, τ, φ, hφ, rfl, hτ⟩

theorem exists_ihara : ∃ ι : AnabelianReciprocityLaw.GaloisGroup K →ₜ* Out Tripod, ∀ σ t, IharaValue θ σ t ↔ ι σ = t := by
  have : IsAlgClosed (algebraicClosure ℚ ℂ) := (algebraicClosure.isAlgClosure ℚ ℂ).1
  obtain ⟨μ, hμ, H⟩ := exists_descent (algebraMap (algebraicClosure ℚ ℂ) ℂ)
  obtain ⟨J, hJ⟩ := exists_semilinear (AlgebraicClosure (RatFunc (algebraicClosure ℚ ℂ)))
    (AlgebraicClosure (RatFunc (AlgebraicClosure K))) θ
  have acts {σ t} : IharaValue θ σ t → ActsBy (μ.comp hJ.restrict) σ.toRingEquiv t := by
    rintro ⟨τ, φ, hφ, rfl, hτ⟩ e he
    let σ₀ : algebraicClosure ℚ ℂ ≃+* algebraicClosure ℚ ℂ :=
      τ.restrict _ _ fun _ => (map_mem_algebraicClosure_iff (τ : ℂ →+* ℂ).toRatAlgHom).symm
    obtain ⟨e₀, he₀, same⟩ := exists_restriction (σ := σ₀) hJ he (fun z => (hτ z _ rfl).symm) μ
    simpa only [same] using H σ₀ τ φ hφ (fun _ => rfl) e₀ he₀
  choose _ _ φ _ _ hφ using exists_iharaValue θ
  obtain ⟨ι, hι⟩ := exists_hom_actsBy (K := K) (μ := μ.comp hJ.restrict) (hμ.comp hJ.restrict_surjective)
    fun σ => ⟨_, acts (hφ σ)⟩
  exact ⟨ι, fun σ t => ⟨fun h => hι σ t (acts h), fun h => h ▸ hι σ _ (acts (hφ σ)) ▸ hφ σ⟩⟩

omit [RiemannLine] in
variable (K) in
theorem nonempty_orientation : Nonempty (algebraicClosure ℚ ℂ →+* AlgebraicClosure K) :=
  let _ := (algebraicClosure ℚ ℂ).algebra' (R' := ℚ)
  ⟨(IsAlgClosed.lift (R := ℚ) (S := algebraicClosure ℚ ℂ) (M := AlgebraicClosure K)).toRingHom⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
