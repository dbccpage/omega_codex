import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LocalRingSpan
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.BaseExtension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.TensorFractionField

noncomputable section

open Classical

namespace PadicSections.G.SingleDegreeAssembly

open PadicSections.G.ThetaVarieties

theorem deg_single {K F : Type} [Field K] [Field F] [Algebra K F] (v : B.HPlace K F) (n : ℤ) :
    B.HDiv.deg (Finsupp.single v n : B.HDiv K F) = n * (v.deg : ℤ) := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

theorem assemble (p : ℕ) (hp : p.Prime) {K₁ Ω E : Type} [Field K₁] [Field Ω] [Field E] [Algebra K₁ Ω]
    [Algebra Ω E] [Algebra K₁ E] [IsScalarTower K₁ Ω E] (hU : IsUniversalDomain p K₁ K₁ Ω)
    (Φ : IntermediateField K₁ E) (hF : B.IsFunField K₁ Φ) (g : ℕ) (hg : B.IsGenus K₁ Φ g)
    (hg1 : 1 ≤ g)
    (hfree : ∀ (n : ℕ) (x : Fin n → Φ), LinearIndependent K₁ x →
      LinearIndependent Ω (fun i => ((x i : Φ) : E)))
    (htop : Subfield.closure (Set.range (algebraMap Ω E) ∪ (Φ : Set E)) = ⊤) :
    ∃ (C₁ : Cv K₁ Ω) (Θ : C₁.F ≃ₐ[Ω] E), C₁.IsCurveModel ∧ ∀ f ∈ C₁.F₀, Θ f ∈ Φ := by
  have : IsAlgClosed K₁ := hU.2.1.isAlgClosed
  obtain ⟨-, -, -, -, hinf, hdeg1, -⟩ := PadicSections.V.CBaseT_base K₁ Φ hF
  have : Nonempty (B.HPlace K₁ Φ) := Infinite.nonempty _
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (B.HPlace K₁ Φ))
  have hκ : B.HDiv.deg (Finsupp.single v₀ ((g : ℤ) - 1) : B.HDiv K₁ Φ) = (g : ℤ) - 1 := by
    rw [deg_single, hdeg1 v₀]
    simp
  obtain ⟨C₁, j, e, hC₁, -, hF₀, -, -, -, -, -, -⟩ :=
    PadicSections.G.ThetaVarieties.functionFieldBaseExtension_holds p K₁ Ω hp hU Φ g hF hg hg1 v₀ _ hκ
  have hι : ∀ c : K₁, j (algebraMap K₁ Φ c) = algebraMap Ω C₁.F (algebraMap K₁ Ω c) := by
    intro c
    rw [j.commutes, IsScalarTower.algebraMap_apply K₁ Ω C₁.F]
  have hι' : ∀ c : K₁, (Φ.val : Φ →ₐ[K₁] E) (algebraMap K₁ Φ c) =
      algebraMap Ω E (algebraMap K₁ Ω c) := by
    intro c
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K₁ Ω E]
  have htop₁ : Subfield.closure (Set.range (algebraMap Ω C₁.F) ∪ Set.range (j : Φ →+* C₁.F)) = ⊤ := by
    have h := hC₁.2.2.2.2.1
    unfold Cv.FunctionSubfieldOver at h
    rw [← h, Set.union_comm]
    congr 2
    · rw [hF₀]
      ext x
      simp
    · ext x
      simp
  have hfree₁ : ∀ (n : ℕ) (x : Fin n → Φ), LinearIndependent K₁ x →
      LinearIndependent Ω ((j : Φ →+* C₁.F) ∘ x) := by
    intro n x hx
    refine hC₁.2.2.2.2.2.1 n _ (fun i => ?_) ?_
    · rw [hF₀]
      exact ⟨x i, rfl⟩
    · exact hx.map' j.toLinearMap (LinearMap.ker_eq_bot.2 j.toRingHom.injective)
  have htop' : Subfield.closure (Set.range (algebraMap Ω E) ∪
      Set.range ((Φ.val : Φ →ₐ[K₁] E) : Φ →+* E)) = ⊤ := by
    rw [← htop]
    congr 2
    ext x
    simp
  obtain ⟨J, hJ, hbij⟩ := PadicSections.G.FractionFieldExtension.ext_holds K₁ Ω C₁.F E Φ Φ (j : Φ →+* C₁.F)
    ((Φ.val : Φ →ₐ[K₁] E) : Φ →+* E) hι hι' htop₁ hfree₁ (fun n x hx => hfree n x hx)
    (AlgHom.id K₁ Φ)
  have hJb := hbij ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩ htop'
  refine ⟨C₁, AlgEquiv.ofBijective J hJb, hC₁, ?_⟩
  intro f hf
  rw [hF₀] at hf
  obtain ⟨φ, rfl⟩ := (AlgHom.mem_fieldRange).1 hf
  have h1 := congrArg (fun h : Φ →+* E => h φ) ((hJ J).2 rfl)
  have h2 : J (j φ) = (φ : E) := h1
  show J (j φ) ∈ Φ
  rw [h2]
  exact φ.2

end PadicSections.G.SingleDegreeAssembly
