import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.HeightPairing.PointsOverCurve
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ClosureOfCompositum

noncomputable section

open Classical Polynomial

namespace PadicSections.G.TranscendentalElementMoved

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.PointsAlgebraicOverParameter IntermediateField

theorem transcendental_element_moved_of (hXs : PlaceDivisorTenthStatement) : FxP := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU τ S hS hSa a ha
  have hU' := hU
  obtain ⟨-, hKk, hΩ, -⟩ := hU'
  haveI : IsAlgClosed Ω := hΩ
  haveI : Algebra.IsAlgebraic K k := hKk.isAlgebraic
  let E : IntermediateField K Ω := S ⊔ k0 K k Ω
  have hk0 : ∀ c ∈ k0 K k Ω, ∃ d : k, algebraMap k Ω d = c := by
    rintro c ⟨d, rfl⟩
    exact ⟨d, (IsScalarTower.toAlgHom_apply K k Ω d).symm⟩
  have hEA : E ≤ AlgebraicClosureOfAdjoin K k τ := sup_le (fun b hb => (mem_Ac τ b).2 (hSa b hb))
    (fun c hc => by obtain ⟨d, rfl⟩ := hk0 c hc; exact (mem_Ac τ _).2 (alg_k τ d))
  have htr : Transcendental E a := by
    intro hE
    have h1 : IsAlgebraic (AlgebraicClosureOfAdjoin K k τ) a := PadicSections.G.TranscendenceDegreeOfClosure.alg_mono hEA hE
    apply ha
    let A' := algebraicClosure (IntermediateField.adjoin k {τ}) Ω
    let f : (AlgebraicClosureOfAdjoin K k τ) →+* A' :=
      { toFun := fun z => ⟨z.1, z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    letI : Algebra (AlgebraicClosureOfAdjoin K k τ) A' := f.toAlgebra
    haveI : IsScalarTower (AlgebraicClosureOfAdjoin K k τ) A' Ω := .of_algebraMap_eq fun _ => rfl
    have h2 : IsAlgebraic A' a :=
      h1.extendScalars (fun x y hxy => Subtype.ext (congrArg Subtype.val hxy))
    rw [isAlgebraic_iff_isIntegral] at h2 ⊢
    exact isIntegral_trans a h2
  have htr1 : Transcendental E (a + 1) := by
    intro h1
    apply htr
    have := (isAlgebraic_iff_isIntegral.1 h1).sub (isIntegral_one : IsIntegral E (1 : Ω))
    simpa using isAlgebraic_iff_isIntegral.2 this
  let ψ : E[X] →ₐ[E] Ω := Polynomial.aeval (a + 1)
  have hψ : Function.Injective ψ := transcendental_iff_injective.1 htr1
  let φ1 : RatFunc E →ₐ[E] Ω :=
    RatFunc.liftAlgHom ψ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hψ)
  let φ0 : IntermediateField.adjoin E {a} →ₐ[E] Ω :=
    φ1.comp (RatFunc.algEquivOfTranscendental a htr).symm.toAlgHom
  have hφa : φ0 (AdjoinSimple.gen E a) = a + 1 := by
    simp [φ0, φ1, ψ, RatFunc.liftAlgHom_apply]
  let L0 : IntermediateField K Ω := (IntermediateField.adjoin E {a}).restrictScalars K
  let e : L0 ≃ₐ[K] (IntermediateField.adjoin E {a}) :=
    { toFun := fun z => ⟨z.1, z.2⟩, invFun := fun z => ⟨z.1, z.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let φ : L0 →ₐ[K] Ω := (φ0.restrictScalars K).comp e.toAlgHom
  obtain ⟨G, hG⟩ := hS
  let s : Set Ω := (G : Set Ω) ∪ {a}
  have hs : s.Finite := (G.finite_toSet).union (Set.finite_singleton a)
  let Y : IntermediateField K Ω := (algebraicClosure (IntermediateField.adjoin K s) Ω).restrictScalars K
  have hY := PadicSections.G.TranscendenceDegreeOfClosure.trdeg_cl (K := K) s hs
  have memY : ∀ y : Ω, IsAlgebraic (IntermediateField.adjoin K s) y → y ∈ Y := fun y hy =>
    (IntermediateField.mem_restrictScalars K).2 (mem_algebraicClosure_iff.2 hy)
  have inY : ∀ y ∈ s, y ∈ Y := fun y hy =>
    memY y (isAlgebraic_algebraMap (⟨y, IntermediateField.subset_adjoin K s hy⟩ :
      IntermediateField.adjoin K s))
  have hEY : E ≤ Y := by
    refine sup_le ?_ ?_
    · rw [← hG]
      exact IntermediateField.adjoin_le_iff.2 fun y hy => inY y (Or.inl hy)
    · intro c hc
      obtain ⟨d, rfl⟩ := hk0 c hc
      apply memY
      have h1 : IsAlgebraic K (IsScalarTower.toAlgHom K k Ω d) :=
        (Algebra.IsAlgebraic.isAlgebraic d).algHom _
      rw [IsScalarTower.toAlgHom_apply] at h1
      exact h1.extendScalars (algebraMap K (IntermediateField.adjoin K s)).injective
  have hLY : L0 ≤ Y := by
    show (IntermediateField.adjoin E {a}).restrictScalars K ≤ Y
    rw [IntermediateField.restrictScalars_adjoin]
    refine IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun y hy => hEY hy) ?_)
    rintro y rfl
    exact inY y (Or.inr rfl)
  have hL0 : Algebra.trdeg K L0 < Cardinal.aleph0 :=
    (trdeg_le_of_injective (IntermediateField.inclusion hLY)
      (IntermediateField.inclusion hLY).injective).trans_lt hY
  obtain ⟨σ, hσ⟩ := hXs p K k Ω hp hU L0 hL0 φ
  have fixE : ∀ b ∈ E, σ b = b := by
    intro b hb
    have hbL : b ∈ L0 := (IntermediateField.mem_restrictScalars K).2
      ((IntermediateField.adjoin E {a}).algebraMap_mem ⟨b, hb⟩)
    rw [hσ ⟨b, hbL⟩]
    show φ0 ⟨b, _⟩ = b
    exact φ0.commutes ⟨b, hb⟩
  have haL : a ∈ L0 := (IntermediateField.mem_restrictScalars K).2 (IntermediateField.mem_adjoin_simple_self E a)
  have hσa : σ a = a + 1 := by
    rw [hσ ⟨a, haL⟩]
    exact hφa
  refine ⟨σ, fun c hc => fixE c (le_sup_right (a := S) hc), fun b hb => fixE b (le_sup_left (b := k0 K k Ω) hb), ?_⟩
  rw [hσa]
  intro h
  have := congrArg (· - a) h
  simp at this

end PadicSections.G.TranscendentalElementMoved
