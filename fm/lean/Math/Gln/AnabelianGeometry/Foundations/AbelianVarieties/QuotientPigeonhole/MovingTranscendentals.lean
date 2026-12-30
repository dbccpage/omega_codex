import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.GenericRatios
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ClosureOfCompositum

noncomputable section

open Classical Polynomial

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties IntermediateField

theorem isAlgebraic_trans_of_forall_mem {F K Ω : Type} [Field F] [Field K] [Field Ω] [Algebra F Ω] [Algebra K Ω]
    (B : IntermediateField F Ω) (L : IntermediateField K Ω) (hL : ∀ b ∈ L, IsAlgebraic B b)
    (a : Ω) (ha : IsAlgebraic L a) : IsAlgebraic B a := by
  let E : IntermediateField B Ω := IntermediateField.adjoin B (L : Set Ω)
  have hEalg : Algebra.IsAlgebraic B E :=
    IntermediateField.isAlgebraic_adjoin (fun b hb => (hL b hb).isIntegral)
  have hle : ∀ x ∈ L, x ∈ E := fun x hx => IntermediateField.subset_adjoin B _ hx
  let φ : L →+* E :=
    { toFun := fun x => ⟨x, hle x x.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  letI : Algebra L E := φ.toAlgebra
  haveI : IsScalarTower L E Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral E a := (ha.tower_top E).isIntegral
  haveI : Algebra.IsIntegral B E := ⟨fun x => (hEalg.isAlgebraic x).isIntegral⟩
  exact (isIntegral_trans (R := B) a h1).isAlgebraic

theorem exists_algEquiv_fixing_moving_transcendental (hXs : PlaceDivisorTenthStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (S : Finset Ω) (a : Ω)
    (ha : Transcendental (IntermediateField.adjoin (k0 K k Ω) (S : Set Ω)) a) :
    ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) ∧ (∀ b ∈ S, σ b = b) ∧ σ a ≠ a := by
  have hU' := hU
  obtain ⟨-, hKk, hΩ, -⟩ := hU'
  haveI : IsAlgClosed Ω := hΩ
  haveI : Algebra.IsAlgebraic K k := hKk.isAlgebraic
  set F := k0 K k Ω
  let E : IntermediateField K Ω := (IntermediateField.adjoin F (S : Set Ω)).restrictScalars K
  have hk0 : ∀ c ∈ F, ∃ d : k, algebraMap k Ω d = c := by
    rintro c ⟨d, rfl⟩
    exact ⟨d, (IsScalarTower.toAlgHom_apply K k Ω d).symm⟩
  have htr : Transcendental E a := by
    intro hE
    apply ha
    let f : E →+* IntermediateField.adjoin F (S : Set Ω) :=
      { toFun := fun z => ⟨z.1, z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    letI : Algebra E (IntermediateField.adjoin F (S : Set Ω)) := f.toAlgebra
    haveI : IsScalarTower E (IntermediateField.adjoin F (S : Set Ω)) Ω :=
      .of_algebraMap_eq fun _ => rfl
    exact hE.tower_top _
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
  let s : Set Ω := (S : Set Ω) ∪ {a}
  have hs : s.Finite := (S.finite_toSet).union (Set.finite_singleton a)
  let Y : IntermediateField K Ω := (algebraicClosure (IntermediateField.adjoin K s) Ω).restrictScalars K
  have hY := PadicSections.G.TranscendenceDegreeOfClosure.trdeg_cl (K := K) s hs
  have memY : ∀ y : Ω, IsAlgebraic (IntermediateField.adjoin K s) y → y ∈ Y := fun y hy =>
    (IntermediateField.mem_restrictScalars K).2 (mem_algebraicClosure_iff.2 hy)
  have inY : ∀ y ∈ s, y ∈ Y := fun y hy =>
    memY y (isAlgebraic_algebraMap (⟨y, IntermediateField.subset_adjoin K s hy⟩ :
      IntermediateField.adjoin K s))
  have hFY : ∀ c ∈ F, c ∈ Y := by
    intro c hc
    obtain ⟨d, rfl⟩ := hk0 c hc
    apply memY
    have h1 : IsAlgebraic K (IsScalarTower.toAlgHom K k Ω d) :=
      (Algebra.IsAlgebraic.isAlgebraic d).algHom _
    rw [IsScalarTower.toAlgHom_apply] at h1
    exact h1.extendScalars (algebraMap K (IntermediateField.adjoin K s)).injective
  have hEY : E ≤ Y := by
    show (IntermediateField.adjoin F (S : Set Ω)).restrictScalars K ≤ Y
    rw [IntermediateField.restrictScalars_adjoin]
    exact IntermediateField.adjoin_le_iff.2
      (Set.union_subset (fun y hy => hFY y hy) (fun y hy => inY y (Or.inl hy)))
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
  have haL : a ∈ L0 :=
    (IntermediateField.mem_restrictScalars K).2 (IntermediateField.mem_adjoin_simple_self E a)
  have hσa : σ a = a + 1 := by
    rw [hσ ⟨a, haL⟩]
    exact hφa
  refine ⟨σ, fun c hc => fixE c ?_, fun b hb => fixE b ?_, ?_⟩
  · exact (IntermediateField.mem_restrictScalars K).2
      ((IntermediateField.adjoin F (S : Set Ω)).algebraMap_mem ⟨c, hc⟩)
  · exact (IntermediateField.mem_restrictScalars K).2 (IntermediateField.subset_adjoin F _ hb)
  · rw [hσa]
    intro h
    have := congrArg (· - a) h
    simp at this

end PadicSections.G.ZarhinThetaJacobians
