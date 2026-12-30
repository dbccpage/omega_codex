import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.RationalFunctionFieldGenus

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
variable {p : ℕ} [Fact p.Prime]
theorem mc_chi {F k L Ω : Type} [Field F] [Field k] [Algebra F k] [CharZero k] [IsAlgClosed k] [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    (κ : k →+* Ω) (γ : Ω ≃ₐ[L] Ω) (τ : k ≃ₐ[F] k) (h : ∀ c, κ (τ c) = γ (κ c)) : cy p F k τ = cy p L Ω γ := by
  have hl0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : CharZero Ω := charZero_of_injective_ringHom κ.injective
  ext1
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hl0⟩
  have : NeZero ((p ^ n : ℕ) : k) := ⟨Nat.cast_ne_zero.2 (pow_ne_zero n hl0)⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (p ^ n)
  apply ZMod.val_injective
  refine (hz.map_of_injective κ.injective).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← map_pow]
  exact (congrArg κ (cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ k τ) z hz.pow_eq_one).symm).trans ((h z).trans
    (cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (Ω ≃ₐ[L] Ω) Ω γ) (κ z) (by rw [← map_pow, hz.pow_eq_one, map_one])))
theorem mc_sub {g n : ℕ} {B F E : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E]
    {χ : B →* ℤ_[p]ˣ} (M : Mx χ g n F E) (C : FunctionFieldGaloisData) (i : C.G →* E) (h : IsProPCurveGroup₂ M C i) (hs : Function.Surjective i) (J : Subgroup B)
    (hJ : IsClosed (J : Set B)) : IsImageOfCurveGroupOver M J := by
  obtain ⟨ic, hg, hχ, S, b, ε, π, h1, h2, h3, h4⟩ := h
  let K := (J.comap M.π.toMonoidHom).comap i
  have Kc : IsClosed (K : Set C.G) := hJ.preimage (M.π.continuous.comp ic)
  have e1 : (IntermediateField.fixedField K).fixingSubgroup = K := InfiniteGalois.fixingSubgroup_fixedField ⟨K, Kc⟩
  let L' := (IntermediateField.fixedField K).comap (IsScalarTower.toAlgHom C.L C.M C.Ω)
  have := puncturedCurve_functionField_charZero C
  have : IsGalois C.M C.Ω := IsGalois.tower_top_of_isGalois C.L C.M C.Ω
  have : IsGalois L' C.Ω := IsGalois.tower_top_of_isGalois C.L L' C.Ω
  let C' : FunctionFieldGaloisData := { k := C.k, M := C.M, Ω := C.Ω, L := L', kp := fun γ c => C.kp (γ.restrictScalars C.L) c }
  let ρ : C'.G →* C.G := ⟨⟨fun δ : C.Ω ≃ₐ[L'] C.Ω => δ.restrictScalars C.L, rfl⟩, fun _ _ => rfl⟩
  have ρc : Continuous ρ := AbsoluteGrothendieck.CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun x z => (AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq z (x z)).mem_nhds rfl
  refine ⟨C', i.comp ρ, ⟨ic.comp ρc, hg, fun γ => hχ (ρ γ), S, b, ε, π, h1, h2, h3, h4⟩, le_antisymm ?_ (hs.forall.2 fun γ hγ => ?_)⟩
  · rintro _ ⟨γ, rfl⟩
    refine e1.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => ?_)
    have : z ∈ (⊥ : IntermediateField C.M C.Ω) := by
      rw [← InfiniteGalois.fixedField_bot]
      refine fun δ => hz ⟨δ.1.restrictScalars C.L, ?_⟩
      show M.π (i _) ∈ J
      rw [h4, (M.ex _).2 ⟨_, rfl⟩]; exact J.one_mem
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 this
    exact γ.commutes (⟨y, hz⟩ : L')
  · exact ⟨AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun y : L' => y.2 ⟨γ, hγ⟩, congrArg i (AlgEquiv.ext fun _ => rfl)⟩
theorem mc_gen {k : Type} [Field k] (S : Subfield (RatFunc k)) (h1 : RatFunc.X ∈ S) (h2 : ∀ c, algebraMap k _ c ∈ S) (z) : z ∈ S := by
  have : z ∈ k⟮(RatFunc.X : RatFunc k)⟯ := by rw [RatFunc.adjoin_X]; trivial
  refine (Subfield.closure_le.2 ?_ : Subfield.closure _ ≤ S) this
  rintro _ (⟨c, rfl⟩ | rfl)
  exacts [h2 c, h1]
end ProPGrothendieck.CuspidalExtension
