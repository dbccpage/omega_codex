import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CyclotomicCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Uniqueness.DataIsomorphism

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (MarkedSurfaceExtensionHypotheses Nod Can)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)}

theorem exists_curve_descent_of_action_eq {F B J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group B] [TopologicalSpace B]
    [CompactSpace B] {C : Cv p F B J} {ε : ℕ+ → Qb p} {ι : F →* B} {pr : B →* Γ} {y : J → F} {h : ProfiniteInt₂} {g : ℕ}
    (hC : IsMaximalUnramifiedTower C ε ι (Γ.subtype.comp pr) y h g) (hc : Continuous pr) (hs : Function.Surjective pr)
    (ha : ∀ γ γ' : B, pr γ = pr γ' → ∀ z : C.M, C.a γ z = C.a γ' z) :
    ∃ (X : MarkedFunctionFieldAction p Γ J) (ψ : C.M ≃+* X.M), X.IsMarkedCurveOfGenus g ∧ IdentifiesCurve C X pr ψ := by
  obtain ⟨a, ha'⟩ : ∃ a : Γ →* RingAut C.M, ∀ e : B, a (pr e) = C.a e :=
    ⟨pr.liftOfSurjective hs ⟨C.a, fun e he => RingEquiv.ext fun z => by
      rw [ha e 1 (he.trans (map_one pr).symm), map_one]⟩, fun e => pr.liftOfRightInverse_comp_apply _ _ _ e⟩
  refine ⟨{ M := C.M, b := C.b, a := a }, RingEquiv.refl _, ⟨hC.1, hC.2.1, fun σ => ?_, fun z => ?_⟩,
    fun s => rfl, fun e z => ?_, fun c z => Iff.rfl⟩
  · obtain ⟨e, rfl⟩ := hs σ
    change ProPCurveIsomorphisms.Semi p _ (a (pr e) : C.M ≃+* C.M) ∧ ∀ (c : J) (z : C.M), z ∈ (C.b c).1 ↔ a (pr e) z ∈ (C.b c).1
    rw [ha']
    exact hC.2.2.2.2.1 e
  · rw [← (isQuotientMap_of_compact_of_surjective hc hs).isOpen_preimage]
    convert hC.2.2.2.2.2.2.1 (algebraMap C.M (Fx C.π) z) using 1
    ext e
    change a (pr e) z = z ↔ C.Φ e _ = _
    rw [ha', hC.2.2.2.2.2.2.2.2.1, (algebraMap C.M (Fx C.π)).injective.eq_iff]
  · change C.a e z = a (pr e) z
    rw [ha']

theorem exists_cyclotomicCocycle_descent {E : Type} [Group E] [TopologicalSpace E] [CompactSpace E] {π : E →* Γ} (hc : Continuous π)
    {K : Subgroup E} (hK : IsClosed (K : Set E)) (hs : ∀ σ : Γ, ∃ γ ∈ K, π γ = σ) {θ : E → ProfiniteInt₂}
    (h1 : ContinuousOn θ K) (h2 : ∀ γ ∈ K, ∀ γ' ∈ K, θ (γ * γ') = θ γ + chF π γ * θ γ')
    (h3 : ∀ d ∈ K, π d = 1 → θ d = 0) : ∃ θ' : Γ → ProfiniteInt₂, IsCyclotomicCocycleProfinite θ' ∧ ∀ γ ∈ K, θ' (π γ) = θ γ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  choose s s1 s2 using hs
  have key : ∀ γ ∈ K, θ (s (π γ)) = θ γ := fun γ hγ => by
    have e : π (s (π γ) * γ⁻¹) = 1 := by rw [map_mul, map_inv, s2, mul_inv_cancel]
    have m := K.mul_mem (s1 (π γ)) (K.inv_mem hγ)
    have q := h2 _ m _ hγ
    rw [inv_mul_cancel_right, h3 _ m e, zero_add] at q
    rw [q]
    unfold chF
    rw [e, OneMemClass.coe_one, profiniteCyclotomicChar_one, one_mul]
  refine ⟨fun σ => θ (s σ), ⟨?_, fun σ τ => ?_⟩, key⟩
  · rw [(isQuotientMap_of_compact_of_surjective (f := fun γ : K => π γ) (hc.comp continuous_subtype_val)
      fun σ => ⟨⟨_, s1 σ⟩, s2 σ⟩).continuous_iff]
    exact (h1.comp_continuous continuous_subtype_val fun γ : K => γ.2).congr fun γ => (key γ γ.2).symm
  · have q := key _ (K.mul_mem (s1 σ) (s1 τ))
    rw [map_mul, s2, s2, h2 _ (s1 σ) _ (s1 τ)] at q
    beta_reduce
    rw [q]
    unfold chF
    rw [s2]

theorem profiniteInt_eq_of_rootSystem_pow_mul_eq {ε : ℕ+ → Qb p} (hε : IsCompatiblePrimitiveRootSystem₃ ε) {ρ : ℕ+ → Qb p} (h0 : ρ 1 ≠ 0)
    (hρ : ∀ m m' : ℕ+, ρ (m * m') ^ (m' : ℕ) = ρ m) {a b : ProfiniteInt₂}
    (h : ∀ m : ℕ+, ε m ^ ex a m * ρ m = ε m ^ ex b m * ρ m) : a = b :=
  eq_of_rootSystem_pow_ex_eq hε fun m => mul_right_cancel₀ (fun e => h0 (by rw [← hρ 1 m, one_mul, e, zero_pow m.ne_zero])) (h m)

theorem action_iota_mul_eq_action {F B J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group B] [TopologicalSpace B]
    {C : Cv p F B J} {ε : ℕ+ → Qb p} {ι : F →* B} {pr : B →* padicAbsGaloisGroup p} {y : J → F} {h : ProfiniteInt₂} {g : ℕ}
    (hC : IsMaximalUnramifiedTower C ε ι pr y h g) (d : F) (e : B) (z : C.M) : C.a (ι d * e) z = C.a e z := by
  have h3 := hC.2.2.2.2.2.2.2.2.1
  apply (algebraMap C.M (Fx C.π)).injective
  rw [← h3 (ι d * e) z, map_mul, RingAut.mul_apply, h3 e z]
  obtain ⟨γ, rfl⟩ := hC.2.2.2.1.2.1 d
  exact Subtype.ext ((hC.2.2.2.2.2.2.2.1 γ _).trans (γ.commutes _))

theorem chF_eq_of_proj_eq {E E' : Type} [Group E] [Group E'] {π : E →* Γ} {π' : E' →* Γ} {γ : E} {γ' : E'}
    (h : π' γ' = π γ) : chF π' γ' = chF π γ := by
  unfold chF
  rw [h]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
