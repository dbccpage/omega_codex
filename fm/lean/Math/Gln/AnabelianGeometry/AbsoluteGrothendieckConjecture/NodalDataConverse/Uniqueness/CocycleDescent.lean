import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.LocalIsomorphismsConjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Valuation

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)}

theorem isQuotientMap_of_compact_of_surjective {B : Type} [TopologicalSpace B] [CompactSpace B] {f : B → Γ} (hc : Continuous f)
    (hs : Function.Surjective f) : Topology.IsQuotientMap f := hc.isClosedMap.isQuotientMap hc hs

theorem exists_descended_functionFieldAction {F B J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group B] [TopologicalSpace B]
    [CompactSpace B] {C : Cv p F B J} {ε : ℕ → Qb p} {ι : F →* B} {pr : B →* Γ} {y : J → F} {h : ℤ_[p]} {g : ℕ}
    (hC : C.IsCurveGaloisGroup ε ι (Γ.subtype.comp pr) y h g) (hc : Continuous pr) (hs : Function.Surjective pr)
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

theorem exists_descended_cocycle {E : Type} [Group E] [TopologicalSpace E] [CompactSpace E] {π : E →* Γ} (hc : Continuous π)
    {K : Subgroup E} (hK : IsClosed (K : Set E)) (hs : ∀ σ : Γ, ∃ γ ∈ K, π γ = σ) {θ : E → ℤ_[p]}
    (h1 : ContinuousOn θ K) (h2 : ∀ γ ∈ K, ∀ γ' ∈ K, θ (γ * γ') = θ γ + chE π γ * θ γ')
    (h3 : ∀ d ∈ K, π d = 1 → θ d = 0) : ∃ θ' : Γ → ℤ_[p], Coc θ' ∧ ∀ γ ∈ K, θ' (π γ) = θ γ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  choose s s1 s2 using hs
  have key : ∀ γ ∈ K, θ (s (π γ)) = θ γ := fun γ hγ => by
    have e : π (s (π γ) * γ⁻¹) = 1 := by rw [map_mul, map_inv, s2, mul_inv_cancel]
    have m := K.mul_mem (s1 (π γ)) (K.inv_mem hγ)
    have q := h2 _ m _ hγ
    rw [inv_mul_cancel_right, h3 _ m e, zero_add] at q
    rw [q]
    unfold chE
    rw [e, OneMemClass.coe_one, map_one, Units.val_one, one_mul]
  refine ⟨fun σ => θ (s σ), ⟨?_, fun σ τ => ?_⟩, key⟩
  · rw [(isQuotientMap_of_compact_of_surjective (f := fun γ : K => π γ) (hc.comp continuous_subtype_val)
      fun σ => ⟨⟨_, s1 σ⟩, s2 σ⟩).continuous_iff]
    exact (h1.comp_continuous continuous_subtype_val fun γ : K => γ.2).congr fun γ => (key γ γ.2).symm
  · have q := key _ (K.mul_mem (s1 σ) (s1 τ))
    rw [map_mul, s2, s2, h2 _ (s1 σ) _ (s1 τ)] at q
    beta_reduce
    rw [q]
    unfold chE chG
    rw [s2]

theorem padicInt_eq_of_rootOfUnity_pow_mul_eq {ε : ℕ → Qb p} (hε : CurveSurfaceGroup.Eps p ε) {ρ : ℕ → Qb p} (h0 : ρ 0 ≠ 0)
    (hρ : ∀ m : ℕ, ρ (m + 1) ^ p = ρ m) {a b : ℤ_[p]}
    (h : ∀ m : ℕ, ε m ^ (PadicInt.toZModPow m a).val * ρ m = ε m ^ (PadicInt.toZModPow m b).val * ρ m) :
    a = b := by
  have h1 : ∀ m : ℕ, ρ m ≠ 0 := fun m => by
    induction m with
    | zero => exact h0
    | succ m ih => exact fun e => ih (by rw [← hρ, e, zero_pow (Fact.out : p.Prime).ne_zero])
  refine PadicInt.ext_of_toZModPow.1 fun m => ?_
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact ZMod.val_injective _ ((hε m).1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (mul_right_cancel₀ (h1 m) (h m)))

theorem valuation_uniformizer_div_eq_one {M : Type} [Field M] [Algebra (Qb p) M] {V : Place (Qb p) M} {s s' : M} (hs : IsUnif V s)
    (hs' : IsUnif V s') : V.1.valuation (s' / s) = 1 := by
  rw [map_div₀, le_antisymm (hs.2.2 _ hs'.2.1) (hs'.2.2 _ hs.2.1)]
  exact div_self ((map_ne_zero _).2 hs.1)

theorem exists_compatible_p_power_roots (u : Qb p) : ∃ ρ : ℕ → Qb p, ρ 0 = u ∧ ∀ m : ℕ, ρ (m + 1) ^ p = ρ m := by
  choose r hr using fun z : Qb p => IsAlgClosed.exists_pow_nat_eq z (Fact.out : p.Prime).pos
  exact ⟨fun m => r^[m] u, rfl, fun m => by beta_reduce; rw [Function.iterate_succ_apply', hr]⟩

end
end AbsoluteGrothendieck.NodalDataConverse
