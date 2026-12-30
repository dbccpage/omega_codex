import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.VanishingClass

namespace AbsoluteGrothendieck.UniformWeights.TateGroupBound
open Classical Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {U : Subgroup G} {x : G} {χ : G → ZMod p}

theorem tateGroupsVanish_invariants_two_of_three {X Y Z : Type} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]
    [AddCommGroup Z] [Module (ZMod p) Z] (hxp : x ^ p ∈ U) (hn : conjPreservesSubgroup U x)
    (rX : Representation (ZMod p) G X) (rY : Representation (ZMod p) G Y) (rZ : Representation (ZMod p) G Z)
    (hY : HasOpenStabilizers p rY) (f : X →ₗ[ZMod p] Y) (g : Y →ₗ[ZMod p] Z) (hf : ∀ y v, f (rX y v) = rY y (f v))
    (hg : ∀ y v, g (rY y v) = rZ y (g v)) (hi : Function.Injective f) (hs : Function.Surjective g)
    (hex : Function.Exact f g) (h1 : firstCohomologyVanishes (restrictRepToSubgroup U rX)) :
    (tateGroupsVanish p (actionOnInvariants rX hn) → tateGroupsVanish p (actionOnInvariants rY hn) → tateGroupsVanish p (actionOnInvariants rZ hn)) ∧
    (tateGroupsVanish p (actionOnInvariants rX hn) → tateGroupsVanish p (actionOnInvariants rZ hn) → tateGroupsVanish p (actionOnInvariants rY hn)) ∧
    (tateGroupsVanish p (actionOnInvariants rY hn) → tateGroupsVanish p (actionOnInvariants rZ hn) → tateGroupsVanish p (actionOnInvariants rX hn)) := by
  refine tateGroupsVanish_two_of_three _ _ _ (actionOnInvariants_pow_prime rX hn hxp) (actionOnInvariants_pow_prime rY hn hxp) (actionOnInvariants_pow_prime rZ hn hxp) (invariantsMap₂ rX rY f hf)
    (invariantsMap₂ rY rZ g hg) (Im_inj rX rY f hf hi) ?_ (Im_exact rX rY rZ f g hf hg hi hex)
    (Im_t rX rY f hf hn) (Im_t rY rZ g hg hn)
  intro z
  obtain ⟨y, hy, e⟩ := exists_invariant_lift_of_firstCohomologyVanishes (restrictRepToSubgroup U rX) (restrictRepToSubgroup U rY) (restrictRepToSubgroup U rZ) (smooth_restrict rY hY) f g
    (fun u v => hf u.1 v) (fun u v => hg u.1 v) hi hs hex h1 z.1 (fun u => z.2 u.1 u.2)
  exact ⟨⟨y, fun u hu => hy ⟨u, hu⟩⟩, Subtype.ext e⟩

theorem tateVanishingClass_thick [CompactSpace G] (hc : isCharacterWithKernel₂ p U x χ) (hUo : IsOpen (U : Set G)) {d : ℕ} (a : Fin d → U)
    (ρ : Fin d → MonoidAlgebra (ZMod p) U) (hD : (Subgroup.closure (Set.range a)).topologicalClosure = ⊤)
    (hF : foxSecondClause (p := p) a ρ)
    (h3 : ∀ (r : Representation (ZMod p) U (LocallyConstant U (ZMod p))),
      (∀ (z y : U) (f : LocallyConstant U (ZMod p)), r z f y = f (y * z)) →
      ∀ f : LocallyConstant U (ZMod p), ∃ φ : Fin d → LocallyConstant U (ZMod p),
        ∑ i : Fin d, r.asAlgebraHom (ρ i) (φ i) = f) : Thick p U x (tateVanishingClass p U x) := by
  refine ⟨fun M _ _ r _ h => T_hasE hc hUo r h, ?_⟩
  intro A B C _ _ _ _ _ _ rA rB rC i π _ hB _ hi hs hex ei eπ
  have e1i := quotientFunctionsMap_equivariant p i ei
  have e1π := quotientFunctionsMap_equivariant p π eπ
  have i1 := quotientFunctionsMap_injective p i ei hi
  have s1 := quotientFunctionsMap_surjective p π eπ hs
  have x1 := quotientFunctionsMap_exact p i π ei eπ hB hs hex
  have key := tateGroupsVanish_invariants_two_of_three (pow_prime_mem_of_indexCharacter hc) (Nor_of hc) (locConstQuotientRep (locConstQuotientRep rA)) (locConstQuotientRep (locConstQuotientRep rB)) (locConstQuotientRep (locConstQuotientRep rC))
    (smooth_locConstQuotientRep _) (locConstQuotientMap p _ e1i) (locConstQuotientMap p _ e1π) (quotientFunctionsMap_equivariant p _ e1i) (quotientFunctionsMap_equivariant p _ e1π)
    (quotientFunctionsMap_injective p _ e1i i1) (quotientFunctionsMap_surjective p _ e1π s1) (quotientFunctionsMap_exact p _ _ e1i e1π (smooth_locConstQuotientRep rB) s1 x1)
    (H1_doubleQuotient_vanishes hc hUo a ρ hD hF h3 rA)
  exact ⟨fun h h' hn => key.1 (h hn) (h' hn), fun h h' hn => key.2.1 (h hn) (h' hn),
    fun h h' hn => key.2.2 (h hn) (h' hn)⟩

end
end AbsoluteGrothendieck.UniformWeights.TateGroupBound
