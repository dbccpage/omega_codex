import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.CohomologyVanishing

namespace AbsoluteGrothendieck.UniformWeights.TateGroupBound
open Classical Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def tateVanishingClass (U : Subgroup G) (x : G) : ModuleClass p G := fun _ _ _ r =>
  ∀ hn : conjPreservesSubgroup U x, tateGroupsVanish p (actionOnInvariants (U := U) (locConstQuotientRep (locConstQuotientRep r)) hn)

variable {p}
variable {M : Type} [AddCommGroup M] [Module (ZMod p) M]

def orbitFunLinear (r : Representation (ZMod p) G M) (hr : HasOpenStabilizers p r) : M →ₗ[ZMod p] locConstFuns p G M where
  toFun := orbitFun r hr
  map_add' m n := Subtype.ext (funext fun y => map_add (r y) m n)
  map_smul' c m := Subtype.ext (funext fun y => map_smul (r y) c m)

theorem ioL_eq (r : Representation (ZMod p) G M) (hr : HasOpenStabilizers p r) (g : G) (m : M) :
    orbitFunLinear r hr (r g m) = locConstRep p G M g (orbitFunLinear r hr m) :=
  Subtype.ext (funext fun y => by
    show r y (r g m) = r (y * g) m; rw [map_mul, Module.End.mul_apply])

theorem ioL_inj (r : Representation (ZMod p) G M) (hr : HasOpenStabilizers p r) : Function.Injective (orbitFunLinear r hr) :=
  fun m n e => by
    have := congrArg (fun F : locConstFuns p G M => F.1 1) e
    simpa [orbitFunLinear, orbitFunction_apply] using this

theorem ioL_exact (r : Representation (ZMod p) G M) (hr : HasOpenStabilizers p r) :
    Function.Exact (orbitFunLinear r hr) (orbitFuns r).mkQ := by
  intro f
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, Subtype.ext (funext fun y => (hm y).symm)⟩
  · rintro ⟨m, rfl⟩; exact orbitFunction_mem_S r hr m

variable {U : Subgroup G} {x : G} {χ : G → ZMod p}

theorem T_hasE [CompactSpace G] (hc : isCharacterWithKernel₂ p U x χ) (hUo : IsOpen (U : Set G))
    (r : Representation (ZMod p) G M) (h : IdIsNormOfEndomorphism p U x r) : tateVanishingClass p U x M r := fun _ =>
  hasE_TT hc _ (hasE_Q _ hc hUo (hasE_Q r hc hUo h))

theorem H1_doubleQuotient_vanishes [CompactSpace G] (hc : isCharacterWithKernel₂ p U x χ) (hUo : IsOpen (U : Set G)) {d : ℕ} (a : Fin d → U)
    (ρ : Fin d → MonoidAlgebra (ZMod p) U) (hD : (Subgroup.closure (Set.range a)).topologicalClosure = ⊤)
    (hF : foxSecondClause (p := p) a ρ)
    (h3 : ∀ (r : Representation (ZMod p) U (LocallyConstant U (ZMod p))),
      (∀ (z y : U) (f : LocallyConstant U (ZMod p)), r z f y = f (y * z)) →
      ∀ f : LocallyConstant U (ZMod p), ∃ φ : Fin d → LocallyConstant U (ZMod p),
        ∑ i : Fin d, r.asAlgebraHom (ρ i) (φ i) = f)
    (r : Representation (ZMod p) G M) : firstCohomologyVanishes (restrictRepToSubgroup U (locConstQuotientRep (locConstQuotientRep r))) := by
  have hsQ : HasOpenStabilizers p (locConstQuotientRep r) := smooth_locConstQuotientRep r
  have h2E : secondCohomologyVanishes ρ (restrictRepToSubgroup U (locConstRep p G M)) := H2_E hc hUo ρ h3
  have h2Q : secondCohomologyVanishes ρ (restrictRepToSubgroup U (locConstQuotientRep r)) :=
    H2_quot _ _ (orbitFuns r).mkQ (fun g v => rfl) (Submodule.mkQ_surjective _) h2E
  exact firstCohomologyVanishes_quotient hD hF (restrictRepToSubgroup U (locConstQuotientRep r)) (restrictRepToSubgroup U (locConstRep p G (locConstQuotient r))) (restrictRepToSubgroup U (locConstQuotientRep (locConstQuotientRep r)))
    (smooth_restrict _ hsQ) (smooth_restrict _ smooth_locConstRep) (smooth_restrict _ (smooth_locConstQuotientRep _))
    (orbitFunLinear (locConstQuotientRep r) hsQ) (orbitFuns (locConstQuotientRep r)).mkQ (fun g v => ioL_eq _ hsQ g.1 v) (fun g v => rfl)
    (Submodule.mkQ_surjective _) (ioL_exact _ hsQ) (H1_E hc hUo) h2Q

end
end AbsoluteGrothendieck.UniformWeights.TateGroupBound
