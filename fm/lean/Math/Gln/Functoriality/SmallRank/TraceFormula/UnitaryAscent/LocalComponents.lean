import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open NumberField in
instance LocC.trB {E : Type} [Field E] [NumberField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [FiniteDimensional E 𝔅]
    (w : AdelicSymplecticBasics.Pl E) : IsTopologicalRing (LocalisedAlgebra 𝔅 w) := IsModuleTopology.isTopologicalRing (AdelicSymplecticBasics.Fv E w) _
theorem loc : LocalComponentProperty := fun _ E _ _ _ n 𝔅 _ _ _ _ _ A Z _ _ => by
  refine ⟨fun M N hM hN => ⟨fun w hw => ?_, fun v hv => ?_⟩, fun M N hM hN w => ?_⟩
  · obtain ⟨⟨ρ, h1, h2⟩, h3⟩ := LocA.occ M N hN (LocB.localSplitting_unitary_split Z hw) hM
    exact ⟨⟨ρ, (LocB.localComponent_unitary_iff_occurs Z M N hw ρ).2 h1, h2⟩, fun ρ ρ' a b =>
      h3 ρ ρ' ((LocB.localComponent_unitary_iff_occurs Z M N hw ρ).1 a) ((LocB.localComponent_unitary_iff_occurs Z M N hw ρ').1 b)⟩
  · obtain ⟨⟨ρ, h1, h2⟩, h3⟩ := LocA.occ M N hN (LocC.localSplitting_unitary_inert Z hv) hM
    exact ⟨⟨ρ, (LocC.localComponent_inert_iff_occurs Z hv M N ρ).2 h1, h2⟩, fun ρ ρ' a b =>
      h3 ρ ρ' ((LocC.localComponent_inert_iff_occurs Z hv M N ρ).1 a) ((LocC.localComponent_inert_iff_occurs Z hv M N ρ').1 b)⟩
  · obtain ⟨⟨ρ, h1, h2⟩, h3⟩ := LocA.occ M N hN (LocB.localSplitting_finiteAdelicUnits Z w) hM
    exact ⟨⟨ρ, (LocB.localComponent_units_iff_occurs Z M N w ρ).2 h1, h2⟩, fun ρ ρ' a b =>
      h3 ρ ρ' ((LocB.localComponent_units_iff_occurs Z M N w ρ).1 a) ((LocB.localComponent_units_iff_occurs Z M N w ρ').1 b)⟩
end UnitaryBaseChange
end
end
section
open scoped Topology
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V cP Split)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace LocT
open AutomorphicComparison (Rp)
open LocB
def rc {G G' : Type} [Group G] [Group G'] (ρ : Rp G) (f : G' →* G) : Rp G' := ⟨ρ.Y, ρ.π.comp f⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
def θ (w u : Pl E) : (LocalisedAlgebra 𝔅 w)ˣ →* (LocalisedAlgebra 𝔅 u)ˣ where
  toFun a := prW u (star (Z.inc w a))⁻¹
  map_one' := by simp
  map_mul' a b := by simp only [map_mul, star_mul, mul_inv_rev]
theorem θ_cont (w u : Pl E) : Continuous (θ Z w u) :=
  (Z.cont u).comp ((continuous_star_finiteAdelicUnits.comp (Z.inc_cont w)).inv)
theorem localProj_splitEmbedding_conjPlace {w u : Pl E} (hw : cP w ≠ w) (hu : cP w = u) (a) : prW u (jG Z w hw a).1 = θ Z w u a := by
  have : u ≠ w := hu ▸ hw
  rw [splitEmbedding_val, map_mul, map_inv, Z.inc_ne _ _ _ this, one_mul]; rfl
theorem jG_theta_eq {w u : Pl E} (hw : cP w ≠ w) (hu : cP w = u) (hu' : cP u ≠ u) (a) :
    jG Z u hu' (θ Z w u a) = jG Z w hw a := by
  rw [← localProj_splitEmbedding_conjPlace Z hw hu]
  refine jG_prW_eq_self_of_trivial_away Z hu' _ fun x h1 h2 => ?_
  have : cP u = w := by rw [← hu, conjPlace_conjPlace_eq_self]
  exact localProj_splitEmbedding_of_ne Z hw a x (this ▸ h2) (hu ▸ h1)
theorem θθ {w u : Pl E} (hw : cP w ≠ w) (hu : cP w = u) (a) : θ Z u w (θ Z w u a) = a := by
  have hu' : cP u ≠ u := fun e => hw (by rw [hu, ← e, ← hu, conjPlace_conjPlace_eq_self])
  have hw' : cP u = w := by rw [← hu, conjPlace_conjPlace_eq_self]
  rw [← localProj_splitEmbedding_conjPlace Z hu' hw', jG_theta_eq Z hw hu hu', localProj_splitEmbedding]
theorem localComponent_unitary_conjPlace (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (N : Submodule ℂ M.Y) {w u : Pl E} (hw : cP w ≠ w) (hu : cP w = u)
    (ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ) (h : IsSplitLocalComponent₂ M N w ρ) : IsSplitLocalComponent₂ M N u (rc ρ (θ Z u w)) := by
  have hu' : cP u ≠ u := fun e => hw (by rw [hu, ← e, ← hu, conjPlace_conjPlace_eq_self])
  have hw' : cP u = w := by rw [← hu, conjPlace_conjPlace_eq_self]
  obtain ⟨s, i, j, j0, jN, jh⟩ := (localComponent_unitary_iff_occurs Z M N hw ρ).1 h
  refine (localComponent_unitary_iff_occurs Z M N hu' _).2 ⟨fun ξ => (s ξ).preimage (θ_cont Z u w), ⟨i.1, fun W hW => i.2 W fun g y hy => ?_⟩,
    j, j0, jN, fun b y => ?_⟩
  · have := hW (θ Z w u g) y hy
    have e : ∀ y' : ρ.Y, (ρ.π.comp (θ Z u w)) (θ Z w u g) y' = ρ.π g y' := fun y' => by
      rw [MonoidHom.comp_apply, θθ Z hw hu]
    exact (e y) ▸ this
  · have := jh (θ Z u w b) y
    rw [jG_theta_eq Z hu' hw' hw] at this
    exact this
theorem rc_good {w u : Pl E} (hw : cP w ≠ w) (hu : cP w = u) (ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ) (s : SymplecticTransfer.Smooth ρ.π)
    (i : SymplecticTransfer.Irred ρ.π) : SymplecticTransfer.Smooth (rc ρ (θ Z u w)).π ∧ SymplecticTransfer.Irred (rc ρ (θ Z u w)).π := by
  refine ⟨fun ξ => (s ξ).preimage (θ_cont Z u w), ⟨i.1, fun W hW => i.2 W fun g y hy => ?_⟩⟩
  have := hW (θ Z w u g) y hy
  have e : ∀ y' : ρ.Y, (ρ.π.comp (θ Z u w)) (θ Z w u g) y' = ρ.π g y' := fun y' => by
    rw [MonoidHom.comp_apply, θθ Z hw hu]
  exact (e y) ▸ this
theorem inc_θ {w u : Pl E} (hw : cP w ≠ w) (hu : cP w = u) (b : (LocalisedAlgebra 𝔅 u)ˣ) :
    (star (Z.inc w (θ Z u w b)))⁻¹ = Z.inc u b := by
  have hu' : cP u ≠ u := fun e => hw (by rw [hu, ← e, ← hu, conjPlace_conjPlace_eq_self])
  have hw' : cP u = w := by rw [← hu, conjPlace_conjPlace_eq_self]
  refine Z.ext _ _ fun x => ?_
  by_cases e : x = u
  · subst e; rw [Z.inc_self]; exact θθ Z hu' hw' b
  · rw [map_inv, star_inc Z w _ x (hu ▸ e), inv_one, Z.inc_ne _ _ _ e]
theorem localComponent_units_conjPlace (M : Rp (FiniteAdelicUnits₃ E 𝔅)) (N : Submodule ℂ M.Y) (hN : IsIrreducibleSubrepresentation M N) (k : Module.End ℂ M.Y) (hk : ThSt M N k)
    (hk0 : ∃ y ∈ N, k y ≠ 0) {w u : Pl E} (hw : cP w ≠ w) (hu : cP w = u)
    (ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ) (h : IsUnitsLocalComponent M N w ρ) : IsUnitsLocalComponent M N u (rc ρ (θ Z u w)) := by
  obtain ⟨s, i, j, j0, jN, jh⟩ := (localComponent_units_iff_occurs Z M N w ρ).1 h
  have inj : ∀ y ∈ N, k y = 0 → y = 0 := by
    rcases hN.2.2 (N ⊓ LinearMap.ker k) inf_le_left (fun g y hy => ⟨hN.2.1 g y hy.1, by
      show k _ = 0; rw [(hk y hy.1).2 g, show k y = 0 from hy.2, map_zero]⟩) with e | e
    · intro y hy hy0
      have : y ∈ N ⊓ LinearMap.ker k := ⟨hy, hy0⟩
      rwa [e, Submodule.mem_bot] at this
    · obtain ⟨y, hy, hy0⟩ := hk0
      exact absurd ((e.symm ▸ hy : y ∈ N ⊓ LinearMap.ker k).2) hy0
  refine (localComponent_units_iff_occurs Z M N u _).2 ⟨(rc_good Z hw hu ρ s i).1, (rc_good Z hw hu ρ s i).2, k ∘ₗ j, fun e => j0 ?_,
    fun y => (hk _ (jN y)).1, fun b y => ?_⟩
  · refine LinearMap.ext fun y => inj _ (jN y) ?_
    have := LinearMap.congr_fun e y
    exact this
  · have := jh (θ Z u w b) y
    show k (j (ρ.π (θ Z u w b) y)) = _
    rw [this, (hk _ (jN y)).2, inc_θ Z hw hu]
    rfl
end LocT
end UnitaryBaseChange
end
end
