import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.Statements
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators Up
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {Z : Fr E n 𝔅} {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {N : Submodule ℂ M.Y}
theorem exists_iwahori_level_at_place (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N) {u : Pl E} (hu : u ∉ Z.SB) (su : ∀ ρ, IsSplitLocalComponent₂ M N u ρ → UnitaryBaseChange.fx ρ (Z.K u) ≠ ⊥)
    (w : Pl E) : ∃ J : Subgroup (LocalisedAlgebra 𝔅 w)ˣ, (IsOpen (J : Set (LocalisedAlgebra 𝔅 w)ˣ) ∧ J ≤ Z.K w) ∧
      (cP w ≠ w → ∃ ρ, IsSplitLocalComponent₂ M N w ρ ∧ UnitaryBaseChange.fx ρ J ≠ ⊥) ∧
      ((∀ ρ, IsSplitLocalComponent₂ M N w ρ → UnitaryBaseChange.fx ρ (Z.K w) ≠ ⊥) → w ≠ u → J = Z.K w) ∧
      ∀ hw : w ∉ Z.SB, w = u → J = (AutomorphicRepresentationsGL.Iw w _).comap (Z.gl hw) := by
  by_cases e : w = u
  · subst e
    have le : (AutomorphicRepresentationsGL.Iw w _).comap (Z.gl hu) ≤ Z.K w := fun x hx => (Z.K_spl w hu x).2 (SimpleTraceFormula.Iw.I_le hx)
    exact ⟨_, ⟨SimpleTraceFormula.Iw.I_open.preimage (Continuous.units_map _ (LocC.psi_cont Z w hu)), le⟩,
      fun h => (g_ex Z hM hN h).imp fun ρ g => ⟨g, fixedVectors_ne_bot_mono le (su ρ g)⟩, fun _ h => (h rfl).elim, fun _ _ => rfl⟩
  by_cases f : ∀ ρ, IsSplitLocalComponent₂ M N w ρ → UnitaryBaseChange.fx ρ (Z.K w) ≠ ⊥
  · exact ⟨_, ⟨Z.K_open w, le_rfl⟩, fun h => (g_ex Z hM hN h).imp fun ρ g => ⟨g, f ρ g⟩, fun _ _ => rfl,
      fun _ h => (e h).elim⟩
  obtain ⟨ρ, g⟩ : ∃ ρ, IsSplitLocalComponent₂ M N w ρ := by by_contra! x; exact f fun ρ g => (x ρ g).elim
  have := g.2.1.1
  obtain ⟨ξ, ξ0⟩ := exists_ne (0 : ρ.Y)
  let St : Subgroup (LocalisedAlgebra 𝔅 w)ˣ :=
    { carrier := {x | ρ.π x ξ = ξ}
      one_mem' := by simp
      mul_mem' := fun {x y} (hx : ρ.π x ξ = ξ) (hy : ρ.π y ξ = ξ) => show ρ.π (x * y) ξ = ξ by
        rw [map_mul, Module.End.mul_apply, hy, hx]
      inv_mem' := fun {x} (hx : ρ.π x ξ = ξ) => show ρ.π x⁻¹ ξ = ξ by
        conv_lhs => rw [← hx, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl }
  exact ⟨St ⊓ Z.K w, ⟨(g.1 ξ).inter (Z.K_open w), inf_le_right⟩, fun _ => ⟨ρ, g, fixes_iff.1 ⟨ξ, ξ0, fun k hk => hk.1⟩⟩,
    fun h => (f h).elim, fun _ h => (e h).elim⟩
theorem exists_level_at_inert_place (smallLevelFixedVectors_holds : SmallLevelFixedVectors) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N) (v : V E) :
    ∃ B : Subgroup (LocalInvolutionMatrixUnits n v), (∀ hv : ¬ Split v, Kind B 1 ∧ ∃ σ, IsInertLocalComponent Z M N hv σ ∧ UnitaryBaseChange.fx σ (UnitaryLevelPullback B) ≠ ⊥) ∧
      ((∀ (hv : ¬ Split v) σ, IsInertLocalComponent Z M N hv σ → UnitaryBaseChange.fx σ (UnitaryLevelPullback (IntegralLevelSubgroup n v)) ≠ ⊥) → B = IntegralLevelSubgroup n v) := by
  by_cases f : ∀ (hv : ¬ Split v) σ, IsInertLocalComponent Z M N hv σ → UnitaryBaseChange.fx σ (UnitaryLevelPullback (IntegralLevelSubgroup n v)) ≠ ⊥
  · exact ⟨_, fun hv => ⟨.inl ⟨rfl, rfl⟩, (i_ex Z hM hN hv).imp fun σ g => ⟨g.1, f hv σ g.1⟩⟩, fun _ => rfl⟩
  push Not at f
  obtain ⟨hv, σ, g, e⟩ := f
  have := g.2.1.1
  obtain ⟨ξ, ξ0⟩ := exists_ne (0 : σ.Y)
  obtain ⟨a, b⟩ := smallLevelFixedVectors_holds E n v hE hv hn
  obtain ⟨j, j1, hj⟩ := b σ g.1 ξ
  exact ⟨PrincipalLevelSubgroup n v j, fun _ => ⟨a j j1, σ, g, (Submodule.ne_bot_iff _).2 ⟨ξ, hj, ξ0⟩⟩, fun h => (h hv σ g e).elim⟩
theorem lev' : ExistsIwahoriLevel := fun smallLevelFixedVectors_holds hfx soft lm mult E _ _ n 𝔅 _ _ _ _ _ A Z W hE hn M N hM hN X => by
  have sp : ∀ w ∈ W.W, cP w ≠ w := fun w hw => (W.spec w).2 (.inl hw)
  have ae := sph_ae Z hM hN
  obtain ⟨u, uW, hu⟩ := ((LocT.W_inf W).sdiff (((eventually_cofinite.1 ae).union X.finite_toSet).union
    Z.SB.finite_toSet)).nonempty
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, not_or, not_not] at hu
  obtain ⟨⟨gu, uX⟩, uS⟩ := hu
  choose J J1 J2 J3 J4 using exists_iwahori_level_at_place (Z := Z) hM hN uS (gu.1 (sp u uW))
  choose B B1 B2 using exists_level_at_inert_place (Z := Z) smallLevelFixedVectors_holds hE hn hM hN
  have aJ : ∀ᶠ w in cofinite, w ∈ W.W → J w = Z.K w := by
    filter_upwards [ae, eventually_cofinite_ne u] with w h e hw using J3 w (h.1 (sp w hw)) e
  have aB : ∀ᶠ w in cofinite, cP w = w → B (orb w) = IntegralLevelSubgroup n _ := by
    filter_upwards [ae] with w h _ using B2 _ fun hv σ g => h.2 _ hv (mem_orb w) σ g
  obtain ⟨L, l1, l2⟩ := exists_level_of_local lm hE hn W J (fun w _ => J1 w) aJ B (fun v hv => ⟨1, (B1 v hv).1⟩) aB
  have t0 : LvT L ∅ := fun v => by rw [if_neg (Finset.notMem_empty v), l2]; exact (B1 v.1 v.2).1
  refine ⟨u, uS, L, uW, uX, by rw [l1 u uW]; exact J4 u uS rfl, t0, ?_⟩
  refine (hfx soft lm mult E n 𝔅 A Z W L ∅ (fun _ _ => 1) hE hn t0).1 M N hM hN (fun w hw => ?_) fun v hv => ?_
  · obtain ⟨ρ, g, h⟩ := J2 w (sp w hw)
    exact ⟨ρ, g, by rwa [l1 w hw]⟩
  · obtain ⟨-, σ, g, h⟩ := B1 v hv
    exact ⟨σ, g, by rwa [l2]⟩
end UnitaryBaseChange.UnitaryDescentAscent
