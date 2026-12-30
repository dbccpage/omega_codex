import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.Statements
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Lemmas
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent.UnitaryIsolation
open AdelicMatching InertHeckeOperators Up
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
theorem iso_restrict_of_iso {G G' : Type} [Group G] [Group G'] {ρ ρ' : Rp G} (f : G' →* G) (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') :
    AutomorphicRepresentationsGL.IsIsomorphicRep (LocT.rc ρ f) (LocT.rc ρ' f) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun g y => he (f g) y⟩
def Tw (Z : Fr E n 𝔅) (P : Cusp E (Fin (2 * n + 1))) : Prop := ∀ (w u : Pl E) (hw : cP w ≠ w) (hu : cP w = u)
  (a : w ∉ Z.SB) (b : u ∉ Z.SB), AutomorphicRepresentationsGL.IsIsomorphicRep (Z.pull b (P.loc u)) (LocT.rc (Z.pull a (P.loc w)) (LocT.θ Z u w))
theorem tw_H {M : Rp (FiniteAdelicUnits₃ E 𝔅)} {N : Submodule ℂ M.Y} {k : Module.End ℂ M.Y} {P : Cusp E (Fin (2 * n + 1))} (hM : IsSmoothAdmissibleUnitarisable M)
    (hN : IsIrreducibleSubrepresentation M N) (hk : ThSt M N k) (k0 : ∃ y ∈ N, k y ≠ 0) (r : HasCuspFormFiniteComponents Z M N P) : Tw Z P := fun w u hw hu a b =>
  localComponent_units_unique Z hM hN (r.1 u b) (LocT.localComponent_units_conjPlace Z M N hN k hk k0 hw hu _ (r.1 w a))
theorem tw_G {a' : EmbeddingWeights E n} {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {N : Submodule ℂ M.Y} {P : Cusp E (Fin (2 * n + 1))} (hM : IsSmoothAdmissibleUnitarisable M)
    (hN : IsIrreducibleSubrepresentation M N) (r : IsBaseChangeOfConstituent Z a' M N P) : Tw Z P := fun w u hw hu a b => by
  have hu' : cP u ≠ u := fun e => hw (by rw [hu, ← e, ← hu, LocB.conjPlace_conjPlace_eq_self])
  exact localComponent_unitary_unique Z hM hN hu' (r.split u b hu') (LocT.localComponent_unitary_conjPlace Z M N hw hu _ (r.split w a hw))
theorem differ (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) {P P' : Cusp E (Fin (2 * n + 1))} (u₁ : P.Unitary) (u₂ : P'.Unitary) (t₁ : Tw Z P) (t₂ : Tw Z P')
    (W : UnitaryTraceComparison.Half E) (u : Pl E) {z : NonsplitPlace E → Fin n → ℂˣ} (hz : ∀ v : NonsplitPlace E, AutomorphicRepresentationsGL.HeckeM (P.loc (chosenPlaceAbove₂ v.1).1) (uEig (z v)))
    (ne : P' ≠ P) : (∃ w ∈ W.W, w ≠ u ∧ ∃ _ : w ∉ Z.SB, ¬ AutomorphicRepresentationsGL.IsIsomorphicRep (P.loc w) (P'.loc w)) ∨
      ∃ v : NonsplitPlace E, ¬ AutomorphicRepresentationsGL.HeckeM (P'.loc (chosenPlaceAbove₂ v.1).1) (uEig (z v)) := by
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  refine ne (UQ.strong_multiplicity_one₂ hS (Nat.succ_pos _) u₂ u₁ ?_)
  have c := Z.SB.finite_toSet.eventually_cofinite_notMem
  have c' : ∀ᶠ w : Pl E in cofinite, cP w ∉ (Z.SB : Set (Pl E)) :=
    (Function.Involutive.injective (LocB.conjPlace_conjPlace_eq_self (E := E))).tendsto_cofinite.eventually c
  filter_upwards [c, c', eventually_cofinite_ne u, eventually_cofinite_ne (cP u)] with w a b e1 e2
  have a' : w ∉ Z.SB := a
  have b' : cP w ∉ Z.SB := b
  by_cases e : cP w = w
  · have x : (chosenPlaceAbove₂ (orb w)).1 = w := inert_eq (orb_inert e) (chosenPlaceAbove₂ _).2 (mem_orb w)
    refine .inr ⟨uEig (z ⟨orb w, orb_inert e⟩), ?_, ?_⟩
    · have := h2 ⟨orb w, orb_inert e⟩
      rwa [show (chosenPlaceAbove₂ (orb w)).1 = w from x] at this
    · have := hz ⟨orb w, orb_inert e⟩
      rwa [show (chosenPlaceAbove₂ (orb w)).1 = w from x] at this
  refine .inl ?_
  have tr := harmonicCochain_statement_holds E n 𝔅 Z
  rcases (W.spec w).1 e with x | x
  · exact UQ.repIso_symm₆ (h1 w x e1 a')
  · have hne : cP w ≠ u := fun q => e2 (by rw [← q, LocB.conjPlace_conjPlace_eq_self])
    have e' : cP (cP w) ≠ cP w := by rw [LocB.conjPlace_conjPlace_eq_self]; exact fun q => e q.symm
    have r := (tr.2.2.2.2.1 _ b' _ _).2 (h1 _ x hne b')
    have r' := iso_restrict_of_iso (LocT.θ Z w (cP w)) r
    have s1 := t₁ (cP w) w e' (LocB.conjPlace_conjPlace_eq_self w) b' a'
    have s2 := t₂ (cP w) w e' (LocB.conjPlace_conjPlace_eq_self w) b' a'
    exact UQ.repIso_symm₆ ((tr.2.2.2.2.1 _ a' _ _).1 (UQ.repIso_trans₅ s1 (UQ.repIso_trans₅ r' (UQ.repIso_symm₆ s2))))
theorem g_cl {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {N N' : Submodule ℂ M.Y} (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N) (hN' : IsIrreducibleSubrepresentation M N')
    (e : Cl M N = Cl M N') {w : Pl E} {ρ} (a : IsSplitLocalComponent₂ M N w ρ) : IsSplitLocalComponent₂ M N' w ρ := by
  obtain ⟨f, hf, rfl⟩ := (prj Sf.locallyProfinite_finAdelicUnitary hM).of_le hN.2.1 hN' (e ▸ le_cl)
  obtain ⟨s, i, j, j0, jN, jh⟩ := a
  exact ⟨s, i, f ∘ₗ j, fun z => j0 (LinearMap.ext fun y => irr_inj hN hf hN'.1 _ (jN y) (LinearMap.congr_fun z y)),
    fun y => ⟨_, jN y, rfl⟩, fun x hx y => by simp only [LinearMap.comp_apply, jh x hx, hf x]⟩
theorem i_cl {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {N N' : Submodule ℂ M.Y} (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N) (hN' : IsIrreducibleSubrepresentation M N')
    (e : Cl M N = Cl M N') {v : V E} {hv : ¬ Split v} {σ : Rp (LocalOddUnitary n v)} (a : IsInertLocalComponent Z M N hv σ) : IsInertLocalComponent Z M N' hv σ := by
  obtain ⟨f, hf, rfl⟩ := (prj Sf.locallyProfinite_finAdelicUnitary hM).of_le hN.2.1 hN' (e ▸ le_cl)
  obtain ⟨s, i, j, j0, jN, jh⟩ := a
  exact ⟨s, i, f ∘ₗ j, fun z => j0 (LinearMap.ext fun y => irr_inj hN hf hN'.1 _ (jN y) (LinearMap.congr_fun z y)),
    fun y => ⟨_, jN y, rfl⟩, fun x t hx ht y => by simp only [LinearMap.comp_apply, jh x t hx ht, hf x]⟩
theorem finite_cohomological_of_level (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) {a' : EmbeddingWeights E n} {M : Rp (FiniteAdelicUnits₃ E 𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) (L : FrameLevel₂ Z) :
    {P | Coh a' P ∧ ∃ N', IsIrreducibleSubrepresentation M N' ∧ N' ⊓ fx M L.J ≠ ⊥ ∧ HasCuspFormFiniteComponents Z M N' P}.Finite := by
  have o : IsOpen (L.J : Set (FiniteAdelicUnits₃ E 𝔅)) := by
    convert (Z.lev L.Jw L.op L.ae).1 using 1
    ext x; exact AdelicMatching.mem_J (L := L)
  have : FiniteDimensional ℂ (fx M L.J) := UnitaryBaseChange.UnitaryDescentAscent.finiteDimensional_fx_of_admissible hM.2.1 o
  refine (((ss Sf.locallyProfinite_finAdelicUnits hM).fin (fx M L.J)).biUnion
    (t := fun d => {P | Coh a' P ∧ ∃ N', IsIrreducibleSubrepresentation M N' ∧ d = Cl M N' ∧ HasCuspFormFiniteComponents Z M N' P}) fun d _ => ?_).subset ?_
  · refine Set.Subsingleton.finite ?_
    rintro P ⟨c1, N1, i1, e1, r1⟩ P' ⟨c2, N2, i2, e2, r2⟩
    refine UQ.strong_multiplicity_one₂ hS (Nat.succ_pos _) c1.1 c2.1 ?_
    filter_upwards [Z.SB.finite_toSet.eventually_cofinite_notMem] with w hw
    exact .inl (((harmonicCochain_statement_holds E n 𝔅 Z).2.2.2.2.1 w hw _ _).1
      (localComponent_units_unique Z hM i2 (h_cl Z hM i1 i2 (e1.symm.trans e2) (r1.1 w hw)) (r2.1 w hw)))
  · rintro P ⟨c1, N1, i1, e1, r1⟩
    exact Set.mem_biUnion (x := Cl M N1) ⟨N1, i1, e1, rfl⟩ ⟨c1, N1, i1, rfl, r1⟩
theorem u_open (L : FrameLevel₂ Z) : IsOpen (L.U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) := by
  have o : IsOpen (L.J : Set (FiniteAdelicUnits₃ E 𝔅)) := by
    convert (Z.lev L.Jw L.op L.ae).1 using 1
    ext x; exact AdelicMatching.mem_J (L := L)
  exact o.preimage continuous_subtype_val
theorem g_same (hK : UnitarySphericalHeckeStatement) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) {a' : EmbeddingWeights E n} {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : IsSmoothAdmissibleUnitarisable M)
    {N N' : Submodule ℂ M.Y} (i1 : IsIrreducibleSubrepresentation M N) (i2 : IsIrreducibleSubrepresentation M N') (e : Cl M N = Cl M N') {P P' : Cusp E (Fin (2 * n + 1))}
    (r : IsBaseChangeOfConstituent Z a' M N P) (r' : IsBaseChangeOfConstituent Z a' M N' P') {v : V E} (hv : ¬ Split v)
    (fxd : ∀ σ, IsInertLocalComponent Z M N hv σ → AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v)) :
    ∃ α, AutomorphicRepresentationsGL.HeckeM (P.loc (chosenPlaceAbove₂ v).1) α ∧ AutomorphicRepresentationsGL.HeckeM (P'.loc (chosenPlaceAbove₂ v).1) α := by
  obtain ⟨σ, l, ad⟩ := i_ex Z hM i1 hv
  have f := fxd σ l
  obtain ⟨-, z₀, -, -, -, uq⟩ := (hK E n v hE hv hn σ l.1 l.2.1 ad).1 f
  obtain ⟨z₁, q₁, h₁⟩ := r.unr v hv σ l f
  obtain ⟨z₂, q₂, h₂⟩ := r'.unr v hv σ (i_cl hM i1 i2 e l) f
  exact ⟨_, h₁ _ rfl, h₂ _ ((uq z₁ q₁).trans (uq z₂ q₂).symm)⟩
theorem finG (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (hK : UnitarySphericalHeckeStatement) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) {a' : EmbeddingWeights E n} {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) (L : FrameLevel₂ Z)
    (fxd : ∀ N, IsIrreducibleSubrepresentation M N → N ⊓ fx M L.U ≠ ⊥ → ∀ (v : V E) (hv : ¬ Split v) σ, IsInertLocalComponent Z M N hv σ → AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v)) :
    {P | ∃ N', IsIrreducibleSubrepresentation M N' ∧ N' ⊓ fx M L.U ≠ ⊥ ∧ IsBaseChangeOfConstituent Z a' M N' P}.Finite := by
  have : FiniteDimensional ℂ (fx M L.U) := UnitaryBaseChange.UnitaryDescentAscent.finiteDimensional_fx_of_admissible hM.2.1 (u_open L)
  refine (((ss Sf.locallyProfinite_finAdelicUnitary hM).fin (fx M L.U)).biUnion
    (t := fun d => {P | ∃ N', IsIrreducibleSubrepresentation M N' ∧ N' ⊓ fx M L.U ≠ ⊥ ∧ d = Cl M N' ∧ IsBaseChangeOfConstituent Z a' M N' P}) fun d _ => ?_).subset ?_
  · refine Set.Subsingleton.finite ?_
    rintro P ⟨N1, i1, f1, e1, r1⟩ P' ⟨N2, i2, f2, e2, r2⟩
    refine UQ.strong_multiplicity_one₂ hS (Nat.succ_pos _) r1.coh.1 r2.coh.1 ?_
    filter_upwards [Z.SB.finite_toSet.eventually_cofinite_notMem] with w hw
    have hw' : w ∉ Z.SB := hw
    by_cases c : cP w = w
    · have x : (chosenPlaceAbove₂ (orb w)).1 = w := inert_eq (orb_inert c) (chosenPlaceAbove₂ _).2 (mem_orb w)
      have := g_same hK hE hn hM i1 i2 (e1.symm.trans e2) r1 r2 (orb_inert c) (fxd N1 i1 f1 _ _)
      rw [show (chosenPlaceAbove₂ (orb w)).1 = w from x] at this
      exact .inr this
    · exact .inl (((harmonicCochain_statement_holds E n 𝔅 Z).2.2.2.2.1 w hw' _ _).1
        (localComponent_unitary_unique Z hM i2 c (g_cl hM i1 i2 (e1.symm.trans e2) (r1.split w hw' c)) (r2.split w hw' c)))
  · rintro P ⟨N1, i1, f1, r1⟩
    exact Set.mem_biUnion (x := Cl M N1) ⟨N1, i1, f1, rfl⟩ ⟨N1, i1, f1, rfl, r1⟩
theorem pick {ι A B : Type} {F : Set ι} (hF : F.Finite) (gd : A → Prop) (p : A → ι → Prop) (q : B → ι → Prop)
    (h : ∀ P ∈ F, (∃ w, gd w ∧ p w P) ∨ ∃ v, q v P) : ∃ (S : Finset A) (T : Finset B), (∀ w ∈ S, gd w) ∧
      ∀ P ∈ F, (∃ w ∈ S, p w P) ∨ ∃ v ∈ T, q v P := by
  have : ∀ P, ∃ (s : Finset A) (t : Finset B), (∀ w ∈ s, gd w) ∧ (P ∈ F → (∃ w ∈ s, p w P) ∨ ∃ v ∈ t, q v P) := fun P => by
    by_cases m : P ∈ F
    · rcases h P m with ⟨w, a, b⟩ | ⟨v, b⟩
      · exact ⟨{w}, ∅, by simpa using a, fun _ => .inl ⟨w, by simp, b⟩⟩
      · exact ⟨∅, {v}, by simp, fun _ => .inr ⟨v, by simp, b⟩⟩
    · exact ⟨∅, ∅, by simp, fun e => (m e).elim⟩
  choose s t h1 h2 using this
  refine ⟨hF.toFinset.biUnion s, hF.toFinset.biUnion t, fun w hw => ?_, fun P m => ?_⟩
  · obtain ⟨P, -, b⟩ := Finset.mem_biUnion.1 hw
    exact h1 P w b
  · have m' := hF.mem_toFinset.2 m
    rcases h2 P m with ⟨w, a, b⟩ | ⟨v, a, b⟩
    · exact .inl ⟨w, Finset.mem_biUnion.2 ⟨P, m', a⟩, b⟩
    · exact .inr ⟨v, Finset.mem_biUnion.2 ⟨P, m', a⟩, b⟩
end UnitaryBaseChange.UnitaryDescentAscent.UnitaryIsolation
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent.UnitaryIsolation
open AdelicMatching InertHeckeOperators Up
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
theorem gen_le' {G : Type} [Group G] (ρ : Rp G) (J : Subgroup G) {X : Type} (Λ : Set X) (t : X → G) (χ : X → ℂ) :
    gen ρ J Λ t χ ≤ fx ρ J := Submodule.span_le.2 fun _ h => h.1
theorem mkT (lm : InertPointwiseMatching) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) (W : UnitaryTraceComparison.Half E) (L₀ : FrameLevel₂ Z) (T : Finset (NonsplitPlace E)) :
    ∃ L : FrameLevel₂ Z, LvT L T ∧ (∀ w ∈ W.W, L.Jw w = L₀.Jw w) ∧ ∀ v : NonsplitPlace E, v ∉ T → L.Jv v.1 = IntegralLevelSubgroup n v.1 := by
  let B' : ∀ v : V E, Subgroup (LocalInvolutionMatrixUnits n v) := fun v => if ∃ hv, (⟨v, hv⟩ : NonsplitPlace E) ∈ T then IwH n v else IntegralLevelSubgroup n v
  have b1 : ∀ v ∈ T, B' v.1 = IwH n v.1 := fun v hv => if_pos ⟨v.2, hv⟩
  have b2 : ∀ v : NonsplitPlace E, v ∉ T → B' v.1 = IntegralLevelSubgroup n v.1 := fun v hv => if_neg fun ⟨_, h⟩ => hv h
  obtain ⟨L, m1, m2⟩ := exists_level_of_local lm hE hn W L₀.Jw (fun w _ => L₀.op w) (L₀.ae.mono fun w h _ => h) B' (fun v hv => by
    by_cases h : (⟨v, hv⟩ : NonsplitPlace E) ∈ T
    · rw [show B' v = IwH n v from b1 ⟨v, hv⟩ h]
      exact ⟨_, UnitaryIwahoriSubgroup.diagonalTorus_mem_of_strictAnti hv (f := fun i => -(i : ℕ)) fun a b l => by have := Fin.lt_def.1 l; beta_reduce; omega⟩
    · exact ⟨1, (b2 _ h).symm ▸ .inl ⟨rfl, rfl⟩⟩) (by
    filter_upwards [(T.image fun v => (chosenPlaceAbove₂ v.1).1).finite_toSet.eventually_cofinite_notMem] with w e hw
    refine b2 ⟨_, orb_inert hw⟩ fun x => e ?_
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, x, inert_eq (orb_inert hw) (chosenPlaceAbove₂ _).2 (mem_orb w)⟩))
  refine ⟨L, fun v => ?_, m1, fun v hv => m2 ▸ b2 v hv⟩
  rw [m2]; split_ifs with h
  exacts [b1 v h, (b2 v h).symm ▸ .inl ⟨rfl, rfl⟩]
theorem t0 {L₀ : FrameLevel₂ Z} (h : ∀ v, L₀.Jv v = IntegralLevelSubgroup n v) : LvT L₀ ∅ := fun v => by
  rw [if_neg (Finset.notMem_empty v), h]; exact .inl ⟨rfl, rfl⟩
theorem h_T (kh : KHs) (gl : BaseChangeAndInduction.Glob) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) (P : Cusp E (Fin (2 * n + 1))) {v : NonsplitPlace E}
    {zv : Fin n → ℂˣ} (ng : Neg zv)
    (g : gen (P.loc (chosenPlaceAbove₂ v.1).1) (AutomorphicRepresentationsGL.Iw _ _) (ΛI n v.1) (toH (chosenPlaceAbove₂ v.1)) (chT (uEig zv)) ≠ ⊥) :
    AutomorphicRepresentationsGL.HeckeM (P.loc (chosenPlaceAbove₂ v.1).1) (uEig zv) := by
  obtain ⟨g1, g2, g3, -⟩ := gl E _ P (chosenPlaceAbove₂ v.1).1 (Nat.succ_pos _)
  exact ((kh E n v.1 hE v.2 hn _ g1 _ ng).1 ⟨_, g3.1, g3.2, g2⟩ g).2 _ rfl
theorem g_T (kg : UnitarySphericalHeckeStatement) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) {a' : EmbeddingWeights E n} {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {N : Submodule ℂ M.Y}
    {P : Cusp E (Fin (2 * n + 1))} (r : IsBaseChangeOfConstituent Z a' M N P) {v : NonsplitPlace E} {σ : Rp (LocalOddUnitary n v.1)} (l : IsInertLocalComponent Z M N v.2 σ)
    (ad : SymplecticTransfer.Admis σ.π) {zv : Fin n → ℂˣ} (ng : Neg zv) (g : gen σ (UnitaryLevelPullback (IwH n v.1)) (ΛI n v.1) nG (chT (uEig zv)) ≠ ⊥) :
    AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v.1) ∧ AutomorphicRepresentationsGL.HeckeM (P.loc (chosenPlaceAbove₂ v.1).1) (uEig zv) := by
  obtain ⟨k1, k2⟩ := kg E n v.1 hE v.2 hn σ l.1 l.2.1 ad
  obtain ⟨f, q⟩ := k2 zv ng g
  obtain ⟨-, z₀, -, -, -, uq⟩ := k1 f
  obtain ⟨z₁, q₁, h₁⟩ := r.unr v.1 v.2 σ l f
  exact ⟨f, h₁ _ ((uq zv q).trans (uq z₁ q₁).symm)⟩
variable {A : Arc (E := E) 𝔅 (2 * n + 1)} {W : UnitaryTraceComparison.Half E} {L L₀ : FrameLevel₂ Z} {T : Finset (NonsplitPlace E)}
theorem h_lvl (fxh : FX) (so : Soft) (lm : InertPointwiseMatching) (mu : InertHeckeMultiplicativity) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) (A : Arc (E := E) 𝔅 (2 * n + 1))
    (hT : LvT L T) (h0 : LvT L₀ ∅) (z : NonsplitPlace E → Fin n → ℂˣ) (m1 : ∀ w ∈ W.W, L.Jw w = L₀.Jw w)
    (m2 : ∀ v : NonsplitPlace E, v ∉ T → L.Jv v.1 = L₀.Jv v.1) {M : Rp (FiniteAdelicUnits₃ E 𝔅)} {N : Submodule ℂ M.Y} (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N)
    (ne : N ⊓ fx M L.J ≠ ⊥) {P : Cusp E (Fin (2 * n + 1))} (r : HasCuspFormFiniteComponents Z M N P)
    (sp : ∀ v ∈ T, (P.loc (chosenPlaceAbove₂ v.1).1).Sph) : N ⊓ fx M L₀.J ≠ ⊥ := by
  have fT := fxh so lm mu E n 𝔅 A Z W L T z hE hn hT
  refine (fxh so lm mu E n 𝔅 A Z W L₀ ∅ z hE hn h0).2.2.1 M N hM hN fun w => ?_
  by_cases h : ∃ v ∈ T, w ∈ v.1.1
  · obtain ⟨v, hv, hw⟩ := h
    obtain rfl : w = (chosenPlaceAbove₂ v.1).1 := inert_eq v.2 hw (chosenPlaceAbove₂ _).2
    obtain ⟨y, y0, hy⟩ := sp v hv
    exact ⟨_, r.1 _ (Z.nS v.2 _ hw), fixes_iff.1 ⟨y, y0, fun k hk => hy _ ((Z.K_spl _ _ k).1 ((L₀.op _).2 hk))⟩⟩
  obtain ⟨ρ, hρ⟩ := h_ex Z hM hN w
  refine ⟨ρ, hρ, fixedVectors_ne_bot_mono ?_ (fT.2.2.2.1 M N hM hN ne w ρ hρ)⟩
  by_cases e : cP w = w
  · exact Jw_le_of_Jv_le (orb_inert e) (mem_orb w) (m2 ⟨_, orb_inert e⟩ fun x => h ⟨_, x, mem_orb w⟩).ge
  rcases (W.spec w).1 e with x | x
  · rw [m1 w x]
  · exact Jw_le_of_Jw_conj_le (by rw [m1 _ x])
theorem g_lvl (fxh : FX) (so : Soft) (lm : InertPointwiseMatching) (mu : InertHeckeMultiplicativity) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) (A : Arc (E := E) 𝔅 (2 * n + 1))
    (hT : LvT L T) (h0 : LvT L₀ ∅) (z : NonsplitPlace E → Fin n → ℂˣ) (m1 : ∀ w ∈ W.W, L.Jw w = L₀.Jw w)
    (m2 : ∀ v : NonsplitPlace E, v ∉ T → L.Jv v.1 = L₀.Jv v.1) {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {N : Submodule ℂ M.Y} (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N)
    (ne : N ⊓ fx M L.U ≠ ⊥)
    (fxT : ∀ v ∈ T, ∀ σ, IsInertLocalComponent Z M N v.2 σ → SymplecticTransfer.Admis σ.π → fx σ (UnitaryLevelPullback (L₀.Jv v.1)) ≠ ⊥) : N ⊓ fx M L₀.U ≠ ⊥ := by
  have fT := (fxh so lm mu E n 𝔅 A Z W L T z hE hn hT).2.1 M N hM hN ne
  refine (fxh so lm mu E n 𝔅 A Z W L₀ ∅ z hE hn h0).1 M N hM hN (fun w hw => ?_) fun v hv => ?_
  · obtain ⟨ρ, g⟩ := g_ex Z hM hN ((W.spec w).2 (.inl hw))
    exact ⟨ρ, g, by rw [← m1 w hw]; exact fT.1 w hw ρ g⟩
  · obtain ⟨σ, l, ad⟩ := i_ex Z hM hN hv
    refine ⟨σ, l, ?_⟩
    by_cases h : (⟨v, hv⟩ : NonsplitPlace E) ∈ T
    · exact fxT _ h σ l ad
    · have := fT.2 v hv σ l
      rwa [show L.Jv v = L₀.Jv v from m2 ⟨v, hv⟩ h] at this
end UnitaryBaseChange.UnitaryDescentAscent.UnitaryIsolation
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators Up UnitaryIsolation
theorem iso' : IsolationByFinitelyManyPlaces := by
  intro inp upg fxh E _ _ n 𝔅 _ _ _ _ _ A Z c a MG MH I a₀ m s hE hn idA hp W cW P N₀ k co i₀ r₀ th₀ kn sc ρ ρ1 ρ2 z hz
    L₀ hL₀ B u BW uB cB sB
  obtain ⟨soft, am, lm, mult, kg, stringCondition_of_inertHeckeMultiplicativity, jq, trace_identity_on_genEigenspaces, upf, smoi, glob, -⟩ := id inp
  have hG : IsSmoothAdmissibleUnitarisable MG := (idA.2 W u cW).hG
  have hH : IsSmoothAdmissibleUnitarisable MH := (idA.2 W u cW).hH
  have h0 : LvT L₀ ∅ := t0 hL₀
  have f0 := fxh soft lm mult E n 𝔅 A Z W L₀ ∅ z hE hn h0
  have kgK : ∀ (v : V E) (hv : ¬ Split v), UnitaryLevelPullback (IntegralLevelSubgroup n v) = UnitaryLift.OddUnitaryIntegralPoints n v := fun v hv => (mult E n v hE hv hn).2.2.2.2.1
  have fxd : ∀ N, IsIrreducibleSubrepresentation MG N → N ⊓ fx MG L₀.U ≠ ⊥ → ∀ (v : V E) (hv : ¬ Split v) σ, IsInertLocalComponent Z MG N hv σ →
      AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v) := fun N hN ne v hv σ l => by
    have := (f0.2.1 MG N hG hN ne).2 v hv σ l
    rw [hL₀, kgK v hv] at this
    exact fixes_iff.2 this
  have hF := (((finite_cohomological_of_level smoi (a' := a) hH L₀).union (finG smoi kg hE hn (a' := a) hG L₀ fxd)).inter_of_left
    {P' | P'.Unitary ∧ Tw Z P'}).inter_of_left {P' | P' ≠ P}
  have t₀ : Tw Z P := tw_H hH i₀ th₀ kn r₀
  obtain ⟨S₁, T, g1, g2⟩ := pick hF (fun w => w ∈ W.W ∧ w ≠ u)
    (fun w P' => ∃ _ : w ∉ Z.SB, ¬ AutomorphicRepresentationsGL.IsIsomorphicRep (P.loc w) (P'.loc w))
    (fun (v : NonsplitPlace E) P' => ¬ AutomorphicRepresentationsGL.HeckeM (P'.loc (chosenPlaceAbove₂ v.1).1) (uEig (z v))) (fun P' h => by
      rcases differ smoi co.1 h.1.2.1 t₀ h.1.2.2 W u (fun v => (hz v).2) h.2 with ⟨w, a1, a2, a3⟩ | x
      · exact .inl ⟨w, ⟨a1, a2⟩, a3⟩
      · exact .inr x)
  obtain ⟨L, hT, m1, m2⟩ := mkT lm hE hn W L₀ T
  have m2' : ∀ v : NonsplitPlace E, v ∉ T → L.Jv v.1 = L₀.Jv v.1 := fun v hv => (m2 v hv).trans (hL₀ _).symm
  have m1' : ∀ w ∈ W.W, L.Jw w = L₀.Jw w := m1
  have fT := fxh soft lm mult E n 𝔅 A Z W L T z hE hn hT
  have tyW : Z.SB = ∅ ∨ ∃ w ∈ Z.SB, w ∈ B := by
    rcases Z.SB.eq_empty_or_nonempty with e | ⟨w, hw⟩
    · exact .inl e
    refine .inr ?_
    rcases (W.spec w).1 (Z.Conj_ne_and_conj_mem w hw).1 with x | x
    · exact ⟨w, hw, sB w hw x⟩
    · exact ⟨_, (Z.Conj_ne_and_conj_mem w hw).2, sB _ (Z.Conj_ne_and_conj_mem w hw).2 x⟩
  refine ⟨B ∪ S₁, T, L, Finset.subset_union_left, fun w hw => ?_, fun h => ?_, hT, m1, m2, ?_, ?_⟩
  · rcases Finset.mem_union.1 hw with x | x
    exacts [BW w x, (g1 w x).1]
  · rcases Finset.mem_union.1 h with x | x
    exacts [uB x, (g1 u x).2 rfl]
  · rintro N hN ⟨k', hk', k0⟩ lS ne
    obtain ⟨P', co', r'⟩ := hp.up N hN ⟨k', hk', k0⟩ (tyW.imp id fun ⟨w, h1, h2⟩ =>
      ⟨w, h1, ρ w, P.loc w, lS w (Finset.mem_union_left _ h2), ρ2 w h1⟩)
    have ne' : N ⊓ fx MH L.J ≠ ⊥ := ne_bot_of_le_ne_bot ne (inf_le_inf_left _ (gen_le' _ _ _ _ _))
    have hk : ∀ v ∈ T, AutomorphicRepresentationsGL.HeckeM (P'.loc (chosenPlaceAbove₂ v.1).1) (uEig (z v)) := fun v hv =>
      h_T stringCondition_of_inertHeckeMultiplicativity glob hE hn P' (hz v).1 (fT.2.2.2.2.2.2 MH N hH hN ne v hv _ (r'.1 _ _))
    have n0 := h_lvl (W := W) fxh soft lm mult hE hn A hT h0 z m1' m2' hH hN ne' r' fun v hv => (hk v hv).1
    by_contra e
    have e' : P' ≠ P := fun q => e (q ▸ r')
    rcases g2 P' ⟨⟨.inl ⟨co', N, hN, n0, r'⟩, co'.1, tw_H hH hN hk' k0 r'⟩, e'⟩ with ⟨w, hw, hb, nr⟩ | ⟨v, hv, nr⟩
    · exact nr (((harmonicCochain_statement_holds E n 𝔅 Z).2.2.2.2.1 w hb _ _).1
        (localComponent_units_unique Z hH hN (ρ1 w hb ▸ lS w (Finset.mem_union_right _ hw)) (r'.1 w hb)))
    · exact nr (hk v hv)
  · intro N hN lS ne
    have ne' : N ⊓ fx MG L.U ≠ ⊥ := ne_bot_of_le_ne_bot ne (inf_le_inf_left _ (gen_le' _ _ _ _ _))
    obtain ⟨P', r'⟩ := upg inp E n 𝔅 A Z c a MG MH I a₀ m s hE hn idA hp N hN (fun w hw =>
      ⟨(idA.1 w hw).2.2, P.loc w, sc w hw, ρ1 w (idA.1 w hw).2.2 ▸ lS w (Finset.mem_union_left _ (cB hw))⟩)
      (tyW.imp id fun ⟨w, h1, h2⟩ => ⟨w, h1, ρ w, P.loc w, lS w (Finset.mem_union_left _ h2), ρ2 w h1⟩)
    have gT : ∀ v ∈ T, ∀ σ, IsInertLocalComponent Z MG N v.2 σ → SymplecticTransfer.Admis σ.π →
        AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v.1) ∧ AutomorphicRepresentationsGL.HeckeM (P'.loc (chosenPlaceAbove₂ v.1).1) (uEig (z v)) := fun v hv σ l ad =>
      g_T kg hE hn r' l ad (hz v).1 (fT.2.2.2.2.2.1 MG N hG hN ne v hv σ l)
    have n0 := g_lvl (W := W) fxh soft lm mult hE hn A hT h0 z m1' m2' hG hN ne' fun v hv σ l ad => by
      rw [hL₀, kgK v.1 v.2]
      exact fixes_iff.1 (gT v hv σ l ad).1
    have eq : P' = P := by
      by_contra e'
      rcases g2 P' ⟨⟨.inr ⟨N, hN, n0, r'⟩, r'.coh.1, tw_G hG hN r'⟩, e'⟩ with ⟨w, hw, hb, nr⟩ | ⟨v, hv, nr⟩
      · have sp : cP w ≠ w := (W.spec w).2 (.inl (g1 w hw).1)
        exact nr (((harmonicCochain_statement_holds E n 𝔅 Z).2.2.2.2.1 w hb _ _).1
          (localComponent_unitary_unique Z hG hN sp (ρ1 w hb ▸ lS w (Finset.mem_union_right _ hw)) (r'.split w hb sp)))
      · obtain ⟨σ, l, ad⟩ := i_ex Z hG hN v.2
        exact nr (gT v hv σ l ad).2
    refine ⟨eq ▸ r', fun v hv => ?_⟩
    obtain ⟨σ, l, ad⟩ := i_ex Z hG hN hv
    refine ⟨σ, l, ?_⟩
    by_cases h : (⟨v, hv⟩ : NonsplitPlace E) ∈ T
    · exact (gT _ h σ l ad).1
    · have := (fT.2.1 MG N hG hN ne').2 v hv σ l
      rw [show L.Jv v = IntegralLevelSubgroup n v from m2 ⟨v, hv⟩ h, kgK v hv] at this
      exact fixes_iff.2 this
end UnitaryBaseChange.UnitaryDescentAscent
end
end
