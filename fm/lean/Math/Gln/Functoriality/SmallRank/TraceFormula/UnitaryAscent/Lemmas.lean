import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.HalvesOfSplitPlaces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LevelsAndSemigroups
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.InertExponentBound
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.HarmonicCochains
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Up
open UnitaryDescentAscent
section abs
open LocA in
theorem fixedVectors_ne_bot_of_occurs {H G1 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] {j1 : G1 →* H} {p : H →* G1} (hs : Spl j1 p)
    {M : Rp H} {N : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) (hM : IsSmoothAdmissibleUnitarisable M) {ρ : Rp G1} (h : OccursAlong j1 M N ρ) {J : Subgroup G1}
    {y : M.Y} (hy : y ∈ N) (y0 : y ≠ 0) (hJ : ∀ a ∈ J, M.π (j1 a) y = y) : fx ρ J ≠ ⊥ := by
  obtain ⟨ip, i1, i2, i3⟩ := hM.2.2
  let τ := invariantSubrepresentation₂ M N hN.2.1
  let ipN : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ := (ip.comp N.subtype).compl₂ N.subtype
  have pd : LocalHarmonicAnalysis.PD ipN := ⟨fun x hx => i1 x.1 (by simpa using hx), fun x y => i2 x.1 y.1⟩
  obtain ⟨-, h2⟩ := LocalHarmonicAnalysis.smoothFlathProperty_holds _ _ _ _ hs.fl2 N τ ipN (sub_adm M N hN hM) (sub_irr M N hN) pd fun g x y => i3 g x.1 y.1
  obtain ⟨_, ir, j, j0, jN, jh⟩ := h
  obtain ⟨ipU, ipH, pk⟩ := h2 ρ.Y ρ.π ir fun e => j0 (by
    have hT : (LinearMap.codRestrict N j jN) ∈ LocalHarmonicAnalysis.AlgebraicIntertwiners ρ.π τ j1 := fun g u => Subtype.ext (jh g u)
    rw [e, Submodule.mem_bot] at hT
    ext y; simpa using congrArg Subtype.val (LinearMap.congr_fun hT y))
  obtain ⟨m, ι, q, -, q1, -, -, q2⟩ := pk.split {⟨y, hy⟩}
  intro e
  have z : ∀ a, q a ⟨y, hy⟩ = 0 := fun a => (Submodule.eq_bot_iff _).1 e _ (mem_fx_iff₂.2 fun k hk => by
    rw [← q1]; exact congrArg (q a) (Subtype.ext (hJ k hk)))
  have := q2 ⟨y, hy⟩ (by simp)
  simp only [z, map_zero, Finset.sum_const_zero] at this
  exact y0 (congrArg Subtype.val this).symm
theorem pigeon {ι β : Type} {s : Set β} (hs : s.Finite) (q : ι → β → Prop)
    (h : ∀ F : Finset ι, ∃ b ∈ s, ∀ i ∈ F, q i b) : ∃ b ∈ s, ∀ i, q i b := by
  by_contra! e
  choose f hf using e
  obtain ⟨b, hb, hq⟩ := h (hs.toFinset.attach.image fun b : {b // b ∈ hs.toFinset} => f b.1 (hs.mem_toFinset.1 b.2))
  exact hf b hb (hq _ (Finset.mem_image.2 ⟨⟨b, hs.mem_toFinset.2 hb⟩, Finset.mem_attach _ _, rfl⟩))
theorem fx_ne_bot_of_iso {H : Type} [Group H] {ρ ρ' : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') {J : Subgroup H} (f : fx ρ J ≠ ⊥) : fx ρ' J ≠ ⊥ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨y, hy, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot f
  exact (Submodule.ne_bot_iff _).2 ⟨e y, mem_fx_iff₂.2 fun k hk => by rw [← he, mem_fx_iff₂.1 hy k hk], by simpa using y0⟩
theorem fixes_iff {H : Type} [Group H] {ρ : Rp H} {J : Subgroup H} : AutomorphicRepresentationsGL.Fixes ρ J ↔ fx ρ J ≠ ⊥ :=
  ⟨fun ⟨y, a, b⟩ => (Submodule.ne_bot_iff _).2 ⟨y, mem_fx_iff₂.2 b, a⟩, fun h =>
    let ⟨y, a, b⟩ := (Submodule.ne_bot_iff _).1 h; ⟨y, b, mem_fx_iff₂.1 a⟩⟩
theorem fixedVectors_ne_bot_mono {H : Type} [Group H] {ρ : Rp H} {J J' : Subgroup H} (h : J ≤ J') (f : fx ρ J' ≠ ⊥) : fx ρ J ≠ ⊥ :=
  let ⟨y, a, b⟩ := fixes_iff.2 f; fixes_iff.1 ⟨y, a, fun k hk => b k (h hk)⟩
end abs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
section uniq
variable (Z) {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {N : Submodule ℂ M.Y} (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N)
include Z hM hN
theorem g_ex {w : Pl E} (hw : cP w ≠ w) : ∃ ρ, IsSplitLocalComponent₂ M N w ρ :=
  let ⟨ρ, h, _⟩ := (LocA.occ M N hN (LocB.localSplitting_unitary_split Z hw) hM).1; ⟨ρ, (LocB.localComponent_unitary_iff_occurs Z M N hw ρ).2 h⟩
theorem localComponent_unitary_unique {w : Pl E} (hw : cP w ≠ w) {ρ ρ'} (a : IsSplitLocalComponent₂ M N w ρ) (b : IsSplitLocalComponent₂ M N w ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' :=
  (LocA.occ M N hN (LocB.localSplitting_unitary_split Z hw) hM).2 _ _ ((LocB.localComponent_unitary_iff_occurs Z M N hw _).1 a) ((LocB.localComponent_unitary_iff_occurs Z M N hw _).1 b)
theorem i_ex {v : V E} (hv : ¬ Split v) : ∃ σ, IsInertLocalComponent Z M N hv σ ∧ SymplecticTransfer.Admis σ.π :=
  let ⟨ρ, h, h'⟩ := (LocA.occ M N hN (LocC.localSplitting_unitary_inert Z hv) hM).1; ⟨ρ, (LocC.localComponent_inert_iff_occurs Z hv M N ρ).2 h, h'⟩
theorem localComponent_inert_unique {v : V E} (hv : ¬ Split v) {ρ ρ'} (a : IsInertLocalComponent Z M N hv ρ) (b : IsInertLocalComponent Z M N hv ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' :=
  (LocA.occ M N hN (LocC.localSplitting_unitary_inert Z hv) hM).2 _ _ ((LocC.localComponent_inert_iff_occurs Z hv M N _).1 a) ((LocC.localComponent_inert_iff_occurs Z hv M N _).1 b)
theorem sph_ae : ∀ᶠ w in cofinite, (cP w ≠ w → ∀ ρ, IsSplitLocalComponent₂ M N w ρ → fx ρ (Z.K w) ≠ ⊥) ∧
    ∀ (v : V E) (hv : ¬ Split v), w ∈ v.1 → ∀ σ, IsInertLocalComponent Z M N hv σ → fx σ (UnitaryLevelPullback (IntegralLevelSubgroup n v)) ≠ ⊥ := by
  obtain ⟨y, hy, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN.1
  obtain ⟨X, hX, hx⟩ := (mem_nhds_subtype _ _ _).1 ((hM.1 y).mem_nhds (show (1 : FiniteAdelicUnitaryGroup₃ E 𝔅) ∈ _ by simp))
  obtain ⟨S, Y, hY, hS⟩ := Z.nhd X hX
  have key : ∀ g : FiniteAdelicUnitaryGroup₃ E 𝔅, (∀ w ∈ S, prW w g.1 = 1) → (∀ w, prW w g.1 ∈ Z.K w) → M.π g y = y := fun g a b =>
    hx (hS g.1 (fun w hw => by rw [a w hw]; exact mem_of_mem_nhds (hY w)) b)
  filter_upwards [S.finite_toSet.eventually_cofinite_notMem, (S.image cP).finite_toSet.eventually_cofinite_notMem] with w a b
  refine ⟨fun hw ρ h => fixedVectors_ne_bot_of_occurs (LocB.localSplitting_unitary_split Z hw) hN hM ((LocB.localComponent_unitary_iff_occurs Z M N hw _).1 h) hy y0 fun k hk => key _
    (fun x hx => LocB.localProj_splitEmbedding_of_ne Z hw k x (fun e => a (e ▸ hx)) fun e => b ?_) fun x => ?_,
    fun v hv hw σ h => fixedVectors_ne_bot_of_occurs (LocC.localSplitting_unitary_inert Z hv) hN hM ((LocC.localComponent_inert_iff_occurs Z hv M N _).1 h) hy y0 fun k hk => key _
    (fun x hx => InertHeckeOperators.prW_iH_eq_one Z hv _ fun e => a (AdelicMatching.inert_eq hv e hw ▸ hx)) fun x => ?_⟩
  · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, by rw [e, LocB.conjPlace_conjPlace_eq_self]⟩)
  · by_cases e : x = w
    · subst e; rwa [LocB.localProj_splitEmbedding]
    by_cases e' : x = cP w
    · subst e'
      have := Z.K_star w (LocB.jG Z w hw k).1⁻¹ (by rw [map_inv, LocB.localProj_splitEmbedding]; exact inv_mem hk)
      rwa [LocB.uni_inv (LocB.jG Z w hw k).2] at this
    · rw [LocB.localProj_splitEmbedding_of_ne Z hw k x e e']; exact one_mem _
  · by_cases e : x ∈ v.1
    · rw [AdelicMatching.K_iff Z hv e, InertHeckeOperators.coe_iG_eq_iH_inG, InertHeckeOperators.prI_iH_eq_self]; exact hk
    · rw [InertHeckeOperators.coe_iG_eq_iH_inG, InertHeckeOperators.prW_iH_eq_one Z hv _ e]; exact one_mem _
end uniq
section H
variable (Z) {M : Rp (FiniteAdelicUnits₃ E 𝔅)} {N N' : Submodule ℂ M.Y} (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N)
include Z hM hN
theorem h_ex (w : Pl E) : ∃ ρ, IsUnitsLocalComponent M N w ρ :=
  let ⟨ρ, h, _⟩ := (LocA.occ M N hN (LocB.localSplitting_finiteAdelicUnits Z w) hM).1; ⟨ρ, (LocB.localComponent_units_iff_occurs Z M N w ρ).2 h⟩
theorem localComponent_units_unique {w : Pl E} {ρ ρ'} (a : IsUnitsLocalComponent M N w ρ) (b : IsUnitsLocalComponent M N w ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' :=
  (LocA.occ M N hN (LocB.localSplitting_finiteAdelicUnits Z w) hM).2 _ _ ((LocB.localComponent_units_iff_occurs Z M N w _).1 a) ((LocB.localComponent_units_iff_occurs Z M N w _).1 b)
theorem h_cl (hN' : IsIrreducibleSubrepresentation M N') (e : Cl M N = Cl M N') {w : Pl E} {ρ} (a : IsUnitsLocalComponent M N w ρ) : IsUnitsLocalComponent M N' w ρ := by
  obtain ⟨f, hf, rfl⟩ := (prj Sf.locallyProfinite_finAdelicUnits hM).of_le hN.2.1 hN' (e ▸ le_cl)
  obtain ⟨s, i, j, j0, jN, jh⟩ := a
  exact ⟨s, i, f ∘ₗ j, fun z => j0 (LinearMap.ext fun y => irr_inj hN hf hN'.1 _ (jN y) (LinearMap.congr_fun z y)),
    fun y => ⟨_, jN y, rfl⟩, fun x hx y => by simp only [LinearMap.comp_apply, jh x hx, hf x]⟩
end H
theorem Jw_le_of_Jw_conj_le {L L' : FrameLevel₂ Z} {u : Pl E} (h : L.Jw (cP u) ≤ L'.Jw (cP u)) : L.Jw u ≤ L'.Jw u := fun a ha => by
  have := L'.st _ _ (h (L.st u (Z.inc u a) (by rwa [Z.inc_self])))
  rwa [LocB.conjPlace_conjPlace_eq_self, star_star, Z.inc_self] at this
theorem Jw_le_of_Jv_le {L L' : FrameLevel₂ Z} {v : V E} (hv : ¬ Split v) {w} (hw : w ∈ v.1) (h : L.Jv v ≤ L'.Jv v) : L.Jw w ≤ L'.Jw w :=
  fun a ha => by
    have := (L'.inert v hv ⟨w, hw⟩ (Z.inc w a)).2 (h ((L.inert v hv ⟨w, hw⟩ _).1 (by rwa [Z.inc_self])))
    rwa [Z.inc_self] at this
end UnitaryBaseChange.Up
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Up
open UnitaryDescentAscent
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} {c : Finset (Pl E)} {a : EmbeddingWeights E n} {MG : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {MH : Rp (FiniteAdelicUnits₃ E 𝔅)}
  {I : Module.End ℂ MH.Y} {a₀ : ℂ} {m : ℕ} {s : Matrix (Fin m) (Fin m) ℂ} {N : Submodule ℂ MG.Y}
variable (Z c a MG MH I a₀ m s N) in
structure Ctx (A : Arc (E := E) 𝔅 (2 * n + 1)) : Prop where
  inp : LocalGlobalInputs₂
  gi : GlobalEigenspaceIntersection
  firstAscentHypothesis : GenEigenspaceDimension₂
  secondAscentHypothesis : FX
  hE : UnitaryLift.Unr E
  hn : 1 ≤ n
  ida : IdAll Z c MG MH I a₀
  hp : UnitsSideCuspidalDecomposition Z a MH I m s
  irr : IsIrreducibleSubrepresentation MG N
  sc : ScOn Z c MG N
variable (Z MG N) in
def HasLocalComponentAt (Pi : Cusp E (Fin (2 * n + 1))) (x : Pl E) : Prop := (∀ hx : x ∉ Z.SB, IsSplitLocalComponent₂ MG N x (Z.pull hx (Pi.loc x))) ∧
  (x ∈ Z.SB → ∀ ρ σ, IsSplitLocalComponent₂ MG N x ρ → IsJacquetLanglandsSupercuspidal (n := n) ρ σ → Pi.IsLoc x σ)
def HasInertSatakeParameter₂ (z : NonsplitPlace E → Fin n → ℂˣ) (Pi : Cusp E (Fin (2 * n + 1))) (v : NonsplitPlace E) : Prop :=
  ∀ α, AutomorphicRepresentationsGL.ms α = AutomorphicRepresentationsGL.ms (uEig (z v)) → AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ v.1).1) α
variable (C : Ctx Z c a MG MH I a₀ m s N A)
include C
theorem Ctx.hm : IsSmoothAdmissibleUnitarisable MG ∧ IsSmoothAdmissibleUnitarisable MH := by
  obtain ⟨W, hW⟩ := LocT.half_sup c fun w hw => ⟨(C.ida.1 w hw).1, (C.ida.1 w hw).2.1⟩
  obtain ⟨u, -⟩ := (LocT.W_inf W).nonempty
  exact ⟨(C.ida.2 W u hW).hG, (C.ida.2 W u hW).hH⟩
theorem Ctx.lc {x : Pl E} (hx : cP x ≠ x) {ρ} {N'} (hN' : IsIrreducibleSubrepresentation MH N') (g : IsSplitLocalComponent₂ MG N x ρ) (h : IsUnitsLocalComponent MH N' x ρ) {Pi}
    (r : HasCuspFormFiniteComponents Z MH N' Pi) : HasLocalComponentAt Z MG N Pi x :=
  ⟨fun hw => (harmonicCochain_statement_holds E n 𝔅 Z).1 _ _ _ _ _ g (localComponent_units_unique Z C.hm.2 hN' h (r.1 x hw)), fun hw ρ' σ g' j =>
    r.2 x hw ρ σ h ((harmonicCochain_statement_holds E n 𝔅 Z).2.2.2.1 _ _ _ _ j (localComponent_unitary_unique Z C.hm.1 C.irr hx g' g))⟩
theorem Ctx.step {W : UnitaryTraceComparison.Half E} (cW : (c : Set (Pl E)) ⊆ W.W) {u : Pl E} (uW : u ∈ W.W) (hu : u ∉ Z.SB) (L : FrameLevel₂ Z)
    (Lu : L.Jw u = (AutomorphicRepresentationsGL.Iw u _).comap (Z.gl hu)) {T : Finset (NonsplitPlace E)} (hT : LvT L T) (z : NonsplitPlace E → Fin n → ℂˣ)
    (hz : ∀ v ∈ T, Neg (z v)) {Λ : Set (FiniteAdelicUnits₃ E 𝔅)} {χ : FiniteAdelicUnits₃ E 𝔅 → ℂ} (sg : Sg L Λ)
    (hχ : ∀ x ∈ Λ, χ x ≠ 0 ∧ χ (star x)⁻¹ = χ x ∧ ∀ y ∈ Λ, χ (x * y) = χ x * χ y) (ne : N ⊓ gen MG L.U Λ nF χ ≠ ⊥)
    (imp : ∀ N', IsIrreducibleSubrepresentation MH N' → N' ⊓ gen MH L.J Λ id χ ≠ ⊥ → N' ⊓ gen MH L.J (ΛT Z T) id (χT Z T z) ≠ ⊥)
    (S : Finset (Pl E)) (uS : u ∉ S) (cS : c ⊆ S) (SW : ∀ w ∈ S, w ∈ W.W)
    (ty : Z.SB = ∅ ∨ ∃ w ∈ Z.SB, w ∈ S ∧ ∃ ρ σ, IsSplitLocalComponent₂ MG N w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ) :
    ∃ N' Pi, IsIrreducibleSubrepresentation MH N' ∧ N' ⊓ gen MH L.J Λ id χ ≠ ⊥ ∧ Coh a Pi ∧ HasCuspFormFiniteComponents Z MH N' Pi ∧
      (∀ w ∈ S, HasLocalComponentAt Z MG N Pi w ∧ HasLocalComponentAt Z MG N Pi (cP w)) ∧ ∀ v ∈ T, HasInertSatakeParameter₂ z Pi v := by
  obtain ⟨soft, am, lm, mult, kg, stringCondition_of_inertHeckeMultiplicativity, jq, trace_identity_on_genEigenspaces, upf, smoi, glob, -⟩ := C.inp
  have sp : ∀ w ∈ S, cP w ≠ w := fun w hw => (W.spec w).2 (.inl (SW w hw))
  have : ∀ w : Pl E, ∃ ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ, cP w ≠ w → IsSplitLocalComponent₂ MG N w ρ := fun w => by
    by_cases h : cP w = w
    · exact ⟨⟨MG.Y, 1⟩, fun e => (e h).elim⟩
    · exact (g_ex Z C.hm.1 C.irr h).imp fun _ a _ => a
  choose ρ hρ using this
  obtain ⟨N', hN', g, lh, k, hk, k0⟩ := upf soft am lm mult trace_identity_on_genEigenspaces E n 𝔅 A Z C.hE C.hn C.hn W u c MG MH I a₀
    (C.ida.2 W u cW) uW hu L Λ χ sg hχ Lu N C.irr ne S ρ uS cS (fun w hw => ⟨SW w hw, hρ w (sp w hw)⟩) fun w hw => by
      obtain ⟨h, σ, s1, s2⟩ := C.sc w hw
      exact ⟨h, σ, s1, localComponent_unitary_unique Z C.hm.1 C.irr (sp w (cS hw)) (hρ w (sp w (cS hw))) s2⟩
  obtain ⟨Pi, co, r⟩ := C.hp.up N' hN' ⟨k, hk, k0⟩ (ty.imp id fun ⟨w, h1, h2, ρ', σ, g', j⟩ => ⟨w, h1, ρ w, σ, lh w h2,
    (harmonicCochain_statement_holds E n 𝔅 Z).2.2.2.1 _ _ _ _ j (localComponent_unitary_unique Z C.hm.1 C.irr (sp w h2) g' (hρ w (sp w h2)))⟩)
  refine ⟨N', Pi, hN', g, co, r, fun w hw => ⟨C.lc (sp w hw) hN' (hρ w (sp w hw)) (lh w hw) r, C.lc ?_ hN'
    (LocT.localComponent_unitary_conjPlace Z MG N (sp w hw) rfl _ (hρ w (sp w hw))) (LocT.localComponent_units_conjPlace Z MH N' hN' k hk k0 (sp w hw) rfl _ (lh w hw)) r⟩,
    fun v hv => ?_⟩
  · rw [LocB.conjPlace_conjPlace_eq_self]; exact (sp w hw).symm
  · obtain ⟨g1, g2, g3, -⟩ := glob E _ Pi (chosenPlaceAbove₂ v.1).1 (Nat.succ_pos _)
    exact (((stringCondition_of_inertHeckeMultiplicativity E n v.1 C.hE v.2 C.hn _ g1 _ (hz v hv)).1 ⟨_, g3.1, g3.2, g2⟩
      ((C.secondAscentHypothesis soft lm mult E n 𝔅 A Z W L T z C.hE C.hn hT).2.2.2.2.2.2 MH N' C.hm.2 hN' (imp N' hN' g) v hv _ (r.1 _ _)))).2
theorem Ctx.finite_cohomological_of_level₂ (L : FrameLevel₂ Z) : {Pi | Coh a Pi ∧ ∃ N', IsIrreducibleSubrepresentation MH N' ∧ N' ⊓ UnitaryBaseChange.fx MH L.J ≠ ⊥ ∧ HasCuspFormFiniteComponents Z MH N' Pi}.Finite := by
  obtain ⟨soft, am, lm, mult, kg, stringCondition_of_inertHeckeMultiplicativity, jq, trace_identity_on_genEigenspaces, upf, smoi, glob, -⟩ := C.inp
  have o : IsOpen (L.J : Set (FiniteAdelicUnits₃ E 𝔅)) := by
    convert (Z.lev L.Jw L.op L.ae).1 using 1
    ext x; simp [FrameLevel₂.J, Subgroup.mem_iInf, Subgroup.mem_comap]
  have := finiteDimensional_fx_of_admissible C.hm.2.2.1 o
  refine (((ss Sf.locallyProfinite_finAdelicUnits C.hm.2).fin (UnitaryBaseChange.fx MH L.J)).biUnion
    (t := fun d => {Pi | Coh a Pi ∧ ∃ N', IsIrreducibleSubrepresentation MH N' ∧ d = Cl MH N' ∧ HasCuspFormFiniteComponents Z MH N' Pi}) fun d _ => ?_).subset ?_
  · refine Set.Subsingleton.finite ?_
    rintro P ⟨c1, N1, i1, e1, r1⟩ P' ⟨c2, N2, i2, e2, r2⟩
    refine UQ.strong_multiplicity_one₂ smoi (Nat.succ_pos _) c1.1 c2.1 ?_
    filter_upwards [Z.SB.finite_toSet.eventually_cofinite_notMem] with w hw
    exact .inl (((harmonicCochain_statement_holds E n 𝔅 Z).2.2.2.2.1 w hw _ _).1
      (localComponent_units_unique Z C.hm.2 i2 (h_cl Z C.hm.2 i1 i2 (e1.symm.trans e2) (r1.1 w hw)) (r2.1 w hw)))
  · rintro P ⟨c1, N1, i1, e1, r1⟩
    exact Set.mem_biUnion (x := Cl MH N1) ⟨N1, i1, e1, rfl⟩ ⟨c1, N1, i1, rfl, r1⟩
end UnitaryBaseChange.Up
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Up
open UnitaryDescentAscent
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} {c : Finset (Pl E)} {a : EmbeddingWeights E n} {MG : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {MH : Rp (FiniteAdelicUnits₃ E 𝔅)}
  {I : Module.End ℂ MH.Y} {a₀ : ℂ} {m : ℕ} {s : Matrix (Fin m) (Fin m) ℂ} {N : Submodule ℂ MG.Y}
theorem gen_le {G : Type} [Group G] (ρ : Rp G) (J : Subgroup G) {X : Type} (Λ : Set X) (t : X → G) (χ : X → ℂ) :
    gen ρ J Λ t χ ≤ UnitaryBaseChange.fx ρ J := Submodule.span_le.2 fun _ h => h.1
variable (C : Ctx Z c a MG MH I a₀ m s N A)
include C
theorem Ctx.lev {u : Pl E} (hu : u ∉ Z.SB) (su : ∀ ρ, IsSplitLocalComponent₂ MG N u ρ → UnitaryBaseChange.fx ρ (Z.K u) ≠ ⊥) (w : Pl E) :
    ∃ J : Subgroup (LocalisedAlgebra 𝔅 w)ˣ, (IsOpen (J : Set (LocalisedAlgebra 𝔅 w)ˣ) ∧ J ≤ Z.K w) ∧ (cP w ≠ w → ∃ ρ, IsSplitLocalComponent₂ MG N w ρ ∧ UnitaryBaseChange.fx ρ J ≠ ⊥) ∧
      ((∀ ρ, IsSplitLocalComponent₂ MG N w ρ → UnitaryBaseChange.fx ρ (Z.K w) ≠ ⊥) → w ≠ u → J = Z.K w) ∧
      ∀ hw : w ∉ Z.SB, w = u → J = (AutomorphicRepresentationsGL.Iw w _).comap (Z.gl hw) := by
  by_cases e : w = u
  · subst e
    have le : (AutomorphicRepresentationsGL.Iw w _).comap (Z.gl hu) ≤ Z.K w := fun x hx => (Z.K_spl w hu x).2 (SimpleTraceFormula.Iw.I_le hx)
    exact ⟨_, ⟨SimpleTraceFormula.Iw.I_open.preimage (Continuous.units_map _ (LocC.psi_cont Z w hu)), le⟩,
      fun h => (g_ex Z C.hm.1 C.irr h).imp fun ρ g => ⟨g, fixedVectors_ne_bot_mono le (su ρ g)⟩, fun _ h => (h rfl).elim, fun _ _ => rfl⟩
  by_cases f : ∀ ρ, IsSplitLocalComponent₂ MG N w ρ → UnitaryBaseChange.fx ρ (Z.K w) ≠ ⊥
  · exact ⟨_, ⟨Z.K_open w, le_rfl⟩, fun h => (g_ex Z C.hm.1 C.irr h).imp fun ρ g => ⟨g, f ρ g⟩, fun _ _ => rfl,
      fun _ h => (e h).elim⟩
  obtain ⟨ρ, g⟩ : ∃ ρ, IsSplitLocalComponent₂ MG N w ρ := by by_contra! x; exact f fun ρ g => (x ρ g).elim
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
theorem Ctx.ascent_step {W : UnitaryTraceComparison.Half E} (cW : (c : Set (Pl E)) ⊆ W.W) {u : Pl E} (uW : u ∈ W.W) (hu : u ∉ Z.SB) (uc : u ∉ c)
    (su : ∀ ρ, IsSplitLocalComponent₂ MG N u ρ → UnitaryBaseChange.fx ρ (Z.K u) ≠ ⊥)
    (ty : Z.SB = ∅ ∨ ∃ w ∈ Z.SB, w ∈ W.W ∧ ∃ ρ σ, IsSplitLocalComponent₂ MG N w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ)
    (σ : ∀ v : NonsplitPlace E, Rp (LocalOddUnitary n v.1)) (hσ : ∀ v, IsInertLocalComponent Z MG N v.2 (σ v)) (B : ∀ v : V E, Subgroup (LocalInvolutionMatrixUnits n v))
    (hB : ∀ v : NonsplitPlace E, Kind (B v.1) 1 ∧ UnitaryBaseChange.fx (σ v) (UnitaryLevelPullback (B v.1)) ≠ ⊥) (aB : ∀ᶠ w in cofinite, cP w = w → B (orb w) = IntegralLevelSubgroup n _)
    (𝒮 : Set (NonsplitPlace E)) (z : NonsplitPlace E → Fin n → ℂˣ) (hS : ∀ v ∈ 𝒮, B v.1 = IntegralLevelSubgroup n v.1 ∧ Neg (z v) ∧
      Module.finrank ℂ (gen (σ v) (UnitaryLevelPullback (IwH n v.1)) (ΛI n v.1) nG (chT (uEig (z v)))) ≠ 0)
    (R : Cusp E (Fin (2 * n + 1)) → Prop)
    (prov : ∀ (L : FrameLevel₂ Z) (T : Finset (NonsplitPlace E)), LvT L T → (∀ v ∈ T, v ∈ 𝒮) → (∀ v : NonsplitPlace E, v ∉ T → L.Jv v.1 = B v.1) →
      N ⊓ gen MG L.U (ΛT Z T) nF (χT Z T z) ≠ ⊥ → ∃ (Λ : Set (FiniteAdelicUnits₃ E 𝔅)) (χ : FiniteAdelicUnits₃ E 𝔅 → ℂ), Sg L Λ ∧
      (∀ x ∈ Λ, χ x ≠ 0 ∧ χ (star x)⁻¹ = χ x ∧ ∀ y ∈ Λ, χ (x * y) = χ x * χ y) ∧ N ⊓ gen MG L.U Λ nF χ ≠ ⊥ ∧
      ∀ N', IsIrreducibleSubrepresentation MH N' → N' ⊓ gen MH L.J Λ id χ ≠ ⊥ →
        N' ⊓ gen MH L.J (ΛT Z T) id (χT Z T z) ≠ ⊥ ∧ ∀ Pi, HasCuspFormFiniteComponents Z MH N' Pi → R Pi) :
    ∃ Pi, Coh a Pi ∧ R Pi ∧ (∀ w ∈ W.W, w ≠ u → HasLocalComponentAt Z MG N Pi w ∧ HasLocalComponentAt Z MG N Pi (cP w)) ∧ ∀ v ∈ 𝒮, HasInertSatakeParameter₂ z Pi v := by
  obtain ⟨soft, am, lm, mult, -⟩ := C.inp
  choose J J1 J2 J3 J4 using C.lev hu su
  have sp : ∀ w ∈ W.W, cP w ≠ w := fun w hw => (W.spec w).2 (.inl hw)
  have aJ : ∀ᶠ w in cofinite, w ∈ W.W → J w = Z.K w := by
    filter_upwards [sph_ae Z C.hm.1 C.irr, eventually_cofinite_ne u] with w h e hw using J3 w (h.1 (sp w hw)) e
  obtain ⟨L₀, l1, l2⟩ := exists_level_of_local lm C.hE C.hn W J (fun w _ => J1 w) aJ B (fun v hv => ⟨1, (hB ⟨v, hv⟩).1⟩) aB
  have t0 : LvT L₀ ∅ := fun v => by rw [if_neg (Finset.notMem_empty v), l2]; exact (hB v).1
  refine (pigeon ((C.finite_cohomological_of_level₂ L₀).subset (Set.sep_subset _ R)) (ι := NonsplitPlace E ⊕ Pl E)
    (fun i Pi => i.elim (fun v => v ∈ 𝒮 → HasInertSatakeParameter₂ z Pi v) fun w => w ∈ W.W → w ≠ u → HasLocalComponentAt Z MG N Pi w ∧ HasLocalComponentAt Z MG N Pi (cP w)) ?_).elim
    fun Pi ⟨h1, h2⟩ => ⟨Pi, h1.1.1, h1.2, fun w => h2 (.inr w), fun v => h2 (.inl v)⟩
  intro F
  let T := F.toLeft.filter (· ∈ 𝒮)
  have TS : ∀ v ∈ T, v ∈ 𝒮 := fun v hv => (Finset.mem_filter.1 hv).2
  let B' : ∀ v : V E, Subgroup (LocalInvolutionMatrixUnits n v) := fun v => if ∃ hv, (⟨v, hv⟩ : NonsplitPlace E) ∈ T then IwH n v else B v
  have b1 : ∀ v ∈ T, B' v.1 = IwH n v.1 := fun v hv => if_pos ⟨v.2, hv⟩
  have b2 : ∀ v : NonsplitPlace E, v ∉ T → B' v.1 = B v.1 := fun v hv => if_neg fun ⟨_, h⟩ => hv h
  obtain ⟨L, m1, m2⟩ := exists_level_of_local lm C.hE C.hn W J (fun w _ => J1 w) aJ B' (fun v hv => by
    by_cases h : (⟨v, hv⟩ : NonsplitPlace E) ∈ T
    · rw [show B' v = IwH n v from b1 _ h]
      exact ⟨_, UnitaryIwahoriSubgroup.diagonalTorus_mem_of_strictAnti hv (f := fun i => -(i : ℕ)) fun a b l => by
        have := Fin.lt_def.1 l; beta_reduce; omega⟩
    · exact ⟨1, (b2 _ h).symm ▸ (hB ⟨v, hv⟩).1⟩) (by
    filter_upwards [aB, (T.image fun v => (chosenPlaceAbove₂ v.1).1).finite_toSet.eventually_cofinite_notMem] with w h e hw
    refine (b2 ⟨_, AdelicMatching.orb_inert hw⟩ fun x => e ?_).trans (h hw)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, x, AdelicMatching.inert_eq (AdelicMatching.orb_inert hw) (chosenPlaceAbove₂ _).2 (AdelicMatching.mem_orb w)⟩))
  have hT : LvT L T := fun v => by
    rw [m2]; split_ifs with h
    exacts [b1 v h, (b2 v h).symm ▸ (hB v).1]
  have fT := C.secondAscentHypothesis soft lm mult E n 𝔅 A Z W L T z C.hE C.hn hT
  have n1 : N ⊓ UnitaryBaseChange.fx MG L.U ≠ ⊥ := fT.1 MG N C.hm.1 C.irr (fun w hw => (m1 w hw).symm ▸ J2 w (sp w hw)) fun v hv =>
    ⟨σ ⟨v, hv⟩, hσ ⟨v, hv⟩, fixedVectors_ne_bot_mono (Subgroup.comap_mono (by
      rw [m2]
      by_cases h : (⟨v, hv⟩ : NonsplitPlace E) ∈ T
      · exact ((b1 _ h).le.trans (JK_le_KH _)).trans (hS _ (TS _ h)).1.ge
      · exact (b2 _ h).le)) (hB ⟨v, hv⟩).2⟩
  obtain ⟨k, k1, k2⟩ := C.firstAscentHypothesis C.gi soft lm mult E n 𝔅 A Z W L T z C.hE C.hn hT MG N C.hm.1 C.irr n1 ∅ (fun _ => ⟨MG.Y, 1⟩) σ
    (by simp) fun v _ => hσ v
  obtain ⟨Λ, χ, sg, hχ, ne, imp⟩ := prov L T hT TS (fun v hv => m2 ▸ b2 v hv) fun e => by
    rw [e, finrank_bot, Finset.prod_empty, mul_one] at k2
    exact mul_ne_zero (by omega) (Finset.prod_ne_zero_iff.2 fun v hv => (hS v (TS v hv)).2.2) k2.symm
  obtain ⟨N', Pi, i, g, co, r, s1, s2⟩ := C.step cW uW hu L ((m1 u uW).trans (J4 u hu rfl)) hT z
    (fun v hv => (hS v (TS v hv)).2.1) sg hχ ne (fun N' a b => (imp N' a b).1)
    ((F.toRight ∪ c ∪ Z.SB).filter fun w => w ∈ W.W ∧ w ≠ u) (by simp)
    (fun w hw => Finset.mem_filter.2 ⟨by simp [hw], cW hw, fun e => uc (e ▸ hw)⟩) (fun w hw => (Finset.mem_filter.1 hw).2.1)
    (ty.imp id fun ⟨w, h1, h2, h3⟩ => ⟨w, h1, Finset.mem_filter.2 ⟨by simp [h1], h2, fun e => hu (e ▸ h1)⟩, h3⟩)
  refine ⟨Pi, ⟨⟨co, N', i, ?_, r⟩, (imp N' i g).2 Pi r⟩, ?_⟩
  · refine (C.secondAscentHypothesis soft lm mult E n 𝔅 A Z W L₀ ∅ z C.hE C.hn t0).2.2.1 MH N' C.hm.2 i fun w => ?_
    by_cases h : ∃ v ∈ T, w ∈ v.1.1
    · obtain ⟨v, hv, hw⟩ := h
      obtain rfl : w = (chosenPlaceAbove₂ v.1).1 := AdelicMatching.inert_eq v.2 hw (chosenPlaceAbove₂ _).2
      obtain ⟨y, y0, hy⟩ := (s2 v hv _ rfl).1
      exact ⟨_, r.1 _ (Z.nS v.2 _ hw), fixes_iff.1 ⟨y, y0, fun k hk => hy _ ((Z.K_spl _ _ k).1 ((L₀.op _).2 hk))⟩⟩
    obtain ⟨ρ, hρ⟩ := h_ex Z C.hm.2 i w
    refine ⟨ρ, hρ, fixedVectors_ne_bot_mono ?_ (fT.2.2.2.1 MH N' C.hm.2 i (ne_bot_of_le_ne_bot g (inf_le_inf_left _ (gen_le _ _ _ _ _))) w ρ hρ)⟩
    by_cases e : cP w = w
    · refine Jw_le_of_Jv_le (AdelicMatching.orb_inert e) (AdelicMatching.mem_orb w) ?_
      rw [l2, m2]
      exact (b2 ⟨_, AdelicMatching.orb_inert e⟩ fun x => h ⟨_, x, AdelicMatching.mem_orb w⟩).ge
    rcases (W.spec w).1 e with x | x
    · rw [l1 w x, m1 w x]
    · exact Jw_le_of_Jw_conj_le (by rw [l1 _ x, m1 _ x])
  · rintro (v | w) hi
    · exact fun h => s2 v (Finset.mem_filter.2 ⟨Finset.mem_toLeft.2 hi, h⟩)
    · exact fun h h' => s1 w (Finset.mem_filter.2 ⟨by simp [hi], h, h'⟩)
end UnitaryBaseChange.Up
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Up
open UnitaryDescentAscent
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} {c : Finset (Pl E)} {a : EmbeddingWeights E n} {MG : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {MH : Rp (FiniteAdelicUnits₃ E 𝔅)}
  {I : Module.End ℂ MH.Y} {a₀ : ℂ} {m : ℕ} {s : Matrix (Fin m) (Fin m) ℂ} {N : Submodule ℂ MG.Y}
theorem admissible_of_iso {H : Type} [Group H] [TopologicalSpace H] {ρ ρ' : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ) (s : SymplecticTransfer.Smooth ρ'.π)
    (a : SymplecticTransfer.Admis ρ.π) : SymplecticTransfer.Admis ρ'.π := ⟨s, fun J hJ => by
  obtain ⟨e, he⟩ := h
  obtain ⟨X, f, hX⟩ := a.2 J hJ
  exact ⟨X.map e.symm.toLinearMap, inferInstance, fun ξ hξ => ⟨e ξ, hX _ fun j hj => by rw [← he, hξ j hj], by simp⟩⟩⟩
theorem mz_ne_zero (z : Fin n → ℂˣ) : mz z ≠ 0 :=
  Nat.card_ne_zero.2 ⟨⟨⟨1, fun _ => rfl, rfl⟩⟩, inferInstance⟩
theorem lc_all {W : UnitaryTraceComparison.Half E} {u : Pl E} {Pi : Cusp E (Fin (2 * n + 1))}
    (h : ∀ w ∈ W.W, w ≠ u → HasLocalComponentAt Z MG N Pi w ∧ HasLocalComponentAt Z MG N Pi (cP w)) (w : Pl E) (hw : cP w ≠ w) (a : w ≠ u) (b : w ≠ cP u) :
    HasLocalComponentAt Z MG N Pi w := by
  rcases (W.spec w).1 hw with x | x
  · exact (h w x a).1
  · have := (h _ x fun e => b (by rw [← e, LocB.conjPlace_conjPlace_eq_self])).2
    rwa [LocB.conjPlace_conjPlace_eq_self] at this
variable (C : Ctx Z c a MG MH I a₀ m s N A)
include C
theorem Ctx.cmp {W : UnitaryTraceComparison.Half E} {u u' : Pl E} {Pi Pi' : Cusp E (Fin (2 * n + 1))} (co : Coh a Pi) (co' : Coh a Pi')
    (h : ∀ w ∈ W.W, w ≠ u → HasLocalComponentAt Z MG N Pi w ∧ HasLocalComponentAt Z MG N Pi (cP w))
    (h' : ∀ w ∈ W.W, w ≠ u' → HasLocalComponentAt Z MG N Pi' w ∧ HasLocalComponentAt Z MG N Pi' (cP w)) {z : NonsplitPlace E → Fin n → ℂˣ}
    (k : ∀ᶠ w in cofinite, ∀ e : cP w = w, HasInertSatakeParameter₂ z Pi ⟨orb w, AdelicMatching.orb_inert e⟩ ∧ HasInertSatakeParameter₂ z Pi' ⟨orb w, AdelicMatching.orb_inert e⟩) : Pi = Pi' := by
  obtain ⟨soft, am, lm, mult, kg, stringCondition_of_inertHeckeMultiplicativity, jq, trace_identity_on_genEigenspaces, upf, smoi, glob, -⟩ := C.inp
  refine UQ.strong_multiplicity_one₂ smoi (Nat.succ_pos _) co.1 co'.1 ?_
  filter_upwards [k, Z.SB.finite_toSet.eventually_cofinite_notMem, eventually_cofinite_ne u, eventually_cofinite_ne (cP u),
    eventually_cofinite_ne u', eventually_cofinite_ne (cP u')] with w k hw a1 a2 a3 a4
  by_cases e : cP w = w
  · have p : (chosenPlaceAbove₂ (orb w)).1 = w := AdelicMatching.inert_eq (AdelicMatching.orb_inert e) (chosenPlaceAbove₂ _).2 (AdelicMatching.mem_orb w)
    have x : ∃ α, AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ (orb w)).1) α ∧ AutomorphicRepresentationsGL.HeckeM (Pi'.loc (chosenPlaceAbove₂ (orb w)).1) α :=
      ⟨_, (k e).1 _ rfl, (k e).2 _ rfl⟩
    rw [p] at x
    exact .inr x
  · exact .inl (((harmonicCochain_statement_holds E n 𝔅 Z).2.2.2.2.1 w hw _ _).1
      (localComponent_unitary_unique Z C.hm.1 C.irr e ((lc_all h w e a1 a2).1 hw) ((lc_all h' w e a3 a4).1 hw)))
theorem Ctx.up (smallLevelFixedVectors_holds : SmallLevelFixedVectors) (inertCongruenceLevelEigenspace_holds : InertCongruenceLevelEigenspace) (ty1 : IsSplitOrLocallySupercuspidal Z MG N) : ∃ Pi, IsBaseChangeOfConstituent Z a MG N Pi := by
  obtain ⟨soft, am, lm, mult, kg, stringCondition_of_inertHeckeMultiplicativity, jq, trace_identity_on_genEigenspaces, upf, smoi, glob, -⟩ := C.inp
  obtain ⟨W, cW, ty⟩ : ∃ W : UnitaryTraceComparison.Half E, (c : Set (Pl E)) ⊆ W.W ∧
      (Z.SB = ∅ ∨ ∃ w ∈ Z.SB, w ∈ W.W ∧ ∃ ρ σ, IsSplitLocalComponent₂ MG N w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ) := by
    rcases ty1 with h | ⟨w, h, h'⟩
    · exact (LocT.half_sup c fun w hw => ⟨(C.ida.1 w hw).1, (C.ida.1 w hw).2.1⟩).imp fun W a => ⟨a, .inl h⟩
    · obtain ⟨W, hW⟩ := LocT.half_sup (insert w c) fun x hx => by
        rw [Finset.mem_insert, not_or]
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨(Z.Conj_ne_and_conj_mem x h).1, (Z.Conj_ne_and_conj_mem x h).1, fun e => (C.ida.1 _ e).2.2 (Z.Conj_ne_and_conj_mem x h).2⟩
        · refine ⟨(C.ida.1 x hx).1, fun e => (C.ida.1 x hx).2.2 ?_, (C.ida.1 x hx).2.1⟩
          have := (Z.Conj_ne_and_conj_mem w h).2
          rwa [← e, LocB.conjPlace_conjPlace_eq_self] at this
      exact ⟨W, fun x hx => hW (by simp [Finset.mem_coe.1 hx]), .inr ⟨w, h, hW (by simp), h'⟩⟩
  have ae := sph_ae Z C.hm.1 C.irr
  have good : ∀ x, ∃ u ∈ W.W, u ≠ x ∧ u ∉ Z.SB ∧ u ∉ c ∧ ∀ ρ, IsSplitLocalComponent₂ MG N u ρ → UnitaryBaseChange.fx ρ (Z.K u) ≠ ⊥ := fun x => by
    obtain ⟨u, a, b, d, e, f⟩ := ((LocT.W_inf W).frequently_cofinite.and_eventually ((eventually_cofinite_ne x).and
      (Z.SB.finite_toSet.eventually_cofinite_notMem.and (c.finite_toSet.eventually_cofinite_notMem.and ae)))).exists
    exact ⟨u, a, b, d, e, f.1 ((W.spec u).2 (.inl a))⟩
  choose σ hσ aσ using fun v : NonsplitPlace E => i_ex Z C.hm.1 C.irr v.2
  have uk : ∀ v : NonsplitPlace E, UnitaryLevelPullback (IntegralLevelSubgroup n v.1) = UnitaryLift.OddUnitaryIntegralPoints n v.1 := fun v => (mult E n v.1 C.hE v.2 C.hn).2.2.2.2.1
  have : ∀ v : NonsplitPlace E, ∃ z, AutomorphicRepresentationsGL.Fixes (σ v) (UnitaryLift.OddUnitaryIntegralPoints n v.1) → Neg z ∧ AutomorphicComparison.IsSubquotientRep (Submodule.span ℂ (UnitaryLift.unramifiedPrincipalSeriesInert v.1 z)) (σ v) ∧
      Module.finrank ℂ (gen (σ v) (UnitaryLevelPullback (IwH n v.1)) (ΛI n v.1) nG (chT (uEig z))) ≠ 0 := fun v => by
    by_cases h : AutomorphicRepresentationsGL.Fixes (σ v) (UnitaryLift.OddUnitaryIntegralPoints n v.1)
    · obtain ⟨-, z, z1, z2, z3, -⟩ := (kg E n v.1 C.hE v.2 C.hn (σ v) (hσ v).1 (hσ v).2.1 (aσ v)).1 h
      exact ⟨z, fun _ => ⟨z1, z2, z3 ▸ mz_ne_zero z⟩⟩
    · exact ⟨1, fun e => (h e).elim⟩
  choose z hz using this
  have : ∀ v : V E, ∃ B, ∀ hv, (Kind B 1 ∧ UnitaryBaseChange.fx (σ ⟨v, hv⟩) (UnitaryLevelPullback B) ≠ ⊥) ∧ (AutomorphicRepresentationsGL.Fixes (σ ⟨v, hv⟩) (UnitaryLift.OddUnitaryIntegralPoints n v) → B = IntegralLevelSubgroup n v) := by
    intro v
    by_cases hv : Split v
    · exact ⟨⊥, fun h => (h hv).elim⟩
    by_cases h : AutomorphicRepresentationsGL.Fixes (σ ⟨v, hv⟩) (UnitaryLift.OddUnitaryIntegralPoints n v)
    · exact ⟨IntegralLevelSubgroup n v, fun _ => ⟨⟨.inl ⟨rfl, rfl⟩, (uk ⟨v, hv⟩).symm ▸ fixes_iff.1 h⟩, fun _ => rfl⟩⟩
    · have := (hσ ⟨v, hv⟩).2.1.1
      obtain ⟨ξ, ξ0⟩ := exists_ne (0 : (σ ⟨v, hv⟩).Y)
      obtain ⟨k1, k2⟩ := smallLevelFixedVectors_holds E n v C.hE hv C.hn
      obtain ⟨j, j1, j2⟩ := k2 _ (hσ ⟨v, hv⟩).1 ξ
      exact ⟨PrincipalLevelSubgroup n v j, fun _ => ⟨⟨k1 j j1, (Submodule.ne_bot_iff _).2 ⟨ξ, j2, ξ0⟩⟩, fun e => (h e).elim⟩⟩
  choose B hB using this
  have aS : ∀ᶠ w in cofinite, ∀ e : cP w = w, AutomorphicRepresentationsGL.Fixes (σ ⟨orb w, AdelicMatching.orb_inert e⟩) (UnitaryLift.OddUnitaryIntegralPoints n (orb w)) :=
    ae.mono fun w h e => fixes_iff.2 (uk ⟨_, AdelicMatching.orb_inert e⟩ ▸ h.2 _ (AdelicMatching.orb_inert e) (AdelicMatching.mem_orb w) _ (hσ ⟨_, AdelicMatching.orb_inert e⟩))
  have run : ∀ x, ∃ u ∈ W.W, u ≠ x ∧ ∃ Pi, AgreesAwayFromConjugatePair Z a MG N u Pi ∧
      (∀ w ∈ W.W, w ≠ u → HasLocalComponentAt Z MG N Pi w ∧ HasLocalComponentAt Z MG N Pi (cP w)) ∧ ∀ v : NonsplitPlace E, AutomorphicRepresentationsGL.Fixes (σ v) (UnitaryLift.OddUnitaryIntegralPoints n v.1) → HasInertSatakeParameter₂ z Pi v := by
    intro x
    obtain ⟨u, uW, ux, hu, uc, su⟩ := good x
    obtain ⟨Pi, co, -, l, k⟩ := C.ascent_step cW uW hu uc su ty σ hσ B (fun v => (hB v.1 v.2).1)
      (aS.mono fun w h e => (hB _ (AdelicMatching.orb_inert e)).2 (h e)) {v | AutomorphicRepresentationsGL.Fixes (σ v) (UnitaryLift.OddUnitaryIntegralPoints n v.1)} z
      (fun v hv => ⟨(hB v.1 v.2).2 hv, (hz v hv).1, (hz v hv).2.2⟩) (fun _ => True) fun L T hT _ _ ne =>
      ⟨_, _, (sgT mult C.hE C.hn hT z).1, (sgT mult C.hE C.hn hT z).2, ne, fun _ _ g => ⟨g, fun _ _ => trivial⟩⟩
    refine ⟨u, uW, ux, Pi, ⟨co, fun w hw e a b => (lc_all l w e a b).1 hw, fun w hw => (lc_all l w (Z.Conj_ne_and_conj_mem w hw).1
      (fun e => hu (e ▸ hw)) fun e => hu ?_).2 hw, fun v hv σ' h f => ?_⟩, l, k⟩
    · have := (Z.Conj_ne_and_conj_mem w hw).2
      rwa [e, LocB.conjPlace_conjPlace_eq_self] at this
    · have i := localComponent_inert_unique Z C.hm.1 C.irr hv h (hσ ⟨v, hv⟩)
      have f' := fixes_iff.2 (fx_ne_bot_of_iso i (fixes_iff.1 f))
      exact ⟨z ⟨v, hv⟩, UQ.subQ_of_iso (UQ.repIso_symm₆ i) (hz _ f').2.1, k _ f'⟩
  obtain ⟨x, -⟩ := (LocT.W_inf W).nonempty
  obtain ⟨u, uW, -, Pi, g, l, k⟩ := run x
  obtain ⟨u', uW', ne, Pi', g', l', k'⟩ := run u
  obtain rfl : Pi = Pi' := C.cmp g.coh g'.coh l l' (aS.mono fun w h e => ⟨k _ (h e), k' _ (h e)⟩)
  refine ⟨Pi, unitaryRelated_of_agreesAway g g' ne (fun e => W.disj u uW (show cP u ∈ W.W from e ▸ uW')) fun v hv σ' h θ hθ i lam i1 i2 hJ => ?_⟩
  have iso := localComponent_inert_unique Z C.hm.1 C.irr hv h (hσ ⟨v, hv⟩)
  obtain ⟨t, -, t2, t3, t4, t5⟩ := jq E n v C.hE hv C.hn i i1 i2
  obtain ⟨j₀, hj⟩ := t3 σ' h.1 (admissible_of_iso iso h.1 (aσ _)) lam hJ
  obtain ⟨y, χ, y0, y1, y2, y3⟩ := hj (j₀ + 1) (Nat.le_succ _)
  obtain ⟨u'', uW'', -, hu, uc, su⟩ := good x
  have b1 : Function.update B v (PrincipalLevelSubgroup n v (j₀ + 1)) v = PrincipalLevelSubgroup n v (j₀ + 1) := Function.update_self ..
  have b2 : ∀ v', v' ≠ v → Function.update B v (PrincipalLevelSubgroup n v (j₀ + 1)) v' = B v' := fun v' e => Function.update_of_ne e ..
  have av : ∀ᶠ w in cofinite, cP w = w → orb w ≠ v := (eventually_cofinite_ne (chosenPlaceAbove₂ v).1).mono fun w h e x =>
    h (AdelicMatching.inert_eq hv (x ▸ AdelicMatching.mem_orb w) (chosenPlaceAbove₂ v).2)
  obtain ⟨P, co, ⟨y', r0, r1, r2⟩, l', k'⟩ := C.ascent_step cW uW'' hu uc su ty σ hσ (Function.update B v (PrincipalLevelSubgroup n v (j₀ + 1)))
    (fun v' => by
      by_cases e : v'.1 = v
      · obtain ⟨v', hv'⟩ := v'
        obtain rfl : v' = v := e
        rw [b1]
        exact ⟨(smallLevelFixedVectors_holds E n v' C.hE hv C.hn).1 _ (by omega), fx_ne_bot_of_iso iso ((Submodule.ne_bot_iff _).2 ⟨y, y1, y0⟩)⟩
      · rw [b2 _ e]; exact (hB v'.1 v'.2).1)
    ((aS.and av).mono fun w h e => (b2 _ (h.2 e)).trans ((hB _ (AdelicMatching.orb_inert e)).2 (h.1 e)))
    {v' | AutomorphicRepresentationsGL.Fixes (σ v') (UnitaryLift.OddUnitaryIntegralPoints n v'.1) ∧ v'.1 ≠ v} z
    (fun v' hv' => ⟨(b2 _ hv'.2).trans ((hB v'.1 v'.2).2 hv'.1), (hz v' hv'.1).1, (hz v' hv'.1).2.2⟩)
    (fun P => ∃ y' : (P.loc (chosenPlaceAbove₂ v).1).Y, y' ≠ 0 ∧ y' ∈ UnitaryBaseChange.fx (P.loc (chosenPlaceAbove₂ v).1) ((PrincipalLevelSubgroup n v (j₀ + 1)).map (toH (chosenPlaceAbove₂ v))) ∧
      hk (P.loc (chosenPlaceAbove₂ v).1) ((PrincipalLevelSubgroup n v (j₀ + 1)).map (toH (chosenPlaceAbove₂ v))) (toH (chosenPlaceAbove₂ v) (t (1, 1))) y' = χ (t (1, 1)) • y')
    fun L T hT TS LB ne => by
      have vT : (⟨v, hv⟩ : NonsplitPlace E) ∉ T := fun e => (TS _ e).2 rfl
      obtain ⟨Λ, χ', s1, s2, s3, s4⟩ := inertCongruenceLevelEigenspace_holds C.gi soft lm mult E n 𝔅 A Z W L T z C.hE C.hn hT ⟨v, hv⟩ vT (j₀ + 1) (by omega)
        ((LB _ vT).trans b1) (t (1, 1)) (t2 _ (by omega) _ le_rfl le_rfl) MG N C.hm.1 C.irr σ' h y χ y0 y1 y2 ne
      exact ⟨Λ, χ', s1, s2, s3, fun N' a b => ⟨(s4 MH N' C.hm.2 a b).1, fun P r => (s4 MH N' C.hm.2 a b).2 _ (r.1 _ _)⟩⟩
  obtain rfl : Pi = P := C.cmp g.coh co l l' ((aS.and av).mono fun w h e => ⟨k _ (h.1 e), k' _ ⟨h.1 e, h.2 e⟩⟩)
  exact expl E n v i i1 i2 _ θ lam _ hθ (t4 _ (glob E _ Pi (chosenPlaceAbove₂ v).1 (Nat.succ_pos _)).1.1 _ (by omega) y' _ r0
    (y2 _ (Subsemigroup.subset_closure (by simp))).1 r1 r2) t5
    (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => zpow_pos (SymplecticTransfer.residueCard_pos₃ _) _) y3
omit C in
theorem abstract_ascent_of (gi : GlobalEigenspaceIntersection) (gt : GenEigenspaceDimension₂) (fx : FX) (smallLevelFixedVectors_holds : SmallLevelFixedVectors) (inertCongruenceLevelEigenspace_holds : InertCongruenceLevelEigenspace) : AbstractAscent :=
  fun inp E _ _ n 𝔅 _ _ _ _ _ A Z c a MG MH I a₀ m s hE hn ida hp N irr sc ty =>
    Ctx.up (A := A) ⟨inp, gi, gt, fx, hE, hn, ida, hp, irr, sc⟩ smallLevelFixedVectors_holds inertCongruenceLevelEigenspace_holds ty
end UnitaryBaseChange.Up
end
end
