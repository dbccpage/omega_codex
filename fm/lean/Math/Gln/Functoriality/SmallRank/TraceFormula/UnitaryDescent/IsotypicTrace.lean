import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.Statements
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LevelsAndSemigroups
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LocalData
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Lemmas
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.FixedVectors
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.TameCharacters
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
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
open AdelicMatching InertHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
section abs
variable {G Γ : Type} [Group G] [Group Γ] {M : Rp G} {J : Subgroup G} {σ : Rp Γ} {i : Γ →* G} {p : G →* Γ}
  {Jv : Subgroup Γ} (P : IsLocalProductDecomposition J Jv i p) (hJ : Fin' J) (hv : Fin' Jv) {X : Type} {Λ : Set X} {t : X → G} {χ : X → ℂ}
  (ht : ∀ x ∈ Λ, p (t x) = 1)
include P hJ hv ht in
theorem g_lower (hM : IsSemisimpleRepresentation₂ M) (hσ : IsSchurIrreducible σ) [FiniteDimensional ℂ (fx σ Jv)] [FiniteDimensional ℂ (fx M J)]
    {Ty : Submodule ℂ M.Y → Prop} (hT : ∀ N N', IsIrreducibleSubrepresentation M N → IsIrreducibleSubrepresentation M N' → Cl M N' = Cl M N → Ty N → Ty N') {op g}
    (ho : Acts M J (gen M J Λ t χ) Ty op 1 (i g))
    (h : ∀ N, IsIrreducibleSubrepresentation M N → Ty N → N ⊓ gen M J Λ t χ ≠ ⊥ → ∃ j ∈ IntertwinersAlong σ M i, j ≠ 0 ∧ ∀ y, j y ∈ N) {N₀} (h0 : IsIrreducibleSubrepresentation M N₀) (t0 : Ty N₀) :
    ‖trOn (fx σ Jv) (hkL σ Jv g)‖ * Module.finrank ℂ (Cl M N₀ ⊓ gen M J Λ t χ : Submodule ℂ M.Y) ≤
      ‖trOn (gen M J Λ t χ) op‖ * Module.finrank ℂ (fx σ Jv) := by
  have := Submodule.finiteDimensional_of_le (gen_le hJ : gen M J Λ t χ ≤ fx M J)
  have sg := stable_genEigenspace_heckeOp (M := M) (χ := χ) P hJ hv ht g
  obtain ⟨C, h1, h2⟩ := hM.cover (gen M J Λ t χ)
  have h1' : ∀ c ∈ insert (Cl M N₀) C, ∃ N, IsIrreducibleSubrepresentation M N ∧ c = Cl M N := fun c hc => by
    rcases Finset.mem_insert.1 hc with e | e
    exacts [⟨_, h0, e⟩, h1 c e]
  let f : Submodule ℂ M.Y → ℕ := fun c => if ∃ N, IsIrreducibleSubrepresentation M N ∧ c = Cl M N ∧ Ty N then
    Module.finrank ℂ (c ⊓ gen M J Λ t χ : Submodule ℂ M.Y) else 0
  have k : trOn (gen M J Λ t χ) op * Module.finrank ℂ (fx σ Jv) =
      trOn (fx σ Jv) (hkL σ Jv g) * (∑ c ∈ insert (Cl M N₀) C, f c : ℕ) := by
    rw [hM.split (fn_gen hJ) (operator_stable hM (fn_gen hJ) hJ hT sg ho) (fun N hN => ⟨N, hN, fun y hy =>
      (op_st hM (fn_gen hJ) hJ hT sg ho hN y hy).1⟩) _ h1' (h2.trans (biSup_mono fun c hc => Finset.mem_insert_of_mem hc)),
      Finset.sum_mul, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨N, hN, rfl⟩ := h1' c hc
    rw [op_tr hM (fn_gen hJ) hJ hT sg ho hN]
    by_cases q : Ty N
    · simp only [f, if_pos q, if_pos (⟨N, hN, rfl, q⟩ : ∃ N', IsIrreducibleSubrepresentation M N' ∧ Cl M N = Cl M N' ∧ Ty N'), one_mul]
      by_cases b : Cl M N ⊓ gen M J Λ t χ = ⊥
      · rw [b, trOn_zero (V := ⊥) fun y hy => by simp [show y = 0 from hy]]; simp
      · obtain ⟨j, a, b, c⟩ := h N hN q (cl_bot hM (fn_gen hJ) hN b)
        exact (cls_tr P hJ hv ht hM hN hσ a b c g).1
    · have : ¬ ∃ N', IsIrreducibleSubrepresentation M N' ∧ Cl M N = Cl M N' ∧ Ty N' := fun ⟨N', a, b, c⟩ => q (hT _ _ a hN b c)
      simp [f, q, this]
  have := congrArg norm k
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at this
  rw [this]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) (norm_nonneg _)
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_insert_self _ _))
  exact (if_pos ⟨N₀, h0, rfl, t0⟩).symm
theorem e_le (hM : IsSemisimpleRepresentation₂ M) {N} (hN : IsIrreducibleSubrepresentation M N) {m : ℕ} {e : Fin m → M.Y →ₗ[ℂ] M.Y}
    (he : ∀ i x, ∀ y ∈ N, e i (M.π x y) = M.π x (e i y)) : (⨆ i, N.map (e i)) ≤ Cl M N := iSup_le fun i => by
  obtain ⟨f, a, b⟩ := hM.1.ext hN.2.1 (e i) fun g y hy => he i g y hy
  rintro _ ⟨y, hy, rfl⟩
  exact b y hy ▸ cl_fn f a y (le_cl hy)
theorem isSchurIrreducible_of_irred_of_admissible [TopologicalSpace Γ] (h : SymplecticTransfer.Irred σ.π) (a : SymplecticTransfer.Admis σ.π) : IsSchurIrreducible σ := ⟨h, LocalHarmonicAnalysis.schur_adm a h⟩
theorem small [TopologicalSpace Γ] (s : SymplecticTransfer.Smooth σ.π) (h : SymplecticTransfer.Irred σ.π) {K : Subgroup Γ} (hK : IsOpen (K : Set Γ)) :
    ∃ J : Subgroup Γ, (IsOpen (J : Set Γ) ∧ J ≤ K) ∧ fx σ J ≠ ⊥ := by
  have := h.1
  obtain ⟨ξ, ξ0⟩ := exists_ne (0 : σ.Y)
  exact ⟨LocalHarmonicAnalysis.stab σ.π ξ ⊓ K, ⟨(s ξ).inter hK, inf_le_right⟩, Up.fixes_iff.1 ⟨ξ, ξ0, fun k hk => hk.1⟩⟩
end abs
theorem g_cl {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : IsSemisimpleRepresentation₂ M) {N N'} (hN : IsIrreducibleSubrepresentation M N) (hN' : IsIrreducibleSubrepresentation M N') (e : Cl M N' = Cl M N) {w ρ}
    (h : IsSplitLocalComponent₂ M N w ρ) : IsSplitLocalComponent₂ M N' w ρ := by
  obtain ⟨s, i, j, j0, jN, jh⟩ := h
  obtain ⟨f, a, b, c⟩ := exists_equivariant_comp_ne_zero_of_same_class hM hN hN' e j0 jN
  exact ⟨s, i, f ∘ₗ j, b, c, fun g hg y => by simp [jh g hg, a _]⟩
theorem exists_intertwiner_of_localComponent {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {N w ρ} (hw : cP w ≠ w) (h : IsSplitLocalComponent₂ M N w ρ) : ∃ j ∈ IntertwinersAlong ρ M (iS Z hw), j ≠ 0 ∧ ∀ y, j y ∈ N := by
  obtain ⟨s, i, j, j0, jN, jh⟩ := h
  exact ⟨j, fun a y => by rw [← jh _ fun u h h' => prW_iS_of_ne Z hw a h h', prW_iS], j0, jN⟩
theorem jacquetLanglandsSupercuspidal_iso_cusp_component {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅]
    [FiniteDimensional E 𝔅] {w : Pl E} {ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ} {σ} {Pi : Cusp E (Fin (2 * n + 1))} (h : IsJacquetLanglandsSupercuspidal (n := n) ρ σ)
    (l : Pi.IsLoc w σ) : IsJacquetLanglandsSupercuspidal ρ (Pi.loc w) := by
  have e := (LocalCoefficients.locF_holds E _ Pi w).2.2.1 σ l
  obtain ⟨sc, d, r, a, b, c, f⟩ := h
  exact ⟨AutomorphicRepresentationsGL.ZelevinskyClassification.Supercuspidal₂.iso (x := WeilDeligneTheory.ptV E w) sc e, d, r, a, b, c, fun g g' m => DefiniteUnitaryGroup.HasChar.iso e (f g g' m)⟩
theorem frame_frameInv {w : Pl E} (hw : w ∉ Z.SB) (x) : Z.gl hw (psH Z hw x) = x := gl_psU_eq_self Z hw x
theorem frameInv_frame {w : Pl E} (hw : w ∉ Z.SB) (x) : psH Z hw (Z.gl hw x) = x := Units.ext (by simp [Fr.gl, psH])
theorem gl_cont {w : Pl E} (hw : w ∉ Z.SB) : Continuous (Z.gl hw) := Continuous.units_map _ (LocC.psi_cont Z w hw)
theorem K_eq {w : Pl E} (hw : w ∉ Z.SB) : Z.K w = (SymplecticTransfer.IntegralGLSubgroup w _).comap (Z.gl hw) := Subgroup.ext fun x => Z.K_spl w hw x
theorem fixed_pull_comap {w : Pl E} (hw : w ∉ Z.SB) (π : Rp (GLv (Fin (2 * n + 1)) w)) (J : Subgroup (GLv (Fin (2 * n + 1)) w)) :
    fx (Z.pull hw π) (J.comap (Z.gl hw)) = fx π J := Submodule.ext fun y => (mem_fx_iff₂ (M := Z.pull hw π)).trans
  (Iff.trans ⟨fun h k hk => frame_frameInv hw k ▸ h _ (by rwa [Subgroup.mem_comap, frame_frameInv]), fun h k hk => h _ hk⟩ mem_fx_iff₂.symm)
theorem localLevel_finite_doubleCosets (L : FrameLevel₂ Z) (w : Pl E) : Fin' (L.Jw w) := by
  have : IsTopologicalGroup (LocalisedAlgebra 𝔅 w)ˣ := inferInstance
  exact doubleCoset_cosets_finite (L.op w).1 ((Z.K_cpt w).of_isClosed_subset ((L.Jw w).isClosed_of_isOpen (L.op w).1) (L.op w).2)
theorem finrank_fixed_integralGL_eq_one {k : CharactersWithLocalConditions.Fld} [NumberField k] {N : ℕ} {w : Pl k} {π : Rp (GLv (Fin N) w)} (g : π.Good) (s : π.Sph) :
    Module.finrank ℂ (fx π (SymplecticTransfer.IntegralGLSubgroup w (Fin N))) = 1 := by
  obtain ⟨y, y0, hy⟩ := s
  refine (finrank_eq_one_iff_of_nonzero' (⟨y, mem_fx_iff₂.2 hy⟩ : fx π _) fun e => y0 (congrArg Subtype.val e)).2 fun x => ?_
  obtain ⟨a, e⟩ := UQ.sph_line π g y x.1 y0 hy (mem_fx_iff₂.1 x.2)
  exact ⟨a, Subtype.ext e.symm⟩
theorem mz_unramifiedParameter_pos (z : Fin n → ℂˣ) : 0 < mz z :=
  have : Nonempty {σ : Equiv.Perm (Fin (2 * n + 1)) // (∀ i, σ i.rev = (σ i).rev) ∧ uEig z ∘ σ = uEig z} := ⟨1, fun _ => rfl, rfl⟩
  Nat.card_pos
end UnitaryBaseChange.UnitaryDescentAscent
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
open AdelicMatching InertHeckeOperators
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
  {c : Finset (Pl E)} {a : EmbeddingWeights E n} {MG : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {MH : Rp (FiniteAdelicUnits₃ E 𝔅)} {I : Module.End ℂ MH.Y} {a₀ : ℂ} {m : ℕ}
  {s : Matrix (Fin m) (Fin m) ℂ} {A : Arc (E := E) 𝔅 (2 * n + 1)} {W : UnitaryTraceComparison.Half E} {Pi : Cusp E (Fin (2 * n + 1))}
  {ρ : ∀ w : Pl E, Rp (LocalisedAlgebra 𝔅 w)ˣ} {z : NonsplitPlace E → Fin n → ℂˣ} {N₀ : Submodule ℂ MH.Y} {k : Module.End ℂ MH.Y}
  {e : Fin m → MH.Y →ₗ[ℂ] MH.Y}
theorem k_st {M : Rp (FiniteAdelicUnits₃ E 𝔅)} (hM : Prj M) {N} (hN : IsInvariantSubmodule M N) {k} (hk : ThSt M N k) {L : FrameLevel₂ Z} {Λ} {χ : FiniteAdelicUnits₃ E 𝔅 → ℂ}
    (sg : Sg L Λ) (hχ : ∀ x ∈ Λ, χ (star x)⁻¹ = χ x) : PreservesSubmodule (N ⊓ gen M L.J Λ id χ) k := fun y hy => by
  obtain ⟨p, a, b, c⟩ := hM N hN
  have hJ : Fin' L.J := finite_dc_level (L := L)
  have t := hkL_twist_automorphism (ρ := M) (k := k * p) hJ (θM _) θθ (fun g hg => inv_mem (star_mem_J Z hg)) fun g y => by
    simp only [Module.End.mul_apply, a g]; exact (hk _ (b y)).2 g
  refine ⟨(hk y hy.1).1, ?_⟩
  have h := (mem_gen hJ).1 hy.2
  rw [← c y hy.1]
  refine (mem_gen hJ).2 ⟨t.1 y h.1, fun x hx => (h.2 _ (sg.st x hx)).imp fun m e => ?_⟩
  have := pow_map (k * p) (hkL_stable_fx hJ (θM _ x)) (A' := hkL M L.J x) (fun y hy => by rw [t.2 _ y hy, θθ]) (χ x) m y h.1
  rw [hχ x hx] at e
  exact this.symm.trans ((congrArg (k * p) e).trans (map_zero _))
variable (Z c a MG MH I a₀ s W Pi ρ z N₀ k e) in
structure Cx (A : Arc (E := E) 𝔅 (2 * n + 1)) : Prop where
  inp : LocalGlobalInputs₂
  up : AbstractAscent
  core : SeparationProjectorNonvanishing
  proj : ExistsTypeProjector
  iso : IsolationByFinitelyManyPlaces
  hE : UnitaryLift.Unr E
  hn : 1 ≤ n
  ida : IdAll Z c MG MH I a₀
  hp : UnitsSideCuspidalDecomposition Z a MH I m s
  cW : (c : Set (Pl E)) ⊆ W.W
  coh : Coh a Pi
  sc : ∀ w ∈ c, AutomorphicRepresentationsGL.SC (Pi.loc w)
  ρ1 : ∀ w hw, ρ w = Z.pull hw (Pi.loc w)
  ρ2 : ∀ w ∈ Z.SB, IsJacquetLanglandsSupercuspidal (n := n) (ρ w) (Pi.loc w)
  ρ3 : ∀ w, (ρ w).Good ∧ SymplecticTransfer.Admis (ρ w).π
  hz : ∀ v, Neg (z v) ∧ AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ v.1).1) (uEig (z v))
  irr : IsIrreducibleSubrepresentation MH N₀
  rel : HasCuspFormFiniteComponents Z MH N₀ Pi
  th : ThSt MH N₀ k
  kk : ∀ y ∈ N₀, k (k y) = y
  e1 : ∀ i x, ∀ y ∈ N₀, e i (MH.π x y) = MH.π x (e i y)
  e2 : ∀ y : Fin m → MH.Y, (∀ i, y i ∈ N₀) → ∑ i, e i (y i) = 0 → y = 0
  e3 : ∀ j, ∀ y ∈ N₀, I (e j y) = ∑ i, s i j • e i (k y)
  e4 : ∀ N', IsIrreducibleSubrepresentation MH N' → HasCuspFormFiniteComponents Z MH N' Pi → (Z.SB = ∅ ∨ ∃ w ∈ Z.SB, ∃ ρ σ, IsUnitsLocalComponent MH N' w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ) →
    N' ≤ ⨆ i, N₀.map (e i)
  jl : ∀ w ∈ Z.SB, ∃ ρ, IsUnitsLocalComponent MH N₀ w ρ ∧ IsJacquetLanglandsSupercuspidal ρ (Pi.loc w)
variable (a MG MH W Pi ρ z) in
structure IsotypicTraceSetup (c : Finset (Pl E)) (u : Pl E) (hu : u ∉ Z.SB) (L : FrameLevel₂ Z) (S : Finset (Pl E)) (T : Finset (NonsplitPlace E)) : Prop where
  uW : u ∈ W.W
  uS : u ∉ S
  cS : c ⊆ S
  SW : ∀ w ∈ S, w ∈ W.W
  SB : ∀ w ∈ Z.SB, w ∈ W.W → w ∈ S
  lv : LvT L T
  LevelEqIwahori₃ : L.Jw u = (AutomorphicRepresentationsGL.Iw u _).comap (Z.gl hu)
  ne : ∀ w ∈ W.W, fx (ρ w) (L.Jw w) ≠ ⊥
  r1 : ∀ w ∈ W.W, w ∉ insert u S → Module.finrank ℂ (fx (ρ w) (L.Jw w)) = 1
  off : ∀ v ∉ T, L.Jv v.1 = IntegralLevelSubgroup n v.1
  isoH : ∀ N, IsIrreducibleSubrepresentation MH N → (∃ k, ThSt MH N k ∧ ∃ y ∈ N, k y ≠ 0) → (∀ w ∈ S, IsUnitsLocalComponent MH N w (ρ w)) →
    N ⊓ gen MH L.J (ΛT Z T) id (χT Z T z) ≠ ⊥ → HasCuspFormFiniteComponents Z MH N Pi
  isoG : ∀ N, IsIrreducibleSubrepresentation MG N → (∀ w ∈ S, IsSplitLocalComponent₂ MG N w (ρ w)) → N ⊓ gen MG L.U (ΛT Z T) nF (χT Z T z) ≠ ⊥ →
    IsBaseChangeOfConstituent Z a MG N Pi ∧ IsSphericalAtNonsplitPlaces Z MG N
variable (C : Cx Z c a MG MH I a₀ s W Pi ρ z N₀ k e A)
include C
theorem Cx.k0 : ∃ y ∈ N₀, k y ≠ 0 := by
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 C.irr.1
  exact ⟨y, hy, fun e => y0 (by rw [← C.kk y hy, e, map_zero])⟩
theorem Cx.sph {w} (hw : w ∉ Z.SB) (h : (Pi.loc w).Sph) : Module.finrank ℂ (fx (ρ w) (Z.K w)) = 1 := by
  rw [C.ρ1 w hw, K_eq hw, fixed_pull_comap]
  exact finrank_fixed_integralGL_eq_one (LocalCoefficients.locF_holds E _ Pi w).1.1 h
theorem Cx.setup : ∃ u hu L S T, IsotypicTraceSetup (Z := Z) a MG MH W Pi ρ z c u hu L S T := by
  obtain ⟨soft, am, lm, mult, kg, stringCondition_of_inertHeckeMultiplicativity, jq, trace_identity_on_genEigenspaces, upf, smoi, glob, -⟩ := C.inp
  have fin : {w | w ∈ W.W ∧ (w ∈ Z.SB ∪ c ∨ ¬ (Pi.loc w).Sph)}.Finite :=
    ((Z.SB ∪ c).finite_toSet.union (glob E _ Pi (Classical.arbitrary _) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2).subset fun w h => h.2
  obtain ⟨u, uW, hu⟩ := (LocT.W_inf W).exists_notMem_finite fin
  simp only [Set.mem_setOf_eq, uW, true_and, not_or, not_not, Finset.mem_union] at hu
  choose J0 j1 j2 using fun w => small (C.ρ3 w).1.1 (C.ρ3 w).1.2 (Z.K_open w)
  let B := fin.toFinset
  let J : ∀ w : Pl E, Subgroup (LocalisedAlgebra 𝔅 w)ˣ := Function.update (fun w => if w ∈ B then J0 w else Z.K w) u
    ((AutomorphicRepresentationsGL.Iw u _).comap (Z.gl hu.1.1))
  have Ju : J u = (AutomorphicRepresentationsGL.Iw u _).comap (Z.gl hu.1.1) := Function.update_self ..
  have Jo : ∀ w, w ≠ u → J w = if w ∈ B then J0 w else Z.K w := fun w h => Function.update_of_ne h ..
  have le : (AutomorphicRepresentationsGL.Iw u _).comap (Z.gl hu.1.1) ≤ Z.K u := fun x hx => (Z.K_spl u _ x).2 (SimpleTraceFormula.Iw.I_le hx)
  have nB : ∀ w ∈ W.W, w ∉ B → Module.finrank ℂ (fx (ρ w) (Z.K w)) = 1 := fun w hw h => by
    simp only [B, Set.Finite.mem_toFinset, Set.mem_setOf_eq, hw, true_and, not_or, not_not, Finset.mem_union] at h
    exact C.sph h.1.1 h.2
  have uB : u ∉ B := by simp [B, hu]
  obtain ⟨L₀, l1, l2⟩ := exists_level_of_local (Z := Z) lm C.hE C.hn W J (fun w hw => by
      by_cases q : w = u
      · subst q; rw [Ju]; exact ⟨SimpleTraceFormula.Iw.I_open.preimage (gl_cont _), le⟩
      · rw [Jo w q]; split_ifs; exacts [j1 w, ⟨Z.K_open w, le_rfl⟩])
    (((insert u B).finite_toSet.compl_mem_cofinite : _ ∈ cofinite) |> fun h => Filter.mem_of_superset h fun w hw _ => by
      simp only [Finset.coe_insert, Set.mem_compl_iff, Set.mem_insert_iff, not_or, Finset.mem_coe] at hw
      rw [Jo w hw.1, if_neg hw.2])
    (fun v => IntegralLevelSubgroup n v) (fun v _ => ⟨1, .inl ⟨rfl, rfl⟩⟩) (.of_forall fun _ _ => rfl)
  obtain ⟨S, T, L, s1, s2, s3, s4, s5, s6, s7, s8⟩ := C.iso C.inp C.up (fixedVectors_first_clauses gi) E n 𝔅 A Z c a MG MH I a₀ m s C.hE C.hn C.ida
    C.hp W C.cW Pi N₀ k C.coh C.irr C.rel C.th C.k0 C.sc ρ C.ρ1 C.ρ2 z C.hz L₀ (fun v => by rw [l2]) B u
    (fun w h => (fin.mem_toFinset.1 h).1) uB (fun w h => fin.mem_toFinset.2 ⟨C.cW h, .inl (by simp [h])⟩)
    fun w h h' => fin.mem_toFinset.2 ⟨h', .inl (by simp [h])⟩
  have n1 : ∀ w ∈ W.W, w ∉ B → fx (ρ w) (Z.K w) ≠ ⊥ := fun w hw h e => by have := nB w hw h; rw [e] at this; simp at this
  refine ⟨u, hu.1.1, L, S, T, uW, s3, fun w h => s1 (fin.mem_toFinset.2 ⟨C.cW h, .inl (by simp [h])⟩), s2,
    fun w h h' => s1 (fin.mem_toFinset.2 ⟨h', .inl (by simp [h])⟩), s4, by rw [s5 u uW, l1 u uW, Ju], fun w hw => ?_,
    fun w hw h => ?_, s6, s7, s8⟩
  · rw [s5 w hw, l1 w hw]
    by_cases q : w = u
    · subst q; rw [Ju]; exact Up.fixedVectors_ne_bot_mono le (n1 w hw uB)
    · rw [Jo w q]; split_ifs with h; exacts [j2 w, n1 w hw h]
  · rw [Finset.mem_insert, not_or] at h
    have : w ∉ B := fun b => h.2 (s1 b)
    rw [s5 w hw, l1 w hw, Jo w h.1, if_neg this]; exact nB w hw this
variable {u : Pl E} {hu : u ∉ Z.SB} {L : FrameLevel₂ Z} {S : Finset (Pl E)} {T : Finset (NonsplitPlace E)}
  (U : IsotypicTraceSetup (Z := Z) a MG MH W Pi ρ z c u hu L S T)
include U
theorem Cx.trace_identity_testFunctions : Ident Z W (okT u c) MG MH I a₀ := C.ida.2 W u C.cW
theorem Cx.ssH : IsSemisimpleRepresentation₂ MH := ss Sf.locallyProfinite_finAdelicUnits (C.trace_identity_testFunctions U).hH
theorem Cx.ssG : IsSemisimpleRepresentation₂ MG := ss Sf.locallyProfinite_finAdelicUnitary (C.trace_identity_testFunctions U).hG
theorem Cx.sg : Sg L (ΛT Z T) ∧ ∀ x ∈ ΛT Z T, χT Z T z x ≠ 0 ∧ χT Z T z (star x)⁻¹ = χT Z T z x ∧
    ∀ y ∈ ΛT Z T, χT Z T z (x * y) = χT Z T z x * χT Z T z y := sgT C.inp.2.2.2.1 C.hE C.hn U.lv z
theorem Cx.ty {N} (h : ∀ w ∈ S, IsUnitsLocalComponent MH N w (ρ w)) : Z.SB = ∅ ∨ ∃ w ∈ Z.SB, ∃ ρ σ, IsUnitsLocalComponent MH N w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ := by
  refine Z.SB.eq_empty_or_nonempty.imp_right fun ⟨w, hw⟩ => ?_
  rcases (W.spec w).1 (Z.Conj_ne_and_conj_mem w hw).1 with b | b
  · exact ⟨w, hw, _, _, h w (U.SB w hw b), C.ρ2 w hw⟩
  · exact ⟨_, (Z.Conj_ne_and_conj_mem w hw).2, _, _, h _ (U.SB _ (Z.Conj_ne_and_conj_mem w hw).2 b), C.ρ2 _ (Z.Conj_ne_and_conj_mem w hw).2⟩
theorem Cx.htr (sI : PreservesSubmodule (gen MH L.J (ΛT Z T) id (χT Z T z)) I) {x op} (sx : PreservesSubmodule (gen MH L.J (ΛT Z T) id (χT Z T z)) (hkL MH L.J x))
    (ho : Acts MH L.J (gen MH L.J (ΛT Z T) id (χT Z T z)) (fun N => ∀ w ∈ S, IsUnitsLocalComponent MH N w (ρ w)) op 1 x) :
    ((∀ w ∈ S, IsUnitsLocalComponent MH N₀ w (ρ w)) → trOn (gen MH L.J (ΛT Z T) id (χT Z T z)) (I * op) =
      s.trace * trOn (N₀ ⊓ gen MH L.J (ΛT Z T) id (χT Z T z)) (k * hkL MH L.J x)) ∧
    (¬ (∀ w ∈ S, IsUnitsLocalComponent MH N₀ w (ρ w)) → trOn (gen MH L.J (ΛT Z T) id (χT Z T z)) (I * op) = 0) := by
  have hJ : Fin' L.J := finite_dc_level (L := L)
  have hH := (C.trace_identity_testFunctions U).hH
  have := finiteDimensional_fx_of_admissible hH.2.1 (level_isOpen_and_isCompact L).1
  have := Submodule.finiteDimensional_of_le (gen_le hJ : gen MH L.J (ΛT Z T) id (χT Z T z) ≤ _)
  have hT : ∀ N N', IsIrreducibleSubrepresentation MH N → IsIrreducibleSubrepresentation MH N' → Cl MH N' = Cl MH N → (∀ w ∈ S, IsUnitsLocalComponent MH N w (ρ w)) → ∀ w ∈ S, IsUnitsLocalComponent MH N' w (ρ w) :=
    fun N N' a b e h w hw => Up.h_cl Z hH a b e.symm (h w hw)
  have hI : ∀ g y, I (MH.π g y) = MH.π (θM _ g) (I y) := fun g => LinearMap.congr_fun ((C.trace_identity_testFunctions U).int g)
  have hII : ∀ y, I (I y) = y := LinearMap.congr_fun (C.trace_identity_testFunctions U).inv
  rw [tw_one (C.ssH U) (fn_gen hJ) hJ hT sx ho θθ hI hII sI C.irr fun N hN ne => by
    obtain ⟨t, b, d⟩ := tw_term (C.ssH U) (fn_gen hJ) hJ hT sx ho θθ hI hII sI hN ne
    exact (C.ssH U).1.cl_eq C.irr hN ((C.e4 N hN (U.isoH N hN d t b) (C.ty U t)).trans (e_le (C.ssH U) C.irr C.e1))]
  have oc := op_cl (C.ssH U) (fn_gen hJ) hJ hT sx ho C.irr
  refine ⟨fun q => ?_, fun q => trOn_zero fun y hy => by rw [Module.End.mul_apply, oc y hy, if_neg q]; simp⟩
  · rw [trOn_congr (A := I * op) (B := I * hkL MH L.J x) fun y hy => by
      rw [Module.End.mul_apply, oc y hy, if_pos q, one_smul]; rfl]
    refine (pt _ MH N₀ _ (C.ssH U) C.irr (fn_gen hJ) m e C.e1 C.e2).2 I k _ s ?_ C.e3
      (k_st (C.ssH U).1 C.irr.2.1 C.th (C.sg U).1 fun x hx => ((C.sg U).2 x hx).2.1) ((hkL_stable_of_isInvariantSubmodule hJ C.irr.2.1 x).inf sx)
      fun f a y _ => (map_hkL_of_intertwines hJ f x fun g => a g y).symm
    refine ((C.ssH U).span (cl_inv C.irr.2.1)).trans (iSup_le fun N => ?_)
    have ce := ((C.ssH U).1.cl_eq C.irr N.2.1 N.2.2).symm
    exact C.e4 _ N.2.1 ⟨fun w hw => Up.h_cl Z hH C.irr N.2.1 ce (C.rel.1 w hw), fun w hw r σ l j =>
      C.rel.2 w hw r σ (Up.h_cl Z hH N.2.1 C.irr ce.symm l) j⟩ (C.ty U (hT _ _ C.irr N.2.1 ce.symm q))
end UnitaryBaseChange.UnitaryDescentAscent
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
open AdelicMatching InertHeckeOperators UQ
theorem cls_ne {G : Type} [Group G] {M : Rp G} {J : Subgroup G} {V N₀ : Submodule ℂ M.Y} [FiniteDimensional ℂ V] (hM : IsSemisimpleRepresentation₂ M)
    (hV : Fn M V) (hJ : Fin' J) {Ty : Submodule ℂ M.Y → Prop} (hT : ∀ N N', IsIrreducibleSubrepresentation M N → IsIrreducibleSubrepresentation M N' → Cl M N' = Cl M N → Ty N → Ty N')
    {op : Module.End ℂ M.Y} {g : G} (sg : PreservesSubmodule V (hkL M J g)) (ho : ∀ N, IsIrreducibleSubrepresentation M N → ∀ y ∈ N ⊓ V, op y = if Ty N then (1 : ℂ) • hkL M J g y else 0)
    (h0 : IsIrreducibleSubrepresentation M N₀) (t0 : Ty N₀) {m : ℕ} {e : Fin m → M.Y →ₗ[ℂ] M.Y} (he : ∀ i x, ∀ y ∈ N₀, e i (M.π x y) = M.π x (e i y))
    (hi : ∀ y : Fin m → M.Y, (∀ i, y i ∈ N₀) → ∑ i, e i (y i) = 0 → y = 0) {I k : Module.End ℂ M.Y} {s : Matrix (Fin m) (Fin m) ℂ}
    (hC : Cl M N₀ ≤ ⨆ i, N₀.map (e i)) (hI : ∀ j, ∀ y ∈ N₀, I (e j y) = ∑ i, s i j • e i (k y)) (sk : PreservesSubmodule (N₀ ⊓ V) k)
    (ne : trOn (Cl M N₀ ⊓ V) (I * op) ≠ 0) : s.trace ≠ 0 := by
  have p := (pt G M N₀ V hM h0 hV m e he hi).2 I k (hkL M J g) s hC hI sk
    (fun y hy => ⟨hkL_stable_of_isInvariantSubmodule hJ h0.2.1 g y hy.1, sg y hy.2⟩) fun f hf y _ => (map_hkL_of_intertwines hJ f g fun a => hf a y).symm
  intro z
  refine ne ?_
  rw [trOn_congr (B := I * hkL M J g) fun y hy => ?_, p, z, zero_mul]
  have := op_cl hM hV hJ hT sg ho h0 y hy
  rw [if_pos t0] at this
  simp [Module.End.mul_apply, this]
theorem isJacquetLanglandsSupercuspidal_of_iso {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] {w : Pl E} {ρ ρ' : Rp (LocalisedAlgebra 𝔅 w)ˣ} {σ} (h : IsJacquetLanglandsSupercuspidal (n := n) ρ σ) (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') :
    IsJacquetLanglandsSupercuspidal (n := n) ρ' σ := by
  obtain ⟨sc, d, r, a, b⟩ := h
  exact ⟨sc, d, r, repIso_trans₅ (repIso_symm₆ e) a, b⟩
theorem descentFirstClause_of (smallLevelFixedVectors_holds : SmallLevelFixedVectors) (secondAscentHypothesis : FX) (iwahoriTraceNonvanishing_holds : IwahoriTraceNonvanishing) : DescentFirstClause := fun core proj lev inp E _ _ n 𝔅 _ _ _ _ _ A Z c a MG MH I a₀ m s hE hn hId hP ⟨N, hN, hSc, hTy⟩ => by
  obtain ⟨soft, am, lm, mult, kg, stringCondition_of_inertHeckeMultiplicativity, jq, trace_identity_on_genEigenspaces, finite_ascent, smoi, glob, jlloc, unl, cen, sco, trit, cone⟩ := inp
  obtain ⟨-, -, lH, lG, aH', aG', -⟩ := soft E 𝔅 _ A (by omega)
  obtain ⟨hc, hI⟩ := hId
  obtain ⟨W, hW⟩ := LocT.half_sup c fun w hw => ⟨(hc w hw).1, (hc w hw).2.1⟩
  obtain ⟨u₀, -⟩ := Infinite.exists_notMem_finset (∅ : Finset (Pl E))
  have hG := (hI W u₀ hW).hG
  have hH := (hI W u₀ hW).hH
  obtain ⟨u, hu, L, huW, huX, hLu, hLT, hfix⟩ := lev smallLevelFixedVectors_holds secondAscentHypothesis soft lm mult E n 𝔅 A Z W hE hn MG N hG hN (c ∪ Z.SB)
  have hu' : cP u ≠ u := W_spl huW
  let zz : NonsplitPlace E → Fin n → ℂˣ := fun _ _ => 1
  have sg := sgT mult hE hn hLT zz
  have Gi := gi soft lm mult E n 𝔅 A Z W L ∅ zz hE hn hLT
  have gH : ∀ y, y ∈ gen MH L.J (ΛT Z ∅) id (χT Z ∅ zz) ↔ y ∈ fx MH L.J := fun y => (Gi.1 MH y).trans (by simp)
  have gG : ∀ y, y ∈ gen MG L.U (ΛT Z ∅) nF (χT Z ∅ zz) ↔ y ∈ fx MG L.U := fun y => (Gi.2 MG y).trans (by simp)
  have LC := UnitaryBaseChange.loc soft E n 𝔅 A Z hE hn
  have LCG := (LC.1 MG N hG hN).1
  have ex : ∀ w : Pl E, ∃ ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ, cP w ≠ w → IsSplitLocalComponent₂ MG N w ρ ∧ SymplecticTransfer.Admis ρ.π := fun w => by
    by_cases h : cP w ≠ w
    · obtain ⟨ρ, a, b⟩ := (LCG w h).1
      exact ⟨ρ, fun _ => ⟨a, b⟩⟩
    · exact ⟨Classical.arbitrary _, fun e => (h e).elim⟩
  choose ρ hρ using ex
  let S : Finset (Pl E) := c ∪ Z.SB.filter (· ∈ W.W)
  have SW : ∀ w ∈ S, w ∈ W.W := fun w hw => by
    rcases Finset.mem_union.1 hw with h | h
    exacts [hW h, (Finset.mem_filter.1 h).2]
  have huS : u ∉ S := fun h => by
    rcases Finset.mem_union.1 h with h | h
    · exact huX (Finset.mem_union_left _ h)
    · exact huX (Finset.mem_union_right _ (Finset.mem_filter.1 h).1)
  have hS : ∀ w ∈ S, w ∈ W.W ∧ (ρ w).Good ∧ SymplecticTransfer.Admis (ρ w).π := fun w hw =>
    have h := hρ w (W_spl (SW w hw))
    ⟨SW w hw, ⟨h.1.1, h.1.2.1⟩, h.2⟩
  have hcS : ∀ w ∈ c, ∃ (hw : w ∉ Z.SB) (σ : Rp (GLv (Fin (2 * n + 1)) w)), AutomorphicRepresentationsGL.SC σ ∧ AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) (Z.pull hw σ) := fun w hw => by
    obtain ⟨h1, σ, sc, l⟩ := hSc w hw
    exact ⟨h1, σ, sc, (LCG w (hc w hw).1).2 _ _ (hρ w (hc w hw).1).1 l⟩
  obtain ⟨c1, ⟨sI, -, sH⟩, c3⟩ := core soft am lm mult trace_identity_on_genEigenspaces sco proj iwahoriTraceNonvanishing_holds trit cone E n 𝔅 A Z hE hn hn W u c MG MH I a₀ (hI W u hW) huW hu hu' L
    (ΛT Z ∅) (χT Z ∅ zz) sg.1 sg.2 hLu S ρ huS Finset.subset_union_left hS hcS
  have hNg : N ⊓ gen MG L.U (ΛT Z ∅) nF (χT Z ∅ zz) ≠ ⊥ := fun e => hfix (eq_bot_iff.2 fun y hy => by
    rw [← e]; exact ⟨hy.1, (gG y).2 hy.2⟩)
  obtain ⟨aa, ha, hne⟩ := c3 N hN hNg fun w hw => (hρ w (W_spl (SW w hw))).1
  obtain ⟨opG, opH, oG, oH, eq⟩ := c1 aa ha
  have ne : trOn (gen MH L.J (ΛT Z ∅) id (χT Z ∅ zz)) (I * opH) ≠ 0 := eq ▸ mul_ne_zero (hI W u hW).ne (hne opG oG)
  have hSS : IsSemisimpleRepresentation₂ MH := ss Sf.locallyProfinite_finAdelicUnits hH
  have hJ : Fin' L.J := finite_dc_level
  have hV : Fn MH (gen MH L.J (ΛT Z ∅) id (χT Z ∅ zz)) := fn_gen hJ
  have hT : ∀ N N', IsIrreducibleSubrepresentation MH N → IsIrreducibleSubrepresentation MH N' → Cl MH N' = Cl MH N → (∀ w ∈ S, IsUnitsLocalComponent MH N w (ρ w)) → ∀ w ∈ S, IsUnitsLocalComponent MH N' w (ρ w) :=
    fun N N' a b e t w hw => Up.h_cl Z hH a b e.symm (t w hw)
  have fd0 : FiniteDimensional ℂ (fx MH L.J) := finiteDimensional_fx_of_admissible hH.2.1 (level_isOpen_and_isCompact L).1
  have fd : FiniteDimensional ℂ (gen MH L.J (ΛT Z ∅) id (χT Z ∅ zz) : Submodule ℂ MH.Y) :=
    Submodule.finiteDimensional_of_le (gen_le hJ)
  have hθ : ∀ g : FiniteAdelicUnits₃ E 𝔅, (star (star g)⁻¹)⁻¹ = g := fun g => by simp [star_inv]
  have hI' : ∀ g y, I (MH.π g y) = MH.π (star g)⁻¹ (I y) := fun g y => LinearMap.congr_fun ((hI W u hW).int g) y
  have hII : ∀ y, I (I y) = y := fun y => LinearMap.congr_fun (hI W u hW).inv y
  obtain ⟨N₁, h1, tr1⟩ := tw_ex hSS hV hJ hT (sH _) oH hθ hI' hII sI ne
  obtain ⟨ty, nb, k, hk, y, hy, ky⟩ := tw_term hSS hV hJ hT (sH _) oH hθ hI' hII sI h1 tr1
  have hk' : ThSt MH N₁ k := hk
  have typ : ∀ w ∈ Z.SB, ∃ (ρ' : Rp (LocalisedAlgebra 𝔅 w)ˣ) (σ : Rp (GLv (Fin (2 * n + 1)) w)), IsUnitsLocalComponent MH N₁ w ρ' ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ' σ := fun w hw => by
    obtain ⟨ρ', σ, lg, jl⟩ := hTy w hw
    have sp := (Z.Conj_ne_and_conj_mem w hw).1
    by_cases hW' : w ∈ W.W
    · have hS' : w ∈ S := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, hW'⟩)
      exact ⟨ρ w, σ, ty w hS', isJacquetLanglandsSupercuspidal_of_iso jl ((LCG w sp).2 _ _ lg (hρ w sp).1)⟩
    · have hu1 : cP w ∈ W.W := ((W.spec w).1 sp).resolve_left hW'
      have hS' : cP w ∈ S := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨(Z.Conj_ne_and_conj_mem w hw).2, hu1⟩)
      have s1 : cP (cP w) ≠ cP w := W_spl hu1
      have e1 : cP (cP w) = w := cPP w
      have l1 := LocT.localComponent_units_conjPlace Z MH N₁ h1 k hk' ⟨y, hy, ky⟩ s1 e1 (ρ (cP w)) (ty _ hS')
      have l2 := LocT.localComponent_unitary_conjPlace Z MG N s1 e1 (ρ (cP w)) (hρ _ s1).1
      exact ⟨_, σ, l1, isJacquetLanglandsSupercuspidal_of_iso jl ((LCG w sp).2 _ _ lg l2)⟩
  have ty1 : ∀ N', (∀ w ∈ Z.SB, ∃ (ρ' : Rp (LocalisedAlgebra 𝔅 w)ˣ) (σ : Rp (GLv (Fin (2 * n + 1)) w)), IsUnitsLocalComponent MH N' w ρ' ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ' σ) →
      Z.SB = ∅ ∨ ∃ w ∈ Z.SB, ∃ (ρ' : Rp (LocalisedAlgebra 𝔅 w)ˣ) (σ : Rp (GLv (Fin (2 * n + 1)) w)), IsUnitsLocalComponent MH N' w ρ' ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ' σ := fun N' h => by
    rcases Z.SB.eq_empty_or_nonempty with e | ⟨w, hw⟩
    exacts [.inl e, .inr ⟨w, hw, h w hw⟩]
  obtain ⟨Pi, coh, rel⟩ := hP.up N₁ h1 ⟨k, hk', y, hy, ky⟩ (ty1 _ typ)
  have jl : ∀ w ∈ Z.SB, ∃ ρ', IsUnitsLocalComponent MH N₁ w ρ' ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ' (Pi.loc w) := fun w hw => by
    obtain ⟨ρ', σ, l, j⟩ := typ w hw
    exact ⟨ρ', l, jacquetLanglandsSupercuspidal_iso_cusp_component j (rel.2 w hw ρ' σ l j)⟩
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · exact (hP.zero h0 N₁ Pi h1 coh rel jl).elim
  obtain ⟨N₀, k₀, e, i0, r0, j0, t0, kk, he, hinj, hIe, hall⟩ := hP.down Pi coh
    (fun w hw => let ⟨_, _, j⟩ := jl w hw; j.1) hm
  have le1 : N₁ ≤ Cl MH N₀ := (hall N₁ h1 rel (ty1 _ typ)).trans (e_le hSS i0 he)
  have eCl : Cl MH N₁ = Cl MH N₀ := hSS.1.cl_eq i0 h1 le1
  have hC : Cl MH N₀ ≤ ⨆ i, N₀.map (e i) := by
    have := hSS.cl_span (V := ⊤) (fun _ _ _ _ => trivial) i0 (X := ⨆ i, N₀.map (e i)) fun N' a b => by
      refine inf_le_left.trans (hall N' a ⟨fun w hw => Up.h_cl Z hH i0 a b.symm (r0.1 w hw),
        fun w hw ρ σ l j => r0.2 w hw ρ σ (Up.h_cl Z hH a i0 b l) j⟩ (ty1 _ fun w hw => ?_))
      obtain ⟨ρ', l, j⟩ := j0 w hw
      exact ⟨ρ', _, Up.h_cl Z hH i0 a b.symm l, j⟩
    simpa using this
  have starJ : ∀ x ∈ L.J, (star x)⁻¹ ∈ L.J := fun x hx => inv_mem ((mem_J Z).2 fun w => by
    have := L.st (cP w) x ((mem_J Z).1 hx _)
    rwa [cPP] at this)
  refine cls_ne hSS hV hJ hT (sH _) oH i0 (fun w hw => Up.h_cl Z hH h1 i0 eCl (ty w hw)) he hinj hC hIe (fun y hy => ⟨(t0 y hy.1).1, ?_⟩)
    (eCl ▸ tr1)
  have hf := (gH y).1 hy.2
  refine (gH _).2 (mem_fx_iff₂.2 fun j hj => ?_)
  have := (t0 y hy.1).2 (star j)⁻¹
  rw [mem_fx_iff₂.1 hf _ (starJ j hj)] at this
  rw [hθ] at this
  exact this.symm
end UnitaryBaseChange.UnitaryDescentAscent
end
end
