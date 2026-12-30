import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.CharactersOverExtension
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.UnramifiedInductionDatum
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.CharactersOverExtension
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section
variable {k L : Fld} [NumberField k] [NumberField L]

def Adm (D : Dat k) (h : k ≤ L) (S : Finset (AutomorphicTensorProduct.Pl k)) : Prop :=
  D.Sig ⊆ S ∧ (∃ u ∈ S, u ∉ D.Sig) ∧ ∀ v ∈ S, SplitIn h v

theorem Adm_insert_of_splitIn {D : Dat k} {h : k ≤ L} (hs : ∀ v ∈ D.Sig, SplitIn h v) {u} (n : u ∉ D.Sig) (su : SplitIn h u) :
    Adm D h (insert u D.Sig) :=
  ⟨Finset.subset_insert _ _, ⟨u, Finset.mem_insert_self _ _, n⟩, fun v m => by
    rcases Finset.mem_insert.1 m with rfl | m
    exacts [su, hs v m]⟩

theorem placesOver_nonempty₃ (h : k ≤ L) {S : Finset (AutomorphicTensorProduct.Pl k)} {u} (m : u ∈ S) : (ovS h S).Nonempty := by
  obtain ⟨w, hw⟩ := AutomorphicTensorProduct.exists_placeUnder_eq h u
  exact ⟨w, mem_placesOver₂.2 (hw ▸ m)⟩

theorem mat_aux [IsTotallyComplex k] (a1 : ConverseTheoremAutomorphy) {D : Dat k} {h : k ≤ L} (TL : ∀ S, Adm D h S → TopLevelIdentityConsequence h D.C S)
    {C' : UnitaryIdeleCharacterPair L} (hN : IsNormPullbackCharacters h D.C C') {S : Finset (AutomorphicTensorProduct.Pl k)} (hS : Adm D h S) (B : Finset (AutomorphicTensorProduct.Pl k)) :
    ∃ R A, Disjoint R (B ∪ S) ∧ Mat C' (ovS h (S ∪ R)) A := by
  obtain ⟨η, hη⟩ := eta_ex k
  obtain ⟨R, hd, ⟨ξ, c, -, hr, c0, hD⟩, -⟩ := TL S hS C' η B hN fun v _ => hη v
  obtain ⟨u, m, -⟩ := hS.2.1
  obtain ⟨A, hA⟩ := a1 k L h D.C C' _ _ _ ξ c hN (archCharacters_of_isNormPullbackCharacters hN (archCharacters_normPullback h D.C D.l D.t D.arch))
    (placesOver_nonempty₃ h (Finset.mem_union_left R m)) hr c0 hD
  exact ⟨R, A, hd, hA⟩

theorem mat_of [IsTotallyComplex k] (a1 : ConverseTheoremAutomorphy) (mv : Mov) {D : Dat k} {h : k ≤ L} (TL : ∀ S, Adm D h S → TopLevelIdentityConsequence h D.C S)
    (hs : ∀ v ∈ D.Sig, SplitIn h v) {C' : UnitaryIdeleCharacterPair L} (hN : IsNormPullbackCharacters h D.C C') : ∃ A, Mat C' (ovS h D.Sig) A := by
  refine mv L C' _ (fun w hw => ?_) ?_
  · obtain ⟨u, n, su⟩ := split_ex h (insert (und h w) D.Sig)
    simp only [Finset.mem_insert, not_or] at n
    obtain ⟨R, A, hd, hA⟩ := mat_aux a1 TL hN (Adm_insert_of_splitIn hs n.2 su) {und h w}
    refine ⟨_, A, fun m => ?_, hA⟩
    rcases Finset.mem_union.1 (mem_placesOver₂.1 m) with m | m
    · rcases Finset.mem_insert.1 m with e | e
      · exact n.1 e.symm
      · exact hw (mem_placesOver₂.2 e)
    · exact Finset.disjoint_left.1 hd m (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  · obtain ⟨u, n, su⟩ := split_ex h D.Sig
    obtain ⟨R, A, -, hA⟩ := mat_aux a1 TL hN (Adm_insert_of_splitIn hs n su) ∅
    exact ⟨_, A, hA⟩

theorem twistedFunctionalEquations_of_admissible (m1 : M1) (sb : SchwartzTwoVariableClosure) (o2 : OneTestFunctionSuffices) (el : EntirePartialLFunctions) {D : Dat k} {h : k ≤ L} (TL : ∀ S, Adm D h S → TopLevelIdentityConsequence h D.C S)
    (mat : ∀ C', IsNormPullbackCharacters h D.C C' → ∃ A, Mat C' (ovS h D.Sig) A) {S : Finset (AutomorphicTensorProduct.Pl k)} (hS : Adm D h S) : TwistedFunctionalEquations h D.C S := by
  intro C' η ξ ν hN hR hC hU hO
  obtain ⟨A, hA⟩ := mat C' hN
  obtain ⟨R0, -, ⟨ξ0, c0, hc0, hr0, -, -⟩, -⟩ := TL S hS C' η ∅ hN hR
  obtain ⟨u, uS, uN⟩ := hS.2.1
  obtain ⟨w, hw⟩ := AutomorphicTensorProduct.exists_placeUnder_eq h u
  have wm : w ∈ ov h u := BaseChangeAndInduction.mem_placesOver₆.2 hw
  have e : ξ w = ξ0 w := (hC u uS w wm).trans (hc0 u uS w wm).symm
  obtain ⟨-, -, x, hx, ne⟩ := hr0 w (mem_placesOver₂.2 (hw ▸ Finset.mem_union_left _ uS))
  have nu : ¬ ν.Unr w := fun r => ne (by
    have e1 := hO w (mem_placesOver₂.2 (hw ▸ uS)) x hx
    have e2 := r x hx
    rw [Hecke.loc_apply] at e2
    rw [e2, one_mul, e] at e1
    exact e1)
  obtain ⟨T, E, E', uT, l1, l2⟩ := (el L C' _ A ν hA hU ⟨w, fun m => uN (hw ▸ mem_placesOver₂.1 m), nu⟩).exists
  obtain ⟨R, hd, -, H2⟩ := TL S hS C' η (T.image (und h)) hN hR
  obtain ⟨Ψ, sΨ, dΨ, nz⟩ := H2 ξ ν hC hU hO fun w' hw' x' hx' => by
    rw [Hecke.loc_apply]
    refine uT.2.2 w' (fun m => ?_) x' hx'
    exact Finset.disjoint_left.1 hd (mem_placesOver₂.1 hw')
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ m))
  exact o2 L T _ _ E E' Ψ (unC_mul C' uT).1 (unC_mul C' uT).2 l1 l2 sΨ fun m hm =>
    ⟨ent_of m1 sb C' ν hU Ψ sΨ dΨ m hm, nz m hm⟩
end

section
variable {k : Fld} [NumberField k] [IsCMField k]

theorem twistedFunctionalEquations_refl (b1 : DegreeOneBaseCase) (D : Dat k) {S : Finset (AutomorphicTensorProduct.Pl k)} (hS : D.Sig ⊆ S) : TwistedFunctionalEquations (le_refl k) D.C S := by
  intro C' η ξ ν hN hR hC hU hO
  obtain ⟨e1, e2⟩ := isNormPullbackCharacters_refl hN
  rw [e1, e2]
  refine b1 k D ν hU fun v hv vu => ?_
  obtain ⟨-, -, x, hx, ne⟩ := hR v (hS hv)
  have wm : v ∈ ov (le_refl k) v := by rw [LocalBaseChange₃.placesOver_refl₄]; exact Finset.mem_singleton_self v
  have e3 := hO v (mem_placesOver₂.2 (by rw [LocalBaseChange₃.placeUnder_refl₅]; exact hS hv)) x hx
  have e4 := vu x hx
  rw [Hecke.loc_apply] at e4
  rw [e4, one_mul, hC v (hS hv) v wm] at e3
  have e5 : cN (le_refl k) v (show Chr (ptV k v) from η v) = (show Chr (ptV k v) from η v) := LocalBaseChange₃.characterCompNorm_refl _
  exact ne ((DFunLike.congr_fun e5 x).symm.trans e3)

def NCa (k : Fld) [NumberField k] (n : ℕ) : Prop := ∀ (D : Dat k) (L : Fld) [NumberField L] (h : k ≤ L) (S : Finset (AutomorphicTensorProduct.Pl k)),
  k.relfinrank L ≤ n → Adm D h S → TwistedFunctionalEquations h D.C S

theorem voronoi_and_dual_of_induction (m2 : M2) (iz : TateIntegralCharacterIsolation) (hv : FieldsToEtaleAlgebras) (de : DualDatumExists) {n : ℕ} (IH : NCa k n) (D : Dat k) {L : Fld} [NumberField L] {h : k ≤ L}
    {S : Finset (AutomorphicTensorProduct.Pl k)} (hS : Adm D h S) {j : ℕ} (hj : j ≤ n) : VoronoiFormula D.C S j ∧ VoronoiFormula D.C.dual S j := by
  obtain ⟨u, m, -⟩ := hS.2.1
  obtain ⟨D', e1, e2, -⟩ := de k D
  refine ⟨hv k D.C S j ⟨u, m⟩ fun L' _ h' r sp => VF_of_NC_of_IsoZ m2 iz (IH D L' h' S (r.trans hj) ⟨hS.1, hS.2.1, sp⟩),
    hv k D.C.dual S j ⟨u, m⟩ fun L' _ h' r sp => VF_of_NC_of_IsoZ m2 iz ?_⟩
  have := IH D' L' h' S (r.trans hj) ⟨e2 ▸ hS.1, by rw [e2]; exact hS.2.1, sp⟩
  rwa [e1] at this

theorem top_of (g : GeometricSide) (sp : SpectralSidesAgree₂) (ht : InductionTopLevelStatement) (m2 : M2) (iz : TateIntegralCharacterIsolation) (hv : FieldsToEtaleAlgebras) (de : DualDatumExists) (hB : Base k) {n : ℕ} (IH : NCa k n)
    (D : Dat k) {L : Fld} [NumberField L] {h : k ≤ L} (r : k.relfinrank L = n + 1) (two : 2 ≤ k.relfinrank L) {S : Finset (AutomorphicTensorProduct.Pl k)}
    (hS : Adm D h S) : TopLevelIdentityConsequence h D.C S :=
  ht g sp k hB D L h S two hS.1 hS.2.1 hS.2.2 fun j hj => voronoi_and_dual_of_induction m2 iz hv de IH D hS (by omega)

theorem eq_of_one {L : Fld} (h : k ≤ L) (r : k.relfinrank L = 1) : L = k :=
  le_antisymm (IntermediateField.relfinrank_eq_one_iff.1 r) h

theorem twistedFunctionalEquations_all_degrees (g : GeometricSide) (sp : SpectralSidesAgree₂) (ht : InductionTopLevelStatement) (m1 : M1) (m2 : M2) (sb : SchwartzTwoVariableClosure) (o2 : OneTestFunctionSuffices) (iz : TateIntegralCharacterIsolation) (hv : FieldsToEtaleAlgebras) (de : DualDatumExists)
    (a1 : ConverseTheoremAutomorphy) (mv : Mov) (el : EntirePartialLFunctions) (b1 : DegreeOneBaseCase) (hB : Base k) (n : ℕ) : NCa k n := by
  induction n with
  | zero =>
    intro D L _ h S r
    exact absurd (CMBaseChange.relfinrank_pos_of_le h) (by omega)
  | succ n IH =>
    intro D L _ h S r hS
    by_cases r' : k.relfinrank L ≤ n
    · exact IH D L h S r' hS
    have e : k.relfinrank L = n + 1 := by omega
    by_cases o : k.relfinrank L = 1
    · obtain rfl := eq_of_one h o
      exact twistedFunctionalEquations_refl b1 D hS.1
    have two : 2 ≤ k.relfinrank L := by have := CMBaseChange.relfinrank_pos_of_le h; omega
    have TL : ∀ S, Adm D h S → TopLevelIdentityConsequence h D.C S := fun S' a => top_of g sp ht m2 iz hv de hB IH D e two a
    exact twistedFunctionalEquations_of_admissible m1 sb o2 el TL (fun C' hN => mat_of a1 mv TL (fun v m => hS.2.2 v (hS.1 m)) hN) hS

theorem core_one (D : Dat k) : ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ rank A = 2 ∧
    (∀ w, und (le_refl k) w ∉ D.Sig → SphI A w ∧ satI A w = (satI {D.π} (und (le_refl k) w)).map (· ^ fd (le_refl k) w)) ∧
    ∀ φ, isobaricInfinitesimalCharacter A φ = isobaricInfinitesimalCharacter {D.π} (φ.comp (incl (le_refl k))) := by
  refine ⟨{D.π}, fun π m => ?_, ?_, fun w hw => ?_, fun φ => ?_⟩
  · rw [Multiset.mem_singleton.1 m]; exact D.uni
  · simp [AutomorphicTensorProduct.rank, D.two]
  · rw [LocalBaseChange₃.placeUnder_refl₅] at hw ⊢
    refine ⟨(D.sph w hw).1, ?_⟩
    rw [LocalBaseChange₃.fd_refl]; simp
  · rw [LocalBaseChange₃.incl_refl]; rfl

theorem core_top (ne : NEx) (ie : InfinitesimalCharacterDetermination) (a1 : ConverseTheoremAutomorphy) (mv : Mov) (D : Dat k) {L : Fld} [NumberField L] (h : k ≤ L)
    (hs : ∀ v ∈ D.Sig, SplitIn h v) (TL : ∀ S, Adm D h S → TopLevelIdentityConsequence h D.C S) (NCS : ∀ S, Adm D h S → TwistedFunctionalEquations h D.C S) :
    ∃ A : Isob L, AutomorphicTensorProduct.Unit A ∧ rank A = 2 ∧ (∀ w, und h w ∉ D.Sig → SphI A w ∧ satI A w = (satI {D.π} (und h w)).map (· ^ fd h w)) ∧
      ∀ φ, isobaricInfinitesimalCharacter A φ = isobaricInfinitesimalCharacter {D.π} (φ.comp (incl h)) := by
  letI := (incl h).toAlgebra
  haveI : IsTotallyComplex L := CMBaseChange.isTotallyComplex_of_extension (K := k) (L := L) inferInstance
  obtain ⟨C', iN, iU, -, iA⟩ := ne k L h D.C
  obtain ⟨l', t', ar, hf⟩ := iA D.l D.t D.arch
  obtain ⟨A, hA⟩ := mat_of a1 mv TL hs iN
  obtain ⟨u, n, su⟩ := split_ex h D.Sig
  have ad := Adm_insert_of_splitIn hs n su
  obtain ⟨η, hη⟩ := eta_ex k
  obtain ⟨R, -, ⟨ξ, c, hc, hr, -, -⟩, -⟩ := TL _ ad C' η ∅ iN fun v _ => hη v
  have sub : ovS h D.Sig ⊆ ovS h (insert u D.Sig) := fun w m =>
    mem_placesOver₂.2 (Finset.mem_insert_of_mem (mem_placesOver₂.1 m))
  refine ⟨A, hA.1, hA.2.1, fun w hw => ?_, hf D.π A D.par fun φ w => ie L C' l' t' (ovS h (insert u D.Sig)) ξ A ar (mat_mono sub hA)
    (fun w m => hr w (mem_placesOver₂.2 (Finset.mem_union_left _ (mem_placesOver₂.1 m))))
    (fun ν hU hO => NCS _ ad C' η ξ ν iN (fun v _ => hη v) hc hU hO) φ w⟩
  obtain ⟨a, b⟩ := hA.2.2 w fun m => hw (mem_placesOver₂.1 m)
  refine ⟨a, ?_⟩
  rw [b, (D.sph _ hw).2, (iU w).1, (iU w).2]
  simp
end
end CyclicBaseChange.E.CharactersOverExtension
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction CharactersOverExtension

theorem nEx : NEx := CharactersOverExtension.nEx

theorem asm (I : AutomorphicTensorProduct.In) : Asm := fun sb m1 m2 o2 iz ne hv ht a1 mv el b1 ie g sp de k _ _ hB D L _ h hs => by
  have NA := twistedFunctionalEquations_all_degrees g sp ht m1 m2 sb o2 iz hv de a1 mv el b1 hB
  by_cases o : k.relfinrank L = 1
  · obtain rfl := eq_of_one h o
    exact core_one D
  have p := CMBaseChange.relfinrank_pos_of_le h
  have two : 2 ≤ k.relfinrank L := by omega
  have r : k.relfinrank L = (k.relfinrank L - 1) + 1 := by omega
  exact core_top ne ie a1 mv D h hs (fun S a => top_of g sp ht m2 iz hv de hB (NA _) D r two a)
    (fun S a => NA _ D L h S le_rfl a)
end CyclicBaseChange.E
end
end
