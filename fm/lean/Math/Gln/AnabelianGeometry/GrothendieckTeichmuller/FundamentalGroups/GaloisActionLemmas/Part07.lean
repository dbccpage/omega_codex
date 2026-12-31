import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial

namespace EquivariantTuples

variable {K : Type} [Field K] {I J : Type}

theorem eq_of_rep_same_tuple {X : Type} [TopologicalSpace X] {l l2 : C(X, M J)} {f : X → J → ℂ}
    (hl : Rep l f) (hl2 : Rep l2 f) : l = l2 := by
  refine ContinuousMap.ext fun x => ?_
  obtain ⟨a, ha, hx⟩ := hl x
  obtain ⟨b, hb, hx2⟩ := hl2 x
  rw [hx, hx2, Subtype.ext (ha.trans hb.symm)]

theorem notMem_range_of_puncturedLine_eq {ι : K →+* ℂ} {S : I ↪ K} (x : PuncturedLine (cf ι S)) {u : K} (hu : x.1 = ι u) :
    u ∉ Set.range S := by
  rintro ⟨i, hi⟩
  exact x.2 ⟨i, by rw [hu, ← hi]; rfl⟩

def consTuple (S : I ↪ K) (u : K) (hu : u ∉ Set.range S) : Option I ↪ K :=
  ⟨fun o => o.elim u S, by
    rintro (_ | i) (_ | k) h
    · rfl
    · exact (hu ⟨k, h.symm⟩).elim
    · exact (hu ⟨i, h⟩).elim
    · exact congrArg some (S.injective h)⟩

theorem inc_eq_pt_consTuple {ι : K →+* ℂ} {S : I ↪ K} (x : PuncturedLine (cf ι S)) {u : K} (hu : x.1 = ι u) :
    inc (cf ι S) x = pt ι (consTuple S u (notMem_range_of_puncturedLine_eq x hu)) := by
  show mk (lineToConf _ x) = mk (cf ι _)
  congr 1
  apply Subtype.ext
  funext o
  cases o
  · exact hu
  · rfl

theorem profinitePathMap_inc_mem_consTuple {ι : K →+* ℂ} {S : I ↪ K} {x y : PuncturedLine (cf ι S)} {u v : K} (hx : x.1 = ι u)
    (hy : y.1 = ι v) {p : G (PuncturedLine (cf ι S))} (hp : p ∈ P x y) :
    profinitePathMap (inc _) p ∈ P (pt ι (consTuple S u (notMem_range_of_puncturedLine_eq x hx))) (pt ι (consTuple S v (notMem_range_of_puncturedLine_eq y hy))) := by
  have := P.map (inc (cf ι S)) hp
  rwa [inc_eq_pt_consTuple x hx, inc_eq_pt_consTuple y hy] at this

theorem exists_polynomial_map_eq_pt {ι : K →+* ℂ} {S : I ↪ K} {h : J → K[X]} {L : C(PuncturedLine (cf ι S), M J)}
    (hL : Rep L (fun z j => (h j).eval₂ ι z.1)) (x : PuncturedLine (cf ι S)) {u : K} (hx : x.1 = ι u) :
    ∃ b : J ↪ K, L x = pt ι b := by
  obtain ⟨a, ha, hLx⟩ := hL x
  have hb : ∀ j, a.1 j = ι ((h j).eval u) := by
    intro j
    rw [ha]
    show (h j).eval₂ ι x.1 = _
    rw [hx, eval₂_hom]
  refine ⟨⟨fun j => (h j).eval u, fun j k hjk => a.2 (by rw [hb, hb]; exact congrArg ι hjk)⟩, ?_⟩
  rw [hLx]
  show mk a = mk (cf ι _)
  congr 1
  exact Subtype.ext (funext hb)


def puncturedLineInclusion (ρ : K →+* ℂ) (S : I ↪ K) {I0 : Type} (j : I0 ↪ I) :
    C(PuncturedLine (cf ρ S), PuncturedLine (cf ρ (j.trans S))) :=
  ⟨fun z => ⟨z.1, fun ⟨i, hi⟩ => z.2 ⟨j i, hi⟩⟩, continuous_subtype_val.subtype_mk _⟩

theorem puncturedLineInclusion_inc (ρ : K →+* ℂ) (S : I ↪ K) {I0 : Type} (j : I0 ↪ I) :
    (inc (cf ρ (j.trans S))).comp (puncturedLineInclusion ρ S j) =
      (fg (Function.Embedding.optionMap j)).comp (inc (cf ρ S)) := by
  refine ContinuousMap.ext fun z => ?_
  show mk _ = mk (forgetConfiguration _ (lineToConf _ z))
  congr 1
  apply Subtype.ext
  funext o
  cases o <;> rfl

theorem isEquivariantTuple_of_trans (hRP : RootsDescendAlongEmbedding) {B : Fam} {ι σ : K →+* ℂ} {E : Fam} (hP : Pre ι σ E B) [Finite I]
    (S : I ↪ K) (h : J → K[X]) (I0 : Type) (j : I0 ↪ I) (hcol : Col (j.trans S) h)
    (hqs : IsEquivariantTuple ι σ E (j.trans S) h) : IsEquivariantTuple ι σ E S h := by
  have : Finite I0 := Finite.of_injective j j.injective
  intro l l' hl hl' u v x y x' y' hx hy hx' hy' p hp p' hp' hE
  obtain ⟨L, hL⟩ := (hRP K ι I0 J (j.trans S) h).1 hcol
  obtain ⟨L', hL'⟩ := (hRP K σ I0 J (j.trans S) h).1 hcol
  have el : l = L.comp (puncturedLineInclusion ι S j) := eq_of_rep_same_tuple hl fun z => hL (puncturedLineInclusion ι S j z)
  have el' : l' = L'.comp (puncturedLineInclusion σ S j) := eq_of_rep_same_tuple hl' fun z => hL' (puncturedLineInclusion σ S j z)
  rw [el, el', profinitePathMap_comp, profinitePathMap_comp]
  refine hqs L L' hL hL' u v _ _ _ _ hx hy hx' hy' _ (P.map _ hp) _ (P.map _ hp') ?_
  rw [← profinitePathMap_comp, ← profinitePathMap_comp, puncturedLineInclusion_inc, puncturedLineInclusion_inc, profinitePathMap_comp, profinitePathMap_comp, ← hE]
  exact (hP.forgetAux (Option I) (Option I0) _ _ _ _ (profinitePathMap_inc_mem_consTuple hx hy hp)).symm

theorem isEquivariantTuple_comp (hRP : RootsDescendAlongEmbedding) {B : Fam} {ι σ : K →+* ℂ} {E : Fam} (hP : Pre ι σ E B) [Finite I]
    [Finite J] (S : I ↪ K) (h : J → K[X]) (J0 : Type) (k : J0 ↪ J) (hcol : Col S h)
    (hqs : IsEquivariantTuple ι σ E S h) : IsEquivariantTuple ι σ E S (h ∘ k) := by
  intro l l' hl hl' u v x y x' y' hx hy hx' hy' p hp p' hp' hE
  obtain ⟨L, hL⟩ := (hRP K ι I J S h).1 hcol
  obtain ⟨L', hL'⟩ := (hRP K σ I J S h).1 hcol
  have hc : ∀ {ρ : K →+* ℂ} {L : C(PuncturedLine (cf ρ S), M J)}, Rep L (fun z j => (h j).eval₂ ρ z.1) →
      Rep ((fg k).comp L) (fun z j => ((h ∘ k) j).eval₂ ρ z.1) := by
    intro ρ L hL z
    obtain ⟨a, ha, hz⟩ := hL z
    refine ⟨forgetConfiguration k a, ?_, ?_⟩
    · show (fun i => a.1 (k i)) = _
      rw [ha]; rfl
    · rw [ContinuousMap.comp_apply, hz]; rfl
  have el : l = (fg k).comp L := eq_of_rep_same_tuple hl (hc hL)
  have el' : l' = (fg k).comp L' := eq_of_rep_same_tuple hl' (hc hL')
  obtain ⟨bu, hbu⟩ := exists_polynomial_map_eq_pt hL x hx
  obtain ⟨bv, hbv⟩ := exists_polynomial_map_eq_pt hL y hy
  have hmem : profinitePathMap L p ∈ P (pt ι bu) (pt ι bv) := by
    have := P.map L hp
    rwa [hbu, hbv] at this
  rw [el, el', profinitePathMap_comp, profinitePathMap_comp, ← hqs L L' hL hL' u v x y x' y' hx hy hx' hy' p hp p' hp' hE]
  exact (hP.forgetAux J J0 k bu bv _ hmem).symm

def tautologicalIndex (S : I ↪ K) (h : J → K[X]) (H : ∀ j, h j = X ∨ ∃ i, h j = C (S i)) (j : J) :
    Option I :=
  @dite _ (h j = X) (Classical.propDecidable _) (fun _ => none)
    (fun hj => some (Classical.choose ((H j).resolve_left hj)))

theorem tautologicalIndex_spec (S : I ↪ K) (h : J → K[X]) (H : ∀ j, h j = X ∨ ∃ i, h j = C (S i))
    (ρ : K →+* ℂ) (z : ℂ) (j : J) :
    (h j).eval₂ ρ z = (tautologicalIndex S h H j).elim z (fun i => ρ (S i)) := by
  unfold tautologicalIndex
  split
  · rename_i hj
    rw [hj, eval₂_X]
    rfl
  · rename_i hj
    have hs := Classical.choose_spec ((H j).resolve_left hj)
    exact (congrArg (eval₂ ρ z) hs).trans (eval₂_C _ _)

theorem isEquivariantTuple_of_X_or_C {B : Fam} {ι σ : K →+* ℂ} {E : Fam} (hP : Pre ι σ E B) [Finite I]
    (S : I ↪ K) (h : J → K[X]) (H : ∀ j, h j = X ∨ ∃ i, h j = C (S i)) : IsEquivariantTuple ι σ E S h := by
  intro l l' hl hl' u v x y x' y' hx hy hx' hy' p hp p' hp' hE
  have hinj : Function.Injective (tautologicalIndex S h H) := by
    intro j k hjk
    obtain ⟨a, ha, -⟩ := hl x
    apply a.2
    rw [ha]
    show (h j).eval₂ ι x.1 = (h k).eval₂ ι x.1
    rw [tautologicalIndex_spec S h H, tautologicalIndex_spec S h H, hjk]
  let e : J ↪ Option I := ⟨tautologicalIndex S h H, hinj⟩
  have hc : ∀ {ρ : K →+* ℂ} (l : C(PuncturedLine (cf ρ S), M J)), Rep l (fun z j => (h j).eval₂ ρ z.1) →
      l = (fg e).comp (inc (cf ρ S)) := by
    intro ρ l hl
    refine eq_of_rep_same_tuple hl fun z => ⟨forgetConfiguration e (lineToConf _ z), ?_, rfl⟩
    funext j
    show _ = (h j).eval₂ ρ z.1
    rw [tautologicalIndex_spec S h H]
    rfl
  rw [hc l hl, hc l' hl', profinitePathMap_comp, profinitePathMap_comp, ← hE]
  exact (hP.forgetAux (Option I) J e _ _ _ (profinitePathMap_inc_mem_consTuple hx hy hp)).symm

theorem fundamentalGroupAction_fifth_holds : EquivarianceMonotone := by
  intro _ hRP B K _ ι σ E hP I J _ _ S h
  exact ⟨fun I0 j hcol hqs => isEquivariantTuple_of_trans hRP hP S h I0 j hcol hqs,
    fun J0 k hcol hqs => isEquivariantTuple_comp hRP hP S h J0 k hcol hqs,
    fun H => isEquivariantTuple_of_X_or_C hP S h H⟩

end EquivariantTuples
end PadicSections.GrothendieckTeichmullerTheory
