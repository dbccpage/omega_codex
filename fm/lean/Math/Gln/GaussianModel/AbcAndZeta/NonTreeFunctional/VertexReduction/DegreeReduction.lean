import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexModels.Grouping
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Uncrossing.PlanarTensorNetwork

open Finset Classical
open Fintype (card)

namespace PlaneNet

open VertexModel

variable {R A D H : Type} [CommRing R] [Fintype D] {n q e : ℕ}

theorem partitionFunction_legDarts {ne} (F : List D → R) (x) :
    (ofShapes D (fun _ : Unit => legDarts Empty (q + 1)) ne).partitionFunction
      (fun r => F (.ofFn r.2)) (legLetters x) = F (.ofFn x) := by
  let 𝒯 := ofShapes D (fun _ : Unit => legDarts Empty (q + 1)) ne
  have len : (legDarts Empty (q + 1)).length = q + 1 := List.length_ofFn
  let r : 𝒯.Site := ⟨(), x ∘ .cast len⟩
  have letters : .ofList (𝒯.lettersAt r) = legLetters (A := Empty) x := by
    rw [legLetters, dartLabelMultiset, Fin.univ_val_map]
    exact congrArg _ <| List.ext_getElem (by simp [𝒯, len])
      (by simp [𝒯, r, legDarts, Fin.cast, -List.ofFn_succ])
  have single : {r} ∈ 𝒯.configurations (legLetters x) := by
    simp [mem_configurations, PairsUp, letters]
  have only (K) (hK : K ∈ 𝒯.configurations (legLetters x)) : K = {r} := by
    have := Nonempty.intro (x 0)
    obtain ⟨η, inside, outside⟩ := formsDiscs_legDarts.formsMaps_ofShapes.exists_edge_data hK
    have same : ∀ s ∈ K, s = r := fun ⟨_, δ⟩ hs => congrArg (Sigma.mk ()) <| funext fun i => by
      have leg : (legDarts Empty (q + 1)).get i = (.inl (i.cast len), false) := List.get_ofFn ..
      simpa only [leg, outside] using! inside _ hs _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    obtain ⟨s, hs, -⟩ := exists_mem_lettersAt_leg hK 0
    exact eq_singleton_iff_unique_mem.2 ⟨by rwa [← same s hs], same⟩
  have all : 𝒯.configurations (legLetters x) = {{r}} := eq_singleton_iff_unique_mem.2 ⟨single, only⟩
  rw [partitionFunction, all, sum_singleton, prod_singleton]
  exact congrArg F (List.ofFn_congr len _)

section
variable {C : Type} [Fintype C] {M : C → List (Dart (Fin (e + 1) ⊕ A))}
  {Γ : ∀ c, PlaneGraph n (M c).length}

variable {ne : ∀ p, substitute Γ p ≠ []}

local notation "𝒮" => ofShapes D (substitute Γ) ne

variable {c : C} (y : Fin (M c).length ⊕ (Γ c).Edge → D)

def graphSite (v : (Γ c).Vertex) : Σ p, Fin (substitute Γ p).length → D :=
  ⟨⟨c, v⟩, fun i => y (((Γ c).darts v).get (i.cast (List.length_map _))).1⟩

omit [Fintype D] [Fintype C] in
theorem ofFn_graphSite (v) : .ofFn (graphSite y v).2 = ((Γ c).darts v).map (y ·.1) :=
  List.ext_getElem (by simp [graphSite]) (by simp [graphSite])

def graphSites : Finset (Σ p, Fin (substitute Γ p).length → D) :=
  ⟨univ.1.map (graphSite y), univ.nodup.map fun _ _ eq => by simpa [graphSite] using congr($eq.1)⟩

omit [Fintype D] [Fintype C] in
theorem graphSite_mem (v) : graphSite y v ∈ graphSites y := Multiset.mem_map_of_mem _ (mem_univ v)

theorem graphSites_mem : graphSites y ∈
    (𝒮).configurations ((dartLabelMultiset (M c).get (y ∘ .inl)).map (.map dartInl id)) := by
  let letter (d) := (placeDart Γ c d, y d.1)
  have flip_letter : Function.Semiconj letter Dart.flip flipLetter :=
    fun d => Prod.ext (semiconj_graft _ _ d) rfl
  have letters (v) : (𝒮).lettersAt (graphSite y v) = ((Γ c).darts v).map letter :=
    List.ext_getElem (by simp [graphSite]) (by simp [graphSite, letter])
  have inside : (graphSites y).1.bind ((𝒮).lettersAt ·) = (dartsOf (Γ c).darts).map letter := by
    simp only [map_sum_coe, ← letters]
    exact Multiset.bind_map ..
  rw [mem_configurations, PairsUp, inside, excess_map_eq flip_letter (Γ c).planar.excess_eq]
  simp [dartLabelMultiset, legDarts, letter, graft, Function.comp_def, Prod.map, renameEdges, dartInl]

theorem existsUnique_graphSites [Nonempty D] {x K γ} (maps : FormsMaps (𝒮).darts γ)
    (hK : K ∈ (𝒮).configurations (legLetters x)) {v l} (hs : ⟨⟨c, v⟩, l⟩ ∈ K) :
    ∃! y : _ ⊕ (Γ c).Edge → D, graphSites y ⊆ K ∧ ⟨⟨c, v⟩, l⟩ ∈ graphSites y := by
  obtain ⟨η, hη, -⟩ := maps.exists_edge_data hK
  let y (a) := η (placeDart Γ c (a, false)).1
  have data {w l} (hs : ⟨⟨c, w⟩, l⟩ ∈ K) : graphSite y w = ⟨⟨c, w⟩, l⟩ :=
    congrArg (Sigma.mk _) <| funext fun i => by
      have shown := hη _ hs _ (List.getElem_mem (n := i) (by simpa using i.2))
      simpa [y] using! shown.symm
  have closes : ClosesInside (substitute Γ ∘ fun s : K => s.1.1) := by
    simpa only [darts_ofShapes] using! (closes_of_mem_configurations hK).closesInside
  have whole (w) : graphSite y w ∈ K := by
    have occurs : 0 < #{s : K | s.1.1 = ⟨c, w⟩} :=
      card_fibre_substitute closes c v w ▸ card_pos.2 ⟨⟨_, hs⟩, (mem_filter_univ _).2 rfl⟩
    obtain ⟨⟨⟨p, l⟩, mem⟩, at_w⟩ := card_pos.1 occurs
    obtain rfl : p = ⟨c, w⟩ := (mem_filter.1 at_w).2
    exact data mem ▸ mem
  refine ⟨y, ⟨Multiset.forall_mem_map_iff.2 fun w _ => whole w, data hs ▸ graphSite_mem y v⟩,
    fun y' ⟨inside, _⟩ => funext fun a => ?_⟩
  obtain ⟨w, hw⟩ := (Γ c).exists_mem_iff (d := (a, false)).2 fun _ => rfl
  have site : graphSite y w = graphSite y' w := data (inside (graphSite_mem y' w))
  have same : ((Γ c).darts w).map (y ·.1) = ((Γ c).darts w).map (y' ·.1) := by
    rw [← ofFn_graphSite, ← ofFn_graphSite, site]
  exact (List.map_inj_left.1 same _ hw).symm

end

variable [Fintype H] [Nonempty D] {M : H → List (Dart (Fin (e + 1) ⊕ A))}
  {ne : ∀ h, M h ≠ []}

theorem FormsDiscs.partitionFunction_substitute (discs : FormsDiscs M) {T : H → Type}
    [∀ h, Fintype (T h)] {F : Sigma T → List D → R} {Γ : ∀ c : Sigma T, PlaneGraph n (M c.1).length}
    {table : ∀ c, (Γ c).Vertex → List D → R} {ne' : ∀ p, PlaneNet.substitute Γ p ≠ []}
    (value : ∀ c y, F c (.ofFn y) = (Γ c).value (table c) y) (x) :
    (ofShapes D (PlaneNet.substitute Γ) ne').partitionFunction
        (fun s => table s.1.1 s.1.2 (.ofFn s.2)) (legLetters x) =
      (ofShapes D M ne).partitionFunction (fun r => ∑ ν, F ⟨r.1, ν⟩ (.ofFn r.2))
        (legLetters x) := by
  let 𝒮 := ofShapes D (PlaneNet.substitute Γ) ne'
  let 𝒯 := ofShapes D M ne
  let entry (s : 𝒮.Site) := table s.1.1 s.1.2 (.ofFn s.2)
  let Q := Σ r : 𝒯.Site, Σ ν, (Γ ⟨r.1, ν⟩).Edge → D
  let part (q : Q) : Finset 𝒮.Site := graphSites (c := ⟨q.1.1, q.2.1⟩) (Sum.elim q.1.2 q.2.2)
  have maps : FormsMaps 𝒮.darts 0 :=
    ((discs.comp Sigma.fst fun _ => rfl).substitute Γ).formsMaps_ofShapes
  have once (K) (hK : K ∈ 𝒮.configurations (legLetters x)) :
      ∀ s ∈ K, ∃! q, part q ⊆ K ∧ s ∈ part q := by
    rintro ⟨⟨⟨h, ν⟩, v⟩, l⟩ hs
    obtain ⟨y, hy, only⟩ := existsUnique_graphSites maps hK hs
    refine ⟨⟨⟨h, y ∘ .inl⟩, ν, y ∘ .inr⟩, by simpa [part] using hy, ?_⟩
    rintro ⟨⟨h', δ⟩, ν', η⟩ hq
    obtain ⟨v, -, ⟨⟩⟩ := Multiset.mem_map.1 hq.2
    obtain rfl := only _ hq
    rfl
  let shown (q : Q) : Multiset (Dart (_ ⊕ A ⊕ Σ c, (Γ c).Edge) × D) :=
    (Multiset.ofList (𝒯.lettersAt q.1)).map (.map dartInl id)
  have boundary (q : Q) : part q ∈ 𝒮.configurations (shown q) := by
    simpa [shown, 𝒯, dartLabelMultiset, Function.comp_def] using!
      graphSites_mem (Γ := Γ) (c := ⟨q.1.1, q.2.1⟩) (Sum.elim q.1.2 q.2.2)
  have nonempty (q) : (part q).Nonempty := ⟨_, graphSite_mem _ (Classical.arbitrary _)⟩
  let ℒ : Finset (Finset Q) := {L | 𝒯.PairsUp (legLetters x) (L.1.map Sigma.fst)}
  have paired_iff (L : Finset Q) :
      excess flipLetter (L.1.bind shown) = excess flipLetter (legLetters x) ↔ L ∈ ℒ := by
    rw [mem_filter_univ, PairsUp, iff_comm, ← excess_map_eq_iff (τ := flipLetter) (fun _ => by rfl)
      ((injective_dartInl (A := A) (B := Σ c, (Γ c).Edge)).prodMap Function.injective_id)]
    simp [𝒯, shown, dartLabelMultiset, Multiset.bind_map, Multiset.map_bind, Function.comp_def]
    rfl
  let partsIn (K : Finset 𝒮.Site) : Finset Q := {q | part q ⊆ K}
  have bij : Set.BijOn partsIn (𝒮.configurations (legLetters x)) ℒ := by
    convert maps.bijOn_parts boundary nonempty Subset.rfl once fun _ hK _ => hK using 1
    · ext
      simp [partsIn]
    · exact Set.ext fun L => (paired_iff L).symm
  have prod_eq (K) (hK : K ∈ 𝒮.configurations (legLetters x)) :
      ∏ s ∈ K, entry s = ∏ q ∈ partsIn K, ∏ s ∈ part q, entry s := by
    rw [prod_eq_multiset_prod K, ← bind_filter_subset (once K hK), Multiset.map_bind,
      Multiset.prod_bind]
    simp only [← prod_eq_multiset_prod, partsIn]
    congr!
  have sum_eq (r : 𝒯.Site) : ∑ y, ∏ s ∈ part ⟨r, y⟩, entry s = ∑ ν, F ⟨r.1, ν⟩ (.ofFn r.2) := by
    simp only [Fintype.sum_sigma, value ⟨_, _⟩, part, graphSites, prod_mk, Multiset.map_map,
      Function.comp_def, entry, ofFn_graphSite]
    rfl
  calc 𝒮.partitionFunction entry (legLetters x)
    _ = ∑ L ∈ ℒ, ∏ q ∈ L, ∏ s ∈ part q, entry s :=
      sum_nbij partsIn bij.mapsTo bij.injOn bij.surjOn prod_eq
    _ = 𝒯.partitionFunction (fun r => ∑ y, ∏ s ∈ part ⟨r, y⟩, entry s) (legLetters x) :=
      (discs.formsMaps_ofShapes.partitionFunction_sum (∏ s ∈ part ·, entry s)).symm
    _ = 𝒯.partitionFunction (fun r => ∑ ν, F ⟨r.1, ν⟩ (.ofFn r.2)) (legLetters x) := by
      simp only [sum_eq]

end PlaneNet
