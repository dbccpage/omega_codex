import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexModels.Defs

open Finset Classical

namespace PlaneNet

variable {E E' D D' R : Type} [CommRing R]

theorem prod_sum_eq_sum_sections {S : Type} [Fintype S] {Y : S → Type} [∀ r, Fintype (Y r)]
    (K : Finset S) (t : Sigma Y → R) :
    ∏ r ∈ K, ∑ y, t ⟨r, y⟩ = ∑ L : Finset (Sigma Y) with L.1.map Sigma.fst = K.1, ∏ q ∈ L, t q := by
  have inj (p : ∀ r : K, Y r) : (fun r : K => (⟨r, p r⟩ : Sigma Y)).Injective :=
    fun _ _ eq => Subtype.ext congr($eq.1)
  let graph (p) : Finset (Sigma Y) := ⟨_, univ.nodup.map (inj p)⟩
  rw [← prod_coe_sort, prod_univ_sum]
  refine sum_nbij graph (fun p _ => ?maps) (fun p _ p' _ same => funext fun r => ?injective)
    (fun L hL => ?onto) (by simp [graph, prod_eq_multiset_prod])
  case maps => exact (mem_filter_univ _).2 ((Multiset.map_map ..).trans (map_val_univ K))
  case injective =>
    have mem : ⟨r, p r⟩ ∈ graph p' := same ▸ Multiset.mem_map.2 ⟨r, mem_univ r, rfl⟩
    obtain ⟨r', -, eq⟩ := Multiset.mem_map.1 mem
    obtain rfl : r' = r := Subtype.ext congr($eq.1)
    simpa using eq.symm
  case onto =>
    obtain ⟨σ, range, hσ⟩ := exists_map_univ_eq ((mem_filter.1 hL).2.trans (map_val_univ K).symm)
    choose p hp using fun r : K => (hσ r ▸ ⟨_, rfl⟩ : ∃ y, σ r = ⟨r, y⟩)
    exact ⟨p, by simp, val_injective (by simpa [graph, ← hp] using range)⟩

theorem bind_filter_subset {S T : Type} [Fintype T] {part : T → Finset S} {K : Finset S}
    (once : ∀ s ∈ K, ∃! q, part q ⊆ K ∧ s ∈ part q) :
    (univ.filter (part · ⊆ K)).1.bind (part · |>.1) = K.1 := by
  have apart : Set.PairwiseDisjoint (univ.filter (part · ⊆ K)) part := fun q hq q' hq' ne =>
    disjoint_left.2 fun s hs hs' => ne ((once s (by grind)).unique (by grind) (by grind))
  rw [← disjiUnion_val _ _ apart, val_inj]
  grind [ExistsUnique]

namespace VertexModel

section
variable {Λ A : Type} [Fintype Λ] {𝒮 : VertexModel (Λ ⊕ A) D} {γ : ℕ} {x : Λ → D}
  (maps : FormsMaps 𝒮.darts γ)
include maps

theorem _root_.PlaneNet.FormsMaps.bijOn_parts {T : Type} [Fintype T]
    {part : T → Finset 𝒮.Site} {shown}
    (mem : ∀ q, part q ∈ 𝒮.configurations (shown q)) (ne : ∀ q, (part q).Nonempty) {𝒦 : Set _}
    (subset : 𝒦 ⊆ 𝒮.configurations (legLetters x))
    (once : ∀ K ∈ 𝒦, ∀ s ∈ K, ∃! q, part q ⊆ K ∧ s ∈ part q)
    (all : ∀ K ∈ 𝒮.configurations (legLetters x), (∀ s ∈ K, ∃ q, part q ⊆ K ∧ s ∈ part q) → K ∈ 𝒦) :
    Set.BijOn (fun K => univ.filter (part · ⊆ K)) 𝒦
      {L | excess flipLetter (L.1.bind shown) = excess flipLetter (legLetters x)} := by
  have union (L : Finset T) : excess flipLetter (L.1.bind shown) =
      excess flipLetter ((L.1.bind (part · |>.1)).bind (𝒮.lettersAt ·)) := by
    rw [Multiset.bind_assoc]
    exact (map_sum _ shown L).trans
      ((sum_congr rfl fun q _ => (mem_configurations.1 (mem q)).symm).trans (map_sum ..).symm)
  refine ⟨fun K hK => ?maps, fun K hK K' hK' same => ?injective, fun L hL => ?onto⟩
  case maps =>
    rw [Set.mem_ofPred, union, bind_filter_subset (once K hK)]
    exact mem_configurations.1 (subset hK)
  case injective =>
    rw [← val_inj, ← bind_filter_subset (once K hK), ← bind_filter_subset (once K' hK')]
    exact congr($(same).1.bind _)
  case onto =>
    have paired : 𝒮.PairsUp (legLetters x) _ := (union L).symm.trans hL
    let K : Finset _ := ⟨_, maps.nodup paired⟩
    have mem_iff (s) : s ∈ K ↔ ∃ q ∈ L, s ∈ part q := Multiset.mem_bind
    have inside (q) (hq : q ∈ L) : part q ⊆ K := fun s hs => (mem_iff s).2 ⟨q, hq, hs⟩
    have hK : K ∈ 𝒦 := all K (mem_configurations.2 paired) (by grind)
    refine ⟨K, hK, Finset.ext fun q => (mem_filter_univ q).trans ⟨fun sub => ?_, inside q⟩⟩
    obtain ⟨s, hs⟩ := ne q
    obtain ⟨q', hq', hs'⟩ := (mem_iff s).1 (sub hs)
    rwa [(once K hK s (sub hs)).unique ⟨sub, hs⟩ ⟨inside q' hq', hs'⟩]

theorem _root_.PlaneNet.FormsMaps.partitionFunction_sum {Y : 𝒮.Site → Type} [∀ r, Fintype (Y r)]
    (t : Sigma Y → R) : 𝒮.partitionFunction (fun r => ∑ y, t ⟨r, y⟩) (legLetters x) =
      ∑ L : Finset (Sigma Y) with 𝒮.PairsUp (legLetters x) (L.1.map Sigma.fst), ∏ q ∈ L, t q := by
  simp only [partitionFunction, prod_sum_eq_sum_sections, sum_filter]
  refine sum_comm.trans (sum_congr rfl fun L _ => ?_)
  split_ifs with paired
  · rw [sum_eq_single_of_mem ⟨_, maps.nodup paired⟩ (mem_configurations.2 paired)
      (by grind [val_inj]), if_pos rfl]
  · exact sum_eq_zero (by grind [mem_configurations])

end

theorem partitionFunction_map {𝒮 : VertexModel E D} {𝒯 : VertexModel E' D'} {o : Multiset _}
    {f : Dart E × D → Dart E' × D'} (injective : f.Injective)
    (comm : f.Semiconj flipLetter flipLetter) {π : 𝒯.Site → 𝒮.Site}
    (apart : π.Injective) (letters : ∀ u, 𝒯.lettersAt u = (𝒮.lettersAt (π u)).map f)
    {t : 𝒮.Site → R} {t' : 𝒯.Site → R} (entries : ∀ u, t' u = t (π u))
    (zero : ∀ s ∉ Set.range π, t s = 0) :
    𝒯.partitionFunction t' (o.map f) = 𝒮.partitionFunction t o := by
  have mem (K : Finset 𝒯.Site) :
      K ∈ 𝒯.configurations (o.map f) ↔ K.map ⟨π, apart⟩ ∈ 𝒮.configurations o := by
    rw [mem_configurations, mem_configurations, PairsUp, PairsUp,
      ← excess_map_eq_iff comm injective]
    simp [letters, Multiset.map_bind, Multiset.bind_map]
  refine sum_of_injOn (·.map ⟨π, apart⟩) (map_injective _).injOn (fun K => (mem K).1)
    (fun K hK missed => by_contra fun ne => ?_) (by simp [entries])
  obtain ⟨K, -, rfl⟩ := (subset_map_iff (f := ⟨π, apart⟩) (t := univ)).1 fun s hs => by
    simpa using! mt (prod_eq_zero hs <| zero s ·) ne
  exact missed ⟨K, (mem K).2 hK, rfl⟩

variable {H : Type} [Fintype H] [Fintype D] {M : H → List (Dart E)} {ne : ∀ h, M h ≠ []}

variable (D M ne) in
noncomputable abbrev ofShapes : VertexModel E D where
  Site := Σ h, Fin (M h).length → D
  lettersAt r := .ofFn fun i => ((M r.1).get i, r.2 i)
  lettersAt_ne_nil r := by simp [ne]

@[simp] theorem darts_ofShapes (r) : (ofShapes D M ne).darts r = M r.1 :=
  List.map_ofFn.trans (List.ofFn_get _)

theorem _root_.PlaneNet.FormsDiscs.formsMaps_ofShapes {A : Type} {e : ℕ}
    {M : H → List (Dart (Fin (e + 1) ⊕ A))} {ne} (discs : FormsDiscs M) :
    FormsMaps (ofShapes D M ne).darts 0 :=
  discs.formsMaps.comp Sigma.fst darts_ofShapes

end VertexModel

end PlaneNet
