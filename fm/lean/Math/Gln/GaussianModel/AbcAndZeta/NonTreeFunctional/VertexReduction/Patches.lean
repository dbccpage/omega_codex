import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexModels.Grouping
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexModels.LabelledVertexModels
import Gln.ForMathlib.Combinatorics.SurfaceMap.Division

open Finset Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {Λ A D R V : Type} [CommRing R] [Fintype V] {g : ℕ}

section
variable {E C : Type} {W : C → Type} [∀ c, Fintype (W c)]

theorem ClosesInside.sigma [Fintype C] {e : ℕ} {P : ∀ c, W c → List (Dart (Fin (e + 1) ⊕ A))} {o}
    (closes : ClosesInside o) (maps : ∀ c, IsCombinatorialMap (P c) (o c)) :
    ClosesInside fun p : Sigma W => P p.1 p.2 := by
  have same : Closes (fun p : Sigma W => P p.1 p.2) (dartsOf o) := by
    rw [Closes, dartsOf, Fintype.sum_sigma, map_sum, map_sum]
    exact sum_congr rfl fun c _ => (maps c).closes
  rwa [ClosesInside, same]

theorem FormsDiscs.contract {e : ℕ} {H : Type} {M : H → List (Dart (Fin (e + 1) ⊕ A))}
    (h : FormsDiscs M) [∀ c, Nonempty (W c)] {site : ∀ c, W c → H} {o}
    (contracts : ∀ c, ContractsTo (M ∘ site c) (o c)) : FormsDiscs o where
  rooted S := fun ⟨c, hc⟩ => by
    obtain ⟨_, ⟨c, hc, v, rfl⟩, d, mem, leg, unpaired⟩ :=
      h.rooted {x | ∃ c ∈ S, ∃ v, site c v = x} ⟨_, c, hc, Classical.arbitrary _, rfl⟩
    have absent (c) (hc : c ∈ S) : ¬∃ v, d.flip ∈ M (site c v) :=
      fun ⟨v, hv⟩ => unpaired _ ⟨c, hc, v, rfl⟩ hv
    exact ⟨c, hc, d, ((contracts c).mem_out d).2 ⟨⟨v, mem⟩, absent c hc⟩, leg,
      fun c hc port => absent c hc (((contracts c).mem_out _).1 port).1⟩
  disc V _ c closes := by
    have parts (v) := (contracts (c v)).toIsCombinatorialMap
    have disc := h.disc _ (fun p : Σ v, W (c v) => site _ p.2) (closes.sigma parts)
    have once := nodup_dartsOf_of_contractsTo disc.nodup_darts (.refl _) (contracts <| c ·)
    refine IsPlanar.isDisc (fun G _ ψ => ?_) once
    obtain ⟨θ, same, le⟩ :=
      exists_prod_le_of_contractsTo disc.nodup_darts (.refl _) (contracts <| c ·) ψ
    rw [← wordValue_congr fun d hd => same d.flip (not_exists.1 ((disc.mem_out d).1 hd).2)]
    exact (disc.planar θ).trans le

end

variable (g) in
def massBound : ℕ := 4 * (2 ^ g + 1) * 49 ^ (192 * g)

variable (Λ A g) in
abbrev VertexLabel := ClusterLabel (Dart (Λ ⊕ A)) (192 * g)

variable (Λ A g) in
abbrev EndLabels := Bool → VertexLabel Λ A g

variable (Λ A g) in
abbrev LabelledVertex := VertexLabel Λ A g × ShortList (Dart (Λ ⊕ A) × EndLabels Λ A g)

abbrev LabelledVertex.darts (v : LabelledVertex Λ A g) := v.2.val.map Prod.fst

@[mk_iff] structure LabelledVertex.IsWellLabelled (v : LabelledVertex Λ A g) : Prop where
  name_mem_head : v.1 0 ∈ v.darts.head?
  label_eq : ∀ z ∈ v.2.val, z.1.1.isRight → z.2 z.1.2 = v.1

abbrev LabelledVertex.lastName (v : LabelledVertex Λ A g) : Dart (Λ ⊕ A) := v.1 (.last _)

def LabelledVertex.farLabels (v : LabelledVertex Λ A g) :=
  ((Multiset.ofList v.2.val).filter (·.1.1.isRight)).map fun (d, c) => c d.flip.2

def LeavesPatch : Dart (Λ ⊕ A) × EndLabels Λ A g → Prop :=
  fun (d, ends) => d.1.isRight → ends d.2 (.last _) ≠ ends d.flip.2 (.last _)

noncomputable def orderedPorts (P : Finset (LabelledVertex Λ A g)) : List (Dart (Λ ⊕ A)) :=
  epsilon (ContractsTo (fun v : P => v.1.darts) ·)

variable [LinearOrder (Dart (Λ ⊕ A))]

@[mk_iff] structure IsPatch (ν : Multiset (LabelledVertex Λ A g)) : Prop where
  obeys : ObeysClusterRules (2 ^ g) Prod.fst LabelledVertex.farLabels ν
  lastName_eq : ∀ u ∈ ν, ∀ v ∈ ν, u.lastName = v.lastName
  card_le : 4 * ν.card ≤ massBound g

def IsCoveredByPatches (μ : Multiset (LabelledVertex Λ A g)) : Prop :=
  ∀ v ∈ μ, ∃ ν ≤ μ, v ∈ ν ∧ IsPatch ν

structure IsConnectedPatch (P : Finset (LabelledVertex Λ A g)) : Prop extends
    IsPatch P.1, ContractsTo (fun v : P => v.1.darts) (orderedPorts P) where
  nonempty : Nonempty P

variable [Fintype Λ] {γ : ℕ}

variable (γ) in
structure IsDivision (μ : Multiset (LabelledVertex Λ A g)) : Prop where
  exists_patch : ∀ v ∈ μ, ∃ P, IsConnectedPatch P ∧ μ.filter (·.lastName = v.lastName) = P.1
  filter_le : ∀ ν ≤ μ, IsPatch ν → ∀ v ∈ ν, μ.filter (·.lastName = v.lastName) ≤ ν
  mul_countP_le : 2 ^ g * (μ.bind (.ofList ·.2.val)).countP LeavesPatch ≤
    8 * μ.card + 2 ^ g * card Λ + γ * massBound g

section Map
variable [Nonempty V] [Nonempty (EndLabels Λ A g)] {M : V → List (Dart (Λ ⊕ A))}
  (deg : ∀ v, M v ≠ [] ∧ (M v).length ≤ 4) (lab : V → VertexLabel Λ A g)

local notation "τ" => vertexOf M

section
omit [Fintype V] [Fintype Λ] [LinearOrder (Dart (Λ ⊕ A))]

variable (M) in
noncomputable abbrev withEndLabels (d : Dart (Λ ⊕ A)) :=
  label (L := EndLabels Λ A g) (fun a b => lab (τ (.inr a, b))) d

noncomputable def labelledVertex (v : V) : LabelledVertex Λ A g :=
  (lab v, .map (withEndLabels M lab) ⟨M v, deg v⟩)

@[simp] theorem darts_labelledVertex (v) : (labelledVertex deg lab v).darts = M v := by
  simp [labelledVertex, LabelledVertex.darts, ShortList.map, Function.comp_def]

end

variable (closes : Closes M (univ.1.map (.inl ·, false))) (once : (dartsOf M).Nodup)
include once

local notation "name" => fun v => List.head (M v) (And.left (deg v))

section
omit [LinearOrder (Dart (Λ ⊕ A))]

omit [Fintype Λ] [Nonempty V] in
theorem injective_name : Function.Injective name := fun u v same =>
  (nodup_dartsOf.1 once).2 u v _ (List.head_mem (deg u).1) (by grind)

include closes

theorem mem_innerDarts_iff {v d} : d ∈ innerDarts M ∧ τ d = v ↔ d ∈ M v ∧ d.1.isRight := by
  have partner (hd : d ∈ M v) : (∃ u, d.flip ∈ M u) ↔ d.1.isRight := by
    grind [closes.unpaired_iff once d, closes.unpaired_iff once d.flip, d.flip_flip, Dart.flip]
  grind [mem_innerDarts, vertexOf_eq once]

theorem eq_labelledVertex {m : V → LabelledVertex Λ A g}
    (h : IsLabelling LabelledVertex.IsWellLabelled M m) :
      m = labelledVertex deg (Prod.fst ∘ m) := by
  obtain ⟨⟨w, named⟩, valid⟩ := h
  suffices ∀ v, ∀ d ∈ M v, label w d = withEndLabels M (Prod.fst ∘ m) d from
    funext fun v => Prod.ext rfl (Subtype.ext ((named v).trans (List.map_congr_left (this v))))
  rintro v ⟨_ | a, b⟩ mem
  · rfl
  obtain ⟨near, far⟩ := mem_innerDarts.1 ((mem_innerDarts_iff closes once).2 ⟨mem, rfl⟩).1
  have occurs (b') : (.inr a, b') ∈ M (τ (.inr a, b')) := by
    obtain rfl | rfl := Bool.eq_or_eq_not b' b
    exacts [near, far]
  have records (b') : w a b' = (m (τ (.inr a, b'))).1 :=
    (valid _).label_eq (label w (.inr a, b')) (named _ ▸ List.mem_map_of_mem (occurs b')) rfl
  exact Prod.ext rfl (funext records)

theorem farLabels_eq (v) : (labelledVertex deg lab v).farLabels = neighbourLabels M lab v := by
  let inner := (Multiset.ofList (M v)).filter (·.1.isRight)
  have nodup : inner.Nodup := .filter _ ((nodup_dartsOf.1 once).1 v)
  have darts : (innerDarts M).1.filter (τ · = v) = inner :=
    (((innerDarts M).2.filter _).ext nodup).2
      fun d => by simp [inner, mem_innerDarts_iff closes once]
  have far : ∀ d ∈ inner, (withEndLabels M lab d).2 d.flip.2 = lab (τ d.flip) := by
    rintro ⟨_ | _, _⟩ hd
    · simp [inner] at hd
    · rfl
  calc _ = inner.map fun d => (withEndLabels M lab d).2 d.flip.2 := by
        simp only [LabelledVertex.farLabels, labelledVertex, ShortList.map, ← Multiset.map_coe,
          Multiset.filter_map, Multiset.map_map]
        rfl
    _ = _ := by rw [Multiset.map_congr rfl far, neighbourLabels, darts]

omit closes [Fintype Λ] in
theorem injective_labelledVertex : (labelledVertex deg lab).Injective := fun u v same =>
  injective_name deg once (by simp only [← darts_labelledVertex deg lab, same])

end

include closes

theorem obeysClusterRules_farLabels_iff {lab : V → VertexLabel Λ A g} {ν}
    (le : ν ≤ univ.1.map (labelledVertex deg lab)) :
    ObeysClusterRules (2 ^ g) Prod.fst LabelledVertex.farLabels ν ↔ ObeysClusterRules (2 ^ g)
      lab (neighbourLabels M lab) (univ.filter (labelledVertex deg lab · ∈ ν)).1 := by
  let m := labelledVertex deg lab
  have nodup : (univ.1.map m).Nodup := univ.nodup.map (injective_labelledVertex deg lab once)
  have part : (univ.1.map m).filter (· ∈ ν) = ν :=
    ((nodup.filter _).ext (Multiset.nodup_of_le le nodup)).2 fun _ =>
      Multiset.mem_filter.trans (and_iff_right_of_imp (Multiset.mem_of_le le))
  have image : (univ.filter (m · ∈ ν)).1.map m = ν := (Multiset.filter_map ..).symm.trans part
  nth_rw 1 [← funext (farLabels_eq deg lab closes once), ← image]
  exact obeysClusterRules_map

variable [Fintype A]

local notation "lab" => clusterLabel (2 ^ g) (192 * g) M name
local notation "m" => labelledVertex (g := g) deg lab
local notation "c" => cluster (2 ^ g) M name (192 * g)

omit closes in
theorem contractsTo_orderedPorts {n} {P : Finset (LabelledVertex Λ A g)}
    (hP : P = (univ.filter (c · = n)).map ⟨m, injective_labelledVertex deg lab once⟩) :
    ContractsTo (fun u : P => u.1.darts) (orderedPorts P) := by
  have mem (u) : u ∈ P ↔ ∃ v, c v = n ∧ m v = u := by simp [hP]
  choose a last eq using fun u : P => (mem u).1 u.2
  have apart : a.Injective := fun u u' same => Subtype.ext (by rw [← eq, same, eq])
  have range (v) : (∃ u, a u = v) ↔ c v = n :=
    ⟨by grind, fun last => ⟨⟨m v, by grind⟩, injective_labelledVertex deg lab once (eq _)⟩⟩
  have nodup : (dartsOf (M <| a ·)).Nodup :=
    nodup_dartsOf.2 (by grind [nodup_dartsOf.1 once])
  have connected : IsConnected (M <| a ·) :=
    isConnected_cluster (injective_name deg once) apart range
  have darts : (fun u : P => u.1.darts) = (M <| a ·) := by simp [← eq]
  rw [orderedPorts, darts]
  exact epsilon_spec (exists_contractsTo nodup connected)

variable (hγ : GenusLE M γ)
include hγ

theorem mul_countP_leavesPatch_le :
    2 ^ g * ((univ.1.map m).bind (.ofList ·.2.val)).countP LeavesPatch ≤
      8 * card V + 2 ^ g * card Λ + γ * massBound g := by
  let ports := (dartsOf M).filter (LeavesPatch <| withEndLabels M lab ·)
  let legs : Multiset (Dart (Λ ⊕ A)) := univ.1.map (.inl ·, false)
  let cut := {d ∈ innerDarts M | c (τ d) ≠ c (τ d.flip)}
  have either : ports ⊆ legs + cut.1 := fun d hd => by
    obtain ⟨occurs, leaves⟩ := Multiset.mem_filter.1 hd
    obtain ⟨v, -, near : d ∈ M v⟩ := Multiset.mem_sum.1 occurs
    have inner := mem_innerDarts_iff closes once (v := v) (d := d)
    obtain ⟨i | a, b⟩ := d
    · have leg := closes.unpaired_iff once (.inl i, false)
      cases b <;> simp_all [legs, Dart.flip]
    · have between : (.inr a, b) ∈ cut := mem_filter.2 ⟨(inner.2 ⟨near, rfl⟩).1, leaves rfl⟩
      exact Multiset.mem_add.2 (.inr between)
  have few : 2 ^ g * #cut ≤ 8 * card V + γ * massBound g := by
    convert! card_cut_le once (injective_name deg once) (deg · |>.2) hγ (g := g) rfl using 2
    unfold dartCount
    congr!
  calc _ = 2 ^ g * ports.card := by
        simp only [ports, Multiset.bind_map, labelledVertex, ShortList.map, ← Multiset.map_coe,
          ← Multiset.map_bind, Multiset.countP_map]
        rfl
    _ ≤ 2 ^ g * (legs + cut.1).card := by
        grw [(Multiset.le_iff_subset (s := ports) (once.filter _)).2 either]
    _ = 2 ^ g * (card Λ + #cut) := by simp [legs]
    _ ≤ _ := by linear_combination few

theorem isDivision : IsDivision γ (univ.1.map m) := by
  have names := injective_name deg once
  have last (v) : (m v).lastName = c v := rfl
  let all := univ.map ⟨m, injective_labelledVertex deg lab once⟩
  have connected (v) : IsConnectedPatch {u ∈ all | u.lastName = c v} := by
    let P := {u ∈ all | u.lastName = c v}
    have mem (u) : m u ∈ P ↔ c u = c v := by simp [P, all, last]
    have obeys : ObeysClusterRules (2 ^ g) lab (neighbourLabels M lab) (univ.filter (m · ∈ P)).1 :=
      obeysClusterRules_clusterLabel (by simp +contextual [mem])
    have small := calc 4 * #P
      _ = 4 * #{u | c u = c v} := by simp [P, all, filter_map, last]
      _ ≤ clusterMass (2 ^ g) M c (c v) := le_add_right (by convert le_rfl)
      _ ≤ massBound g := clusterMass_le names (deg · |>.2) ..
    exact
      { contractsTo_orderedPorts deg once filter_map with
        obeys := (obeysClusterRules_farLabels_iff deg closes once (Multiset.filter_le ..)).2
          (by convert obeys; rfl)
        lastName_eq := by simp +contextual
        card_le := small
        nonempty := ⟨m v, (mem v).2 rfl⟩ }
  have whole {ν} (le : ν ≤ univ.1.map m) (patch : IsPatch ν) {u v} (hv : m v ∈ ν)
      (same : c u = c v) : m u ∈ ν := by
    have obeys : ObeysClusterRules (2 ^ g) lab (neighbourLabels M lab) (univ.filter (m · ∈ ν)).1 :=
      (obeysClusterRules_farLabels_iff deg closes once le).1 patch.obeys
    have mem : u ∈ univ.filter (m · ∈ ν) :=
      obeys.mem_of_eq (s := .last _) names (fun _ => rfl) (fun _ => rfl)
        ((mem_filter_univ v).2 hv) u same
    exact (mem_filter_univ u).1 mem
  refine
    { exists_patch := Multiset.forall_mem_map_iff.2 fun v _ => ⟨_, connected v, rfl⟩
      filter_le ν le patch y hy := ?_
      mul_countP_le := by simpa using mul_countP_leavesPatch_le deg closes once hγ }
  obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le le hy)
  refine (Multiset.le_iff_subset (all.nodup.filter _)).2 fun z hz => ?_
  obtain ⟨occurs, same⟩ := Multiset.mem_filter.1 hz
  obtain ⟨u, -, rfl⟩ := Multiset.mem_map.1 occurs
  exact whole le patch hy same

include deg in
theorem exists_isDivision : ∃ m₀ : V → LabelledVertex Λ A g,
    (IsLabelling LabelledVertex.IsWellLabelled M m₀ ∧ IsDivision γ (univ.1.map m₀)) ∧
      ∀ m', IsLabelling LabelledVertex.IsWellLabelled M m' ∧
        IsCoveredByPatches (univ.1.map m') → m' = m₀ := by
  have first (lab' : V → VertexLabel Λ A g) (v) :
      name v ∈ (labelledVertex deg lab' v).darts.head? := by
    simp [List.head?_eq_some_head (deg v).1]
  have valid (v) : (m v).IsWellLabelled := by
    refine ⟨first _ v, List.forall_mem_map.2 ?_⟩
    rintro ⟨_ | _, _⟩ mem ⟨⟩
    exact congrArg lab (vertexOf_eq once mem)
  have labelling : IsLabelling LabelledVertex.IsWellLabelled M m := ⟨⟨_, fun _ => rfl⟩, valid⟩
  refine ⟨m, ⟨labelling, isDivision deg closes once hγ⟩, fun m' ⟨h, parts⟩ => ?_⟩
  obtain ⟨lab', rfl⟩ : ∃ lab', m' = labelledVertex deg lab' :=
    ⟨_, eq_labelledVertex deg closes once h⟩
  have first' (v) : lab' v 0 = name v := Option.mem_unique (h.2 v).name_mem_head (first _ v)
  refine congrArg _ (eq_clusterLabel (injective_name deg once) first' fun v => ?_)
  obtain ⟨ν, le, mem, patch⟩ := parts _ (Multiset.mem_map_of_mem _ (mem_univ v))
  exact ⟨_, by simpa, (obeysClusterRules_farLabels_iff deg closes once le).1 patch.obeys⟩

end Map

namespace VertexModel

open LabelledSite

variable [Fintype A] [Fintype D] {𝒮 : VertexModel (Λ ⊕ A) D} {x : Λ → D}

variable (𝒮 g) in
noncomputable abbrev clusterLabelled := 𝒮.labelled (LabelledVertex.IsWellLabelled (g := g))

theorem exists_bijOn_isCoveredByPatches [Nonempty Λ] [Nonempty D]
    (maps : FormsMaps 𝒮.darts γ) (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4) (x) :
    ∃ lift, Set.BijOn lift (𝒮.configurations (legLetters x))
      {J ∈ (𝒮.clusterLabelled g).configurations
        (labelledLegs x) | IsCoveredByPatches (J.1.map vertex)} ∧
        ∀ K ∈ 𝒮.configurations (legLetters x),
          (lift K).1.map site = K.1 ∧ IsDivision γ ((lift K).1.map vertex) := by
  have covered (μ : Multiset (LabelledVertex Λ A g)) (h : IsDivision γ μ) : IsCoveredByPatches μ :=
    fun v hv => have ⟨_, patch, eq⟩ := h.exists_patch v hv
      ⟨_, eq ▸ Multiset.filter_le .., eq ▸ Multiset.mem_filter.2 ⟨hv, rfl⟩, patch.toIsPatch⟩
  refine maps.exists_bijOn_labelled x covered fun K hK => ?_
  have closes := closes_of_mem_configurations hK
  obtain ⟨once, genus⟩ := maps K (↑) closes
  have : Nonempty K :=
    (exists_mem_lettersAt_leg hK (Classical.arbitrary Λ)).elim fun s h => ⟨s, h.1⟩
  exact exists_isDivision (by simp [darts, lettersAt_ne_nil, deg]) closes once genus

section
variable (𝒮) (P : Finset (LabelledVertex Λ A g))

abbrev SiteChoice := ∀ v : P, {u : (𝒮.clusterLabelled g).Site // u.vertex = v}

structure HasPatch : Prop extends IsConnectedPatch P where
  filled : Nonempty (𝒮.SiteChoice P)

namespace SiteChoice
variable {𝒮 P} (s : 𝒮.SiteChoice P)
omit [LinearOrder (Dart (Λ ⊕ A))]

noncomputable instance instFintype : Fintype (𝒮.SiteChoice P) := .ofFinite _

noncomputable def sites : Finset (𝒮.clusterLabelled g).Site :=
  univ.map ⟨(s ·), fun v v' eq => Subtype.ext (by grind)⟩

theorem map_vertex_sites : s.sites.1.map vertex = P.1 :=
  (Multiset.map_map ..).trans ((Multiset.map_congr rfl fun v _ => (s v).2).trans (map_val_univ P))

theorem darts_eq {v} (u : {u : (𝒮.clusterLabelled g).Site // u.vertex = v}) :
    darts _ u.1 = LabelledVertex.darts v := by
  simp [← u.2, darts, LabelledVertex.darts, vertex, ShortList.map]

end SiteChoice

end

variable (𝒮 g) in
abbrev Patch := Subtype (𝒮.HasPatch (g := g))

instance (P : 𝒮.Patch g) : Nonempty P.1 := P.2.nonempty

theorem isCombinatorialMap_orderedPorts (P : 𝒮.Patch g) :
    IsCombinatorialMap (fun v : P.1 => v.1.darts) (.ofFn (orderedPorts P.1).get) :=
  (List.ofFn_get _).symm ▸ P.2.toIsCombinatorialMap

abbrev PatchConfiguration (P : 𝒮.Patch g) (δ) :=
  {s : 𝒮.SiteChoice P.1 // HasEdgeData _ (orderedPorts P.1).get δ s.sites.1}

variable [Nonempty Λ] [Nonempty D]

theorem exists_patchConfiguration (maps : FormsMaps 𝒮.darts γ) {J F}
    (hJ : J ∈ configurations _ (labelledLegs x)) (sub : F ⊆ J) {P} (patch : IsConnectedPatch P)
    (eq : F.1.map vertex = P.1) :
    ∃ (P : 𝒮.Patch g) (δ : _) (s : PatchConfiguration P δ), s.1.sites = F := by
  obtain ⟨σ, range, at_vertex⟩ := exists_map_univ_eq (eq.trans (map_val_univ P).symm)
  let s : 𝒮.SiteChoice P := fun v => ⟨σ v, at_vertex v⟩
  have sites : s.sites = F := val_injective range
  obtain ⟨η, hη, -⟩ := maps.labelled.exists_edge_data hJ
  exact ⟨⟨P, patch, ⟨s⟩⟩, _, ⟨s, η, fun v hv => hη v (sub (sites ▸ hv)), fun _ => rfl⟩, sites⟩

omit [Nonempty Λ] [Nonempty D] in
theorem _root_.PlaneNet.IsDivision.eq_filter {J F : Finset (𝒮.clusterLabelled g).Site} {u}
    (h : IsDivision γ (J.1.map vertex)) (patch : IsPatch (F.1.map vertex))
    (within : F ⊆ J ∧ u ∈ F) :
    F = {v ∈ J | v.siteLabel (.last _) = u.siteLabel (.last _)} := by
  have own := Multiset.mem_map_of_mem vertex within.2
  refine eq_of_subset_of_card_le (fun v hv => mem_filter.2
    ⟨within.1 hv, patch.lastName_eq _ (Multiset.mem_map_of_mem _ hv) _ own⟩) ?_
  simpa [Multiset.filter_map] using! Multiset.card_le_card <|
    h.filter_le _ (Multiset.map_le_map (val_le_iff.2 within.1)) patch _ own

omit [Nonempty D] in
theorem _root_.PlaneNet.IsDivision.leavesPatch {J F : Finset (𝒮.clusterLabelled g).Site} {z}
    (hJ : J ∈ configurations _ (labelledLegs x)) (h : IsDivision γ (J.1.map vertex)) (sub : F ⊆ J)
    (patch : IsPatch (F.1.map vertex)) (mem : z ∈ F.1.bind (.ofList ·.letters.1))
    (alone : flipLetter z ∉ F.1.bind (.ofList ·.letters.1)) : LeavesPatch (z.1, z.2.2) := by
  obtain ⟨u, hu, near⟩ := Multiset.mem_bind.1 mem
  obtain ⟨⟨i | a, b⟩, datum, ends⟩ := z <;> rintro ⟨⟩ same
  have partner := mem_or_mem_of_excess_eq flipLetter_flipLetter (mem_configurations.1 hJ)
    (Multiset.mem_bind.2 ⟨u, sub hu, near⟩)
  obtain ⟨v, hv, far⟩ := Multiset.mem_bind.1 (partner.resolve_right (by simp [dartLabelMultiset]))
  have here : ends b = u.siteLabel := u.valid.label_eq _ (List.mem_map_of_mem near) rfl
  have there : ends (!b) = v.siteLabel := v.valid.label_eq _ (List.mem_map_of_mem far) rfl
  have last : v.siteLabel (.last _) = u.siteLabel (.last _) := by
    rw [← here, ← there]
    exact same.symm
  have inside : v ∈ F := h.eq_filter patch ⟨sub, hu⟩ ▸ mem_filter.2 ⟨hv, last⟩
  exact alone (Multiset.mem_bind.2 ⟨v, inside, far⟩)

theorem exists_bijOn_patches (maps : FormsMaps 𝒮.darts γ)
    (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4) (x) {T : Type} [Finite T]
    {part : T → Finset (𝒮.clusterLabelled g).Site} {shown} (apart : part.Injective)
    (ne : ∀ q, (part q).Nonempty) (patch : ∀ q, IsPatch ((part q).1.map vertex))
    (ports : ∀ q, let letters := (part q).1.bind (.ofList ·.letters.1)
      letters.Nodup ∧ shown q = letters.filter (flipLetter · ∉ letters))
    (onto : ∀ J ∈ configurations _ (labelledLegs x), ∀ F ⊆ J, ∀ P, IsConnectedPatch P →
      F.1.map vertex = P.1 → F ∈ Set.range part) :
    ∃ patches, Set.BijOn patches (𝒮.configurations (legLetters x))
        {L : Finset T | excess flipLetter (L.1.bind shown) = excess flipLetter (labelledLegs x)} ∧
      ∀ K ∈ 𝒮.configurations (legLetters x), (patches K).1.bind (part · |>.1.map site) = K.1 ∧
        2 ^ g * ∑ q ∈ patches K, (shown q).card ≤ 8 * #K + 2 ^ g * card Λ + γ * massBound g := by
  have := Fintype.ofFinite T
  obtain ⟨lift, bij, lifts⟩ := exists_bijOn_isCoveredByPatches (g := g) maps deg x
  have once (K) (hK : K ∈ 𝒮.configurations (legLetters x)) (u) (hu : u ∈ lift K) :
      ∃! q, part q ⊆ lift K ∧ u ∈ part q := by
    obtain ⟨P, connected, eq⟩ := (lifts K hK).2.exists_patch _ (Multiset.mem_map_of_mem vertex hu)
    obtain ⟨q, hq⟩ := onto _ (bij.mapsTo hK).1 _ (filter_subset ..) P connected
      ((Multiset.filter_map ..).symm.trans eq)
    exact ⟨q, by simp [hq, hu],
      fun q' hq' => apart (((lifts K hK).2.eq_filter (patch q') hq').trans hq.symm)⟩
  have covered {J : Finset (𝒮.clusterLabelled g).Site} (h : ∀ u ∈ J, ∃ q, part q ⊆ J ∧ u ∈ part q) :
      IsCoveredByPatches (J.1.map vertex) := Multiset.forall_mem_map_iff.2 fun u hu => by
    obtain ⟨q, sub, own⟩ := h u hu
    exact ⟨(part q).1.map vertex, Multiset.map_le_map (val_le_iff.2 sub),
      Multiset.mem_map_of_mem _ own, patch q⟩
  have grouped : Set.BijOn (fun J => univ.filter (part · ⊆ J))
      {J ∈ (𝒮.clusterLabelled g).configurations (labelledLegs x) |
        IsCoveredByPatches (J.1.map vertex)}
      {L : Finset T | excess flipLetter (L.1.bind shown) = excess flipLetter (labelledLegs x)} :=
    maps.labelled.bijOn_parts (fun q => mem_configurations_of_eq_filter (ports q)) ne
      (subset := fun _ => And.left) (once := by rwa [← bij.image_eq, Set.forall_mem_image])
      (all := fun J hJ h => ⟨hJ, covered h⟩)
  let patches (K) : Finset T := {q | part q ⊆ lift K}
  refine ⟨patches, grouped.comp bij, fun K hK => ?_⟩
  have union : (patches K).1.bind (part · |>.1) = (lift K).1 := bind_filter_subset (once K hK)
  obtain ⟨sites, divided⟩ := lifts K hK
  refine ⟨by rw [← Multiset.map_bind, union, sites], ?_⟩
  let leaving (F : Finset (𝒮.clusterLabelled g).Site) :=
    (F.1.bind (.ofList ·.letters.1)).filter fun z => LeavesPatch (z.1, z.2.2)
  have leaves (q) (hq : q ∈ patches K) : shown q ≤ leaving (part q) := by
    refine (ports q).2.trans_le (Multiset.le_filter.2 ⟨Multiset.filter_le .., fun z hz => ?_⟩)
    obtain ⟨mem, alone⟩ := Multiset.mem_filter.1 hz
    exact divided.leavesPatch (bij.mapsTo hK).1 (mem_filter.1 hq).2 (patch q) mem alone
  have total : ∑ q ∈ patches K, leaving (part q) = leaving (lift K) := by
    simp only [leaving, ← union, Multiset.bind_assoc]
    exact (Multiset.filter_bind ..).symm
  let μ := (lift K).1.map vertex
  calc 2 ^ g * ∑ q ∈ patches K, (shown q).card
    _ ≤ 2 ^ g * (leaving (lift K)).card := by
      rw [← total, Multiset.card_sum]
      gcongr with q hq
      exact leaves q hq
    _ = 2 ^ g * (μ.bind (.ofList ·.2.val)).countP LeavesPatch := by
      simp only [leaving, μ, Multiset.bind_map, vertex, ShortList.map, ← Multiset.map_coe,
        ← Multiset.map_bind, Multiset.countP_map]
      rfl
    _ ≤ 8 * μ.card + 2 ^ g * card Λ + γ * massBound g := divided.mul_countP_le
    _ = 8 * #K + 2 ^ g * card Λ + γ * massBound g := by simp [μ, K.card_def, ← sites]

variable {e : ℕ} [LinearOrder (Dart (Fin (e + 1) ⊕ A))] {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D}
  (discs : FormsDiscs 𝒮.darts)
include discs

omit [Nonempty D] in
theorem formsDiscs_orderedPorts : FormsDiscs fun P : 𝒮.Patch g => orderedPorts P.1 := by
  have s (P : 𝒮.Patch g) : 𝒮.SiteChoice P.1 := P.2.filled.some
  exact discs.contract (site := fun P v => (s P v).1.site) fun P => by
    simpa only [Function.comp_def, darts_site, (s P _).2] using P.2.toContractsTo

variable (g) in
noncomputable abbrev patchModel := ofShapes (D × EndLabels (Fin (e + 1)) A g) _
  (formsDiscs_orderedPorts (g := g) discs).rooted.ne_nil

variable (R) in
theorem exists_partitionFunction_patchModel_eq
    (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4) (x : _ → D) : ∃ cut : Finset 𝒮.Site → ℕ,
      (∀ K ∈ 𝒮.configurations (legLetters x), 2 ^ g * cut K ≤ 8 * #K + 2 ^ g * (e + 1)) ∧
        ∀ (t : 𝒮.Site → R) z,
        (patchModel g discs).partitionFunction
          (fun ⟨P, δ⟩ => (∑ s : PatchConfiguration P δ, ∏ v, t (s.1 v).1.site) *
            z ^ (orderedPorts P.1).length)
          (labelledLegs x) =
          ∑ K ∈ 𝒮.configurations (legLetters x), (∏ s ∈ K, t s) * z ^ cut K := by
  let 𝒯 := patchModel g discs
  let sites (q : Σ r : 𝒯.Site, PatchConfiguration r.1 r.2) := q.2.val.sites
  let ports (r : 𝒯.Site) := (orderedPorts r.1.val).length
  let letters (q) := (sites q).1.bind (.ofList ·.letters.1)
  have unpaired (q) : (letters q).Nodup ∧ dartLabelMultiset (orderedPorts q.1.1.val).get q.1.2 =
      (letters q).filter (flipLetter · ∉ letters q) :=
    q.2.prop.dartLabelMultiset_eq (q.2.val · |>.1) rfl <| by
      simpa only [SiteChoice.darts_eq] using! isCombinatorialMap_orderedPorts q.1.1
  have apart : sites.Injective := by
    rintro ⟨⟨P, δ⟩, s, hs⟩ ⟨⟨P', δ'⟩, s', hs'⟩ (same : s.sites = s'.sites)
    obtain rfl : P = P' := by
      rw [Subtype.ext_iff, ← val_inj, ← s.map_vertex_sites, same, s'.map_vertex_sites]
    obtain rfl : s = s' := funext fun v => by
      obtain ⟨v', -, eq : (s' v').1 = s v⟩ :=
        mem_map.1 (same.subset (mem_map_of_mem _ (mem_univ v)))
      obtain rfl : v = v' := Subtype.ext (by rw [← (s v).2, ← eq, (s' v').2])
      exact Subtype.ext eq.symm
    have shown : dartLabelMultiset (orderedPorts P.1).get δ = dartLabelMultiset (orderedPorts P.1).get δ' :=
      (unpaired ⟨⟨P, δ⟩, s, hs⟩).2.trans (unpaired ⟨⟨P, δ'⟩, s, hs'⟩).2.symm
    obtain rfl : δ' = δ := funext fun i => by
      have mem : ((orderedPorts P.1).get i, δ i) ∈ dartLabelMultiset (orderedPorts P.1).get δ' :=
        shown ▸ Multiset.mem_map_of_mem _ (mem_univ_val i)
      simpa [dartLabelMultiset, P.2.nodup.getElem_inj_iff, Fin.val_inj] using mem
    rfl
  have passes (q) : IsPatch ((sites q).1.map vertex) :=
    q.2.val.map_vertex_sites ▸ q.1.1.prop.toIsPatch
  obtain ⟨patches, bij, facts⟩ := exists_bijOn_patches discs.formsMaps deg x apart
    (fun _ => univ_nonempty.map) passes (shown := fun q => 𝒯.lettersAt q.1)
    (fun q => by simpa only [dartLabelMultiset, Fin.univ_val_map] using! unpaired q)
    (onto := fun J hJ F sub P patch eq => by
      obtain ⟨P, δ, s, eq⟩ := exists_patchConfiguration discs.formsMaps hJ sub patch eq
      exact ⟨⟨⟨P, δ⟩, s⟩, eq⟩)
  refine ⟨fun K => ∑ q ∈ patches K, ports q.1,
    fun K hK => by simpa [𝒯, ports] using (facts K hK).2, fun t z => ?_⟩
  let entry (q) := (∏ u ∈ sites q, t u.site) * z ^ ports q.1
  calc _ = 𝒯.partitionFunction (fun r => ∑ s, entry ⟨r, s⟩) (labelledLegs x) := by
        simp only [entry, sites, SiteChoice.sites, prod_map, sum_mul]
        rfl
    _ = ∑ K ∈ 𝒮.configurations (legLetters x), ∏ q ∈ patches K, entry q := by
        rw [(formsDiscs_orderedPorts discs).formsMaps_ofShapes.partitionFunction_sum]
        simp only [PairsUp, Multiset.bind_map]
        exact .symm (sum_nbij _ (by simpa using! bij.mapsTo) bij.injOn (by simpa using! bij.surjOn)
          fun _ _ => rfl)
    _ = _ := sum_congr rfl fun K hK => by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_eq_multiset_prod K, ← (facts K hK).1,
          Multiset.map_bind, Multiset.prod_bind]
        simp only [Multiset.map_map]
        rfl

end VertexModel

end PlaneNet
