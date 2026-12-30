import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.PlaneGraphs.Discs
later_mathlib

open Finset Classical
open Fintype (card)

namespace PlaneNet

variable {E I V : Type} {n q j : ℕ}

section
variable (port : Fin q → Dart E) (name : I → E)

def graft : Dart (Fin q ⊕ I) → Dart E
  | (.inl i, b) => (port i).map id (· ^^ b)
  | (.inr a, b) => (name a, b)

theorem semiconj_graft : (graft port name).Semiconj Dart.flip Dart.flip := by
  rintro ⟨_ | _, _⟩ <;> simp [graft, Dart.flip, Prod.map]

@[simp] theorem map_graft_legDarts : (legDarts I q).map (graft port name) = .ofFn port := by
  simp [legDarts, graft, Function.comp_def, Prod.map]

@[simp] theorem fst_graft (d) : (graft port name d).1 = d.1.elim (port · |>.1) name := by
  obtain ⟨_ | _, _⟩ := d <;> rfl

theorem IsPlanar.conjClass_le_prod_graft [Fintype V] {M : V → _} (h : IsPlanar M (legDarts I q))
    {G : Type} [Group G] (θ : E → G) : conjClass (wordValue θ (.ofFn port)) ≤
      ∏ v, conjClass (wordValue θ ((M v).map (graft port name))) := by
  simpa only [← map_graft_legDarts port name, wordValue_map (semiconj_graft _ _)] using h _

end

variable (n q) in
structure PlaneGraph where
  Edge : Type
  Vertex : Type
  [fintypeEdge : Fintype Edge]
  [fintypeVertex : Fintype Vertex]
  [nonempty : Nonempty Vertex]
  darts : Vertex → List (Dart (Fin q ⊕ Edge))
  dartsOf_eq : dartsOf darts = .ofList (legDarts Edge q) + ∑ b, univ.1.map (.inr ·, b)
  connected : IsConnected darts
  planar : IsPlanar darts (legDarts Edge q)
  card_le : card Vertex ≤ n
  length_le (v) : (darts v).length ≤ 4

attribute [instance] PlaneGraph.fintypeEdge PlaneGraph.fintypeVertex PlaneGraph.nonempty

namespace PlaneGraph
variable (Γ : PlaneGraph n q)

theorem exists_mem_iff {d} : (∃ v, d ∈ Γ.darts v) ↔ (d.1.isLeft → d.2 = false) := by
  have all := congr(d ∈ $Γ.dartsOf_eq)
  obtain ⟨_ | _, _ | _⟩ := d <;> simpa [legDarts] using all

theorem exists_eq_inr {d u v} (hu : d ∈ Γ.darts u) (hv : d.flip ∈ Γ.darts v) :
    ∃ a b, d = (.inr a, b) := by
  grind [Γ.exists_mem_iff.1 ⟨u, hu⟩, Γ.exists_mem_iff.1 ⟨v, hv⟩, Dart.flip, cases eager Prod,
    cases Sum]

theorem sum_length_le : ∑ v, (Γ.darts v).length ≤ 4 * n := by
  grw [Γ.length_le, sum_const, card_univ, Γ.card_le, smul_eq_mul, mul_comm]

theorem card_edge_le : card Γ.Edge ≤ 2 * n := by
  have darts : ∑ v, (Γ.darts v).length = q + 2 * card Γ.Edge := by
    simpa [legDarts, two_mul] using congr(($Γ.dartsOf_eq).card)
  grind [Γ.sum_length_le]

theorem sum_map_graft (port : Fin q → Dart E) (name : Γ.Edge → E) :
    ∑ v, Multiset.ofList ((Γ.darts v).map (graft port name)) =
      .ofList (.ofFn port) + ∑ b, univ.1.map (name ·, b) := by
  rw [← map_sum_coe, ← dartsOf, Γ.dartsOf_eq]
  simp [graft, Function.comp_def]

variable {p : ℕ} {x m z : List (Dart (Fin p ⊕ Fin j ⊕ Γ.Edge))} {port : Fin q → Dart _}

variable (p j) in
abbrev newDarts : List (Dart (Fin p ⊕ Fin j ⊕ Γ.Edge)) := .ofFn (.inr <| .inl ·, false)

abbrev addVertex (legs : legDarts _ p = x ++ m ++ z)
    (rim : .ofFn port = x ++ Γ.newDarts j p ++ z) (hj : j ≠ 0) (short : j + m.length ≤ 4) :
    PlaneGraph (n + 1) p where
  Edge := Fin j ⊕ Γ.Edge
  Vertex := Option Γ.Vertex
  darts := Option.elim' (((Γ.newDarts j p).map Dart.flip).reverse ++ m)
    fun v => (Γ.darts v).map (graft port (.inr <| .inr ·))
  dartsOf_eq := by
    simp only [dartsOf, Fintype.sum_option, Option.elim', Γ.sum_map_graft, rim, legs, List.map_ofFn,
      ← Multiset.coe_add, Multiset.coe_reverse, Fintype.sum_bool, ← univ_disjSum_univ, val_disjSum,
      Multiset.disjSum, Multiset.map_add, Multiset.map_map, ← Fin.univ_val_map, Function.comp_def,
      Dart.flip, Bool.not_false]
    abel
  connected Q passes := by
    let d : Dart (Fin p ⊕ Fin j ⊕ Γ.Edge) := (.inr (.inl ⟨0, by omega⟩), false)
    obtain ⟨u, -, hu⟩ := Multiset.mem_sum.1
      (Γ.sum_map_graft port (.inr <| .inr ·) ▸ Multiset.mem_add.2 (.inl (by simp [rim, d] : d ∈ _)))
    have old := Γ.connected (Q <| some ·) fun u v d hu hv => passes _ _ _ (List.mem_map_of_mem hu)
      (semiconj_graft _ _ d ▸ List.mem_map_of_mem hv)
    grind [passes u none d hu (by simp [d]), passes none u d.flip (by simp [d]) hu, cases Option]
  planar G _ θ := by
    simp only [Fintype.prod_option, Option.elim']
    grw [← Γ.planar.conjClass_le_prod_graft, rim, legs, mul_comm,
      wordValue_append θ (x ++ Γ.newDarts j p), ← conjClass_insert_le]
    simp [wordValue_reverse_map_flip, mul_assoc, -List.map_ofFn]
  card_le := by simpa using Γ.card_le
  length_le := by simp [Option.forall, Γ.length_le, short]

end PlaneGraph

variable {C A : Type} [Fintype C] [Fintype V] {e : ℕ} {M : C → List (Dart (Fin (e + 1) ⊕ A))}
  (Γ : ∀ c, PlaneGraph n (M c).length)

abbrev dartInl {Λ B : Type} : Dart (Λ ⊕ A) → Dart (Λ ⊕ A ⊕ B) := renameEdges .inl

theorem injective_dartInl {Λ B : Type} : (dartInl : Dart (Λ ⊕ A) → Dart (Λ ⊕ A ⊕ B)).Injective :=
  (Function.injective_id.sumMap Sum.inl_injective).prodMap Function.injective_id

abbrev placeDart (c : C) :=
  graft (E := Fin (e + 1) ⊕ A ⊕ Σ c, (Γ c).Edge) (dartInl ∘ (M c).get) (.inr <| .inr ⟨c, ·⟩)

abbrev substitute (p : Σ c, (Γ c).Vertex) := ((Γ p.1).darts p.2).map (placeDart Γ p.1)

omit [Fintype C] in
theorem sum_substitute (c) : ∑ v, Multiset.ofList (substitute Γ ⟨c, v⟩) =
    (Multiset.ofList (M c)).map dartInl + ∑ b, univ.1.map fun a => (.inr (.inr ⟨c, a⟩), b) := by
  simp only [substitute, PlaneGraph.sum_map_graft, ← List.map_ofFn, List.ofFn_get, Multiset.map_coe]

omit [Fintype C] in
theorem count_dartInl_substitute (c d) :
    (∑ v, Multiset.ofList (substitute Γ ⟨c, v⟩)).count (dartInl d) =
      (Multiset.ofList (M c)).count d := by
  rw [sum_substitute, Multiset.count_add, Multiset.count_map_eq_count' _ _ injective_dartInl,
    add_eq_left,
    Multiset.count_eq_zero]
  obtain ⟨_ | _, _⟩ := d <;> simp [Prod.ext_iff]

variable {Γ}

theorem count_new_substitute {c v a b} (mem : (.inr a, b) ∈ (Γ c).darts v) (p) :
    (Multiset.ofList (substitute Γ p)).count (.inr (.inr ⟨c, a⟩), b) =
      if p = ⟨c, v⟩ then 1 else 0 := by
  have once : ∑ p, (Multiset.ofList (substitute Γ p)).count (.inr (.inr ⟨c, a⟩), b) = 1 := by
    simp only [Fintype.sum_sigma, ← Multiset.count_sum', sum_substitute]
    rw [Multiset.count_sum', sum_eq_single_of_mem c (mem_univ c)] <;> cases b <;>
      simp +contextual [Multiset.count_map, Prod.ext_iff, Multiset.filter_eq]
  have here : (Multiset.ofList (substitute Γ ⟨c, v⟩)).count (.inr (.inr ⟨c, a⟩), b) ≠ 0 :=
    Multiset.count_ne_zero.2 (List.mem_map_of_mem (f := placeDart Γ c) mem)
  have only := sum_le_one_iff.1 once.le ⟨c, v⟩ p (mem_univ _) (mem_univ _) here
  obtain rfl | ne := eq_or_ne p ⟨c, v⟩
  · rw [if_pos rfl, (only here).2]
  · rw [if_neg ne]
    exact by_contra fun occurs => ne (only occurs).1.symm

variable {u : V → Σ c, (Γ c).Vertex}

theorem count_new_substitute_comp {c v a b} (mem : (.inr a, b) ∈ (Γ c).darts v) :
    (dartsOf (substitute Γ ∘ u)).count (.inr (.inr ⟨c, a⟩), b) = #{w | u w = ⟨c, v⟩} := by
  simp only [Multiset.count_sum', Function.comp, count_new_substitute mem, card_filter]

theorem card_fibre_substitute (closes : ClosesInside (substitute Γ ∘ u)) (c v v') :
    #{w | u w = ⟨c, v⟩} = #{w | u w = ⟨c, v'⟩} := by
  refine (Γ c).connected (#{w | u w = ⟨c, ·⟩} = _) (fun v w d hv hw eq => ?_) v v' rfl
  obtain ⟨a, b, rfl⟩ := (Γ c).exists_eq_inr hv hw
  rw [← eq, ← count_new_substitute_comp hv, ← count_new_substitute_comp hw, closes.count_inr]

@[to_additive]
theorem prod_eq_prod_copies {m : C → ℕ} (hm : ∀ c v, #{w | u w = ⟨c, v⟩} = m c) {X : Type}
    [CommMonoid X] (g : (Σ c, (Γ c).Vertex) → X) :
    ∏ w, g (u w) = ∏ l : Σ c, Fin (m c), ∏ v, g ⟨l.1, v⟩ := by
  simp only [← prod_fiberwise' univ u g, Fintype.prod_sigma]
  refine prod_congr rfl fun c _ => .trans ?_ (Fin.prod_const _ (∏ v, g ⟨c, v⟩)).symm
  simp [hm, prod_pow]

variable (Γ)

protected theorem IsRooted.substitute (h : IsRooted M) : IsRooted (substitute Γ) := by
  intro S ne
  by_contra! closed : ∀ p ∈ S, ∀ d ∈ substitute Γ p, (∀ i, d.1 = .inl i → i = 0) →
    ∃ p' ∈ S, d.flip ∈ substitute Γ p'
  have whole (c) : ∀ v w, ⟨c, w⟩ ∈ S → ⟨c, v⟩ ∈ S := by
    refine (Γ c).connected (⟨c, ·⟩ ∈ S) fun v w d hv hw mem => ?_
    obtain ⟨a, b, rfl⟩ := (Γ c).exists_eq_inr hv hw
    obtain ⟨p, hp, far⟩ : ∃ p ∈ S, (.inr (.inr ⟨c, a⟩), b) ∈ substitute Γ p := by
      simpa only [Dart.flip, graft, Bool.not_not] using
        closed _ mem _ (List.mem_map_of_mem hw) (by simp [Dart.flip])
    obtain rfl : p = ⟨c, v⟩ := by
      simpa [count_new_substitute hv] using Multiset.count_ne_zero.2 (Multiset.mem_coe.2 far)
    exact hp
  have old (c d) : (∃ v, dartInl d ∈ substitute Γ ⟨c, v⟩) ↔ d ∈ M c := by
    simpa only [Multiset.count_pos, Multiset.mem_sum, mem_univ, true_and, Multiset.mem_coe,
      eq_iff_iff] using congr(0 < $(count_dartInl_substitute Γ c d))
  obtain ⟨_, ⟨⟨c, v⟩, hv, rfl⟩, d, mem, leg, unpaired⟩ := h _ (ne.image Sigma.fst)
  obtain ⟨w, near⟩ : ∃ w, dartInl d ∈ substitute Γ ⟨c, w⟩ := (old c d).2 mem
  obtain ⟨p, hp, far⟩ : ∃ p ∈ S, dartInl d.flip ∈ substitute Γ p :=
    closed _ (whole c w v hv) _ near fun i eq => leg i (by clear * - eq; cases h : d.1 <;> simp_all)
  exact unpaired p.1 ⟨p, hp, rfl⟩ ((old p.1 d.flip).1 ⟨p.2, far⟩)

variable {Γ} in
theorem count_dartInl_substitute_comp {m : C → ℕ} (hm : ∀ c v, #{w | u w = ⟨c, v⟩} = m c) (d) :
    (dartsOf (substitute Γ ∘ u)).count (dartInl d) =
      (dartsOf fun l : Σ c, Fin (m c) => M l.1).count d := by
  have copies : dartsOf (substitute Γ ∘ u) = _ :=
    sum_eq_sum_copies hm (Multiset.ofList <| substitute Γ ·)
  rw [copies, Multiset.count_sum', Multiset.count_sum']
  exact sum_congr rfl fun _ _ => count_dartInl_substitute ..

variable (h : FormsDiscs M)
include h

theorem FormsDiscs.exists_isDisc_copies (closes : ClosesInside (substitute Γ ∘ u)) :
    ∃ m : C → ℕ, (∀ c v, #{w | u w = ⟨c, v⟩} = m c) ∧
      IsDisc (fun l : Σ c, Fin (m c) => M l.1) (legDarts A (e + 1)) := by
  let m (c) := #{w | u w = ⟨c, Classical.arbitrary _⟩}
  have hm (c v) : #{w | u w = ⟨c, v⟩} = m c := card_fibre_substitute closes ..
  refine ⟨m, hm, h.disc _ Sigma.fst ?_⟩
  simpa only [ClosesInside, excess_flip, Function.comp_def M, ← count_dartInl_substitute_comp hm]
    using! closes.imp_left fun h a => h (.inl a)

protected theorem FormsDiscs.substitute : FormsDiscs (substitute Γ) where
  rooted := h.rooted.substitute Γ
  disc V _ u closes := by
    obtain ⟨m, hm, disc⟩ := h.exists_isDisc_copies Γ closes
    have once (c) : m c ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun l l' => by
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (h.rooted.ne_nil c)
      simpa using (nodup_dartsOf.1 disc.nodup_darts).2 ⟨c, l⟩ ⟨c, l'⟩ d hd hd⟩
    have old (d) : (dartsOf (substitute Γ ∘ u)).count (dartInl d) ≤ 1 :=
      (count_dartInl_substitute_comp hm d).trans_le
        (Multiset.nodup_iff_count_le_one.1 disc.nodup_darts d)
    have nodup : (dartsOf (substitute Γ ∘ u)).Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      rintro ⟨i | a | ⟨c, a⟩, b⟩
      · exact old (.inl i, b)
      · exact old (.inr a, b)
      · obtain ⟨v, hv⟩ := (Γ c).exists_mem_iff (d := (.inr a, b)).2 (by simp)
        grw [count_new_substitute_comp hv, hm, once]
    refine IsPlanar.isDisc (fun G _ θ => ?_) nodup
    let word (p) := conjClass (wordValue θ (substitute Γ p))
    calc conjClass (wordValue θ (legDarts _ (e + 1)))
      _ = conjClass (wordValue θ ((legDarts A _).map dartInl)) := by
          simp [legDarts, Function.comp_def]
      _ ≤ ∏ l : Σ c, Fin (m c), conjClass (wordValue θ ((M l.1).map dartInl)) := by
          simpa only [wordValue_map (f := dartInl) fun _ => rfl] using! disc.planar _
      _ ≤ ∏ l : Σ c, Fin (m c), ∏ v, word ⟨l.1, v⟩ := by
          simp only [word, substitute]
          grw [← (Γ _).planar.conjClass_le_prod_graft]
          simp [← List.map_ofFn]
      _ = ∏ w, word (u w) := (prod_eq_prod_copies hm word).symm

theorem FormsDiscs.sum_length_substitute_le [Fintype A] (closes : ClosesInside (substitute Γ ∘ u)) :
    ∑ w, (substitute Γ (u w)).length ≤ 4 * n * card (Dart (Fin (e + 1) ⊕ A)) := by
  obtain ⟨m, hm, disc⟩ := h.exists_isDisc_copies Γ closes
  calc ∑ w, (substitute Γ (u w)).length
    _ = ∑ l : Σ c, Fin (m c), ∑ v, ((Γ l.1).darts v).length := by
        simpa using sum_eq_sum_copies hm (substitute Γ · |>.length)
    _ ≤ ∑ l : Σ c, Fin (m c), 4 * n * (M l.1).length := by
        grw [PlaneGraph.sum_length_le]
        exact sum_le_sum fun l _ =>
          Nat.le_mul_of_pos_right _ (List.length_pos_iff.2 (h.rooted.ne_nil _))
    _ ≤ _ := by
        grw [← card_le_univ ⟨_, disc.nodup_darts⟩]
        simp [mul_sum]

end PlaneNet
