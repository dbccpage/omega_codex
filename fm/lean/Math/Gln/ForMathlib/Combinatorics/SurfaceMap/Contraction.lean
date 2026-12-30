import Gln.ForMathlib.Combinatorics.SurfaceMap.Basic

open Finset

namespace PlaneNet

variable {E V G : Type} [Group G] {M : V → List (Dart E)} {K : Finset V} {w out : List (Dart E)}

variable (M K w) in
structure MergesTo : Prop where
  coe_eq : .ofList w = ∑ v ∈ K, Multiset.ofList (M v)
  exists_prod_eq ⦃G : Type⦄ [Group G] (ψ : E → G) (loops : ∀ d ∈ w, d.flip ∈ w → ψ d.1 = 1) :
    ∃ θ : E → G, (∀ d ∉ w, θ d.1 = ψ d.1) ∧
      ∏ v ∈ K, conjClass (wordValue θ (M v)) = conjClass (wordValue ψ w)

theorem exists_wordValue_eq_splice {x y a b : List (Dart E)} {d : Dart E} (ψ : E → G)
    (absent : ∀ l ∈ [x, y, a, b], d ∉ l ∧ d.flip ∉ l) :
    ∃ ψ' : E → G, (∀ c, c ≠ d → c ≠ d.flip → ψ' c.1 = ψ c.1) ∧ wordValue ψ' (a ++ d :: b) = 1 ∧
      wordValue ψ' (x ++ d.flip :: y) = wordValue ψ (x ++ (b ++ a) ++ y) := by
  classical
  let g := wordValue ψ (b ++ a)
  have unchanged (l) (hl : l ∈ [x, y, a, b]) (h) :
      wordValue (Function.update ψ d.1 h) l = wordValue ψ l :=
    wordValue_update (absent l hl).1 (absent l hl).2
  refine ⟨Function.update ψ d.1 (bif d.2 then g⁻¹ else g),
    fun c ne ne' => Function.update_of_ne (fun eq => (Dart.eq_or_eq_flip eq).elim ne ne') .., ?_⟩
  cases hb : d.2 <;> simp [unchanged, g, Dart.flip, hb, mul_assoc]

variable [Fintype V]

theorem MergesTo.cons (h : MergesTo M K w) (once : (dartsOf M).Nodup) {v d} (hv : v ∉ K)
    (near : d ∈ M v) (far : d.flip ∈ w) : ∃ w', MergesTo M (cons v K hv) w' := by
  have nodup : (M v ++ w).Nodup := by
    rw [← Multiset.coe_nodup, ← Multiset.coe_add, h.coe_eq,
      ← sum_cons (f := fun v => Multiset.ofList (M v)) hv]
    exact Multiset.nodup_of_le (sum_le_sum_of_subset (subset_univ _)) once
  obtain ⟨x, y, old⟩ := List.append_of_mem far
  obtain ⟨a, b, new⟩ := List.append_of_mem near
  let w' := x ++ d.flip :: (b ++ a ++ d :: y)
  have perm : w'.Perm (M v ++ w) := by
    classical
    simp +arith [List.perm_iff_count, w', old, new, List.count_cons]
  have mem (c) : c ∈ w' ↔ c ∈ M v ∨ c ∈ w := perm.mem_iff.trans List.mem_append
  refine ⟨w', by rw [sum_cons, ← h.coe_eq]; exact Multiset.coe_eq_coe.2 perm, fun G _ ψ loops => ?_⟩
  obtain ⟨ψ', other, one, value⟩ :=
    exists_wordValue_eq_splice (x := x) (y := y) (a := a) (b := b) (d := d) ψ (by grind)
  have value' : wordValue ψ' w = wordValue ψ w' := by
    have trivial : ψ d.1 = 1 := loops d (by simp [mem, near]) (by simp [mem, far])
    rw [old, value]
    simp [w', trivial, Dart.flip]
  have apart : ∀ c ∈ M v, c ∉ w := fun _ hc => List.disjoint_of_nodup_append nodup hc
  have old_loops (c) (hc : c ∈ w) (partner : c.flip ∈ w) : ψ' c.1 = 1 := by
    have off : d ∉ w := apart d near
    rw [other c (by grind only) (by grind only [d.flip_flip])]
    exact loops c ((mem _).2 (.inr hc)) ((mem _).2 (.inr partner))
  obtain ⟨θ, same, prod_eq⟩ := h.exists_prod_eq ψ' old_loops
  have at_v : wordValue θ (M v) = 1 := by
    rw [wordValue_congr fun c hc => same c (apart c hc), new, one]
  refine ⟨θ, fun c absent => ?_, by rw [prod_cons, at_v, conjClass_one, one_mul, prod_eq, value']⟩
  obtain ⟨not_new, eq_zero_of_add_smul_up_eq_smul_etaFour⟩ := not_or.1 ((mem c).not.1 absent)
  rw [same c eq_zero_of_add_smul_up_eq_smul_etaFour, other c (ne_of_mem_of_not_mem near not_new).symm
    (ne_of_mem_of_not_mem far eq_zero_of_add_smul_up_eq_smul_etaFour).symm]

theorem IsConnected.exists_mergesTo (once : (dartsOf M).Nodup) (hM : IsConnected M) :
    ∃ w, MergesTo M univ w := by
  obtain _ | ⟨⟨r⟩⟩ := isEmpty_or_nonempty V
  · exact ⟨[], by simp, fun _ _ ψ _ => ⟨ψ, by simp⟩⟩
  obtain ⟨K, root, ⟨w, merges⟩, maximal⟩ :=
    Finite.exists_le_maximal (p := fun K => ∃ w, MergesTo M K w) (a := {r})
      ⟨M r, by simp, fun _ _ ψ _ => ⟨ψ, by simp⟩⟩
  have closed (v u d) (near : d ∈ M v) (far : d.flip ∈ M u) (hu : u ∈ K) : v ∈ K := by
    by_contra hv
    have mem : d.flip ∈ Multiset.ofList w := merges.coe_eq ▸ Multiset.mem_sum.2 ⟨u, hu, far⟩
    exact hv (maximal (merges.cons once hv near mem) (subset_cons hv) (mem_cons_self v K))
  obtain rfl : K = univ := eq_univ_of_forall fun v => hM (· ∈ K) closed v r (root (by simp))
  exact ⟨w, merges⟩

variable (M out) in
structure ContractsTo : Prop extends IsCombinatorialMap M out where
  exists_prod_le ⦃G : Type⦄ [Group G] (ψ : E → G) : ∃ θ : E → G,
    (∀ d, (∀ v, d ∉ M v) → θ d.1 = ψ d.1) ∧
      ∏ v, conjClass (wordValue θ (M v)) ≤ conjClass (wordValue ψ out)

theorem exists_contractsTo (once : (dartsOf M).Nodup) (hM : IsConnected M) :
    ∃ out, ContractsTo M out := by
  classical
  obtain ⟨w, merges⟩ := hM.exists_mergesTo once
  have mem (d) : d ∈ w ↔ ∃ v, d ∈ M v := by simpa using congr(d ∈ $merges.coe_eq)
  have nodup : w.Nodup := Multiset.coe_nodup.1 (by rwa [merges.coe_eq])
  let Open (a : E) := ∃ b, (a, b) ∉ w
  have open_iff (d : Dart E) : Open d.1 ↔ d ∉ w ∨ d.flip ∉ w := by
    obtain ⟨a, _ | _⟩ := d <;> simp [Open, Dart.flip, or_comm]
  have legs : IsCombinatorialMap M (w.filter (Open ·.1)) :=
    { nodup_darts := once
      nodup := nodup.filter _
      mem_out d := by simp +contextual [open_iff, ← mem] }
  refine ⟨_, legs, fun G _ ψ => ?_⟩
  obtain ⟨θ, same, prod_eq⟩ := merges.exists_prod_eq (fun a => if Open a then ψ a else 1)
    fun d hd partner => if_neg (by simp [open_iff, hd, partner])
  refine ⟨θ, fun d absent => ?_, by rw [prod_eq, wordValue_ite]⟩
  have outside : d ∉ w := by simpa [mem] using absent
  rw [same d outside, if_pos ((open_iff d).2 (.inl outside))]

variable {C : Type} [Fintype C] {W : C → Type} [∀ c, Fintype (W c)] {o : C → List (Dart E)}
  (once : (dartsOf M).Nodup) (e : Sigma W ≃ V)
  (h : ∀ c, ContractsTo (fun v => M (e ⟨c, v⟩)) (o c))
include once h

theorem nodup_dartsOf_of_contractsTo : (dartsOf o).Nodup := by
  refine nodup_dartsOf.2 ⟨fun c => (h c).nodup, fun c c' d hd hd' => ?_⟩
  obtain ⟨⟨v, hv⟩, -⟩ := ((h c).mem_out d).1 hd
  obtain ⟨⟨v', hv'⟩, -⟩ := ((h c').mem_out d).1 hd'
  exact congr($(e.injective ((nodup_dartsOf.1 once).2 _ _ d hv hv')).1)

theorem exists_prod_le_of_contractsTo (ψ : E → G) : ∃ θ : E → G,
    (∀ d, (∀ v, d ∉ M v) → θ d.1 = ψ d.1) ∧
      ∏ v, conjClass (wordValue θ (M v)) ≤ ∏ c, conjClass (wordValue ψ (o c)) := by
  classical
  let P (c v) := M (e ⟨c, v⟩)
  have apart (c c' v v' d) (hd : d ∈ P c v) (hd' : d ∈ P c' v') : c = c' :=
    congrArg Sigma.fst (e.injective ((nodup_dartsOf.1 once).2 _ _ d hd hd'))
  choose θ same le using fun c => (h c).exists_prod_le ψ
  let θ' (a) := if changed : ∃ c, θ c a ≠ ψ a then θ changed.choose a else ψ a
  have agree (c v) : ∀ d ∈ P c v, θ' d.1 = θ c d.1 := fun d hd => by
    unfold θ'
    split_ifs with changed
    · grind [changed.choose_spec]
    · exact not_not.1 (not_exists.1 changed c) |>.symm
  refine ⟨θ', fun d hd => dif_neg fun ⟨c, changed⟩ => changed (same c d fun _ => hd _), ?_⟩
  calc _ = ∏ c, ∏ v, conjClass (wordValue θ' (P c v)) := by rw [← e.prod_comp, Fintype.prod_sigma]
    _ = ∏ c, ∏ v, conjClass (wordValue (θ c) (P c v)) := by
        simp only [fun c v => wordValue_congr (agree c v)]
    _ ≤ _ := by grw [le]

theorem GenusLE.contract {γ} (hγ : GenusLE M γ) : GenusLE o γ := by
  intro G _ ψ trivial
  obtain ⟨θ, same, le⟩ := exists_prod_le_of_contractsTo once e h ψ
  have legs (d) (absent : ∀ v, d ∉ M v) : θ d.1 = 1 :=
    (same d absent).trans (trivial d fun c => by simp [(h c).mem_out, absent])
  grw [← le, ← hγ θ legs]

end PlaneNet
