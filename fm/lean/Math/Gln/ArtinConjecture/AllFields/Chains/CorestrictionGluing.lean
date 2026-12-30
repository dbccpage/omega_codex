import Gln.ArtinConjecture.AllFields.Chains.Corestriction
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch.Corestriction₄
open Sys
open ArtinSoluble.Z.K hiding ExactAt cob
attribute [-simp] Subgroup.coe_subtype
variable {R Γ I A : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A] (Φ : Sys R Γ I A) (G : Subgroup Γ) (V : Set I)

def IsBlock : Prop := ∀ γ, ∀ i ∈ V, Φ.act γ i ∈ V ↔ γ ∈ G

def cutOn (F : List I → Submodule R A) (s : List I) : Submodule R A := if ∀ i ∈ s, i ∈ V then F s else ⊥

def block : Sys R G I A := ⟨fun γ => Φ.act γ, fun γ => Φ.ρ γ, cutOn V Φ.sub, cutOn V Φ.null⟩

variable {Φ G V} {F : List I → Submodule R A} {s t : List I} {H N : Subgroup Γ} {U : Set I}

theorem cutOn_le : cutOn V F s ≤ F s := by unfold cutOn; split_ifs <;> simp
theorem cutOn_eq (h : ∀ i ∈ s, i ∈ V) : cutOn V F s = F s := if_pos h

theorem cutOn_map (f : A → A) (z : f 0 = 0) (h : (∀ i ∈ s, i ∈ V) → (∀ i ∈ t, i ∈ V) ∧ ∀ a ∈ F s, f a ∈ F t) : ∀ a ∈ cutOn V F s, f a ∈ cutOn V F t := by
  by_cases k : ∀ i ∈ s, i ∈ V
  · rw [cutOn_eq k, cutOn_eq (h k).1]; exact (h k).2
  · rw [cutOn, if_neg k]; simp [z]

theorem of_chainsOnVertices (h : ∀ i ∈ s, i ∈ V) (a) : Φ.of s a ∈ Φ.chainsOnVertices V := Submodule.subset_span ⟨s, a, h, rfl⟩

theorem chainsOnVertices_le {P : Submodule R Φ.Ch} (h : ∀ s, (∀ i ∈ s, i ∈ V) → ∀ a ∈ Φ.sub s, a ∉ Φ.null s → Φ.of s a ∈ P) : Φ.chainsOnVertices V ≤ P := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨s, a, k, rfl⟩
  by_cases m : a ∉ Φ.sub s ∨ a ∈ Φ.null s
  · simp [of_eq_zero (.inr m)]
  · exact h s k a (by tauto) (by tauto)

theorem IsBlock.valid (h : IsBlock Φ G V) (v : Φ.Valid) : (block Φ G V).Valid :=
  have w := v.res G.subtype Subtype.val_injective
  have k (γ : G) {s : List I} (m : ∀ i ∈ s, i ∈ V) : ∀ i ∈ s.map (Φ.act γ), i ∈ V := List.forall_mem_map.2 fun i hi => (h γ i (m i hi)).2 γ.2
  ⟨w.act_one, w.act_mul, w.free, w.lin, w.ρ_one, w.ρ_mul, fun _ _ n l => cutOn_map id rfl fun m => ⟨fun i hi => m i (l hi), v.sub_anti n l⟩,
    fun _ _ n l => cutOn_map id rfl fun m => ⟨fun i hi => m i (l hi), v.null_anti n l⟩,
    fun γ s => cutOn_map _ (v.lin γ).map_zero fun m => ⟨k γ m, v.sub_act γ s⟩, fun γ s => cutOn_map _ (v.lin γ).map_zero fun m => ⟨k γ m, v.null_act γ s⟩⟩

variable (Φ G V) in
theorem isMap_block : (block Φ G V).IsMap Φ G.subtype id id :=
  ⟨fun _ _ => rfl, fun _ _ => linOn_id, fun _ _ _ _ _ => rfl, fun s _ a m => by simpa using cutOn_le m, fun s _ a _ m => by simpa using cutOn_le m⟩

variable (Φ G V) in
def inc : (block Φ G V).Ch →ₗ[R] Φ.Ch := Sys.map _ _ id id

theorem inc_of {a} (m : a ∈ (block Φ G V).sub s) : inc Φ G V (Sys.of _ s a) = Φ.of s a := by rw [inc, (isMap_block Φ G V).map_of m, List.map_id]; rfl

theorem IsBlock.isHom (h : IsBlock Φ G V) (v : Φ.Valid) : IsHom 0 (inc Φ G V) := (isMap_block Φ G V).isHom (h.valid v) v

theorem le_range : Φ.chainsOnVertices V ≤ LinearMap.range (inc Φ G V) := chainsOnVertices_le fun _ h _ m _ => ⟨_, inc_of ((cutOn_eq h).ge m)⟩

theorem IsBlock.inj (h : IsBlock Φ G V) (v : Φ.Valid) : Injective (inc Φ G V) := by
  have nz {s} (k : (block Φ G V).sub s ≠ ⊥) : ∀ i ∈ s, i ∈ V := by by_contra n; exact k (if_neg n)
  refine map_injective (isMap_block Φ G V) (h.valid v) v (fun s t γ a b e => ?_) fun s a m n => ?_
  · rw [List.map_id, List.map_id] at e; subst e
    rcases s with _ | ⟨i, s⟩
    exacts [⟨1, rfl⟩, ⟨⟨γ, (h γ i (nz a i (by simp))).1 (nz b _ (by simp))⟩, rfl⟩]
  · by_cases k : (block Φ G V).sub s = ⊥
    exacts [(k.le.trans bot_le) m, (cutOn_eq (nz k)).ge (by simpa using n)]

variable (Φ H U) in
structure IsRetr (r : I → I) : Prop where
  block : IsBlock Φ H U
  mem : ∀ i, r i ∈ U
  eqv : ∀ γ ∈ H, ∀ i, r (Φ.act γ i) = Φ.act γ (r i)

theorem IsRetr.rel {r} (h : IsRetr Φ H U r) (v : Φ.Valid) (q : IsQuasiIsomorphism (cor Φ H))
    (up : ∀ s, s ≠ [] → Φ.sub s ≤ Φ.sub (s.map r ++ s) ∧ Φ.null s ≤ Φ.null (s.map r ++ s)) {x} (m : d x ∈ Φ.chainsOnVertices U) : ∃ z, x + d z ∈ Φ.chainsOnVertices U := by
  have w := v.res H.subtype Subtype.val_injective
  have u := h.block.valid v
  have i := isMap_block Φ H U
  have a : (Corestriction₄.block Φ H U).IsMap (Φ.res H.subtype) id id id := ⟨i.act, i.lin, i.eqv, i.sub, i.null⟩
  have mr (s : List I) : ∀ i ∈ s.map r, i ∈ U := List.forall_mem_map.2 fun i _ => h.mem i
  have b : (Φ.res H.subtype).IsMap (Corestriction₄.block Φ H U) id r id := ⟨fun γ => h.eqv γ γ.2, fun _ _ => linOn_id, fun _ _ _ _ _ => rfl,
    fun s n a m => (cutOn_eq (mr s)).ge (v.sub_anti (by simpa) (List.subset_append_left _ _) ((up s n).1 m)),
    fun s n a _ m => (cutOn_eq (mr s)).ge (v.null_anti (by simpa) (List.subset_append_left _ _) ((up s n).2 m))⟩
  have E := a.isEquiv_of_inverse b u w (fun _ => rfl) (fun _ => rfl) (fun s n a m =>
    ⟨rfl, cutOn_map id rfl (fun k => ⟨List.forall_mem_append.2 ⟨mr s, k⟩, (up s n).1⟩) a m,
      cutOn_map id rfl (fun k => ⟨List.forall_mem_append.2 ⟨mr s, k⟩, (up s n).2⟩) a⟩) fun s n a m => ⟨rfl, (up s n).1 m, fun m => (up s n).2 m⟩
  have e : cor Φ H ∘ₗ Sys.map _ _ id id = inc Φ H U := hom_ext fun s _ x m => by rw [LinearMap.comp_apply, a.map_of m, cor_of, inc_of m, List.map_id]; rfl
  have Q := q.comp E.qis (isHom_cor v H) E.toIsHom
  rw [e] at Q
  have c := (h.block.isHom v).comm
  have ra (y) : inc Φ H U y ∈ Φ.chainsOnVertices U := by
    induction y using Ch.ind with
    | of s a m =>
      rw [inc_of m]
      by_cases k : ∀ i ∈ s, i ∈ U
      · exact of_chainsOnVertices k a
      · simp [show a = 0 from (show cutOn U Φ.sub s = ⊥ from if_neg k).le m]
    | add _ _ a b => rw [map_add]; exact add_mem a b
  obtain ⟨y, hy⟩ := le_range (G := H) m
  obtain ⟨y, rfl⟩ := Q.inj y x (h.block.inj v (by rw [← c, hy, v.isDifferentialGraded₂.dd, map_zero])) hy.symm
  obtain ⟨t, z, -, ht⟩ := Q.surj (x - inc Φ H U y) (by simp [c, hy])
  exact ⟨z, by convert add_mem (ra t) (ra y) using 1; rw [ht]; abel⟩

theorem IsRetr.rel_block {r} (h : IsRetr Φ H U r) (v : Φ.Valid) (bl : IsBlock Φ G V) (n : N.Normal) (gen : ∀ γ ∈ G, ∃ ν ∈ G, ν ∈ N ∧ ν * γ ∈ H)
    (orb : ∀ i ∈ V, ∃ ν ∈ G, ν ∈ N ∧ Φ.act ν (r i) = i)
    (fac : ∀ s t, t ≠ [] → (∀ i ∈ s, i ∈ V) → (∀ i ∈ t, i ∈ V) → (∀ i ∈ t, ∃ ν ∈ N, Φ.act ν i ∈ s) → Φ.sub s ≤ Φ.sub t ∧ Φ.null s ≤ Φ.null t)
    (fib : ∀ (Δ : Type) [Group Δ] (ι : Δ →* Γ), Injective ι → ι.range = N ⊓ G → ∀ s, s ≠ [] → (∀ i ∈ s, i ∈ V) → (fibre Φ ι s).Valid →
      IsQuasiIsomorphism (cor (fibre Φ ι s) (H.comap ι))) : ∀ x ∈ Φ.chainsOnVertices V, d x ∈ Φ.chainsOnVertices (V ∩ U) → ∃ z, x + d z ∈ Φ.chainsOnVertices U := by
  intro x m k
  have w := bl.valid v
  have fc : Fac (Corestriction₄.block Φ G V) (N.subgroupOf G) := fun s t ne o => by
    have a (k : ∀ i ∈ s, i ∈ V) (i) (hi : i ∈ t) : i ∈ V := by
      obtain ⟨γ, -, m⟩ := o i hi
      simpa [Corestriction₄.block, ← v.act_mul, v.act_one] using (bl γ.1⁻¹ _ (k _ m)).2 (inv_mem γ.2)
    have b (k) := fac s t ne k (a k) fun i hi => (o i hi).elim fun γ h => ⟨γ, h⟩
    exact ⟨cutOn_map id rfl fun k => ⟨a k, (b k).1⟩, cutOn_map id rfl fun k => ⟨a k, (b k).2⟩⟩
  have off {s} (k : ¬ ∀ i ∈ s, i ∈ V) {F} {P : Submodule R A} : cutOn V F s ≤ P := (if_neg k).le.trans bot_le
  have q : IsQuasiIsomorphism (cor (Corestriction₄.block Φ G V) (H.subgroupOf G)) := by
    refine isQuasiIsomorphism_corestriction_of_fibres w inferInstance fc (fun γ => (gen γ γ.2).elim fun ν h => ⟨⟨ν, h.1⟩, h.2⟩) fun s ne => ?_
    by_cases k : ∀ i ∈ s, i ∈ V
    · have e : fibre (Corestriction₄.block Φ G V) (N.subgroupOf G).subtype s = fibre Φ (G.subtype.comp (N.subgroupOf G).subtype) s := by
        simp only [fibre, Corestriction₄.block, cutOn_eq k]; rfl
      rw [e]
      exact fib _ (G.subtype.comp (N.subgroupOf G).subtype) (Subtype.val_injective.comp Subtype.val_injective) (by simp [MonoidHom.range_comp]) s ne k
        (e ▸ fc.valid w ne)
    · exact isQuasiIsomorphism_of_le fun _ => off k
  have h' : IsRetr (Corestriction₄.block Φ G V) (H.subgroupOf G) U r := ⟨fun γ => h.block γ, h.mem, fun γ => h.eqv γ⟩
  obtain ⟨x, rfl⟩ := le_range (G := G) m
  obtain ⟨y, y1, y2⟩ := chainsOnVertices_le (P := .map (inc Φ G V) (chainsOnVertices _ U))
    (fun s h a m _ => ⟨_, of_chainsOnVertices (fun i hi => (h i hi).2) a, inc_of ((cutOn_eq fun i hi => (h i hi).1).ge m)⟩) k
  obtain rfl := bl.inj v (y2.trans ((bl.isHom v).comm x))
  obtain ⟨z, hz⟩ := h'.rel w q (fun s ne => by
    by_cases k : ∀ i ∈ s, i ∈ V
    · refine fc _ _ (by simp [ne]) (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun i hi => ?_, fun i hi => ⟨1, one_mem _, by rwa [w.act_one]⟩⟩)
      obtain ⟨ν, a, b, c⟩ := orb i (k i hi)
      exact ⟨⟨ν, a⟩, b, by rwa [← c] at hi⟩
    · exact ⟨off k, off k⟩) y1
  refine ⟨inc Φ G V z, ?_⟩
  rw [(bl.isHom v).comm, ← map_add]
  exact chainsOnVertices_le (P := .comap (inc Φ G V) (chainsOnVertices _ U)) (fun s h a m _ => by rw [Submodule.mem_comap, inc_of m]; exact of_chainsOnVertices h a) hz

theorem rel_of_cover {ι : Type} [Fintype ι] (v : Φ.Valid) {V : ι → Set I} (dj : ∀ b c γ, ∀ i ∈ V b, Φ.act γ i ∈ V c → b = c)
    (cover : ∀ s, ¬ Φ.sub s ≤ Φ.null s → (∃ γ, ∀ i ∈ s, Φ.act γ i ∈ U) ∨ ∃ b γ, ∀ i ∈ s, Φ.act γ i ∈ V b)
    (meet : ∀ b s, ¬ Φ.sub s ≤ Φ.null s → (∀ i ∈ s, i ∈ U) → (∃ γ, ∀ i ∈ s, Φ.act γ i ∈ V b) → ∃ γ, ∀ i ∈ s, Φ.act γ i ∈ V b ∩ U)
    (rel : ∀ b, ∀ x ∈ Φ.chainsOnVertices (V b), d x ∈ Φ.chainsOnVertices (V b ∩ U) → ∃ z, x + d z ∈ Φ.chainsOnVertices U) {x} (m : d x ∈ Φ.chainsOnVertices U) : ∃ z, x + d z ∈ Φ.chainsOnVertices U := by
  have mv {V : Set I} {s} (a) : (∃ γ, ∀ i ∈ s, Φ.act γ i ∈ V) → Φ.of s a ∈ Φ.chainsOnVertices V := fun ⟨γ, h⟩ => by
    rw [← Shapiro.of_act v γ]; exact of_chainsOnVertices (List.forall_mem_map.2 h) _
  have dm {V x} : x ∈ Φ.chainsOnVertices V → d x ∈ Φ.chainsOnVertices V := fun m => chainsOnVertices_le (P := .comap Φ.D (Φ.chainsOnVertices V)) (fun s h a m _ => by
    rw [Submodule.mem_comap, D_apply, v.d_of m]; exact cob_mem fun t l _ => of_chainsOnVertices (fun i hi => h i (l hi)) a) m
  obtain ⟨y, y1, y2⟩ : ∃ y : ι → Φ.Ch, (∀ b, y b ∈ Φ.chainsOnVertices (V b)) ∧ x - ∑ b, y b ∈ Φ.chainsOnVertices U := by
    clear m
    induction x using Ch.ind with
    | of s a m =>
      by_cases l : Φ.sub s ≤ Φ.null s
      · exact ⟨0, by simp [of_null (l m)]⟩
      obtain h | ⟨b, h⟩ := cover s l
      · exact ⟨0, by simpa using mv a h⟩
      · exact ⟨Pi.single b (Φ.of s a), fun c => by obtain rfl | e := eq_or_ne c b; exacts [by simpa using mv a h, by simp [e]], by simp⟩
    | add _ _ a b =>
      obtain ⟨y, y1, y2⟩ := a; obtain ⟨z, z1, z2⟩ := b
      exact ⟨fun b => y b + z b, fun b => add_mem (y1 b) (z1 b), by rw [Finset.sum_add_distrib, add_sub_add_comm]; exact add_mem y2 z2⟩
  suffices k : ∀ b, d (y b) ∈ Φ.chainsOnVertices (V b ∩ U) by
    choose z hz using fun b => rel b _ (y1 b) (k b)
    exact ⟨∑ b, z b, by simpa [Finset.sum_add_distrib, ← add_assoc] using add_mem y2 (sum_mem (t := .univ) fun b _ => hz b)⟩
  intro b
  have co : Φ.IsCo fun s a => if ∃ γ, ∀ i ∈ s, Φ.act γ i ∈ V b then Φ.of s a else 0 := by
    refine ⟨by simp, fun s => ?_, fun s a _ n => by simp [of_null n], fun γ s a _ _ => if_congr ?_ (Shapiro.of_act v _ _ _) rfl⟩
    · split_ifs; exacts [Φ.isCo_of.lin s, IsCo.zero.lin s]
    · exact (Equiv.mulRight γ).exists_congr fun δ => by simp [v.act_mul]
  obtain ⟨P, hP⟩ : ∃ P : Φ.Ch →ₗ[R] Φ.Ch, ∀ {s a}, a ∈ Φ.sub s → P (Φ.of s a) = if ∃ γ, ∀ i ∈ s, Φ.act γ i ∈ V b then Φ.of s a else 0 := ⟨_, co.desc_of⟩
  have p1 : Φ.chainsOnVertices U ≤ .comap P (Φ.chainsOnVertices (V b ∩ U)) := chainsOnVertices_le fun s h a m n => by
    rw [Submodule.mem_comap, hP m]; split_ifs with k
    exacts [mv a (meet b s (fun l => n (l m)) h k), zero_mem _]
  have p2 : Φ.chainsOnVertices (V b) ≤ LinearMap.eqLocus P .id := chainsOnVertices_le fun s h a m _ => (hP m).trans (if_pos ⟨1, by simpa [v.act_one]⟩)
  have p3 (c) (ne : c ≠ b) : Φ.chainsOnVertices (V c) ≤ LinearMap.ker P := chainsOnVertices_le fun s h a m _ => (hP m).trans <| by
    rcases s with _ | ⟨i, s⟩
    exacts [by simp, if_neg fun ⟨γ, k⟩ => ne (dj _ _ γ i (h i (by simp)) (k i (by simp)))]
  have : ∑ c, P (d (y c)) ∈ Φ.chainsOnVertices (V b ∩ U) := by simpa using p1 (sub_mem m (dm y2))
  rwa [Fintype.sum_eq_single b fun c ne => LinearMap.mem_ker.1 (p3 c ne (dm (y1 c))), LinearMap.mem_eqLocus.1 (p2 (dm (y1 b)))] at this

end ArtinAllFields.Ch.Corestriction₄
