import Gln.GaussianModel.AllRanks.Toric.Exactness

noncomputable section

namespace Grand.ParametrisedFamilies

open Set Filter Topology Pointwise

section

variable {α ι : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] {c r : ι → α}

theorem column_le (hc : ∀ i j, c i ≤ c j ∨ c j ≤ c i) (hr : ∀ i j, r i ≤ r j ∨ r j ≤ r i) (p : ι) (Q : Finset ι) :
    c p ⊓ Q.sup (fun q => c q ⊓ r q) ≤ Q.sup fun q => r q ⊓ (c p ⊓ c q) := by
  classical
  have : Q.sup (fun q => c q ⊓ r q) ≤ (Q.filter (c p ≤ c ·)).sup r ⊔ Q.sup fun q => r q ⊓ (c p ⊓ c q) := Finset.sup_le fun q m => (hc p q).elim
    (fun l => le_sup_of_le_left (Finset.le_sup_of_le (Finset.mem_filter.2 ⟨m, l⟩) inf_le_right))
    fun l => le_sup_of_le_right (Finset.le_sup_of_le m (by rw [inf_of_le_right l, inf_comm]))
  grw [this]
  rw [← inf_sup_assoc_of_le _ (Finset.sup_le fun _ _ => inf_le_right.trans inf_le_left)]
  refine sup_le ?_ le_rfl
  rcases (Q.filter (c p ≤ c ·)).eq_empty_or_nonempty with e | n
  · simp [e]
  obtain ⟨q, m, top⟩ := Finset.exists_maximalFor r _ n
  obtain ⟨m, l⟩ := Finset.mem_filter.1 m
  exact Finset.le_sup_of_le m (le_inf (inf_le_right.trans (Finset.sup_le fun i m => (hr i q).elim id (top m))) (inf_le_left.trans (le_inf le_rfl l)))

theorem stairs_le (hc : ∀ i j, c i ≤ c j ∨ c j ≤ c i) (hr : ∀ i j, r i ≤ r j ∨ r j ≤ r i) {A B : Finset ι} {Z : α}
    (h : ∀ a ∈ A, ∀ b ∈ B, c a ⊓ c b ⊓ (r a ⊓ r b) ≤ Z) : A.sup (fun q => c q ⊓ r q) ⊓ B.sup (fun q => c q ⊓ r q) ≤ Z := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | insert p A _ ih =>
    rw [Finset.forall_mem_insert] at h
    have one := column_le hc hr p (A ∪ B)
    have two := column_le (r := fun q => c p ⊓ c q) hr (fun i j => (hc i j).imp (inf_le_inf_left _) (inf_le_inf_left _)) p (A ∪ B)
    have key := (inf_le_inf_left _ one).trans two
    rw [Finset.sup_union, Finset.sup_union, ← inf_assoc, inf_comm (r p)] at key
    set a := A.sup fun q => c q ⊓ r q
    set b := B.sup fun q => c q ⊓ r q
    replace key : c p ⊓ r p ⊓ (a ⊔ b) ≤ a ⊔ Z ⊓ b := key.trans <| sup_le_sup (Finset.sup_mono_fun fun _ _ => inf_le_inf inf_le_right inf_le_right)
      (le_inf (Finset.sup_le h.1) (Finset.sup_mono_fun fun _ _ => inf_le_inf inf_le_right inf_le_right))
    calc _ ≤ (a ⊔ c p ⊓ r p) ⊓ (a ⊔ b) ⊓ b := by rw [Finset.sup_insert, sup_comm, inf_assoc, inf_of_le_right (le_sup_right : b ≤ a ⊔ b)]
      _ ≤ (Z ⊓ b ⊔ a) ⊓ b := by
        rw [sup_inf_assoc_of_le _ le_sup_left, sup_comm _ a]; exact inf_le_inf_right _ (sup_le le_sup_left key)
      _ ≤ Z := by rw [sup_inf_assoc_of_le _ inf_le_right]; exact sup_le inf_le_left (ih h.2)

end

variable {U E E' R M ι : Type} [Ring R] [AddCommGroup M] [Module R M] {t : ℝ} {x : M}

def total (n : ℝ → U → Submodule R M) (t : ℝ) (A : Set U) : Submodule R M := ⨆ φ ∈ A, n t φ

section

variable {n : ℝ → U → Submodule R M} {A B O : Set U} {u v : U}

theorem le_total_of_mem (h : u ∈ A) : n t u ≤ total n t A := le_biSup _ h

@[gcongr] theorem total_mono (h : A ⊆ B) : total n t A ≤ total n t B := biSup_mono h

theorem total_union : total n t (A ∪ B) = total n t A ⊔ total n t B := iSup_union

@[simp] theorem total_empty : total n t ∅ = ⊥ := by simp [total]

@[elab_as_elim] theorem total_induction {C : M → Prop} (h : x ∈ total n t A) (zero : C 0) (add : ∀ x y, C x → C y → C (x + y))
    (mem : ∀ u ∈ A, ∀ x ∈ n t u, C x) : C x := by
  rw [total, iSup_subtype'] at h
  exact Submodule.iSup_induction (motive := C) _ h (fun u => mem u u.2) zero add

theorem exists_finite (h : x ∈ total n t A) : ∃ F : Set U, F ⊆ A ∧ F.Finite ∧ x ∈ total n t F := by
  refine total_induction h ⟨∅, by simp⟩ ?_ fun u m _ h => ⟨{u}, by simpa, by simp, le_total_of_mem (mem_singleton u) h⟩
  rintro x y ⟨F, a, f, m⟩ ⟨F', b, g, k⟩
  exact ⟨F ∪ F', union_subset a b, f.union g, by rw [total_union]; exact Submodule.add_mem_sup m k⟩

variable [AddCommGroup U] [Module ℚ U]

def ray (u : U) : Set U := (· • u) '' Ici (0 : ℚ)

theorem zero_mem_ray : 0 ∈ ray u := ⟨0, by simp⟩

theorem convex_ray : Convex ℚ (ray u) := (convex_Ici 0).linear_image (.toSpanSingleton ℚ U u)

def recessionCone (O : Set U) : PointedCone ℚ U where
  carrier := {u | ∀ c ∈ O, ∀ q : ℚ, 0 ≤ q → c + q • u ∈ O}
  zero_mem' := by simp +contextual
  add_mem' a b c m q l := by simpa [add_assoc] using b _ (a c m q l) q l
  smul_mem' r _ a c m q l := by simpa [mul_smul] using a c m _ (mul_nonneg l r.2)

theorem recessionCone_le_add : recessionCone O ≤ recessionCone (O + A) := by
  rintro u h _ ⟨c, m, a, k, rfl⟩ q l
  exact ⟨_, h c m q l, a, k, add_right_comm ..⟩

theorem mem_recessionCone_ray : u ∈ recessionCone (O + ray u) := by
  rintro _ ⟨c, m, _, ⟨r, k, rfl⟩, rfl⟩ q l
  exact ⟨c, m, _, ⟨_, add_nonneg k l, rfl⟩, by simp [add_smul, add_assoc]⟩

def Separates (A B C : Set U) : Prop := Convex ℚ C ∧ ∀ a ∈ A, ∀ b ∈ B, ∃ q ∈ Icc (0 : ℚ) 1, q • a + (1 - q) • b ∈ C

theorem separates_cut (c : Convex ℚ O) (k : Convex ℚ A) (ℓ : U →ₗ[ℚ] ℚ) (r : ℚ) :
    Separates (O ∩ {u | ℓ u ≤ r} + A) (O ∩ {u | r ≤ ℓ u} + A) (O ∩ {u | ℓ u = r} + A) := by
  refine ⟨(c.inter (convex_hyperplane ℓ.isLinear r)).add k, ?_⟩
  rintro _ ⟨a, ha, u, hu, rfl⟩ _ ⟨b, hb, v, hv, rfl⟩
  obtain ⟨p, q, hp, hq, s, e⟩ := Icc_subset_segment (𝕜 := ℚ) ⟨ha.2, hb.2⟩
  obtain rfl := eq_sub_of_add_eq' s
  exact ⟨p, ⟨hp, sub_nonneg.1 hq⟩, _, ⟨c ha.1 hb.1 hp hq s, by simpa using e⟩, _, k hu hv hp hq s, by dsimp; module⟩

theorem cut_induction [Finite ι] (ℓ : ι → U →ₗ[ℚ] ℚ) {δ : ℚ} (pos : 0 ≤ δ) {p : Set U → Prop}
    (small : ∀ O, (∀ u ∈ O, ∀ v ∈ O, ∀ i, |ℓ i (u - v)| ≤ δ) → p O)
    (cut : ∀ O, Convex ℚ O → ∀ i r, p (O ∩ {u | ℓ i u ≤ r}) → p (O ∩ {u | r ≤ ℓ i u}) → p O) (k : ι → ℕ) (c : Convex ℚ O)
    (h : ∀ i, ∃ a, ∀ u ∈ O, ℓ i u ∈ Icc a (a + δ * k i)) : p O := by
  classical
  induction k using WellFoundedLT.induction generalizing O with | _ k ih
  by_cases! l : ∀ i, k i ≤ 1
  · exact small O fun u hu v hv i => (h i).elim fun a b => by
      have := mul_le_of_le_one_right pos (Nat.cast_le_one.2 (l i))
      rw [map_sub, abs_le]; constructor <;> linarith [(b u hu).1, (b u hu).2, (b v hv).1, (b v hv).2]
  obtain ⟨i, l⟩ := l
  obtain ⟨a, b⟩ := h i
  have two : δ * 2 ≤ δ * k i := by gcongr; exact_mod_cast l
  have step {A} (k' : Convex ℚ A) (a) (b : ∀ u ∈ O ∩ A, ℓ i u ∈ Icc a (a + δ * (k i - 1))) : p (O ∩ A) :=
    ih (Function.update k i (k i - 1)) (update_lt_self_iff.2 (by omega)) (c.inter k') fun j => by
      obtain rfl | n := eq_or_ne j i
      · exact ⟨a, by rwa [Function.update_self, Nat.cast_sub l.le, Nat.cast_one]⟩
      · rw [Function.update_of_ne n]; exact (h j).imp fun a b u m => b u m.1
  exact cut O c i (a + δ) (step (convex_halfSpace_le (ℓ i).isLinear _) a fun u m => ⟨(b u m.1).1, by linarith [m.2.out]⟩)
    (step (convex_halfSpace_ge (ℓ i).isLinear _) _ fun u m => ⟨m.2, by linarith [(b u m.1).2]⟩)

structure Varies (n : ℝ → U → Submodule R M) (ℓ : ι → U →ₗ[ℚ] ℚ) : Prop where
  lower {t : ℝ} {u : U} {x : M} : x ∈ n t u → ∀ᶠ s in 𝓝 t, x ∈ n s u
  near {s t : ℝ} : s < t → ∃ δ > 0, ∀ u v, (∀ i, |ℓ i (u - v)| ≤ δ) → n s u ≤ n t v

theorem Varies.glue [Finite ι] {ℓ : ι → U →ₗ[ℚ] ℚ} (h : Varies n ℓ) {K K' : Set U} (k : Convex ℚ (K ∪ K'))
    (sep : ∀ t A B C, Separates A B (C + (K ∪ K')) → total n t A ⊓ total n t B ≤ total n t (C + (K ∪ K'))) {Z : Submodule R M} (c : Convex ℚ O)
    (point : ∀ u ∈ O, total n t ({u} + K) ⊓ total n t ({u} + K') ≤ Z) : total n t (O + K) ⊓ total n t (O + K') ≤ Z := by
  rintro x ⟨a, b⟩
  let B (N : ℚ) := O ∩ ⋂ i, ℓ i ⁻¹' Icc (-N) N
  have bound {K} (m : x ∈ total n t (O + K)) : ∀ᶠ p in atTop ×ˢ 𝓝[<] t, x ∈ total n p.2 (B p.1 + K) := by
    refine total_induction m (by simp) (fun _ _ a b => (a.and b).mono fun _ h => add_mem h.1 h.2) ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩ x m
    exact ((eventually_all.2 fun i => eventually_ge_atTop |ℓ i u|).prod_mk (nhdsWithin_le_nhds (h.lower m))).mono fun p ⟨l, m⟩ =>
      le_total_of_mem (Set.add_mem_add (s := B p.1) ⟨hu, mem_iInter.2 fun i => abs_le.1 (l i)⟩ hv) m
  obtain ⟨⟨N, s⟩, m, l⟩ := (((bound a).and (bound b)).and (eventually_mem_nhdsWithin.prod_inr _)).exists
  obtain ⟨δ, pos, near⟩ := h.near l
  obtain ⟨j, big⟩ := exists_nat_ge (2 * N / δ)
  refine cut_induction (p := fun A => A ⊆ O → total n s (A + K) ⊓ total n s (A + K') ≤ Z) (O := B N) ℓ pos.le (fun A small sub => ?_)
    (fun A c i r lo hi sub => ?_) (fun _ => j) (c.inter (convex_iInter fun i => (convex_Icc ..).linear_preimage _))
    (fun i => ⟨-N, fun u m => ⟨(mem_iInter.1 m.2 i).1, by linarith [(mem_iInter.1 m.2 i).2, (div_le_iff₀ pos).1 big]⟩⟩) inter_subset_left m
  · rcases A.eq_empty_or_nonempty with rfl | ⟨u, m⟩
    · simp
    have le (K : Set U) : total n s (A + K) ≤ total n t ({u} + K) := iSup₂_le fun _ ⟨v, hv, w, hw, e⟩ =>
      (near _ _ (by simpa [← e] using small v hv u m)).trans (le_total_of_mem (Set.add_mem_add (mem_singleton u) hw))
    exact (inf_le_inf (le K) (le K')).trans (point u (sub m))
  refine le_trans ?_ ((Toric.sup_inf_sup_le_of_sup_inf_sup_le ?_).trans (sup_le (lo (inter_subset_left.trans sub)) (hi (inter_subset_left.trans sub))))
  · simp [← total_union, ← union_add, ← inter_union_distrib_left, ← Set.ofPred_or, le_total]
  · rw [← total_union, ← total_union, ← add_union, ← add_union]
    grw [sep s _ _ _ (separates_cut c k (ℓ i) r), add_union, total_union]
    refine sup_le_sup (le_inf ?_ ?_) (le_inf ?_ ?_) <;> exact total_mono (add_subset_add_right (inter_subset_inter_right _ (by simp +contextual)))

end

variable [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] {n : ℝ → E × E' → Submodule R M} {A B C : Set (E × E')}

def Stairs (n : ℝ → E × E' → Submodule R M) : Prop := ∀ t O O', Convex ℚ O → Convex ℚ O' → total n t (O ×ˢ univ) ⊓ total n t (univ ×ˢ O') ≤ total n t (O ×ˢ O')

theorem Stairs.local (h : Stairs n) (a : A.Finite) (b : B.Finite) (sep : Separates A B C)
    (fst : ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B, (u.1 - v.1, 0) ∈ recessionCone C ∨ (v.1 - u.1, 0) ∈ recessionCone C)
    (snd : ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B, (0, u.2 - v.2) ∈ recessionCone C ∨ (0, v.2 - u.2) ∈ recessionCone C) : total n t A ⊓ total n t B ≤ total n t C := by
  classical
  have := (a.union b).fintype
  let X (u : ↥(A ∪ B)) := {φ | (φ - u.1.1, 0) ∈ recessionCone C}
  let Y (u : ↥(A ∪ B)) := {φ | (0, φ - u.1.2) ∈ recessionCone C}
  have cx (u) : Convex ℚ (X u) := by simpa [X, sub_eq_add_neg] using! ((recessionCone C).convex.linear_preimage (.inl ℚ E E')).translate_preimage_left (-u.1.1)
  have cy (u) : Convex ℚ (Y u) := by simpa [Y, sub_eq_add_neg] using! ((recessionCone C).convex.linear_preimage (.inr ℚ E E')).translate_preimage_left (-u.1.2)
  have tx (u v) : X u ⊆ X v ∨ X v ⊆ X u := by refine (fst u u.2 v v.2).imp ?_ ?_ <;> exact fun a φ b => by simpa [X] using add_mem b.out a
  have ty (u v) : Y u ⊆ Y v ∨ Y v ⊆ Y u := by refine (snd u u.2 v v.2).imp ?_ ?_ <;> exact fun a φ b => by simpa [Y] using add_mem b.out a
  have le {F} (l : F ⊆ A ∪ B) : total n t F ≤ Finset.sup {u | u.1 ∈ F} fun u => total n t (X u ×ˢ univ) ⊓ total n t (univ ×ˢ Y u) :=
    iSup₂_le fun u m => Finset.le_sup_of_le (b := ⟨u, l m⟩) (by simpa) (le_inf (le_total_of_mem (by simp [X, ← Prod.zero_eq_mk])) (le_total_of_mem (by simp [Y, ← Prod.zero_eq_mk])))
  refine (inf_le_inf (le subset_union_left) (le subset_union_right)).trans (stairs_le (fun u v => (tx u v).imp (fun _ => by gcongr) fun _ => by gcongr)
    (fun u v => (ty u v).imp (fun _ => by gcongr) fun _ => by gcongr) fun u hu v hv => ?_)
  refine le_trans (inf_le_inf ?_ ?_) ((h t _ _ ((cx u).inter (cx v)) ((cy u).inter (cy v))).trans (total_mono fun w m => ?_))
  · rcases tx u v with l | l <;> simp [inter_eq_left.2, inter_eq_right.2, l]
  · rcases ty u v with l | l <;> simp [inter_eq_left.2, inter_eq_right.2, l]
  obtain ⟨q, l, k⟩ := sep.2 u (by simpa using hu) v (by simpa using hv)
  convert add_mem m.1.2.out m.2.2.out _ (add_mem m.1.1.out m.2.1.out _ k q l.1) _ (sub_nonneg.2 l.2) using 1
  ext <;> simp <;> module

theorem Stairs.inf_le [Module.Finite ℚ E] [Module.Finite ℚ E'] [Finite ι] (h : Stairs n) {ℓ : ι → E × E' →ₗ[ℚ] ℚ} (varies : Varies n ℓ)
    (pure : ∀ t O O' u, Convex ℚ O → Convex ℚ O' → u.1 = 0 ∨ u.2 = 0 → total n t (O ×ˢ O' + ray u) ⊓ total n t (O ×ˢ O' + ray (-u)) ≤ total n t (O ×ˢ O'))
    (sep : Separates A B C) : total n t A ⊓ total n t B ≤ total n t C := by
  suffices ∀ S : Submodule ℚ (E × E'), (∃ X Y, S = .prod X Y) → ∀ t A B C, Separates A B C → (S : Set (E × E')) ⊆ recessionCone C → total n t A ⊓ total n t B ≤ total n t C from
    this ⊥ ⟨⊥, ⊥, by simp⟩ t A B C sep (by simp)
  intro S
  induction S using WellFoundedGT.induction with | _ S ih
  rintro ⟨X, Y, e⟩ t A B C sep inv x ⟨a, b⟩
  have glue {O u} (c : Convex ℚ O) (inv : (S : Set (E × E')) ⊆ recessionCone O) (p : u.1 = 0 ∨ u.2 = 0) :
      total n t (O + ray u) ⊓ total n t (O + ray (-u)) ≤ total n t O := by
    by_cases m : u ∈ S
    · exact inf_le_left.trans (total_mono (by rintro _ ⟨c, k, _, ⟨q, l, rfl⟩, rfl⟩; exact inv m c k q l))
    have whole : (S + ray u) ∪ (S + ray (-u)) = ↑(S ⊔ ℚ ∙ u) := by
      rw [← add_union, Submodule.coe_sup]; congr 1; ext v
      refine ⟨by rintro (⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) <;> simp [Submodule.smul_mem], fun m => ?_⟩
      obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 m
      exact (le_total 0 q).imp (⟨q, ·, rfl⟩) fun l => ⟨-q, by simpa⟩
    refine le_trans (by gcongr <;> exact subset_add_right _ S.zero_mem) (varies.glue (whole ▸ Submodule.convex _) (fun t A B C sep => ?_) c fun v k => ?_)
    · refine ih (S ⊔ ℚ ∙ u) (by simpa) ?_ t A B _ sep ?_
      · rcases p with p | p <;> [use X, Y ⊔ ℚ ∙ u.2; use X ⊔ ℚ ∙ u.1, Y] <;>
          simp only [e, LinearMap.prod_eq_sup_map, Submodule.map_sup, Submodule.map_span, image_singleton, LinearMap.inl_apply, LinearMap.inr_apply, ← p]
        exacts [sup_assoc .., sup_right_comm ..]
      · rw [whole]; rintro v hv _ ⟨c, hc, w, hw, rfl⟩ q -
        exact ⟨c, hc, _, add_mem hw (Submodule.smul_mem _ q hv), (add_assoc ..).symm⟩
    · have : {v} + (S : Set (E × E')) = ({v.1} + (X : Set E)) ×ˢ ({v.2} + (Y : Set E')) := by rw [← prod_add_prod_comm, e]; simp
      rw [← add_assoc, ← add_assoc, this]
      refine (pure t _ _ u ((convex_singleton _).add X.convex) ((convex_singleton _).add Y.convex) p).trans (total_mono (this ▸ ?_))
      rintro _ ⟨_, rfl, w, hw, rfl⟩
      simpa using inv hw _ k 1 zero_le_one
  obtain ⟨A', sa, fa, a⟩ := exists_finite a
  obtain ⟨B', sb, fb, b⟩ := exists_finite b
  have f := fa.union fb
  let T : Set (E × E') := image2 (fun u v => (u.1 - v.1, 0)) (A' ∪ B') (A' ∪ B') ∪ image2 (fun u v => (0, u.2 - v.2)) (A' ∪ B') (A' ∪ B')
  suffices ∀ O ⊇ C, Convex ℚ O → (S : Set (E × E')) ⊆ recessionCone O → (∀ u ∈ T, u ∈ T ∨ u ∈ recessionCone O ∨ -u ∈ recessionCone O) → x ∈ total n t O from
    this C .rfl sep.1 inv fun _ => .inl
  refine Finite.induction_on_subset (motive := fun F _ => ∀ O ⊇ C, Convex ℚ O → (S : Set (E × E')) ⊆ recessionCone O →
    (∀ u ∈ T, u ∈ F ∨ u ∈ recessionCone O ∨ -u ∈ recessionCone O) → x ∈ total n t O) T ((f.image2 _ f).union (f.image2 _ f)) (fun O l c _ d => ?_)
    fun {u F} m _ _ ih O l c inv d => ?_
  · exact h.local fa fb ⟨c, fun a ha b hb => (sep.2 a (sa ha) b (sb hb)).imp fun _ => .imp_right (l ·)⟩
      (fun u a v b => by simpa using d _ (.inl (mem_image2_of_mem a b))) (fun u a v b => by simpa using d _ (.inr (mem_image2_of_mem a b))) ⟨a, b⟩
  have (v) (e : v = u ∨ v = -u) : x ∈ total n t (O + ray v) :=
    ih _ (l.trans (subset_add_left _ zero_mem_ray)) (c.add convex_ray) (inv.trans recessionCone_le_add) fun w m => by
      rcases d w m with (rfl | k) | k
      exacts [.inr (by rcases e with rfl | rfl <;> simp [mem_recessionCone_ray]), .inl k, .inr (k.imp (recessionCone_le_add ·) (recessionCone_le_add ·))]
  exact glue c inv (by rcases m with ⟨_, -, _, -, rfl⟩ | ⟨_, -, _, -, rfl⟩ <;> simp) ⟨this u (.inl rfl), this _ (.inr rfl)⟩

end Grand.ParametrisedFamilies
