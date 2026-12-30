import Gln.ArtinConjecture.AllFields.Chains.FundamentalChainDefs
noncomputable section
open scoped Classical
open Function ArtinSoluble.Z.K
namespace ArtinAllFields.Ch.Fn
variable {G I J M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] {𝔉 : Fib G I} {s t u : List I} {z z' : List I → M} {n m : ℕ}

def inc (t u : List I) : ℤ := cob (fun r => if r = t then (1 : ℤ) else 0) u

theorem bdry_def (z : List I → M) (t) : bdry z t = ∑ᶠ u, inc t u • z u := rfl

theorem inc_ne (h : inc t u ≠ 0) : t ⊆ u ∧ t.length + 1 = u.length := by
  by_contra k
  exact h ((cob_congr fun r a b => if_neg (by rintro rfl; exact k ⟨a, b⟩)).trans cob_zero)

theorem inc_map {f : I → J} (hf : Injective f) : inc (t.map f) (u.map f) = inc t u := by
  simp only [inc, cob_map, (List.map_injective_iff.2 hf).eq_iff]

theorem bdry_congr (h : ∀ u, t ⊆ u → t.length + 1 = u.length → z u = z' u) : bdry z t = bdry z' t := by
  rw [bdry_def, bdry_def]
  refine finsum_congr fun u => ?_
  by_cases e : inc t u = 0
  · simp [e]
  · rw [h u (inc_ne e).1 (inc_ne e).2]

theorem bdry_eq_zero (h : ∀ u, t ⊆ u → t.length + 1 = u.length → z u = 0) : bdry z t = 0 :=
  (bdry_congr (z' := fun _ => 0) h).trans (by simp [bdry])

theorem bdry_eq_sum (T : Finset (List I)) (h : ∀ u, t ⊆ u → z u ≠ 0 → u ∈ T) : bdry z t = ∑ u ∈ T, inc t u • z u :=
  finsum_eq_sum_of_support_subset _ fun u e => h u (inc_ne (left_ne_zero_of_smul e)).1 (right_ne_zero_of_smul e)

def LF (z : List I → M) : Prop := ∀ t, t ≠ [] → ∃ T : Finset (List I), ∀ u, t ⊆ u → z u ≠ 0 → u ∈ T

def del (𝔉 : Fib G I) (z : List I → M) (t : List I) : M := if t ≠ [] ∧ ¬ 𝔉.bd t then bdry z t else 0

@[simp] theorem del_zero : del 𝔉 (fun _ => (0 : M)) t = 0 := by simp [del, bdry]

theorem del_eq (a : t ≠ []) (b : ¬ 𝔉.bd t) : del 𝔉 z t = bdry z t := if_pos ⟨a, b⟩

theorem del_eq_zero : (∀ t, del 𝔉 z t = 0) ↔ ∀ t, t ≠ [] → ¬ 𝔉.bd t → bdry z t = 0 := by simp [del]

theorem LF.del_map (h : LF z) {F : Type} [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (t) :
    del 𝔉 (fun u => f (z u)) t = f (del 𝔉 z t) := by
  unfold del; split_ifs with e
  · obtain ⟨T, k⟩ := h t e.1
    rw [bdry_eq_sum T k, bdry_eq_sum T fun u a b => k u a fun c => b (by simp [c])]; simp
  · simp

theorem LF.pair {z' : List I → N} (h : LF z) (h' : LF z') : LF fun t => (z t, z' t) := fun t e => by
  obtain ⟨T, k⟩ := h t e; obtain ⟨T', k'⟩ := h' t e
  refine ⟨T ∪ T', fun u a b => Finset.mem_union.2 ?_⟩
  exact (not_and_or.1 (mt Prod.mk_eq_zero.2 b)).imp (k u a) (k' u a)

theorem LF.del_add (h : LF z) (h' : LF z') (t) : del 𝔉 (fun u => z u + z' u) t = del 𝔉 z t + del 𝔉 z' t :=
  ((h.pair h').del_map (AddMonoidHom.fst M M + .snd M M) t).trans
    (congrArg₂ (· + ·) ((h.pair h').del_map (AddMonoidHom.fst M M) t) ((h.pair h').del_map (AddMonoidHom.snd M M) t)).symm

theorem LF.del_sub (h : LF z) (h' : LF z') (t) : del 𝔉 (fun u => z u - z' u) t = del 𝔉 z t - del 𝔉 z' t :=
  ((h.pair h').del_map (AddMonoidHom.fst M M - .snd M M) t).trans
    (congrArg₂ (· - ·) ((h.pair h').del_map (AddMonoidHom.fst M M) t) ((h.pair h').del_map (AddMonoidHom.snd M M) t)).symm

theorem LF.del_smul {c : List I → ℤ} (h : LF c) (a : M) (t) : del 𝔉 (fun u => c u • a) t = del 𝔉 c t • a :=
  h.del_map (zmultiplesHom M a) t

theorem LF.del_mul {c : List I → ℤ} (h : LF c) (a : ℤ) (t) : del 𝔉 (fun u => a * c u) t = a * del 𝔉 c t :=
  h.del_map (AddMonoidHom.mulLeft a) t

theorem LF.del_apply {z : List I → J → M} (h : LF z) (t j) : del 𝔉 z t j = del 𝔉 (fun u => z u j) t :=
  (h.del_map (Pi.evalAddMonoidHom (fun _ => M) j) t).symm

variable [Group G] {Δ Δ' : Subgroup G} {γ δ : G}

section
variable (v : 𝔉.Valid)
include v

theorem mv_one (t : List I) : t.map (𝔉.act 1) = t := by rw [show 𝔉.act 1 = id from funext v.act_one, List.map_id]
theorem mv_mv (γ δ) (t : List I) : (t.map (𝔉.act δ)).map (𝔉.act γ) = t.map (𝔉.act (γ * δ)) := by simp [v.act_mul]
theorem inv_mv (γ) (t : List I) : (t.map (𝔉.act γ)).map (𝔉.act γ⁻¹) = t := by rw [mv_mv v, inv_mul_cancel, mv_one v]
theorem mv_inv (γ) (t : List I) : (t.map (𝔉.act γ⁻¹)).map (𝔉.act γ) = t := by rw [mv_mv v, mul_inv_cancel, mv_one v]
theorem ok_map_act_iff : 𝔉.ok (t.map (𝔉.act γ)) ↔ 𝔉.ok t := ⟨fun h => inv_mv v γ t ▸ v.admissibleAct _ _ h, v.admissibleAct _ _⟩
theorem bd_mv : 𝔉.bd (t.map (𝔉.act γ)) ↔ 𝔉.bd t := ⟨fun h => inv_mv v γ t ▸ v.bd_act _ _ h, v.bd_act _ _⟩

theorem act_inj (γ) : Injective (𝔉.act γ) := LeftInverse.injective (g := 𝔉.act γ⁻¹) fun i => by simp [← v.act_mul, v.act_one]

theorem act_free (i) : Injective (𝔉.act · i) := fun γ δ (e : 𝔉.act γ i = 𝔉.act δ i) =>
  inv_mul_eq_one.1 (v.free _ i (by rw [v.act_mul, ← e, ← v.act_mul, inv_mul_cancel, v.act_one]))

theorem mv_free (h : t ≠ []) : Injective fun γ => t.map (𝔉.act γ) := fun _ _ e =>
  act_free v _ (List.map_inj_left.1 e _ (List.head_mem h))

theorem finite_mv (h : t ≠ []) (u : List I) : {γ | t.map (𝔉.act γ) ⊆ u}.Finite :=
  (u.finite_toSet.preimage (act_free v (t.head h)).injOn).subset fun _ k => k (List.mem_map_of_mem (List.head_mem h))

theorem valid_res (Δ : Subgroup G) : (𝔉.res Δ.subtype).Valid :=
  ⟨v.act_one, fun _ _ => v.act_mul _ _, fun _ i h => Subtype.ext (v.free _ i h), v.admissibleAnti₂, v.bd_anti, fun _ => v.admissibleAct _, fun _ => v.bd_act _⟩

theorem bdry_mv (γ) (z : List I → M) (t) : bdry (fun u => z (u.map (𝔉.act γ))) t = bdry z (t.map (𝔉.act γ)) := by
  rw [bdry_def, bdry_def]
  exact finsum_eq_of_bijective (List.map (𝔉.act γ)) (Equiv.bijective ⟨_, _, inv_mv v γ, mv_inv v γ⟩) fun u => by rw [inc_map (act_inj v γ)]

theorem del_mv (γ) (z : List I → M) (t) : del 𝔉 (fun u => z (u.map (𝔉.act γ))) t = del 𝔉 z (t.map (𝔉.act γ)) := by
  simp [del, bdry_mv v, bd_mv v]

end

structure Sup (𝔉 : Fib G I) (Δ : Subgroup G) (n : ℕ) (z : List I → M) : Prop where
  supp : ∀ t, z t ≠ 0 → t.length = n ∧ 𝔉.ok t ∧ ¬ 𝔉.bd t
  fin : ∃ T : Finset (List I), ∀ t, z t ≠ 0 → ∃ γ ∈ Δ, t.map (𝔉.act γ) ∈ T

theorem _root_.ArtinAllFields.Ch.Fib.IsPer.toSup {c} (h : 𝔉.IsPer Δ n c) : Sup 𝔉 Δ n c := ⟨h.supp, h.fin⟩

theorem Sup.per {c} (h : Sup 𝔉 Δ n c) (k : ∀ γ ∈ Δ, ∀ t, c (List.map (𝔉.act γ) t) = c t) : 𝔉.IsPer Δ n c := ⟨h.supp, k, h.fin⟩

theorem Sup.zero : Sup 𝔉 Δ n fun _ => (0 : M) := ⟨by simp, by simp⟩

theorem Sup.mono₂ {z' : List I → N} {w : List I → P} (h : Sup 𝔉 Δ n z) (h' : Sup 𝔉 Δ n z') (k : ∀ t, z t = 0 → z' t = 0 → w t = 0) :
    Sup 𝔉 Δ n w := by
  have k t (e : w t ≠ 0) : z t ≠ 0 ∨ z' t ≠ 0 := by have := k t; tauto
  obtain ⟨T, a⟩ := h.fin; obtain ⟨T', b⟩ := h'.fin
  refine ⟨fun t e => (k t e).elim (h.supp t) (h'.supp t), T ∪ T', fun t e => (k t e).elim (fun e => ?_) fun e => ?_⟩
  · exact (a t e).imp fun _ x => ⟨x.1, by simp [x.2]⟩
  · exact (b t e).imp fun _ x => ⟨x.1, by simp [x.2]⟩

theorem Sup.mono {w : List I → P} (h : Sup 𝔉 Δ n z) (k : ∀ t, z t = 0 → w t = 0) : Sup 𝔉 Δ n w := h.mono₂ h fun t _ => k t
theorem Sup.add (h : Sup 𝔉 Δ n z) (h' : Sup 𝔉 Δ n z') : Sup 𝔉 Δ n fun t => z t + z' t := h.mono₂ h' (by simp +contextual)
theorem Sup.sub (h : Sup 𝔉 Δ n z) (h' : Sup 𝔉 Δ n z') : Sup 𝔉 Δ n fun t => z t - z' t := h.mono₂ h' (by simp +contextual)
theorem Sup.smul {c : List I → ℤ} (h : Sup 𝔉 Δ n c) (a : M) : Sup 𝔉 Δ n fun t => c t • a := h.mono (by simp +contextual)

theorem Sup.eq_zero (h : Sup 𝔉 Δ n z) (l : t.length ≠ n) : z t = 0 := by_contra fun e => l (h.supp t e).1
theorem Sup.bd (h : Sup 𝔉 Δ n z) (l : 𝔉.bd t) : z t = 0 := by_contra fun e => (h.supp t e).2.2 l

theorem Sup.eq_del (h : Sup 𝔉 Δ (n + 1) z) (k : ∀ t, t ≠ [] → ¬ 𝔉.bd t → z t = bdry z' t) (t) : z t = del 𝔉 z' t := by
  by_cases a : t = []
  · simpa [a, del] using h.eq_zero (t := []) (by simp)
  by_cases b : 𝔉.bd t
  · simp [del, b, h.bd b]
  · rw [del_eq a b, k t a b]

theorem Sup.del_eq (h : Sup 𝔉 Δ (n + 2) z) (b : ¬ 𝔉.bd t) : del 𝔉 z t = bdry z t := by
  by_cases a : t = []
  · rw [bdry_eq_zero fun u _ l => h.eq_zero (by simp [← l, a])]; simp [del, a]
  · exact Fn.del_eq a b

theorem Sup.orb (v : 𝔉.Valid) {w : List I → P} (h : Sup 𝔉 Δ n z) (k : ∀ t, w t ≠ 0 → ∃ γ : Δ, z (t.map (𝔉.act γ)) ≠ 0) : Sup 𝔉 Δ n w := by
  obtain ⟨T, a⟩ := h.fin
  refine ⟨fun t e => ?_, T, fun t e => ?_⟩ <;> obtain ⟨γ, e⟩ := k t e
  · simpa [ok_map_act_iff v, bd_mv v] using h.supp _ e
  · obtain ⟨δ, x, y⟩ := a _ e
    exact ⟨δ * γ, mul_mem x γ.2, by rwa [← mv_mv v]⟩

theorem exists_cosets (k : Δ'.relIndex Δ ≠ 0) : ∃ C : Finset G, ∀ γ ∈ Δ, ∃ c ∈ C, c⁻¹ * γ ∈ Δ' := by
  let _ := Subgroup.fintypeOfIndexNeZero k
  refine ⟨Finset.univ.image fun q : Δ ⧸ Δ'.subgroupOf Δ => q.out.1, fun γ h =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, h⟩)), ?_⟩⟩
  exact (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk ⟨γ, h⟩ : Δ ⧸ Δ'.subgroupOf Δ)) :)

theorem Sup.index (v : 𝔉.Valid) (h : Sup 𝔉 Δ n z) (k : Δ'.relIndex Δ ≠ 0) : Sup 𝔉 Δ' n z := by
  obtain ⟨T, a⟩ := h.fin; obtain ⟨C, k⟩ := exists_cosets k
  refine ⟨h.supp, Finset.image₂ (fun c t => t.map (𝔉.act c⁻¹)) C T, fun t e => ?_⟩
  obtain ⟨γ, x, y⟩ := a t e; obtain ⟨c, p, q⟩ := k γ x
  exact ⟨_, q, Finset.mem_image₂.2 ⟨c, p, _, y, mv_mv v _ _ _⟩⟩

theorem Sup.le (h : Sup 𝔉 Δ n z) (k : Δ ≤ Δ') : Sup 𝔉 Δ' n z := ⟨h.supp, h.fin.imp fun _ a t e => (a t e).imp fun _ x => ⟨k x.1, x.2⟩⟩

theorem Sup.conj (v : 𝔉.Valid) (h : Sup 𝔉 Δ n z) (k : ∀ δ ∈ Δ, γ * δ * γ⁻¹ ∈ Δ') : Sup 𝔉 Δ' n fun t => z (t.map (𝔉.act γ⁻¹)) := by
  obtain ⟨T, a⟩ := h.fin
  refine ⟨fun t e => by simpa [ok_map_act_iff v, bd_mv v] using h.supp _ e, T.image (List.map (𝔉.act γ)), fun t e => ?_⟩
  obtain ⟨δ, x, y⟩ := a _ e
  exact ⟨_, k δ x, Finset.mem_image.2 ⟨_, y, by rw [mv_mv v, mv_mv v]⟩⟩

theorem lf_of_finite_support_mod_act (v : 𝔉.Valid) (h : ∃ T : Finset (List I), ∀ t, z t ≠ 0 → ∃ γ, t.map (𝔉.act γ) ∈ T) : LF z := fun t e => by
  obtain ⟨T, a⟩ := h
  refine ⟨T.biUnion fun s => (finite_mv v e s).toFinset.image fun γ => s.map (𝔉.act γ⁻¹), fun u l e => ?_⟩
  obtain ⟨γ, y⟩ := a u e
  exact Finset.mem_biUnion.2 ⟨_, y, Finset.mem_image.2 ⟨γ, (Set.Finite.mem_toFinset _).2 (List.map_subset _ l), inv_mv v _ _⟩⟩

theorem Sup.lf (v : 𝔉.Valid) (h : Sup 𝔉 Δ n z) : LF z := lf_of_finite_support_mod_act v (h.fin.imp fun _ a t e => (a t e).imp fun _ => And.right)

theorem sup_res : Sup (𝔉.res Δ.subtype) ⊤ n z ↔ Sup 𝔉 Δ n z :=
  ⟨fun h => ⟨h.supp, h.fin.imp fun _ a t e => let ⟨γ, _, y⟩ := a t e; ⟨γ, γ.2, y⟩⟩,
    fun h => ⟨h.supp, h.fin.imp fun _ a t e => let ⟨γ, x, y⟩ := a t e; ⟨⟨γ, x⟩, trivial, y⟩⟩⟩

theorem mem_stab {α : G →* Equiv.Perm J} {a : List J} : γ ∈ stab α a ↔ ∀ x ∈ a, α γ x = x := by
  simp [stab, mem_fixingSubgroup_iff]

theorem mem_stab₁ {α : G →* Equiv.Perm J} {a : J} : γ ∈ stab α [a] ↔ α γ a = a := by simp [mem_stab]

theorem Sup.move (v : 𝔉.Valid) {α : G →* Equiv.Perm J} {a : List J} (h : Sup 𝔉 (stab α a) n z) (γ) :
    Sup 𝔉 (stab α (a.map (α γ))) n fun t => z (t.map (𝔉.act γ⁻¹)) := h.conj v (by simp [mem_stab])

theorem eqv_choice {X Z : Type} (p : G → X → X) (q : G → Z → Z) (p1 : ∀ x, p 1 x = x) (pm : ∀ γ δ x, p (γ * δ) x = p γ (p δ x))
    (qm : ∀ γ δ z, q (γ * δ) z = q γ (q δ z)) (Q : X → Z → Prop) (hQ : ∀ γ x z, Q x z → Q (p γ x) (q γ z))
    (ex : ∀ x, ∃ z, Q x z ∧ ∀ γ, p γ x = x → q γ z = z) : ∃ σ : X → Z, (∀ x, Q x (σ x)) ∧ ∀ γ x, σ (p γ x) = q γ (σ x) := by
  obtain ⟨r, a, b⟩ : ∃ r : X → X, (∀ γ x, r (p γ x) = r x) ∧ ∀ x, ∃ γ, p γ (r x) = x := by
    let _ : MulAction G X := { smul := p, one_smul := p1, mul_smul := pm }
    let S := MulAction.orbitRel G X
    exact ⟨fun x => (Quotient.mk S x).out, fun γ x => congrArg Quotient.out (Quotient.sound ⟨γ, rfl⟩), fun x => S.symm (Quotient.mk_out x)⟩
  choose g b using b; choose z c e using ex
  refine ⟨fun x => q (g x) (z (r x)), fun x => by simpa only [b] using hQ (g x) _ _ (c (r x)), fun γ x => ?_⟩
  have k : p (g (p γ x)) (r x) = p (γ * g x) (r x) := by rw [pm, b, ← a γ x, b]
  have := congrArg (q (γ * g x)) (e (r x) ((γ * g x)⁻¹ * g (p γ x)) (by rw [pm, k, ← pm, inv_mul_cancel, p1]))
  simpa only [a, ← qm, mul_inv_cancel_left] using this

end ArtinAllFields.Ch.Fn
