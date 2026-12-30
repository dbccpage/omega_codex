import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.Duality
noncomputable section
open scoped Classical
open Function ArtinSoluble.Z.K
namespace ArtinAllFields.Ch
variable {G I 𝒜 𝒜' : Type} [Group G] {𝔉 : Fib G I} {Δ : Subgroup G} {D n : ℕ} {c : List I → ℤ} {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜}
  {f : List 𝒜 → List I → ℤ}
namespace Fn

theorem stab_anti {a b : List 𝒜} (h : b ⊆ a) : stab α a ≤ stab α b := fun _ k => mem_stab.2 fun x m => mem_stab.1 k x (h m)

theorem stab_index (comm : ∀ a ∈ good, ∀ b ∈ good, (stab α [a]).Commensurable (stab α [b])) {a b : List 𝒜} (g : ∀ x ∈ a, x ∈ good)
    {y} (m : y ∈ b) (gy : y ∈ good) : (stab α a).relIndex (stab α b) ≠ 0 := by
  refine mt (Subgroup.relIndex_eq_zero_of_le_right (stab_anti (b := [y]) (by simpa))) ?_
  induction a with
  | nil => rw [show stab α [] = ⊤ by ext; simp [mem_stab]]; simp
  | cons x a ih =>
    rw [show stab α (x :: a) = stab α [x] ⊓ stab α a by ext; simp [mem_stab]]
    exact Subgroup.relIndex_inf_ne_zero (comm x (g x (by simp)) y gy).1.relIndex_ne_zero (ih fun x m => g x (by simp [m]))

theorem per_move (v : 𝔉.Valid) {a} (h : 𝔉.IsPer (stab α a) n c) (γ) : 𝔉.IsPer (stab α (a.map (α γ))) n fun t => c (t.map (𝔉.act γ⁻¹)) := by
  refine (h.toSup.move v γ).per fun δ k t => ?_
  rw [← h.inv (γ⁻¹ * δ * γ) (mem_stab.2 fun x m => by simp [mem_stab.1 k _ (List.mem_map_of_mem m)]) (t.map (𝔉.act γ⁻¹)), mv_mv v, mv_mv v,
    mul_inv_cancel_right]

theorem per_cob (v : 𝔉.Valid) {a : List 𝒜} (h : ∀ b ⊆ a, b.length + 1 = a.length → 𝔉.IsPer Δ n (f b)) :
    𝔉.IsPer Δ n (fun t => cob (f · t) a) ∧ ∀ t, del 𝔉 (fun t => cob (f · t) a) t = cob (fun b => del 𝔉 (f b) t) a := by
  induction a generalizing f with
  | nil => simp [per_zero]
  | cons x a ih =>
    obtain ⟨p, e⟩ := ih (f := fun b => f (x :: b)) fun b l e => h _ (List.cons_subset_cons x l) (by simpa using e)
    have q := h a (by simp) rfl
    simp only [cob_cons]
    exact ⟨per_sub q p, fun t => by rw [(q.toSup.lf v).del_sub (p.toSup.lf v), e]⟩

theorem fam_edge (h : 𝔉.IsFam D α good f) {a b} (ha : a ∈ good) (hb : b ∈ good) (t) : f [b] t - f [a] t = del 𝔉 (f [a, b]) t :=
  (((h.per [b] (by simpa)).toSup.le le_top).sub ((h.per [a] (by simpa)).toSup.le le_top)).eq_del
    (fun t x y => by simp [h.closed [a, b] (by simp [ha, hb]) t x y, cob_cons]) t

theorem fam_sim (h : 𝔉.IsFam D α good f) {a b} (ha : a ∈ good) (hb : b ∈ good) : Sim 𝔉 (stab α [b]) D (f [b]) (f [a]) :=
  ⟨_, (h.per [a, b] (by simp [ha, hb])).toSup.le (stab_anti (by simp)), fam_edge h ha hb⟩

theorem fund_extend (v : 𝔉.Valid) (st : ∀ γ, ∀ a ∈ good, α γ a ∈ good) (comm : ∀ a ∈ good, ∀ b ∈ good, (stab α [a]).Commensurable (stab α [b]))
    (f : List 𝒜 → List I → ℤ) (c) (P : List 𝒜 → Prop) (P0 : P []) (P1 : ∀ a, P [a]) (Pf : ∀ a, P a → ∀ b ⊆ a, b.length + 1 = a.length → P b) (nil : f [] = 0)
    (eqv : ∀ γ a, P a → P (a.map (α γ)) ∧ ∀ t, f (a.map (α γ)) (t.map (𝔉.act γ)) = f a t)
    (per : ∀ a, P a → (∀ x ∈ a, x ∈ good) → 𝔉.IsPer (stab α a) (D + a.length) (f a) ∧ ∀ t, t ≠ [] → ¬ 𝔉.bd t → bdry (f a) t = cob (f · t) a)
    (du : ∀ a ∈ good, 𝔉.IsDual (stab α [a]) D (f [a]) ∧ Sim 𝔉 (stab α [a]) D (f [a]) c) :
    ∃ F, 𝔉.IsFund D α good F ∧ ∀ a, P a → F a = f a := by
  let q (γ : G) (z : List I → ℤ) (t : List I) := z (t.map (𝔉.act γ⁻¹))
  let p (γ : G) (x : List 𝒜 × (List I → ℤ)) := (x.1.map (α γ), q γ x.2)
  have qm γ δ z : q (γ * δ) z = q γ (q δ z) := by simp only [q, mv_mv v, mul_inv_rev]
  have p1 x : p 1 x = x := by simp [p, q, mv_one v]
  have pm γ δ x : p (γ * δ) x = p γ (p δ x) := by simp [p, qm]
  let Q (x : List 𝒜 × (List I → ℤ)) w := 𝔉.IsPer (stab α x.1) (D + x.1.length) w ∧ ∀ t, del 𝔉 w t = x.2 t
  have hQ γ x w (h : Q x w) : Q (p γ x) (q γ w) := ⟨by simpa only [p, List.length_map] using per_move v h.1 γ, fun t => (del_mv v _ _ _).trans (h.2 _)⟩
  obtain ⟨σ, sol, hσ⟩ := eqv_choice p q p1 pm qm (fun x w => (∃ w, Q x w) → Q x w)
    (fun γ x w h ⟨w', k⟩ => hQ _ _ _ (h ⟨q γ⁻¹ w', by simpa only [← pm, inv_mul_cancel, p1] using hQ γ⁻¹ _ _ k⟩)) fun x => by
      obtain ⟨w, h⟩ | h := em (∃ w, Q x w)
      · exact ⟨w, fun _ => h, fun γ e => funext (h.1.inv _ (inv_mem (mem_stab.2 (List.map_inj_left.1 ((congrArg Prod.fst e).trans (List.map_id _).symm)))))⟩
      · exact ⟨0, fun k => (h k).elim, fun _ _ => rfl⟩
  have wf := InvImage.wf (List.length (α := 𝒜)) wellFounded_lt
  obtain ⟨F, hF⟩ : ∃ F : List 𝒜 → List I → ℤ, ∀ a, F a = if P a then f a else σ (a, fun t => cob (F · t) a) := by
    refine ⟨wf.fix (C := fun _ => List I → ℤ) fun a F => if P a then f a else σ (a, fun t => cob (fun b => if h : b.length < a.length then F b h t else 0) a), fun a => ?_⟩
    rw [wf.fix_eq]; congr 3; exact funext fun t => cob_congr fun b _ _ => dif_pos (by omega)
  have old a (h : P a) : F a = f a := by rw [hF, if_pos h]
  have key a : (∀ x ∈ a, x ∈ good) → 𝔉.IsPer (stab α a) (D + a.length) (F a) ∧ ∀ t, t ≠ [] → ¬ 𝔉.bd t → bdry (F a) t = cob (F · t) a := by
    induction a using wf.induction with | _ a ih
    intro g
    by_cases h : P a
    · rw [old a h]
      exact (per a h g).imp_right fun k t x y => (k t x y).trans (cob_congr fun b l e => by rw [old b (Pf a h b l e)])
    rw [hF a, if_neg h]
    refine (sol (a, _) ?_).imp_right fun k t x y => (del_eq x y).symm.trans (k t)
    have ih b (l : b ⊆ a) (e : b.length + 1 = a.length) := ih b (show b.length < a.length by omega) fun x m => g x (l m)
    obtain ⟨x, y, r, ha⟩ : ∃ x y r, a = x :: y :: r := by
      rcases a with _ | ⟨x, _ | ⟨y, r⟩⟩; exacts [(h P0).elim, (h (P1 x)).elim, ⟨_, _, _, rfl⟩]
    have len : a.length = r.length + 2 := by simp [ha]
    have gx := g x (by simp [ha]); have gy := g y (by simp [ha])
    have ix := stab_index comm g (List.mem_singleton_self x) gx
    have dx := (du x gx).1.mono v (stab_anti (by simp [ha])) ix
    obtain ⟨pz, dz⟩ := per_cob (f := F) (Δ := stab α a) (n := D + r.length + 1) (a := a) v fun b l e => by
      obtain ⟨y, m⟩ := List.exists_mem_of_length_pos (l := b) (by omega)
      rw [show D + r.length + 1 = D + b.length by omega]
      exact per_mono v (ih b l e).1 (stab_anti l) (stab_index comm g m (g y (l m)))
    obtain ⟨u, w, o, pw, e⟩ := dual_int v dx (Nat.le_add_right _ _) pz (del_eq_zero.2 fun t x y => by
      rw [← del_eq x y, dz]; exact (cob_congr fun b l e => (del_eq x y).trans ((ih b l e).2 t x y)).trans cob_cob)
    suffices u = 0 from ⟨w, by rw [len]; exact pw, fun t => by simp [e, this]⟩
    rcases r with _ | _; swap; exact o (by simp)
    obtain ⟨w', s, e'⟩ := ((du y gy).2.index v (stab_index comm g (List.mem_singleton_self y) gy)).eucl v ((du x gx).2.index v ix)
    refine dual_uniq v dx (s.sub pw.toSup) fun t => ?_
    rw [(s.lf v).del_sub (pw.toSup.lf v), ← e', eq_sub_iff_add_eq, smul_eq_mul, ← e]; simp [ha, cob_cons, old _ (P1 _)]
  refine ⟨F, ⟨⟨v, st, comm, (old _ P0).trans nil, fun a g => (key a g).1, fun γ a => ?_, fun a g => (key a g).2⟩, fun a g => old _ (P1 a) ▸ (du a g).1⟩, old⟩
  induction a using wf.induction with | _ a ih
  intro t
  by_cases h : P a
  · rw [old a h, old _ (eqv γ a h).1, (eqv γ a h).2]
  have : (a.map (α γ), fun t => cob (F · t) (a.map (α γ))) = p γ (a, fun t => cob (F · t) a) :=
    Prod.ext rfl (funext fun t => (cob_map _ _ _).trans (cob_congr fun b _ _ => by rw [← ih b (show b.length < a.length by omega), mv_inv v]))
  rw [hF a, hF (a.map _), if_neg h, if_neg fun k => h (by simpa using (eqv γ⁻¹ _ k).1), this, hσ]
  simp only [q, inv_mv v]

end Fn
open Fn

theorem Fib.IsDual.exists_fund (v : 𝔉.Valid) (h : 𝔉.IsDual Δ D c)
    (ori : ∀ γ, ∃ Δ' w, Δ'.Commensurable Δ ∧ 𝔉.IsPer Δ' (D + 2) w ∧ ∀ t, ¬ 𝔉.bd t → c (t.map (𝔉.act γ)) - c t = bdry w t)
    (st : ∀ γ, ∀ a ∈ good, α γ a ∈ good) (du : ∀ a ∈ good, (stab α [a]).Commensurable Δ ∧ ∃ c, 𝔉.IsDual (stab α [a]) D c) :
    ∃ f, 𝔉.IsFund D α good f := by
  have ex a (g : a ∈ good) : ∃ z, 𝔉.IsDual (stab α [a]) D z ∧ Sim 𝔉 (stab α [a]) D z c := by
    obtain ⟨k, z, e⟩ := du a g; obtain ⟨u, s⟩ := dual_sign v e h k
    exact ⟨_, dual_mul v e u, s⟩
  obtain ⟨σ, sol, hσ⟩ := eqv_choice (fun γ a => α γ a) (fun γ (z : List I → ℤ) t => z (t.map (𝔉.act γ⁻¹))) (by simp) (by simp)
    (fun _ _ _ => by simp only [mv_mv v, mul_inv_rev]) (fun a z => a ∈ good → 𝔉.IsDual (stab α [a]) D z ∧ Sim 𝔉 (stab α [a]) D z c)
    (fun γ a z k g => by
      obtain ⟨k, w, s, e⟩ := k (by simpa using st γ⁻¹ _ g)
      obtain ⟨Δ', w', cm, s', e'⟩ := ori γ⁻¹
      have : Sim 𝔉 (stab α [α γ a]) D (fun t => z (t.map (𝔉.act γ⁻¹))) c := .trans (c' := fun t => c (t.map (𝔉.act γ⁻¹))) v
        ⟨_, s.move v γ, fun t => by rw [del_mv v, ← e]⟩ ⟨w', s'.toSup.index v ((du _ g).1.trans cm.symm).1.relIndex_ne_zero,
          ((h.1.toSup.conj (Δ' := ⊤) (γ := γ) v (by simp)).sub (h.1.toSup.le le_top)).eq_del fun t _ => e' t⟩
      obtain ⟨z', a, b⟩ := ex _ g
      exact ⟨dual_sim v a (per_move v k.1 γ) (fun t => by rw [del_mv v, del_eq_zero.2 k.closed]) (this.eucl v b), this⟩)
    fun a => by
      by_cases g : a ∈ good
      · obtain ⟨z, k⟩ := ex a g
        exact ⟨z, fun _ => k, fun γ e => funext (k.1.inv _ (inv_mem (mem_stab₁.2 e)))⟩
      · exact ⟨0, fun k => (g k).elim, fun _ _ => rfl⟩
  refine (fund_extend v st (fun a x b y => (du a x).1.trans (du b y).1.symm) (fun a => a.head?.elim 0 σ) c (·.length ≤ 1) (by simp) (by simp)
    (fun _ _ _ _ _ => by omega) rfl (fun γ a l => ⟨by simpa using l, fun t => ?_⟩) ?_ sol).imp fun _ => And.left
  · rcases a with _ | ⟨a, _⟩
    · rfl
    · exact (congrFun (hσ γ a) _).trans (congrArg (σ a) (inv_mv v _ _))
  · rintro (_ | ⟨a, _ | _⟩) l g
    · exact ⟨per_zero, by simp [bdry]⟩
    · have k := (sol a (by simpa using g)).1
      exact ⟨k.1, by simpa [cob_cons] using k.closed⟩
    · simp at l

theorem Fib.IsFund.glue {α' : G →* Equiv.Perm 𝒜'} {good' f'} (h : 𝔉.IsFund D α good f) (h' : 𝔉.IsFund D α' good' f')
    (comm : ∀ a ∈ good, ∀ b ∈ good', (stab α [a]).Commensurable (stab α' [b])) :
    ∃ (u : ℤˣ) (F : _), 𝔉.IsFund D ((Equiv.Perm.sumCongrHom 𝒜 𝒜').comp (α.prod α')) (.inl '' good ∪ .inr '' good') F ∧
      (∀ a, F (List.map .inl a) = f a) ∧ ∀ a, F (List.map .inr a) = u • f' a := by
  have v := h.valid
  obtain ⟨u, c, s, s'⟩ : ∃ (u : ℤˣ) (c : _), (∀ a ∈ good, Sim 𝔉 (stab α [a]) D (f [a]) c) ∧ ∀ a ∈ good', Sim 𝔉 (stab α' [a]) D (fun t => u * f' [a] t) c := by
    obtain rfl | ⟨a, x⟩ := good.eq_empty_or_nonempty <;> obtain rfl | ⟨b, y⟩ := good'.eq_empty_or_nonempty
    · simp
    · exact ⟨1, _, by simp, fun _ k => (fam_sim h'.1 y k).mul v _⟩
    · exact ⟨1, _, fun _ => fam_sim h.1 x, by simp⟩
    · obtain ⟨u, s⟩ := dual_sign v (h'.dual b y) (h.dual a x) (comm a x b y).symm
      exact ⟨u, _, fun _ => fam_sim h.1 x, fun _ k => ((fam_sim h'.1 y k).mul v _).trans v (s.index v (h'.comm _ k _ y).1.relIndex_ne_zero)⟩
  set β := (Equiv.Perm.sumCongrHom 𝒜 𝒜').comp (α.prod α')
  have sl (a : List 𝒜) : stab β (a.map .inl) = stab α a := by ext; simp [mem_stab, β]
  have sr (a : List 𝒜') : stab β (a.map .inr) = stab α' a := by ext; simp [mem_stab, β]
  have sl₁ a : stab β [.inl a] = _ := sl [a]
  have sr₁ a : stab β [.inr a] = _ := sr [a]
  obtain ⟨g, gl, gr⟩ : ∃ g : List (𝒜 ⊕ 𝒜') → List I → ℤ, (∀ a, g (List.map .inl a) = f a) ∧ ∀ a, g (List.map .inr a) = fun t => u * f' a t := by
    have z {A B : Type} (a : List A) : a.filterMap (fun _ => (none : Option B)) = [] := by simp
    exact ⟨fun a t => f (a.filterMap Sum.getLeft?) t + u * f' (a.filterMap Sum.getRight?) t, by simp [comp_def, z, h.nil, h'.nil]⟩
  refine ⟨u, (fund_extend v ?_ ?_ g c (fun a => a ∈ Set.range (List.map Sum.inl) ∨ a ∈ Set.range (List.map Sum.inr)) (.inl ⟨[], rfl⟩) ?_ ?_
    ((gl []).trans h.nil) ?_ ?_ ?_).imp fun F k => ⟨k.1, fun a => (k.2 _ (.inl ⟨a, rfl⟩)).trans (gl a), fun a => (k.2 _ (.inr ⟨a, rfl⟩)).trans (gr a)⟩⟩
  · rintro γ _ (⟨a, x, rfl⟩ | ⟨a, x, rfl⟩); exacts [.inl ⟨_, h.good_act γ a x, rfl⟩, .inr ⟨_, h'.good_act γ a x, rfl⟩]
  · rintro _ (⟨a, x, rfl⟩ | ⟨a, x, rfl⟩) _ (⟨b, y, rfl⟩ | ⟨b, y, rfl⟩) <;> simp only [sl₁, sr₁]
    exacts [h.comm a x b y, comm a x b y, (comm b y a x).symm, h'.comm a x b y]
  · rintro (a | a); exacts [.inl ⟨[a], rfl⟩, .inr ⟨[a], rfl⟩]
  · simp only [Set.range_list_map]; exact fun a k b l _ => k.imp (fun k x m => k x (l m)) fun k x m => k x (l m)
  · rintro γ _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [show (a.map .inl).map (β γ) = (a.map (α γ)).map .inl by simp [β], gl, gl]; exact ⟨.inl ⟨_, rfl⟩, h.eqv γ a⟩
    · rw [show (a.map .inr).map (β γ) = (a.map (α' γ)).map .inr by simp [β], gr, gr]; exact ⟨.inr ⟨_, rfl⟩, by simp [h'.eqv]⟩
  · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) k <;> simp only [cob_map, gl, gr, sl, sr, List.length_map]
    · exact ⟨h.per a (by simpa using k), h.closed a (by simpa using k)⟩
    · have p := h'.per a (by simpa using k)
      exact ⟨per_mul p _, fun t x y => by rw [← del_eq x y, (p.toSup.lf v).del_mul, del_eq x y, h'.closed a (by simpa using k) t x y, cob_mul]⟩
  · rintro _ (⟨a, x, rfl⟩ | ⟨a, x, rfl⟩)
    · rw [sl₁, show g [.inl a] = _ from gl [a]]; exact ⟨h.dual a x, s a x⟩
    · rw [sr₁, show g [.inr a] = _ from gr [a]]; exact ⟨dual_mul v (h'.dual a x) u, s' a x⟩

end ArtinAllFields.Ch
