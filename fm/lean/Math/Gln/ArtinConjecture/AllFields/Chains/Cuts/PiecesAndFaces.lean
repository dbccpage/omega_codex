import Gln.ArtinConjecture.AllFields.Chains.Cuts.PeriodicDuality
noncomputable section
open scoped Classical
open Function
open ArtinSoluble.Z.K hiding ExactAt
namespace ArtinAllFields.Ch.Cut
open Fn (Cell del inc LF valid_res)
variable {G I 𝒜 : Type} [Group G] {𝔉 𝔉' : Fib G I} {Δ P : Subgroup G} {𝔎 𝔚 𝔄 ℭ : Fib P I} {n D : ℕ} {c c' : List I → ℤ} {s t : List I}
  {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {f g : List 𝒜 → List I → ℤ}

def ab (𝔉 : Fib G I) : Fib G I := ⟨𝔉.act, 𝔉.ok, fun _ => False⟩

theorem valid_ab (v : 𝔉.Valid) : (ab 𝔉).Valid := ⟨v.act_one, v.act_mul, v.free, v.admissibleAnti₂, fun _ _ _ => id, v.admissibleAct, fun _ _ => id⟩
theorem per_ab (h : 𝔉.IsPer Δ n c) : (ab 𝔉).IsPer Δ n c := ⟨fun t e => ⟨(h.supp t e).1, (h.supp t e).2.1, id⟩, h.inv, h.fin⟩
omit [Group G] in
theorem del_ab (n : t ≠ []) : del (ab 𝔉) c t = bdry c t := Fn.del_eq n id
theorem eq_zero_of_isPeriodic_of_not_admissible (h : 𝔉.IsPer Δ n c) (o : ¬ 𝔉.ok t) : c t = 0 := by_contra fun e => o (h.supp t e).2.1

theorem per_lin (h : 𝔉.IsPer Δ n c) (h' : 𝔉.IsPer Δ n c') (k : ℤ) : 𝔉.IsPer Δ n fun t => c t - k * c' t :=
  (h.toSup.mono₂ h'.toSup (by simp +contextual)).per fun γ m t => by rw [h.inv γ m, h'.inv γ m]

theorem bdry_lin (v : 𝔉.Valid) (h : 𝔉.IsPer Δ n c) (h' : 𝔉.IsPer Δ n c') (k : ℤ) (ne : t ≠ []) :
    bdry (fun t => c t - k * c' t) t = bdry c t - k * bdry c' t :=
  bdry_eq (((hasSum_bdry (h.toSup.lf v) ne).sub ((hasSum_bdry (h'.toSup.lf v) ne).mul_left k)).congr_fun fun _ => by ring)

theorem bdry_keep_not (v : 𝔉.Valid) (o : ¬ 𝔉.ok t) : bdry (𝔉.keep c) t = 0 := boundary_eq_zero_of_not_admissible v (fun _ e => (ite_ne_right_iff.1 e).1.1) o

variable (𝔉 𝔎) in
structure Piece : Prop where
  valid : 𝔎.Valid
  act : ∀ γ, 𝔎.act γ = 𝔉.act γ
  sep : ∀ γ t, 𝔎.ok t → ¬ 𝔎.bd (t.map (𝔉.act γ)) → γ ∈ P

theorem Piece.per (p : Piece 𝔉 𝔎) (v : 𝔉.Valid) (h : (ab 𝔉).IsPer Δ n c) : 𝔎.IsPer (Δ.subgroupOf P) n (𝔎.keep c) := by
  refine ⟨fun t k => ⟨(h.supp t (ite_ne_right_iff.1 k).2).1, (ite_ne_right_iff.1 k).1⟩, fun γ m t => ?_, ?_⟩
  · rw [keep_act p.valid, p.act]; congr 1; exact funext (h.inv γ m)
  obtain ⟨T, hT⟩ := h.fin
  choose! δ m b using fun (t : List I) (h : ∃ δ ∈ Δ, ¬ 𝔎.bd (t.map (𝔉.act δ))) => h
  refine ⟨T.image fun t => t.map (𝔉.act (δ t)), fun t k => ?_⟩
  obtain ⟨⟨o, nb⟩, k⟩ := ite_ne_right_iff.1 k
  obtain ⟨γ, mγ, k⟩ := hT t k
  have ex : ∃ δ ∈ Δ, ¬ 𝔎.bd ((t.map (𝔉.act γ)).map (𝔉.act δ)) := ⟨γ⁻¹, inv_mem mγ, by rwa [Fn.inv_mv v]⟩
  have b := b _ ex
  rw [Fn.mv_mv v] at b
  exact ⟨⟨_, p.sep _ t o b⟩, Δ.mul_mem (m _ ex) mγ, Finset.mem_image.2 ⟨_, k, by rw [p.act]; exact Fn.mv_mv v _ _ _⟩⟩

theorem Piece.isFam (p : Piece 𝔉 𝔎) (h : 𝔉.IsFam n α good f) (nil : g [] = 0)
    (per : ∀ a, (∀ x ∈ a, x ∈ good) → (ab 𝔉).IsPer (stab α a) (D + a.length) (g a))
    (eqv : ∀ γ a t, g (List.map (α γ) a) (List.map (𝔉.act γ) t) = g a t)
    (cl : ∀ a, (∀ x ∈ a, x ∈ good) → ∀ t, Cell 𝔎 t → bdry (𝔎.keep (g a)) t = cob (g · t) a) :
    𝔎.IsFam D (α.comp P.subtype) good fun a => 𝔎.keep (g a) := by
  refine ⟨p.valid, (h.good_act ·), fun a ha b hb => ?_, by ext; simp [nil, Fib.keep], fun a k => p.per h.valid (per a k), fun γ a t => ?_,
    fun a k t n b => ?_⟩
  · have e (a) : stab (α.comp P.subtype) a = (stab α a).comap P.subtype := (Subgroup.comap_comap _ _ _).symm
    have k := h.comm a ha b hb
    rw [e, e]; generalize stab α [a] = A, stab α [b] = B at k
    exact ⟨k.1.comap P.subtype, k.2.comap P.subtype⟩
  · rw [keep_act p.valid, p.act]; congr 1; exact funext (eqv γ a)
  · by_cases o : 𝔎.ok t
    · rw [cl a k t ⟨n, o, b⟩]; simp [Fib.keep, o, b]
    · rw [bdry_keep_not p.valid o]; simp [Fib.keep, o]

theorem bdry_keep (v : 𝔉.Valid) (b : ¬ 𝔉.bd t) (h : ∀ u, t ⊆ u → ¬ 𝔉.bd u → ¬ 𝔉.ok u → c u = 0) : bdry (𝔉.keep c) t = bdry c t :=
  Fn.bdry_congr fun u l _ => ite_eq_left_iff.2 fun k => have b := mt (v.bd_anti l) b; (h u l b (k ⟨·, b⟩)).symm

theorem Piece.isFam_keep (p : Piece 𝔉 𝔎) (h : 𝔉.IsFam D α good f) (ok : ∀ t, 𝔉.ok t → ¬ 𝔎.bd t → 𝔎.ok t) (bd : ∀ t, 𝔉.bd t → 𝔎.bd t) :
    𝔎.IsFam D (α.comp P.subtype) good fun a => 𝔎.keep (f a) :=
  p.isFam h h.nil (fun a k => per_ab (h.per a k)) h.eqv fun a k t ⟨n, _, b⟩ =>
    (bdry_keep p.valid b fun u _ b o => eq_zero_of_isPeriodic_of_not_admissible (h.per a k) (o <| ok u · b)).trans (h.closed a k t n (mt (bd t) b))

variable (𝔉 𝔎) in
structure Face : Prop extends Piece 𝔉 𝔎 where
  ok : ∀ t, ¬ 𝔎.bd t → (𝔎.ok t ↔ 𝔉.ok t ∧ 𝔉.bd t)
  nil : 𝔎.bd []

theorem Face.keep_del (p : Face 𝔉 𝔎) : 𝔎.keep (del (ab 𝔉) c) = 𝔎.keep (bdry c) :=
  funext fun t => if_ctx_congr .rfl (fun k => del_ab fun e => k.2 (e ▸ p.nil)) fun _ => rfl

theorem Face.bdry_keep (p : Face 𝔉 𝔎) (b : ¬ 𝔎.bd t) (h1 : ∀ u, ¬ 𝔉.ok u → c u = 0) (h2 : ∀ u, u ≠ [] → ¬ 𝔉.bd u → c u = 0) :
    bdry (𝔎.keep c) t = bdry c t :=
  Cut.bdry_keep p.valid b fun u _ b o => (not_and_or.1 (mt (p.ok u b).2 o)).elim (h1 u) (h2 u fun e => b (e ▸ p.nil))

theorem Face.isFam (p : Face 𝔉 𝔎) (h : 𝔉.IsFam (D + 1) α good f) :
    𝔎.IsFam D (α.comp P.subtype) good fun a => (-1) ^ (a.length + 1) • 𝔎.keep (bdry (f a)) := by
  have v := valid_ab h.valid
  have nil : del (ab 𝔉) (f []) = 0 := by rw [h.nil]; exact funext fun _ => Fn.del_zero
  have pf (a k) : (ab 𝔉).IsPer (stab α a) (D + a.length + 1) (f a) := Nat.add_right_comm _ _ _ ▸ per_ab (h.per a k)
  have per : ∀ a, (∀ x ∈ a, x ∈ good) → (ab 𝔉).IsPer (stab α a) (D + a.length) (del (ab 𝔉) (f a)) := by
    rintro (_ | ⟨x, a⟩) k
    · rw [nil]; exact Fn.Sup.zero.per (by simp)
    · exact per_del v (pf _ k)
  have e : (fun a : List 𝒜 => (-1) ^ (a.length + 1) • 𝔎.keep (bdry (f a))) = fun a => 𝔎.keep fun t => (-1) ^ (a.length + 1) * del (ab 𝔉) (f a) t := by
    ext a t; rw [← p.keep_del]; simp [Fib.keep]
  rw [e]
  refine p.toPiece.isFam h (by ext; simp [nil]) (fun a k => ((per a k).toSup.mono (by simp)).per fun γ m t => by rw [(per a k).inv γ m])
    (fun γ a t => ?_) fun a k t ⟨n, _, b⟩ => ?_
  · rw [List.length_map]; congr 1
    exact (Fn.del_mv v γ _ t).symm.trans (congrArg (del _ · t) (funext (h.eqv γ a)))
  have z (u) (e : ¬ 𝔉.ok u ∨ 𝔉.bd u) : cob (f · u) a = 0 := (cob_congr fun a' l _ =>
    have q := h.per a' fun y m => k y (l m); e.elim (eq_zero_of_isPeriodic_of_not_admissible q) q.toSup.bd).trans cob_zero
  trans bdry (𝔎.keep fun u => (-1) ^ (a.length + 1) * (del (ab 𝔉) (f a) u - cob (f · u) a)) t
  · exact Fn.bdry_congr fun u _ _ => if_ctx_congr .rfl (fun k => by simp [z u (.inr ((p.ok u k.2).1 k.1).2)]) fun _ => rfl
  rw [p.bdry_keep b (fun u o => by simp [z u (.inl o), eq_zero_of_isPeriodic_of_not_admissible (per a k) o]) fun u n b => by simp [del_ab n, h.closed a k u n b]]
  have s := ((hasSum_bdry ((per a k).toSup.lf v) n).sub (hasSum_cob (a := a) fun a' l =>
    hasSum_bdry ((h.per a' fun y m => k y (l m)).toSup.lf h.valid) n)).mul_left ((-1) ^ (a.length + 1))
  rw [bdry_eq (s.congr_fun fun u => by simp only [cob_mul]; ring), bdry_del v (pf a k) t n id, zero_sub, ← cob_neg, ← cob_mul]
  exact cob_congr fun a' _ l => by rw [del_ab n, ← l]; ring

variable (𝔉 𝔉' 𝔎 𝔚 𝔄 ℭ) in
structure Collar (E : List I → Prop) (r : I → I) : Prop where
  triple : Triple 𝔚 𝔄 ℭ
  va : 𝔄.Valid
  vc : ℭ.Valid
  isPairHomotopyEquiv₂ : IsPairHomotopyEquiv 𝔚 𝔎 r (.refl P)
  mor : Mor (ab 𝔉') (ab 𝔉) (MulEquiv.refl G) r
  inv : ∀ γ t, E (List.map (𝔉'.act γ) t) ↔ E t
  anti : ∀ t u, t ⊆ u → E u → E t
  inner : ∀ t, 𝔉'.ok t → ¬ 𝔉.bd (t.map r) → E t ∧ ¬ 𝔉'.bd t
  wall : ∀ t, t ≠ [] → 𝔉'.ok t → E t → 𝔎.ok (t.map r) → 𝔚.ok t
  bd : ∀ t, 𝔉'.bd t → 𝔚.bd t
  side : ∀ t, 𝔉'.ok t → ¬ 𝔚.bd t → (ℭ.ok t ∧ ¬ ℭ.bd t ↔ ¬ E t)

theorem Collar.isDual {E r} (K : Collar 𝔉 𝔉' 𝔎 𝔚 𝔄 ℭ E r) (F : Face 𝔉 𝔎) (v : 𝔉.Valid) (v' : 𝔉'.Valid) (h : 𝔉.IsDual Δ (D + 1) c)
    (h' : 𝔉'.IsDual Δ (D + 1) c') (hc : ℭ.IsDual (Δ.subgroupOf P) (D + 1) (ℭ.keep c')) : 𝔎.IsDual (Δ.subgroupOf P) D (𝔎.keep (bdry c)) := by
  have va := valid_ab v
  have du := K.isPairHomotopyEquiv₂.isDual (Δ' := Δ.subgroupOf P) (by exact fun _ => .rfl) (K.triple.isDual K.isPairHomotopyEquiv₂.src K.va K.vc hc)
  obtain ⟨e, he⟩ : ∃ e : List I → ℤ, ∀ t, e t = if E t then -c' t else 0 := ⟨_, fun _ => rfl⟩
  have pc := per_ab h.toIsPer; have pc' := per_ab h'.toIsPer
  have pe : (ab 𝔉').IsPer Δ (D + 2) e := (pc'.toSup.mono (by simp +contextual [he])).per fun γ m t => by simp only [he, ab, K.inv, h'.inv γ m]
  have be (t) (k : ¬ (𝔉'.ok t ∧ E t)) : bdry e t = 0 := Fn.bdry_eq_zero fun u l _ => by_contra fun z =>
    k ⟨v'.admissibleAnti₂ l (pe.supp u z).2.1, K.anti t u l (ite_ne_right_iff.1 (he u ▸ z)).1⟩
  have be' (t) (n : t ≠ []) (b : ¬ 𝔉'.bd t) : bdry e t = bdry (fun u => e u - -1 * c' u) t := by
    rw [bdry_lin (valid_ab v') pe pc' _ n, h'.closed t n b]; simp
  obtain ⟨pp, dp, -⟩ := K.mor.per (Δ' := Δ) (valid_ab v') va (by exact fun _ => .rfl) pe
  generalize (ab 𝔉).keep (push r e) = p at pp dp
  obtain ⟨k, w, pw, ew⟩ := exists_mul v h (per_keep (𝔊 := ab 𝔉) v rfl pp) fun t n b => by
    rw [bdry_keep (c := p) v b fun u _ _ o => eq_zero_of_isPeriodic_of_not_admissible pp o, ← del_ab (𝔉 := 𝔉) n, dp]
    refine ite_eq_right_iff.2 fun _ => push_eq_zero ?_
    rintro t rfl
    have n : t ≠ [] := by simpa using n
    rw [del_ab n]
    by_cases o : 𝔉'.ok t; swap; exact be t (o ·.1)
    refine (be' t n (K.inner t o b).2).trans (Fn.bdry_eq_zero fun u l _ => ?_)
    by_cases o : 𝔉'.ok u
    · simp [he, (K.inner u o (mt (v.bd_anti (List.map_subset r l)) b)).1]
    · simp [he, eq_zero_of_isPeriodic_of_not_admissible pc' o]
  have p1 := per_lin pp pc k; have p2 := per_del va (per_ab pw); have pu := per_lin p1 p2 1
  rw [← F.keep_del]
  refine isDual_of_dvd F.valid du (F.per v (per_del va pc)) (fun t n b => ?_) k (F.per v pu) fun t ⟨n, o, b⟩ => ?_
  · rw [F.bdry_keep (c := del (ab 𝔉) c) b (fun u o => eq_zero_of_isPeriodic_of_not_admissible (per_del va pc) o) fun u n b => (del_ab n).trans (h.closed u n b), bdry_del va pc t n id]
  rw [F.bdry_keep b (fun u o => (eq_zero_of_isPeriodic_of_not_admissible pu o :)) fun u n b => by
    by_cases o : 𝔉.ok u; swap; exact eq_zero_of_isPeriodic_of_not_admissible pu o
    rw [show p u = _ from (if_pos ⟨o, b⟩).symm.trans (ew u), del_ab n, Fn.del_eq n b]; ring]
  rw [bdry_lin va p1 p2 _ n, bdry_lin va pp pc _ n, bdry_del va (per_ab pw) t n id, Fib.keep, Fib.keep, if_pos ⟨o, b⟩, if_pos ⟨o, b⟩, del_ab n,
    mul_zero, sub_zero, add_sub_cancel, ← del_ab (𝔉 := 𝔉) n, dp, Fib.keep, if_pos ⟨((F.ok t b).1 o).1, id⟩]
  refine push_congr ?_
  rintro t rfl
  have n : t ≠ [] := by simpa using n
  rw [del_ab n]
  by_cases ow : 𝔚.ok t; swap
  · exact (if_neg (ow ·.1)).trans (be t fun k => ow (K.wall t n k.1 k.2 o)).symm
  have bw := mt (K.isPairHomotopyEquiv₂.mor.bd t n ow) b
  rw [Fib.keep, if_pos ⟨ow, bw⟩, Fn.del_eq n (mt (K.triple.inj t) bw), be' t n (mt (K.bd t) bw)]
  refine Fn.bdry_congr fun u l _ => ?_
  by_cases o : 𝔉'.ok u
  · by_cases k : E u <;> simp [Fib.keep, he, K.side u o (mt (K.isPairHomotopyEquiv₂.src.bd_anti l) bw), k]
  · simp [Fib.keep, he, eq_zero_of_isPeriodic_of_not_admissible pc' o]

end ArtinAllFields.Ch.Cut
