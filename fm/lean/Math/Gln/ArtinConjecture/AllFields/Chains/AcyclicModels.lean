import Gln.ArtinConjecture.AllFields.Chains.Shuffle
noncomputable section
namespace ArtinAllFields.Ch.Models
open ArtinSoluble.Z.K Shuffle
open FreeAbelianGroup (of)
variable {I J I' J' V W V' W' X Y X' Y' M N : Type} [AddCommGroup M] [AddCommGroup N]

abbrev Fr (X : Type) := FreeAbelianGroup X

def ev (c : X → M) : Fr X →+ M := FreeAbelianGroup.lift c

@[simp] theorem ev_of (c : X → M) (x) : ev c (of x) = c x := FreeAbelianGroup.lift_apply_of _ _

theorem map_ev {F : Type} [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (c : X → M) (z) : f (ev c z) = ev (fun x => f (c x)) z := by
  induction z using FreeAbelianGroup.induction_on <;> simp [*]

@[simp] theorem ev_zero (z : Fr X) : ev (fun _ => (0 : M)) z = 0 := (map_ev (0 : M →+ M) 0 z).symm
@[simp] theorem ev_self (z : Fr X) : ev of z = z := by induction z using FreeAbelianGroup.induction_on <;> simp [*]

theorem ev_add (c c' : X → M) (z) : ev (fun x => c x + c' x) z = ev c z + ev c' z := by
  induction z using FreeAbelianGroup.induction_on <;> simp [*] <;> abel

theorem ev_sub (c c' : X → M) (z) : ev (fun x => c x - c' x) z = ev c z - ev c' z := by simp [eq_sub_iff_add_eq, ← ev_add]

def sp (P : X → Prop) : AddSubgroup (Fr X) := .closure (of '' {x | P x})

theorem of_mem {P : X → Prop} {x} (h : P x) : of x ∈ sp P := AddSubgroup.subset_closure ⟨x, h, rfl⟩

theorem ev_mem {P : X → Prop} {z} (hz : z ∈ sp P) {c : X → M} {S : AddSubgroup M} (h : ∀ x, P x → c x ∈ S) : ev c z ∈ S :=
  (AddSubgroup.closure_le (S.comap (ev c))).2 (by rintro _ ⟨x, hx, rfl⟩; simpa using h x hx) hz

theorem ev_congr {P : X → Prop} {z} (hz : z ∈ sp P) {c c' : X → M} (h : ∀ x, P x → c x = c' x) : ev c z = ev c' z := by
  rw [← sub_eq_zero, ← ev_sub]
  exact ev_mem hz (S := ⊥) fun x hx => sub_eq_zero.2 (h x hx)

theorem mem_sp_and {P Q : X → Prop} {z} (p : z ∈ sp P) (q : z ∈ sp Q) : z ∈ sp fun x => P x ∧ Q x := by
  classical
  rw [← ev_self z, ev_congr p (c' := fun x => if P x then of x else 0) fun x h => (if_pos h).symm]
  exact ev_mem q fun x k => by split_ifs with h; exacts [of_mem ⟨h, k⟩, zero_mem _]

theorem exists_finsupp {P : X → Prop} {z} (hz : z ∈ sp P) (i : V → Y) (j : X → Y) (h : ∀ x, P x → ∃ a, j x = i a) :
    ∃ w : V →₀ ℤ, ∀ (M : Type) [AddCommGroup M] (c : Y → M), (w.sum fun a n => n • c (i a)) = ev (fun x => c (j x)) z := by
  classical
  choose a ha using h
  refine ⟨ev (fun x => if h : P x then Finsupp.single (a x h) 1 else 0) z, fun M _ c => ?_⟩
  rw [← Finsupp.linearCombination_apply, map_ev]
  exact ev_congr hz fun x h => by simp [h, ← ha]

structure Model (V X : Type) where
  rk : X → ℕ
  bd : X → Fr X
  cone : V → X → Fr X
  ε : X → ℤ
  bd_rk : ∀ x, bd x ∈ sp fun y => rk y + 1 = rk x
  cone_rk : ∀ v x, cone v x ∈ sp fun y => rk y = rk x + 1
  ε_rk : ∀ x, rk x ≠ 0 → ε x = 0
  dd : ∀ x, ev bd (bd x) = 0
  contr : ∀ v, ∃ w, ∀ x, ev bd (cone v x) + ev (cone v) (bd x) = of x - ε x • (w : Fr X)

def Natural (f : X → X') (g : Y → Y') (T : X → Fr Y) (T' : X' → Fr Y') : Prop := ∀ x, ev (fun y => of (g y)) (T x) = T' (f x)

section
variable (S : Model V X) (U : Model W Y) (hd : X → W) (T : X → Fr Y)

def hh (x : X) : Fr Y := ev (U.cone (hd x)) (T x - ev (fun y => if _h : S.rk y < S.rk x then hh y else 0) (S.bd x))
termination_by S.rk x

theorem coneHomotopy_eq (x : X) : hh S U hd T x = ev (U.cone (hd x)) (T x - ev (hh S U hd T) (S.bd x)) := by
  rw [hh]
  congr 2
  exact ev_congr (S.bd_rk x) fun y h => dif_pos (by omega)

theorem Model.ind {P : X → Prop} (h : ∀ x, (∀ y, S.rk y + 1 = S.rk x → P y) → P x) (x) : P x := h x fun y _ => ind h y
termination_by S.rk x

variable {S U T}

theorem hh_mem_sp_rk_succ (h : ∀ x, T x ∈ sp fun y => U.rk y = S.rk x) : ∀ x, hh S U hd T x ∈ sp fun y => U.rk y = S.rk x + 1 := S.ind fun x ih => by
  rw [coneHomotopy_eq]
  exact ev_mem (sub_mem (h x) (ev_mem (S.bd_rk x) fun y e => by rw [← e]; exact ih y e)) fun y e => by rw [← e]; exact U.cone_rk _ _

theorem hh_mem {P : X → Prop} {Q : Y → Prop} (b : ∀ x, P x → S.bd x ∈ sp P) (c : ∀ x, P x → ∀ y, Q y → U.cone (hd x) y ∈ sp Q)
    (h : ∀ x, P x → T x ∈ sp Q) : ∀ x, P x → hh S U hd T x ∈ sp Q := S.ind fun x ih p => by
  rw [coneHomotopy_eq]
  exact ev_mem (sub_mem (h x p) (ev_mem (mem_sp_and (S.bd_rk x) (b x p)) fun y e => ih y e.1 e.2)) (c x p)

theorem natural_hh {S' : Model V' X'} {U' : Model W' Y'} (hd' : X' → W') {T' f g} (b : Natural f f S.bd S'.bd)
    (c : ∀ x, Natural g g (U.cone (hd x)) (U'.cone (hd' (f x)))) (h : Natural f g T T') :
    Natural f g (hh S U hd T) (hh S' U' hd' T') := S.ind fun x ih => by
  have : T' (f x) - ev (hh S' U' hd' T') (S'.bd (f x)) = ev (fun y => of (g y)) (T x - ev (hh S U hd T) (S.bd x)) := by
    rw [map_sub, h x, map_ev, ev_congr (S.bd_rk x) ih, ← b x, map_ev]
    simp
  rw [coneHomotopy_eq, coneHomotopy_eq, this, map_ev, map_ev]
  simp only [c x _, ev_of]

theorem augmentation_coneHomotopy (x) : ev U.ε (hh S U hd T x) = 0 := by
  have k (v y) : ev U.ε (U.cone v y) = 0 := ev_mem (U.cone_rk v y) (S := ⊥) fun z e => U.ε_rk z (by omega)
  rw [coneHomotopy_eq, map_ev]
  simp only [k, ev_zero]

theorem boundary_coneHomotopy (h : ∀ x, ev U.bd (T x) = ev T (S.bd x)) (e : ∀ x, ev U.ε (T x) = 0) :
    ∀ x, ev U.bd (hh S U hd T x) = T x - ev (hh S U hd T) (S.bd x) := S.ind fun x ih => by
  have k (z) (a : ev U.bd z = 0) (b : ev U.ε z = 0) : ev U.bd (ev (U.cone (hd x)) z) = z := by
    obtain ⟨w, hw⟩ := U.contr (hd x)
    have := congrArg (ev · z) (funext hw)
    have l : ev U.ε z • w = ev (fun y => U.ε y • w) z := map_ev (zmultiplesHom _ w) _ _
    simp only [ev_add, ev_sub] at this
    rw [← map_ev (ev U.bd), ← map_ev (ev (U.cone (hd x))), ← l] at this
    simpa [a, b] using this
  rw [coneHomotopy_eq]
  refine k _ ?_ (by simp [e, map_ev, augmentation_coneHomotopy])
  rw [map_sub, h, map_ev, ev_congr (S.bd_rk x) ih, ev_sub, ← map_ev (ev (hh S U hd T)), S.dd]
  simp

end

structure NonemptySimplex (I : Type) where
  hd : I
  tl : List I

def NonemptySimplex.l (x : NonemptySimplex I) : List I := x.hd :: x.tl
def NonemptySimplex.map (f : I → J) (x : NonemptySimplex I) : NonemptySimplex J := ⟨f x.hd, x.tl.map f⟩
@[simp] theorem NonemptySimplex.l_map (f : I → J) (x : NonemptySimplex I) : (x.map f).l = x.l.map f := rfl
theorem NonemptySimplex.len (x : NonemptySimplex I) : x.l.length = x.tl.length + 1 := rfl
theorem NonemptySimplex.ne (x : NonemptySimplex I) : x.l ≠ [] := List.cons_ne_nil _ _
theorem NonemptySimplex.mem (x : NonemptySimplex I) : x.hd ∈ x.l := List.mem_cons_self

def b₁ : List I → Fr (NonemptySimplex I) | [] => 0 | x :: s => of ⟨x, s⟩

theorem ev_b₁ (c : List I → M) (s) : ev (fun x : NonemptySimplex I => c x.l) (b₁ s) = c s - e0 s • c [] := by cases s <;> simp [b₁, NonemptySimplex.l]
theorem b₁_map (f : I → J) (s) : ev (fun x => of (NonemptySimplex.map f x)) (b₁ s) = b₁ (s.map f) := by cases s <;> simp [b₁, NonemptySimplex.map]

theorem b₁_mem {P : NonemptySimplex I → Prop} {s} (h : ∀ x : NonemptySimplex I, x.l = s → P x) : b₁ s ∈ sp P := by
  cases s
  exacts [zero_mem _, of_mem (h _ rfl)]

def simplex (I : Type) : Model I (NonemptySimplex I) where
  rk x := x.tl.length
  bd x := cob b₁ x.l
  cone v x := b₁ (v :: x.l)
  ε x := e1 x.l
  bd_rk x := cob_mem fun t _ e => b₁_mem (by rintro y rfl; simpa [NonemptySimplex.len] using e)
  cone_rk v x := of_mem rfl
  ε_rk := by rintro ⟨x, _ | _⟩ <;> simp [NonemptySimplex.l]
  dd x := by simp [map_cob, ev_b₁ (cob b₁)]
  contr v := ⟨b₁ [v], fun x => by
    simp only [map_cob, ev_b₁ (cob b₁), ev_b₁ fun s => b₁ (v :: s)]
    simp [cob_cons, cob_sub, cob_e0, show of x = b₁ x.l from rfl]⟩

theorem bd_b₁ (s) : ev (simplex I).bd (b₁ s) = cob b₁ s := (ev_b₁ (cob b₁) s).trans (by simp)
theorem ε_b₁ (s) : ev (simplex I).ε (b₁ s) = e1 s := (ev_b₁ e1 s).trans (by simp)

theorem simplex_bd (f : I → J) : Natural (NonemptySimplex.map f) (NonemptySimplex.map f) (simplex I).bd (simplex J).bd := fun x => by
  simp only [simplex, map_cob, b₁_map, NonemptySimplex.l_map, cob_map]

theorem simplex_cone (f : I → J) (v) : Natural (NonemptySimplex.map f) (NonemptySimplex.map f) ((simplex I).cone v) ((simplex J).cone (f v)) := fun x => b₁_map f (v :: x.l)

section
variable (U : Model W Y) (hd : I → W) (T : List I → Fr Y)

def hl (s : List I) : Fr Y := ev (hh (simplex I) U (fun x => hd x.hd) fun x => T x.l) (b₁ s)

variable {U T}

theorem hl_mem_sp_rk_eq_length (h : ∀ s, T s ∈ sp fun y => U.rk y + 1 = s.length) (s) : hl U hd T s ∈ sp fun y => U.rk y = s.length :=
  ev_mem (b₁_mem fun _ => id) (by rintro x rfl; exact hh_mem_sp_rk_succ (S := simplex I) _ (fun x => by simpa [NonemptySimplex.len, simplex] using h x.l) x)

theorem hl_mem {Q : Y → Prop} {s : List I} (c : ∀ x ∈ s, ∀ y, Q y → U.cone (hd x) y ∈ sp Q) (h : ∀ t ⊆ s, T t ∈ sp Q) : hl U hd T s ∈ sp Q :=
  ev_mem (b₁_mem (P := fun x => x.l ⊆ s) (by simp +contextual)) <|
    hh_mem _ (fun _ k => cob_mem fun _ u _ => b₁_mem fun _ e => e ▸ List.Subset.trans u k) (fun x k => c _ (k x.mem)) fun _ => h _

theorem natural_hl {U' : Model W' Y'} (hd' : J → W') {T' f g} (c : ∀ x, Natural g g (U.cone (hd x)) (U'.cone (hd' (f x))))
    (h : Natural (List.map f) g T T') : Natural (List.map f) g (hl U hd T) (hl U' hd' T') := fun s => by
  simp only [hl, ← b₁_map, map_ev, ev_of]
  exact congrArg (ev · (b₁ s)) (funext (natural_hh _ _ (simplex_bd f) (fun x => c x.hd) fun x => h x.l))

theorem boundary_listConeHomotopy (n : T [] = 0) (h : ∀ s, ev U.bd (T s) = cob T s) (e : ∀ s, ev U.ε (T s) = 0) (s) :
    ev U.bd (hl U hd T s) = T s - cob (hl U hd T) s := by
  cases s with
  | nil => simp [hl, b₁, n]
  | cons x s =>
    rw [hl, b₁, ev_of, boundary_coneHomotopy _ (fun x => by simp [h, simplex, map_cob, ev_b₁ T, n]) fun x => e _]
    exact congrArg _ (map_cob _ _ _)

end

def b₂ : List I → List J → Fr (NonemptySimplex I × NonemptySimplex J)
  | x :: s, y :: t => of (⟨x, s⟩, ⟨y, t⟩)
  | _, _ => 0

@[simp] theorem b₂_nil (t : List J) : b₂ ([] : List I) t = 0 := by simp [b₂]
@[simp] theorem b₂_nil' (s : List I) : b₂ s ([] : List J) = 0 := by simp [b₂]

theorem ev_b₂ (m : List I → List J → M) (l : ∀ t, m [] t = 0) (r : ∀ s, m s [] = 0) (s t) :
    ev (fun x : NonemptySimplex I × NonemptySimplex J => m x.1.l x.2.l) (b₂ s t) = m s t := by cases s <;> cases t <;> simp [b₂, NonemptySimplex.l, l, r]

theorem b₂_map (f : I → I') (g : J → J') (s t) : ev (fun x => of (Prod.map (NonemptySimplex.map f) (NonemptySimplex.map g) x)) (b₂ s t) = b₂ (s.map f) (t.map g) := by
  cases s <;> cases t <;> simp [b₂, NonemptySimplex.map]

theorem b₂_mem {P : NonemptySimplex I × NonemptySimplex J → Prop} {s t} (h : ∀ (x : NonemptySimplex I) (y : NonemptySimplex J), x.l = s → y.l = t → P (x, y)) : b₂ s t ∈ sp P := by
  cases s <;> cases t
  exacts [zero_mem _, zero_mem _, zero_mem _, of_mem (h _ _ rfl rfl)]

theorem b₂_in {s s' : List I} {t t' : List J} (a : s ⊆ s') (b : t ⊆ t') : b₂ s t ∈ sp fun x => x.1.l ⊆ s' ∧ x.2.l ⊆ t' :=
  b₂_mem (by rintro x y rfl rfl; exact ⟨a, b⟩)

theorem map_cob₂ (f : M →+ N) (m : List I → List J → M) (s t) : f (cob₂ m s t) = cob₂ (fun s t => f (m s t)) s t := by
  simp only [cob₂, map_sub, map_zsmul, map_cob]

theorem ev_cob₂ (s t) : ev (fun x : NonemptySimplex I × NonemptySimplex J => cob₂ b₂ x.1.l x.2.l) (b₂ s t) = cob₂ b₂ s t :=
  ev_b₂ (cob₂ b₂) (by simp [cob₂]) (by simp [cob₂]) s t

def square (I J : Type) : Model (I × J) (NonemptySimplex I × NonemptySimplex J) where
  rk x := x.1.tl.length + x.2.tl.length
  bd x := cob₂ b₂ x.1.l x.2.l
  cone v x := b₂ (v.1 :: x.1.l) x.2.l + e1 x.1.l • b₂ [v.1] (v.2 :: x.2.l)
  ε x := e1 x.1.l * e1 x.2.l
  bd_rk x := by
    refine sub_mem ?_ (zsmul_mem ?_ _) <;> refine cob_mem fun t _ e => b₂_mem fun y z a b => ?_ <;>
      (apply_fun List.length at a b; simp only [NonemptySimplex.len] at a b e ⊢; omega)
  cone_rk v x := add_mem (of_mem (by simp [NonemptySimplex.len]; omega)) (by
    obtain ⟨⟨x, _ | _⟩, y⟩ := x
    exacts [zsmul_mem (of_mem (by simp [NonemptySimplex.len])) _, by simp [NonemptySimplex.l]])
  ε_rk := by rintro ⟨⟨x, _ | _⟩, y, _ | _⟩ <;> simp [NonemptySimplex.l]
  dd x := by
    simp only [map_cob₂, ev_cob₂]
    simp only [cob₂, cob_sub, cob_smul, cob_sign]
    rw [cob_comm b₂]
    simp
  contr v := ⟨b₂ [v.1] [v.2], fun x => by
    have k (s t) : ev (fun x : NonemptySimplex I × NonemptySimplex J => b₂ (v.1 :: x.1.l) x.2.l + e1 x.1.l • b₂ [v.1] (v.2 :: x.2.l)) (b₂ s t) =
        b₂ (v.1 :: s) t - e0 s • b₂ [v.1] t + e1 s • (b₂ [v.1] (v.2 :: t) - e0 t • b₂ [v.1] [v.2]) := by
      cases s <;> cases t <;> simp [b₂, NonemptySimplex.l]
    have e : (-1) ^ x.1.l.length * e1 x.1.l = -e1 x.1.l := by obtain ⟨⟨x, _ | _⟩, y⟩ := x <;> simp [NonemptySimplex.l]
    simp only [map_cob₂, k, map_add, map_zsmul, ev_cob₂]
    simp only [cob₂, cob_cons, cob_nil, cob_sub, cob_add, cob_smul, cob_e0, cob_e1, b₂_nil, List.length_cons, List.length_nil,
      show of x = b₂ x.1.l x.2.l from rfl, show e0 x.1.l = 0 from rfl]
    linear_combination (norm := module) e • (e1 x.2.l • b₂ [v.1] [v.2] - cob (fun t => b₂ [v.1] (v.2 :: t)) x.2.l)⟩

theorem bd_b₂ (s t) : ev (square I J).bd (b₂ s t) = cob₂ b₂ s t := ev_cob₂ s t
theorem ε_b₂ (s t) : ev (square I J).ε (b₂ s t) = e1 s * e1 t := ev_b₂ (fun s t => e1 s * e1 t) (by simp) (by simp) s t

theorem b₂_rk {s : List I} {t : List J} {n} (h : s.length + t.length = n + 1) : b₂ s t ∈ sp fun x => (square I J).rk x + 1 = n :=
  b₂_mem (by rintro x y rfl rfl; simp only [NonemptySimplex.len, square] at h ⊢; omega)

theorem square_bd (f : I → I') (g : J → J') :
    Natural (Prod.map (NonemptySimplex.map f) (NonemptySimplex.map g)) (Prod.map (NonemptySimplex.map f) (NonemptySimplex.map g)) (square I J).bd (square I' J').bd := fun x => by
  simp only [square, map_cob₂, b₂_map]
  simp [cob₂, cob_map]

theorem square_cone (f : I → I') (g : J → J') (v) : Natural (Prod.map (NonemptySimplex.map f) (NonemptySimplex.map g)) (Prod.map (NonemptySimplex.map f) (NonemptySimplex.map g))
    ((square I J).cone v) ((square I' J').cone (Prod.map f g v)) := fun x => by simp [square, b₂_map]

theorem square_in {s : List I} {t : List J} {v : I × J} (a : v.1 ∈ s) (b : v.2 ∈ t) (x : NonemptySimplex I × NonemptySimplex J) (h : x.1.l ⊆ s ∧ x.2.l ⊆ t) :
    (square I J).cone v x ∈ sp fun x => x.1.l ⊆ s ∧ x.2.l ⊆ t :=
  add_mem (b₂_in (by simp [a, h]) h.2) (zsmul_mem (b₂_in (by simpa) (by simp [b, h])) _)

end ArtinAllFields.Ch.Models
