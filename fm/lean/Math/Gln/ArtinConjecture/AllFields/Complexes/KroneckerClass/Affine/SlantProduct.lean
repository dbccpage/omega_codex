import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.ConeHomotopy
noncomputable section
namespace ArtinAllFields.Kron.AffineCocycles
open Filter
open ArtinSoluble.Z.K (cob cob_cons cob_nil cob_add cob_sub cob_mul cob_map cob_congr prism map_prism prism_sub cob_prism prism_mem)
variable {V V' V'' A : Type} [CommRing A]

section
variable (f g : V → V') (c c' : List V' → A) (s : List V)
theorem prism_add : prism f g (fun t => c t + c' t) s = prism f g c s + prism f g c' s := by
  induction s generalizing c c' <;> simp [prism, *]; ring
theorem prism_mul (a : A) : prism f g (fun t => a * c t) s = a * prism f g c s := (map_prism (AddMonoidHom.mulLeft a) f g c s).symm
theorem prism_map (e : V'' → V) (s) : prism f g c (List.map e s) = prism (f ∘ e) (g ∘ e) c s := by induction s generalizing c <;> simp [prism, *]
theorem prism_comp (e : V' → V'') (c : List V'' → A) : prism f g (fun t => c (t.map e)) s = prism (e ∘ f) (e ∘ g) c s := by
  induction s generalizing c with
  | nil => rfl
  | cons a s ih => simp [prism, ← ih]
@[simp] theorem prism_zero : prism f g (fun _ => (0 : A)) s = 0 := by induction s <;> simp [prism, *]

variable {c} in
theorem Normal.prism (h : Normal c) : Normal (prism f g c) := fun s v t => by
  induction s generalizing c with
  | nil => have a := h []; have b := h [f v]; simp_all [ArtinSoluble.Z.K.prism]
  | cons a s ih => simpa [ArtinSoluble.Z.K.prism, ih (h.cons _)] using h (f a :: g a :: s.map g) _ _

theorem prism_self (h : Normal c) : prism f f c s = 0 := by
  induction s generalizing c with
  | nil => rfl
  | cons a s ih => simpa [prism, ih _ (h.cons _)] using h [] _ _

variable (π : V' → V'') (ρ : V → V'') (hf : π ∘ f = ρ) (hg : π ∘ g = ρ)
include hf hg
theorem prism_aw_eq_aw_prism (K : List V' → List V'' → A) (h : ∀ x, Normal (K x)) :
    prism f g (aw fun x y => K x (y.map π)) = aw fun x y => prism f g (K · (y.map ρ)) x := by
  have f' (v) : π (f v) = ρ v := congrFun hf v
  have g' (v) : π (g v) = ρ v := congrFun hg v
  ext s
  induction s generalizing K with
  | nil => rfl
  | cons a s ih =>
    have z (x v t) : K x (v :: v :: t) = 0 := h x [] v t
    simp [prism, aw, prism_add, ih (fun x => K (f a :: x)) fun _ => h _, alexanderWhitney_sub₂, alexanderWhitney_map₂, f', g', hf, hg, z,
      prism_comp f g s π fun t => K [f a] (ρ a :: t), prism_self _ _ _ ((h _).cons _), add_sub_assoc]

theorem prism_back (K : List V'' → List V' → A) (h : ∀ y, Normal (K · y)) :
    prism f g (aw fun x y => K (x.map π) y) = aw fun x y => -(-1) ^ (x.map ρ).length * prism f g (K (x.map ρ)) y := by
  have f' (v) : π (f v) = ρ v := congrFun hf v
  have g' (v) : π (g v) = ρ v := congrFun hg v
  ext s
  induction s generalizing K with
  | nil => rfl
  | cons a s ih =>
    have z (v t) : K (v :: v :: t) = fun _ => 0 := funext fun y => h y [] v t
    simp [prism, aw, prism_add, ih (fun x => K (ρ a :: x)) fun y => (h y).cons _, f', g', z, pow_succ, aw_neg_eq_neg_aw,
      aw_eq_zero_of_sublist (K := fun _ _ : List V' => (0 : A))]
    ring
end

abbrev SquareVertex := Bool → Bool

def side (b : Bool) (w : Bool × V) : SquareVertex × V := ((cond · w.1 b), w.2)
def slant (c : List (SquareVertex × V) → A) : List V → A := prism (false, ·) (true, ·) (prism (side false) (side true) c)
def Over (r : List (SquareVertex × V)) (s : List V) : Prop := ∀ w ∈ r, w.2 ∈ s
def Face (r : List (SquareVertex × V)) : Prop := ∃ k b, ∀ w ∈ r, w.1 k = b

def cup (o : Bool) (a b : List V → A) : List V → A := aw fun x y => b (cond o y x) * a (cond o x y)

theorem cup_map (o) (a b : List V → A) (f : V' → V) (s) : cup o a b (List.map f s) = cup o (fun t => a (t.map f)) (fun t => b (t.map f)) s := by
  cases o <;> simp [cup, alexanderWhitney_map₂]
theorem cup_not (o) (a b : List V → A) : cup (!o) a b = cup o b a := by cases o <;> simp [cup, mul_comm]

theorem cup_eq {a : List V → A} (b) {n} (h : ∀ s, s.length ≠ n + 1 → a s = 0) (s) : cup true a b s = a (s.take (n + 1)) * b (s.drop n) := by
  induction s generalizing a n with
  | nil => simp [cup, aw, h []]
  | cons v s ih =>
    rcases n with _ | n
    · rw [cup, aw, aw_eq_zero_of_sublist fun x _ _ _ e => by simp [h (v :: x) (by simpa)]]; simp [mul_comm]
    · simpa [cup, aw, h [v]] using ih (a := fun t => a (v :: t)) (n := n) fun _ e => h _ (by simpa)

section
variable {c c' : List (SquareVertex × V) → A} {s : List V}
theorem slant_add : slant (fun t => c t + c' t) s = slant c s + slant c' s := by simp only [slant, ← prism_add]
theorem slant_sub : slant (fun t => c t - c' t) s = slant c s - slant c' s := by simp only [slant, ← prism_sub]
theorem slant_mul (a : A) : slant (fun t => a * c t) s = a * slant c s := by simp only [slant, ← prism_mul]

theorem slant_map (f : V' → V) (s) : slant c (List.map f s) = slant (fun r => c (r.map fun w => (w.1, f w.2))) s := by
  rw [slant, prism_map]
  refine (prism_comp (false, ·) (true, ·) s (Prod.map id f) _).symm.trans (congrArg (prism _ _ · s) (funext fun t => ?_))
  rw [prism_map, prism_comp]; rfl

theorem slant_zero (h : ∀ r, Over r s → r.length = s.length + 2 → c r = 0) : slant c s = 0 :=
  prism_mem (S := (⊥ : AddSubgroup A)) fun t a _ => prism_mem fun r b _ => h r (fun w hw => by
    obtain ⟨x, hx, rfl | rfl⟩ := b w hw <;> obtain ⟨v, hv, rfl | rfl⟩ := a x hx <;> exact hv) (by omega)

theorem slant_congr (h : ∀ r, Over r s → c r = c' r) : slant c s = slant c' s := by
  rw [← sub_eq_zero, ← slant_sub]; exact slant_zero fun r a _ => sub_eq_zero.2 (h r a)

theorem cob_slant (h : ∀ r, Over r s → Face r → c r = 0) : cob (slant c) s = slant (cob c) s := by
  have a (b : Bool) : prism (side false) (side true) c (s.map (b, ·)) = 0 := prism_mem (S := (⊥ : AddSubgroup A)) fun r e _ => by
    have (w) (hw : w ∈ r) : w.2 ∈ s ∧ w.1 true = b := by
      obtain ⟨x, hx, rfl | rfl⟩ := e w hw <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx <;> exact ⟨hv, rfl⟩
    exact h r (fun w a => (this w a).1) ⟨_, _, fun w a => (this w a).2⟩
  have b (b : Bool) : prism (false, ·) (true, ·) (fun t => c (t.map (side b))) s = 0 := prism_mem (S := (⊥ : AddSubgroup A)) fun r e _ =>
    h _ (List.forall_mem_map.2 fun x hx => by obtain ⟨v, hv, rfl | rfl⟩ := e x hx <;> exact hv) ⟨false, b, List.forall_mem_map.2 fun _ _ => rfl⟩
  rw [slant, cob_prism, funext (cob_prism _ _ c)]
  simp [prism_sub, a, b, slant]

theorem slant_cup (o) {b : List V → A} (h : Normal b) : slant (cup o c fun r => b (r.map Prod.snd)) = cup o (slant c) b := by
  cases o <;> simp only [slant, cup, cond_true, cond_false]
  · rw [prism_back (side false) (side true) Prod.snd Prod.snd rfl rfl (b · * c ·) fun _ _ _ _ => by simp [h _],
      prism_back (false, ·) (true, ·) Prod.snd id rfl rfl (fun x y => -(-1) ^ x.length * prism (side false) (side true) (b x * c ·) y)
        fun _ _ _ _ => by simp [h _]]
    simp only [prism_mul]; simp [← mul_assoc, ← mul_pow]
  · rw [prism_aw_eq_aw_prism (side false) (side true) Prod.snd Prod.snd rfl rfl (fun x y => b y * c x) fun _ _ _ _ => by simp [h _],
      prism_aw_eq_aw_prism (false, ·) (true, ·) Prod.snd id rfl rfl (fun x y => prism (side false) (side true) (b y * c ·) x) fun _ _ _ _ => by simp [h _]]
    simp [prism_mul]
end

variable (A) in
structure Lim where
  L : (ℕ → A) →ₗ[A] A
  zero : ∀ a, (∀ᶠ i in atTop, a i = 0) → L a = 0

def Based (x : V → List (SquareVertex × V) → ℕ → A) (s : List V) : Prop := ∀ u ∈ s, ∀ u' ∈ s, ∀ r, Over r s → ∀ᶠ i in atTop, x u r i = x u' r i

namespace Lim
variable (Λ : Lim A) {x y : V → List (SquareVertex × V) → ℕ → A} {s t : List V}

def val (x : V → List (SquareVertex × V) → ℕ → A) : List V → A
  | [] => 0
  | u :: s => slant (fun r => Λ.L (x u r)) (u :: s)

theorem val_add : Λ.val (fun u r i => x u r i + y u r i) s = Λ.val x s + Λ.val y s := by cases s <;> simp [val, l_add, slant_add]
theorem val_mul (a : A) : Λ.val (fun u r i => a * x u r i) s = a * Λ.val x s := by cases s <;> simp [val, l_mul, slant_mul]
theorem val_map (f : V' → V) : ∀ s, Λ.val x (List.map f s) = Λ.val (fun u r i => x (f u) (r.map fun w => (w.1, f w.2)) i) s
  | [] => rfl
  | u :: s => slant_map f (u :: s)

theorem val_zero (h : ∀ u ∈ s, ∀ r, Over r s → r.length = s.length + 2 → ∀ i, x u r i = 0) : Λ.val x s = 0 := by
  cases s
  exacts [rfl, slant_zero fun r a b => Λ.zero _ (.of_forall (h _ (by simp) r a b))]

theorem val_congr (h : ∀ u ∈ s, ∀ r, Over r s → ∀ i, x u r i = y u r i) : Λ.val x s = Λ.val y s := by
  cases s
  exacts [rfl, slant_congr fun r a => congrArg _ (funext (h _ (by simp) r a))]

theorem val_normal (h : ∀ u i, Normal (x u · i)) : Normal (Λ.val x) := by
  have this (u) : Normal (slant fun r => Λ.L (x u r)) := .prism _ _ (.prism _ _ fun s v t => Λ.zero _ (.of_forall (h u · s v t)))
  rintro (_ | ⟨u, s⟩) v t
  exacts [this v [] v t, this u (u :: s) v t]

theorem val_base (h : Based x s) {u} (hu : u ∈ s) (ht : t ⊆ s) : Λ.val x t = slant (fun r => Λ.L (x u r)) t := by
  cases t
  · rfl
  refine slant_congr fun r a => ?_
  rw [← sub_eq_zero, ← l_sub]
  exact Λ.zero _ ((h _ (ht (.head _)) u hu r fun w b => ht (a w b)).mono fun _ => sub_eq_zero.2)

theorem cob_val (h : Based x s) (f : ∀ u ∈ s, ∀ r, Over r s → Face r → ∀ i, x u r i = 0) :
    cob (Λ.val x) s = Λ.val (fun u r i => cob (x u · i) r) s := by
  cases s
  · rfl
  rw [cob_congr fun t a _ => Λ.val_base h (.head _) a, cob_slant fun r a b => Λ.zero _ (.of_forall (f _ (.head _) r a b))]
  simp only [val, l_cob]

theorem cup_val (h : Based x s) (o) {b : List V → A} (n : Normal b) :
    cup o (Λ.val x) b s = Λ.val (fun u r i => cup o (x u · i) (fun r => b (r.map Prod.snd)) r) s := by
  rcases s with _ | ⟨u, s⟩
  · rfl
  have k (K : _ → _ → ℕ → A) (r : List (SquareVertex × V)) : Λ.L (fun i => aw (K · · i) r) = aw (fun x y => Λ.L (K x y)) r := by
    induction r generalizing K <;> simp [aw, l_add, *]
  have e (b r) : Λ.L (fun i => cup o (x u · i) b r) = cup o (fun r => Λ.L (x u r)) b r := by simp only [cup, k, l_mul]
  simp only [val.eq_2, e]
  rw [slant_cup o n, cup, cup, ← sub_eq_zero, ← alexanderWhitney_sub₂]
  exact aw_eq_zero_of_sublist fun y z a c _ => by rw [Λ.val_base h (.head _) (by cases o; exacts [c.subset, a.subset]), sub_self]

end Lim
end ArtinAllFields.Kron.AffineCocycles
