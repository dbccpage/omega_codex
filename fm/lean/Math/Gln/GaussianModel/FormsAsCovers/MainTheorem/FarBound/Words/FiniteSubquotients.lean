import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.LiftLength

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Function RamanujanBound

variable {G N : Type} {V : Values} [AddCommGroup N] [Module V.R N]

variable (V N) in
structure Pair where
  (hi lo : Submodule V.R N)
  finite : moduleLength V.R (hi ⧸ lo.comap hi.subtype) ≠ ⊤

namespace Pair

instance : Preorder (Pair N V) := .lift fun P => (P.hi, P.lo)

instance : OrderBot (Pair N V) where
  bot := ⟨⊥, ⊥, (elength_zero (ModuleCat.isZero_of_subsingleton _)).trans_ne ENNReal.zero_ne_top⟩
  bot_le _ := ⟨bot_le, bot_le⟩

variable (P : Pair N V) {Q W : Pair N V} {f g : Module.End V.R N}

def space : Mod ℤ V := ⟨_, P.finite, Int.castRingHom _⟩
def cls : P.hi →ₗ[V.R] P.space.M := Submodule.mkQ _

theorem cls_surjective : Surjective P.cls := Submodule.mkQ_surjective _
@[simp] theorem cls_eq_zero {v} : P.cls v = 0 ↔ v.1 ∈ P.lo := Submodule.Quotient.mk_eq_zero _

def ring : Subring (Module.End V.R N) where
  carrier := {f | (∀ v ∈ P.hi, f v ∈ P.hi) ∧ ∀ v ∈ P.lo, f v ∈ P.lo}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := ⟨fun v m => add_mem (a.1 v m) (b.1 v m), fun v m => add_mem (a.2 v m) (b.2 v m)⟩
  mul_mem' a b := ⟨fun v m => a.1 _ (b.1 v m), fun v m => a.2 _ (b.2 v m)⟩

open Classical in
def act (f : Module.End V.R N) : Module.End V.R P.space.M := if h : f ∈ P.ring then Submodule.mapQ _ _ (f.restrict h.1) fun v => h.2 v else 0

abbrev ops (ω : G → Module.End V.R N) : Ops G V := ⟨P.space, fun g => P.act (ω g)⟩

variable {P}

def incl (h : P ≤ Q) : P.space.M →ₗ[V.R] Q.space.M := Submodule.mapQ _ _ (Submodule.inclusion h.1) fun _ m => h.2 m

@[simp] theorem act_cls (h : f ∈ P.ring) (v) : P.act f (P.cls v) = P.cls ⟨f v, h.1 v v.2⟩ := LinearMap.congr_fun (dite_eq_left h : P.act f = _) _
@[simp] theorem incl_cls (h : P ≤ Q) (v) : incl h (P.cls v) = Q.cls ⟨v, h.1 v.2⟩ := rfl

theorem ext {M : Type} [AddCommGroup M] [Module V.R M] {a b : P.space.M →ₗ[V.R] M} (h : ∀ v, a (P.cls v) = b (P.cls v)) : a = b :=
  LinearMap.ext (P.cls_surjective.forall.2 h)

@[simp] theorem act_zero : P.act 0 = 0 := ext (by simp)
@[simp] theorem act_one : P.act 1 = 1 := ext (by simp)
theorem act_mul (a : f ∈ P.ring) (b : g ∈ P.ring) : P.act (f * g) = P.act f * P.act g := ext (by simp [a, b, mul_mem a b])
theorem act_add (a : f ∈ P.ring) (b : g ∈ P.ring) : P.act (f + g) = P.act f + P.act g := ext (by simp [a, b, add_mem a b, ← map_add])

theorem commute (h : Commute f g) : Commute (P.act f) (P.act g) := by
  by_cases a : f ∈ P.ring
  · by_cases b : g ∈ P.ring
    exacts [(act_mul a b).symm.trans (h.eq ▸ act_mul b a), by rw [show P.act g = 0 from dite_eq_right b]; simp]
  · rw [show P.act f = 0 from dite_eq_right a]; simp

@[simp] theorem incl_incl (h : P ≤ Q) (k : Q ≤ W) : ∀ x, incl k (incl h x) = incl (h.trans k) x := P.cls_surjective.forall.2 fun _ => rfl
@[simp] theorem incl_self (h : P ≤ P) : ∀ x, incl h x = x := P.cls_surjective.forall.2 fun _ => rfl

theorem incl_act (h : P ≤ Q) (a : f ∈ P.ring) (b : f ∈ Q.ring) : ∀ x, incl h (P.act f x) = Q.act f (incl h x) := P.cls_surjective.forall.2 (by simp [a, b])

theorem mem_bot : f ∈ (⊥ : Pair N V).ring := and_self_iff.2 fun _ m => (congrArg f m).trans f.map_zero

theorem len_bot : (⊥ : Pair N V).space.len = 0 :=
  have : Subsingleton (⊥ : Pair N V).space.M := subsingleton_of_forall_eq 0 ((cls_surjective _).forall.2 fun v => (cls_eq_zero _).2 v.2)
  congrArg ENNReal.toReal (elength_zero (ModuleCat.isZero_of_subsingleton (.of V.R (⊥ : Pair N V).space.M)))

end Pair

end FormsAsCovers.Summit.Far.Words
