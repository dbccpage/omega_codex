import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LiftLength
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Hull

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Finset GenericFibreTheory.Rational
open Lift (numbers Frac)

variable {G B S R R' : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring R] [BigLength R] [Ring R'] [BigLength R'] {A : Rich 𝔸} (h : G) (𝒰 : Set (Lift.Chart A)) (K : ℕ) (e : ℝ)
  {X N N' : Ops (Lift.Sym A) (Spaces R)} (π : X ⟶ N) (π' : N ⟶ N') (M M' : GrMod 𝒜 (Spaces R))

inductive IsUsed : G → Prop
  | row {n} : n ∈ Icc 1 K → IsUsed (n • h)
  | chart {n c} : n ∈ Icc 1 K → c ∈ 𝒰 → IsUsed (n • h + c.u.g)

structure Partial where
  app (c : G) : M.obj c ⟶ M'.obj c
  comm {a b : G} : IsUsed h 𝒰 K a → IsUsed h 𝒰 K b → ∀ x, app a ≫ M'.act a b x = M.act a b x ≫ app b
  near : ∀ n ∈ Icc 1 K, isoError (app (n • h)) ≤ e

structure Presents [NeZero r] where
  {T T₀ : Spaces R}
  i : T₀ ⟶ T
  β : T ⟶ X.obj
  f (n : ℕ) : X.obj ⟶ M.obj (n • h)
  v (n : ℕ) : T ⟶ M'.obj (n • h)
  mem : r + 1 ∈ Icc 1 K ∧ (numbers r).b ∈ Icc 1 K
  row : X.e .row ≫ f (numbers r).b = f _
  sec (x : B) : X.e (.sec x) ≫ f (numbers r).b = f (r + 1) ≫ M.act _ _ x
  frac {q : Frac A} {n} : q.1 ∈ 𝒰 → n ∈ Icc 1 K → X.e (.frac q) ≫ f n ≫ M.act _ (n • h + q.1.u.g) q.1.u.x = f n ≫ M.act _ _ (q.1.s q.2).x
  secs (x : B) : ∃ g, g ≫ β = β ≫ X.e (.sec x) ∧ g ≫ v (numbers r).b = v (r + 1) ≫ M'.act _ _ x
  fracs {q : Frac A} : q.1 ∈ 𝒰 → ∃ (T' : _) (t g : T' ⟶ T), Epi t ∧ g ≫ β = t ≫ β ≫ X.e (.frac q) ∧
    g ≫ v (r + 1) ≫ M'.act _ ((r + 1) • h + q.1.u.g) q.1.u.x = t ≫ v (r + 1) ≫ M'.act _ _ (q.1.s q.2).x
  acts {m n : ℕ} : m ∈ Icc 1 K → n ∈ Icc 1 K → ∀ x, ∃ g, g ≫ β ≫ f n = β ≫ f m ≫ M.act _ _ x ∧ g ≫ v n = v m ≫ M'.act _ _ x
  rel : i ≫ v (numbers r).b = 0 ∧ (i ≫ β) ≫ π.f = 0 ∧ len X.obj = rank (i ≫ β) + rank π.f
  zero : (β ≫ π.f) ≫ π'.f = 0
  fills : len N.obj ≤ rank (β ≫ π.f) + rank π'.f + e
  onto : ∀ n ∈ Icc 1 K, len (M'.obj (n • h)) ≤ rank (v n) + e
  sound : ∀ n ∈ Icc 1 K, beyond (β ≫ f n) (v n) ≤ e
  complete : beyond (v (numbers r).b) (β ≫ X.e .row ≫ π.f) ≤ e

variable {h 𝒰 K e π π' M M'} {Z M₁ M₂ : GrMod 𝒜 (Spaces R)} {η : ℝ}

open Classical in
def Partial.ofSpan (u : Z ⟶ M) (v : Z ⟶ M') (iso : ∀ ⦃c⦄, IsUsed h 𝒰 K c → IsIso (u.app c)) (near : ∀ n ∈ Icc 1 K, isoError (v.app (n • h)) ≤ e) : Partial h 𝒰 K e M M' where
  app c := if _ : IsIso (u.app c) then inv (u.app c) ≫ v.app c else 0
  comm {a b} x y s := by have := iso x; have := iso y; rw [← cancel_epi (u.app a)]; simp [iso x, iso y, ← u.comm_assoc, v.comm]
  near n m := by have := iso (.row m); simpa [this, isoError_eq, len_congr (asIso (u.app (n • h)))] using near n m

theorem isoError_parts {U V : Spaces R} {f : U ⟶ V} (l : isoError f ≤ e) : len U - rank f ≤ e ∧ len V - rank f ≤ e ∧ 0 ≤ e := by
  rw [isoError_eq] at l; refine ⟨?_, ?_, ?_⟩ <;> linarith [rank_le_src f, rank_le_tgt f]

namespace Presents
variable [NeZero r] (P : Presents h 𝒰 K e π π' M M')

def push (p : Partial h 𝒰 K η M M₁) (q : Partial h 𝒰 K η M' M₂) : Presents h 𝒰 K (e + η) π π' M₁ M₂ := { P with
  f n := P.f n ≫ p.app _
  v n := P.v n ≫ q.app _
  row := (reassoc_of% P.row) _
  sec x := by rw [reassoc_of% P.sec, Category.assoc, p.comm (.row P.mem.1) (.row P.mem.2)]
  frac m k := by simp only [Category.assoc, p.comm (.row k) (.chart k m), reassoc_of% P.frac m k]
  secs x := (P.secs x).imp fun g => .imp_right fun k => by rw [reassoc_of% k, Category.assoc, q.comm (.row P.mem.1) (.row P.mem.2)]
  fracs m := let ⟨_, t, g, a, b, k⟩ := P.fracs m; ⟨_, t, g, a, b, by simp only [Category.assoc, q.comm (.row P.mem.1) (.chart P.mem.1 m), reassoc_of% k]⟩
  acts a b x := (P.acts a b x).imp fun g k => by
    simp only [Category.assoc, p.comm (.row a) (.row b), q.comm (.row a) (.row b), reassoc_of% k.1, reassoc_of% k.2, and_self]
  rel := ⟨by rw [← Category.assoc, P.rel.1, zero_comp], P.rel.2⟩
  fills := by linarith [P.fills, (isoError_parts (p.near _ P.mem.1)).2.2]
  onto n m := by linarith [P.onto n m, (isoError_parts (q.near n m)).2.1, rank_sylvester (P.v n) (q.app _)]
  sound n m := by grw [beyond_comp, ← Category.assoc, comp_beyond, P.sound n m, (isoError_parts (p.near n m)).1]
  complete := by grw [comp_beyond, P.complete, (isoError_parts (q.near _ P.mem.2)).1] }

theorem _root_.FormsAsCovers.Summit.Far.Subquotient₃.beyond_map (J : Spaces R ⥤ Spaces R') [J.Additive] [PreservesFiniteLimits J] (same : ∀ {U V} (f : U ⟶ V), rank (J.map f) = rank f)
    {T U V} (f : T ⟶ U) (g : T ⟶ V) : beyond (J.map f) (J.map g) = beyond f g := by
  rw [beyond, beyond, ← same, ← rank_epi_comp (kernelComparison f J), kernelComparison_comp_ι_assoc, J.map_comp]

def map (J : Spaces R ⥤ Spaces R') [J.Additive] [PreservesFiniteLimits J] [J.PreservesEpimorphisms] (same : ∀ {U V} (f : U ⟶ V), rank (J.map f) = rank f) (a b) :
    Presents h 𝒰 K e (X := ⟨J.obj X.obj, (J.map <| X.e ·)⟩) (N := ⟨J.obj N.obj, (J.map <| N.e ·)⟩) (N' := ⟨J.obj N'.obj, (J.map <| N'.e ·)⟩)
      ⟨J.map π.f, a⟩ ⟨J.map π'.f, b⟩ (M.map J) (M'.map J) := by
  have size V : len (J.obj V) = len V := by simpa using same (𝟙 V)
  have act (M : GrMod 𝒜 (Spaces R)) a b x : (M.map J).act a b x = J.map (M.act a b x) := rfl
  refine ⟨J.map P.i, J.map P.β, (J.map <| P.f ·), (J.map <| P.v ·), P.mem, ?_, fun x => ?_, fun m k => ?_, fun x => (P.secs x).imp' J.map fun g k => ?_,
    fun m => (P.fracs m).elim fun _ ⟨t, g, _, k⟩ => ⟨_, J.map t, J.map g, inferInstance, ?_⟩, fun a b x => (P.acts a b x).imp' J.map fun g k => ?_,
    ?_, ?_, ?_, fun n m => (size _).trans_le ?_, fun n m => ?_, ?_⟩ <;> simp only [act, ← J.map_comp, same, size, beyond_map J same]
  exacts [congrArg _ P.row, congrArg _ (P.sec x), congrArg _ (P.frac m k), k.imp (congrArg _) (congrArg _), k.imp (congrArg _) (congrArg _), k.imp (congrArg _) (congrArg _),
    ⟨P.rel.1 ▸ J.map_zero .., P.rel.2.1 ▸ J.map_zero .., P.rel.2.2⟩, P.zero ▸ J.map_zero .., P.fills, P.onto n m, P.sound n m, P.complete]

end Presents
end FormsAsCovers.Summit.Far.Subquotient₃
