import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.RegularityBound

noncomputable section
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport GenericFibreTheory.Rational
open scoped Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] (A : Rich 𝔸)

structure Bridge where
  h : G
  charts : Set (Chart A)
  y : Axes.Form 𝒜
  far : Support A
  mem : y ∈ Submonoid.closure (Chart.u '' charts)
  eq : far.h = h + y.g
  none : far.charts = ∅
  small : ∀ c ∈ charts, Dom A ((huge r)⁻¹ • h) c.u.g
  few : ∀ c ∈ charts, c.n ≤ huge r

variable {A}

structure Tied (𝒰 : Set (Chart A)) (n : ℕ) {C : Type*} [Category C] [Abelian C] [SemiLength C] {T X X' : C} (ω : Sym A → (X ⟶ X)) (ω' : Sym A → (X' ⟶ X'))
    (p : T ⟶ X) (p' : T ⟶ X') (γ : ℝ) : Prop where
  left : isoError p ≤ γ
  right : isoError p' ≤ γ
  row : imageInvarianceDefectLeak p p' (ω .row) (ω' .row) ≤ γ
  arrows {ι : Type} [Fintype ι] (i : ι → Arrows 𝒰) : (∀ k, (i k).1.2.length ≤ n) → imageInvarianceDefectLeak p p' (∑ k, wordOp ω (i k).1) (∑ k, wordOp ω' (i k).1) ≤ γ

namespace Bridge

def of {h} (ample : IsAmple A h) (moves : Rate.Moves 𝒜 .univ) {𝒰 : Set (Chart A)} (small : ∀ c ∈ 𝒰, Dom A ((huge r)⁻¹ • h) c.u.g) (few : ∀ c ∈ 𝒰, c.n ≤ huge r)
    {y} (mem : y ∈ Submonoid.closure (Chart.u '' 𝒰)) (kill : Set (Axes.Form 𝒜)) (dom : ∀ e ∈ kill, Dom A y.g e.g) : Bridge A :=
  have nef := nef_of_mem mem
  have p := huge_pos (r := r)
  { h, small, few, mem := pow_mem mem ⌈huge r⌉₊, charts := 𝒰, y := _, eq := rfl, none := rfl
    far := ⟨h + ⌈huge r⌉₊ • y.g, ∅, ∅, kill, ∅, ample.imp fun _ => .imp_right fun m => add_sub_right_comm h .. ▸ add_mem m (nsmul_mem nef _), moves,
      fun e m => ((Dom.zero (A.nef.smul_mem (inv_pos.2 p).le ample.nef)).add ((dom e (by simpa using m)).congr (a := (1 : ℝ) • y.g) (b := e.g) |>.of_le nef
        ((one_le_inv_mul₀ p).2 (Nat.le_ceil _)))).congr, nofun⟩ }

variable (β : Bridge A)

structure ApproximatingLocalClass (T : 𝔸.Mod R → ℝ) (w : ℝ) where
  D : Support A
  t : 𝔸.Mod R → ℝ
  eq : D.h = β.h
  test : D.IsTest t
  close {Y : 𝔸.Mod R} : D.Has Y → Inv β.charts Y → β.far.Has Y → |t Y - T Y| ≤ w * size D.h Y

abbrev joint (D : Support A) (eq : D.h = β.h) : Support A := { D with
  charts := D.charts ∪ β.charts
  small := by
    rintro _ (⟨c, m | m, rfl⟩ | m)
    exacts [D.small _ (.inl ⟨c, m, rfl⟩), eq ▸ β.small c m, D.small _ (.inr m)]
  concave := fun y m => (D.concave y m).imp fun _ => .imp_left (Submonoid.closure_mono (Set.image_mono Set.subset_union_left) ·) }

def ApproximatingLocalClass.Holds {β : Bridge A} {T : 𝔸.Mod R → ℝ} {w : ℝ} (b : β.ApproximatingLocalClass T w) {X : Spaces R} (ω : Sym A → (X ⟶ X)) (γ : ℝ) : Prop :=
  ∃ F, Nonempty ((β.joint b.D b.eq).Near ω F γ) ∧ β.far.Has F ∧ w * size b.D.h F ≤ γ

end Bridge
end FormsAsCovers.Summit.Far.Lift
