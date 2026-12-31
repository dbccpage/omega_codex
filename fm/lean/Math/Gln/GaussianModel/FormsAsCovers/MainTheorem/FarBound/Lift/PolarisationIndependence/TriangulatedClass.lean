import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.AbstractRankLimit
import Gln.GaussianModel.Ramanujan.Descent.Cone

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Lift.Same
open CategoryTheory Limits RamanujanBound FormsAsCovers.Hall.Angles.Regular FormsAsCovers.Hall.Angles.Ordinary

variable {r : ℕ} {s : Setting r} {𝒮 : Stock}

structure Part (s : Setting r) where
  P : ObjectProperty s.D
  [tri : P.IsTriangulated]
  [replete : P.IsClosedUnderIsomorphisms]
  koszul : HasKoszul s
  twist (a : ℚ) {X : s.D} : P X → P ((s.T a).obj X)

attribute [instance] Part.tri Part.replete

namespace Part
variable (p : Part s)

abbrev T (a : ℚ) : p.P.FullSubcategory ⥤ p.P.FullSubcategory := p.P.lift (p.P.ι ⋙ s.T a) fun X => p.twist a X.2

def add (a b c : ℚ) (e : a + b = c) : p.T a ⋙ p.T b ≅ p.T c :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ ((s.add a b c e).app X.obj)) fun f => ObjectProperty.hom_ext _ ((s.add a b c e).hom.naturality f.hom)

def zero : p.T 0 ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (s.zero.app X.obj)) fun f => ObjectProperty.hom_ext _ (s.zero.hom.naturality f.hom)

theorem induction {a : ℚ} (pos : 0 < a) (Q : ℕ → p.P.FullSubcategory → Prop) (zero : ∀ X, IsZero X → Q 0 X)
    (step : ∀ n X C, IsExt X ((p.T a).obj X) C → Q n C → Q (n + 1) X) (X) : Q (r + 1) X :=
  p.koszul a pos (fun n X => ∀ m, Q n ⟨X, m⟩) (fun _ z _ => zero _ (IsZero.of_full_of_faithful_of_isZero p.P.ι _ z))
    (fun n X C t k m => step n ⟨X, m⟩ ⟨C, let ⟨_, _, _, t⟩ := t; p.P.ext_of_isTriangulatedClosed₃ _ t m (p.twist a m)⟩ ((isExt_map_iff p.P.ι).1 t) (k _)) _ X.2

theorem iterate_difference_eq_zero₂ (a : ℚ) {t : p.P.FullSubcategory → ℝ} (add : TriAdditive t) : (fun t X => t ((p.T a).obj X) - t X)^[r + 1] t = 0 := by
  have h (a n) : TriAdditive ((fun t X => t ((p.T a).obj X) - t X)^[n] t) := Function.Iterate.rec TriAdditive add (fun _ h => (h.comp _).sub h) n
  have up {a} (pos : 0 < a) := p.induction pos (fun n X => (fun t X => t ((p.T a).obj X) - t X)^[n] t X = 0) (fun _ => add.zero) fun n X C e k => by
    rw [Function.iterate_succ_apply', h a n e, k]; ring
  obtain n | rfl | pos := lt_trichotomy a 0
  · have key (k : ℕ) (X) : (fun t X => t ((p.T a).obj X) - t X)^[k] t X = (-1) ^ k * (fun t X => t ((p.T (-a)).obj X) - t X)^[k] t ((p.T (k * a)).obj X) := by
      induction k generalizing X with
      | zero => rw [Nat.cast_zero, zero_mul, pow_zero, one_mul]; exact (add.iso (p.zero.app X)).symm
      | succ k ih =>
        have u := (h (-a) k).iso ((p.add a (k * a) ((k + 1 : ℕ) * a) (by push_cast; ring)).app X)
        have v := (h (-a) k).iso ((p.add ((k + 1 : ℕ) * a) (-a) (k * a) (by push_cast; ring)).app X)
        rw [Functor.comp_obj] at u v
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ih, u, v]; ring
    exact funext fun X => by rw [key, up (neg_pos.2 n), mul_zero]; rfl
  · rw [Function.iterate_succ_apply, show (fun X => t ((p.T 0).obj X) - t X) = 0 from funext fun X => sub_eq_zero.2 (add.iso (p.zero.app X))]
    exact Function.iterate_fixed (funext fun _ => sub_self _) r
  · exact funext (up pos)

abbrev setting : Setting r where
  D := p.P.FullSubcategory
  T := p.T
  add := p.add
  zero := p.zero
  span a a0 δ δ0 := by
    obtain ⟨k, x, h⟩ := s.span a a0 δ δ0
    exact ⟨k, fun i => ⟨fun X => ObjectProperty.homMk ((x i).app X.obj), fun _ _ f => ObjectProperty.hom_ext _ ((x i).naturality f.hom)⟩,
      fun X Q q z far => ObjectProperty.hom_ext _ (h q.hom (fun i => congrArg (·.hom) (z i))
        fun b m j l => ((Perp.map_iff p.P.ι).2 (far b m j l)).of_iso ((p.P.ι.commShiftIso j).app _) (.refl _))⟩
  dies := p.iterate_difference_eq_zero₂
  χ X := s.χ X.obj
  additive := s.additive.comp p.P.ι
  χ_twist a X := s.χ_twist a X.obj

theorem hasKoszul : HasKoszul p.setting := fun _ => p.induction

theorem isLength {H : s.D → ℝ} (h : IsLength H) : IsLength (s := p.setting) fun X => H X.obj :=
  ⟨fun _ => h.nonneg _, fun z => h.zero (p.P.ι.map_isZero z), fun t => h.le (t.map p.P.ι), fun {A _ B} t => (h.ge (t.map p.P.ι)).trans_eq
    (congrArg₂ (_ + · + ·) (h.iso ((p.P.ι.commShiftIso (1 : ℤ)).app A)).symm (h.iso ((p.P.ι.commShiftIso (-1 : ℤ)).app B)).symm)⟩

variable (α : Hall.Angles.Ordinary.Action 𝒮 s) (keeps : ∀ A X, p.P X → p.P ((α.Φ.obj A).obj X))

def Φ : 𝒮.𝒞 ⥤ p.P.FullSubcategory ⥤ p.P.FullSubcategory where
  obj A := p.P.lift (p.P.ι ⋙ α.Φ.obj A) fun X => keeps A _ X.2
  map x := ⟨fun X => ObjectProperty.homMk ((α.Φ.map x).app X.obj), fun _ _ f => ObjectProperty.hom_ext _ ((α.Φ.map x).naturality f.hom)⟩
  map_id A := NatTrans.ext (funext fun X => ObjectProperty.hom_ext _ ((α.on X.obj).map_id A))
  map_comp x y := NatTrans.ext (funext fun X => ObjectProperty.hom_ext _ ((α.on X.obj).map_comp x y))

def action : Hall.Angles.Ordinary.Action 𝒮 p.setting where
  Φ := p.Φ α keeps
  additive := ⟨NatTrans.ext (funext fun X => ObjectProperty.hom_ext _ (α.on X.obj).map_add)⟩
  iso a := NatIso.ofComponents (fun X => ObjectProperty.isoMk _ ((α.iso a).app X.obj)) fun f => ObjectProperty.hom_ext _ ((α.iso a).hom.naturality f.hom)
  span a a0 δ δ0 X Q q z far := ObjectProperty.hom_ext _ (α.span a a0 δ δ0 q.hom (fun i => congrArg (·.hom) (z i))
    fun b m j l => ((Perp.map_iff p.P.ι).2 (far b m j l)).of_iso ((p.P.ι.commShiftIso j).app _) (.refl _))
  zero A _ z := IsZero.of_full_of_faithful_of_isZero p.P.ι _ (α.zero A (p.P.ι.map_isZero z))
  nine x X Y Z t :=
    have e (X : p.P.FullSubcategory) := ((IsTri.cone (((p.Φ α keeps).map x).app X)).choose_spec.choose_spec.map p.P.ι).coneIso
    (isExt_map_iff p.P.ι).1 ((α.nine x (t.map p.P.ι)).of_iso (e X) (e Y) (e Z))

end Part
end FormsAsCovers.Summit.Far.Lift.Same
