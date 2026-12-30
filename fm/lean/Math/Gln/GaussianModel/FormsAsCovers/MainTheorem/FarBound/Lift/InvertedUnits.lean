import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.Defs
import Gln.GaussianModel.AllRanks.Complexes.Devissage

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology GenericFibreTheory.Rational Robustness.Ranks Real
open FormsAsCovers.Shear (tw sec natural_sec)
open Language.Thick (coh)
open Grand.GradedComplexes (Kills kills_id kills_mul kills_twist nil_iff)
open scoped Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {A : Rich 𝔸} {𝒰 𝒱 : Set (Chart A)} {X Y Z : 𝔸.Mod R} {y : Axes.Form 𝒜} {a b g : G}

theorem rows_ext {V} {u v : V ⟶ (coh 0 (X ⊞ Y)).obj a} (l : u ≫ (cohMap biprod.fst).app a = v ≫ (cohMap biprod.fst).app a)
    (k : u ≫ (cohMap biprod.snd).app a = v ≫ (cohMap biprod.snd).app a) : u = v := by
  simpa using show u ≫ (cohMap (𝟙 _)).app a = v ≫ (cohMap (𝟙 _)).app a by rw [← biprod.total]; simp [-biprod.total, reassoc_of% l, reassoc_of% k]

theorem kills_iff {f : X ⟶ Y} : Kills y f.hom ↔ f ≫ sec y.cen y.g Y = 0 := (isFin _).ι.map_eq_zero_iff (f := f ≫ sec y.cen y.g Y)

theorem nil_iff_sec : Nil y X.obj ↔ ∃ n : ℕ, sec (y ^ n).cen (y ^ n).g X = 0 :=
  nil_iff.trans <| exists_congr fun _ => (kills_iff (f := 𝟙 X)).trans (by rw [Category.id_comp])

theorem Chart.isIso (c : Chart A) (h : ∀ k, ∃ e, e ≫ sec c.u.cen c.u.g X = sec (c.s k).cen c.u.g X) : IsIso (sec c.u.cen c.u.g X) := by
  obtain ⟨C, p, d, t⟩ := Pretriangulated.distinguished_cocone_triangle (sec c.u.cen c.u.g X)
  refine (IsTri.isIso_left ⟨d, t⟩).2 (FinPart.isZero_iff.2 (Large.isZero_of_nil c.noZero ?_))
  rintro _ ⟨k, rfl⟩
  obtain ⟨e, h⟩ := h k
  obtain ⟨w, hw⟩ := ((isTri_of_mem (Pretriangulated.rot_of_distTriang _ t)).map (tw 𝔸 R c.u.g)).lift (sec (c.s k).cen c.u.g C) <| by
    obtain ⟨_, s⟩ := (Shear.isCentral_sec R (c.s k).cen c.u.g).shift X
    have z : d ≫ (sec c.u.cen c.u.g X)⟦(1 : ℤ)⟧' = 0 := Pretriangulated.comp_distTriang_mor_zero₃₁ _ t
    refine (natural_sec _ _ d).symm.trans ?_
    rw [← s, ← h, natural_sec _ _ e, Functor.map_comp, Category.assoc, reassoc_of% z, zero_comp]
  have z : Kills (c.s k) p.hom := by
    rw [kills_iff, c.deg, natural_sec _ _ p, ← (Shear.isCentral_sec R _ _).map, ← Functor.map_comp, ← h, Category.assoc, IsTri.zero ⟨d, t⟩]; simp
  refine ⟨c.s k, rfl, nil_iff.2 ⟨2, ?_⟩⟩
  rw [sq, kills_mul, Category.id_comp, c.deg]
  change Kills _ (sec (c.s k).cen c.u.g C).hom
  rw [← hw]; exact (kills_twist.2 z).left w.hom

open Classical in
def frac (f : Frac A) (X : 𝔸.Mod R) : X ⟶ X := if _ : IsIso (sec f.1.u.cen f.1.u.g X) then sec (f.1.s f.2).cen _ X ≫ inv (sec f.1.u.cen f.1.u.g X) else 0

def fracs (l : List (Frac A)) (X : 𝔸.Mod R) : X ⟶ X := l.foldr (frac · X ≫ ·) (𝟙 X)

def arrowOp (a b : G) (X : 𝔸.Mod R) (i : B × List (Frac A)) : (coh 0 X).obj a ⟶ (coh 0 X).obj b := (cohMap (fracs i.2 X)).app a ≫ (coh 0 X).act a b i.1

theorem arrowOp_cons (x f l) : arrowOp (A := A) a b X (x, f :: l) = (cohMap (frac f X)).app a ≫ arrowOp a b X (x, l) := by simp [arrowOp, fracs]

theorem nef_of_mem (m : y ∈ Submonoid.closure (Chart.u '' 𝒰)) : y.g ∈ A.nef :=
  Submonoid.closure_induction (by rintro _ ⟨c, -, rfl⟩; exact c.nef) (zero_mem _) (fun _ _ _ _ => add_mem) m

namespace Inv

theorem mono (x : Inv 𝒰 X) (l : 𝒱 ⊆ 𝒰) : Inv 𝒱 X := fun c m => x c (l m)

theorem of_le (x : Inv 𝒰 X) (y : Inv 𝒰 Y) (l : ∀ μ : 𝔸.Mod R → ℝ, IsSize μ → μ Z ≤ μ X + μ Y) : Inv 𝒰 Z := fun c m =>
  isIso_sec.2 fun a => (l _ (isSize_lossAt ..)).trans (add_nonpos (isIso_sec.1 (x c m) a) (isIso_sec.1 (y c m) a))

theorem isIso (x : Inv 𝒰 X) (m : y ∈ Submonoid.closure (Chart.u '' 𝒰)) : IsIso (sec y.cen y.g X) := by
  induction m using Submonoid.closure_induction with
  | mem _ m => obtain ⟨c, m, rfl⟩ := m; exact x c m
  | one => exact isIso_sec.2 fun a => hasSum_le (fun j => by change isoError (GrMod.act _ a (a + 0) 1) ≤ 0; rw [add_zero]; simp) (hasSum_lossAt ..) hasSum_zero
  | mul y z _ _ a b =>
    refine isIso_sec.2 fun c => (lossAt_mul (b := c + z.g) (s := z.x) (by simpa using z.mem) _ y.x).trans (add_nonpos (isIso_sec.1 b c) ?_)
    rw [Grand.GradedComplexes.mul_g, add_comm y.g, ← add_assoc]; exact isIso_sec.1 a _

variable {f : Frac A}

@[reassoc] theorem frac_sec (x : Inv 𝒰 X) (m : f.1 ∈ 𝒰) : frac f X ≫ sec f.1.u.cen f.1.u.g X = sec (f.1.s f.2).cen _ X := by
  have := x _ m
  simp [frac, this]

theorem frac_act (x : Inv 𝒰 X) (m : f.1 ∈ 𝒰) (a) :
    (cohMap (frac f X)).app a ≫ (coh 0 X).act a (a + f.1.u.g) f.1.u.x = (coh 0 X).act _ _ (f.1.s f.2).x := by
  obtain ⟨i, e⟩ := exists_twist X (a := a) (g := f.1.u.g) rfl
  rw [← e f.1.u.cen, ← e (f.1.s f.2).cen, ← x.frac_sec m]; simp

theorem natural (x : Inv 𝒰 X) (y : Inv 𝒰 Y) (p : X ⟶ Y) (m : f.1 ∈ 𝒰) : p ≫ frac f Y = frac f X ≫ p := by
  have := y _ m
  rw [← cancel_mono (sec f.1.u.cen f.1.u.g Y), Category.assoc, y.frac_sec m, Category.assoc, natural_sec _ _ p, natural_sec _ _ p, x.frac_sec_assoc m]

theorem naturals (x : Inv 𝒰 X) (y : Inv 𝒰 Y) (p : X ⟶ Y) {l : List (Frac A)} (m : ∀ f ∈ l, f.1 ∈ 𝒰) : p ≫ fracs l Y = fracs l X ≫ p := by
  induction l with
  | nil => simp [fracs]
  | cons f l ih =>
    rw [List.forall_mem_cons] at m
    change p ≫ frac f Y ≫ fracs l Y = (frac f X ≫ fracs l X) ≫ p
    rw [reassoc_of% x.natural y p m.1, ih m.2, Category.assoc]

theorem _root_.FormsAsCovers.Summit.Far.Lift.exists_arrows (𝒰 : Set (Chart A)) (a b : G)
    (skoda : ∀ c ∈ 𝒰, ∀ g ∈ A.nef, ∀ x ∈ 𝒜 (b - a + (c.u.g + g)), ∃ w : _ → B, (∀ k, w k ∈ 𝒜 (b - a + g)) ∧ ∑ k, (c.s k).x * w k = x)
    (m : y ∈ Submonoid.closure (Chart.u '' 𝒰)) : ∃ n, ∀ x ∈ 𝒜 (b - a + y.g), ∃ (ι : Type) (_ : Fintype ι) (i : ι → Arrows 𝒰),
      (∀ k, (i k).1.2.length ≤ n) ∧ ∀ (R : Type) [Ring R] [BigLength R] (X : 𝔸.Mod R), Inv 𝒰 X →
        (coh 0 X).act a (b + y.g) x = (∑ k, arrowOp a b X (i k).1) ≫ (coh 0 X).act _ _ y.x := by
  induction m using Submonoid.closure_induction_left with
  | one =>
    refine ⟨0, fun x _ => ⟨Unit, inferInstance, fun _ => ⟨(x, []), nofun⟩, fun _ => le_rfl, fun R _ _ X _ => ?_⟩⟩
    change GrMod.act _ a (b + 0) x = _ ≫ GrMod.act _ b (b + 0) 1
    rw [add_zero]; simp [arrowOp, fracs]
  | mul_left _ u y k ih =>
    obtain ⟨⟨c, m, rfl⟩, n, ih⟩ := And.intro u ih
    refine ⟨n + 1, fun x deg => ?_⟩
    obtain ⟨w, mem, rfl⟩ := skoda c m _ (nef_of_mem k) x deg
    choose ι _ i le e using fun k => ih _ (mem k)
    refine ⟨Σ k, ι k, inferInstance, fun k => ⟨((i k.1 k.2).1.1, ⟨c, k.1⟩ :: (i k.1 k.2).1.2), List.forall_mem_cons.2 ⟨m, (i ..).2⟩⟩,
      fun _ => Nat.succ_le_succ (le ..), fun R _ _ X inv => ?_⟩
    rw [map_sum, Fintype.sum_sigma, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [arrowOp_cons, ← Preadditive.comp_sum, Category.assoc, Grand.GradedComplexes.mul_x]
    rw [(c.s k).central, ← GrMod.act_comp _ (b := a + c.u.g) (by simpa [c.deg] using (c.s k).mem), ← inv.frac_act (f := ⟨c, k⟩) m, Category.assoc,
      GrMod.act_comp _ (by simpa using c.u.mem), ← c.u.central, ← GrMod.act_comp _ (b := b + y.g) (add_sub_right_comm b .. ▸ mem k), e k R X inv,
      Category.assoc, GrMod.act_comp _ (by simpa using y.mem)]

end Inv
end FormsAsCovers.Summit.Far.Lift
