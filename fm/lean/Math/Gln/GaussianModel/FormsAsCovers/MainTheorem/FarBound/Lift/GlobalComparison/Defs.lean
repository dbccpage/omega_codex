import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.FlatPolarisations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LiftLength

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Wider
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Robustness.Ranks
open FormsAsCovers.Shear (tw sec twAdd)
open Language.Thick (coh)
open Transport.Frame (irreg)
open scoped Grand.GradedComplexes

section
variable {I J : Type} (ι : I → J) (C : Type*) [Category C]

abbrev reads : Ops J C ⥤ Ops I C where
  obj X := ⟨X.obj, fun a => X.e (ι a)⟩
  map f := ⟨f.f, fun a => f.comm (ι a)⟩

variable [Abelian C]

instance : (reads ι C).Additive where

instance : PreservesFiniteColimits (reads ι C) :=
  have : PreservesFiniteColimits (reads ι C ⋙ Ops.forget I C) := inferInstanceAs (PreservesFiniteColimits (Ops.forget J C))
  preservesFiniteColimits_of_reflects_of_preserves _ (Ops.forget I C)

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {A : Rich 𝔸} {F Y Z : 𝔸.Mod R} {e : ℝ}

def Flattens (𝒰 : Set (Chart A)) (y : Axes.Form 𝒜) : Prop :=
  ∃ u ∈ Submonoid.closure (Chart.u '' 𝒰), y ∣ u ∧ ∀ n > (0 : ℕ), ∃ p : Axes.Form 𝒜, p ∣ u ∧ p.g = (n : ℝ)⁻¹ • y.g

theorem divides_of {p u : Axes.Form 𝒜} : p ∣ u → Same.Divides 𝒜 u.g u.cen p.cen p.g := by
  rintro ⟨q, rfl⟩; exact ⟨q.cen, p.mem, by simpa using! q.mem, rfl⟩

variable (A) in
structure Bridge where
  far : Support A

abbrev more (D : Support A) {𝒰} (sub : D.charts ⊆ 𝒰) (small : ∀ c ∈ 𝒰, Dom A ((huge r)⁻¹ • D.h) c.u.g) : Support A := { D with
  charts := 𝒰
  small := by rintro _ (⟨c, m, rfl⟩ | m); exacts [small c m, D.small _ (.inr m)]
  concave := fun y m => (D.concave y m).imp fun _ => .imp_left (Submonoid.closure_mono (Set.image_mono sub) ·) }

namespace Bridge
variable (β : Bridge A)

structure LocalClassWithCharts where
  D : Support A
  y : Axes.Form 𝒜
  eq : β.far.h = D.h + y.g
  (charts own : Set (Chart A))
  sub : D.charts ⊆ charts
  sub' : β.far.charts ⊆ own
  small : ∀ c ∈ charts, Dom A ((huge r)⁻¹ • D.h) c.u.g
  small' : ∀ c ∈ charts ∪ own, Dom A ((huge r)⁻¹ • β.far.h) c.u.g
  flat : Flattens charts y ∨ y ∈ Submonoid.closure (Chart.u '' charts)

structure ApproximatingChartedClass (T : 𝔸.Mod R → ℝ) (w : ℝ) extends β.LocalClassWithCharts where
  t : 𝔸.Mod R → ℝ
  test : D.IsTest t
  inv_own_of_inv_charts {Y : 𝔸.Mod R} : Inv charts Y → Inv own Y
  inv_charts {Y : 𝔸.Mod R} : Inv own Y → β.far.Has Y → Inv charts Y
  close {Y : 𝔸.Mod R} : D.Has Y → Inv charts Y → β.far.Has Y → |t Y - T Y| ≤ w * size D.h Y

variable {β}

def LocalClassWithCharts.cross (s : β.LocalClassWithCharts) (n : ℕ) (Y : 𝔸.Mod R) : (coh 0 Y).obj (n • s.D.h) ⟶ (coh 0 Y).obj (n • β.far.h) := (coh 0 Y).act _ _ (s.y ^ n).x

@[reassoc] theorem cross_comm (s : β.LocalClassWithCharts) (n) (f : Y ⟶ Z) : s.cross n Y ≫ (cohMap f).app _ = (cohMap f).app _ ≫ s.cross n Z := (cohMap f).comm ..

variable {s : β.LocalClassWithCharts} (inv : Inv s.charts Y)
include inv

theorem isIso_pow (n : ℕ) : IsIso (sec (s.y ^ n).cen (s.y ^ n).g Y) :=
  s.flat.elim (fun ⟨_, m, d, _⟩ => isIso_sec.2 ((divides_of (pow_dvd_pow_of_dvd d n)).inverts (isIso_sec.1 (inv.isIso (pow_mem m n))))) fun m => inv.isIso (pow_mem m n)

theorem isIso_cross (n) : IsIso (s.cross n Y) := by
  have := isIso_pow inv n
  rw [LocalClassWithCharts.cross, s.eq, smul_add]; exact isIso_act (y := (s.y ^ n).cen) (g := (s.y ^ n).g) ..

theorem homologyLength_nsmul_far_eq (n : ℕ) (j) : Y.obj.hl (n • β.far.h) j = Y.obj.hl (n • s.D.h) j := by
  have := isIso_pow inv n
  rw [s.eq, smul_add, cohomologyLength_eq, cohomologyLength_eq]; exact congrArg _ (len_congr (@asIso _ _ _ _ _ (isIso_act (X := Y) (y := (s.y ^ n).cen) (g := (s.y ^ n).g) _ j))).symm

theorem charge_far : charge β.far.h Y = charge s.D.h Y := by simp only [charge, chi, ← add_smul, homologyLength_nsmul_far_eq inv]

theorem size_far : size β.far.h Y = size s.D.h Y := Finset.sum_congr rfl fun n _ => tsum_congr fun j => by
  simpa [cohomologyLength_eq, len_nonneg] using congrArg ENNReal.toReal (homologyLength_nsmul_far_eq inv n j)

theorem irreg_far (n : ℕ) : irreg Y (n • β.far.h) = irreg Y (n • s.D.h) := by simp only [irreg_eq, side, homologyLength_nsmul_far_eq inv]

theorem angles [Algebra ℚ R] (θ) : ((β.far.σ R).below θ Y ↔ (s.D.σ R).below θ Y) ∧ ((β.far.σ R).above θ Y ↔ (s.D.σ R).above θ Y) := by
  have := isIso_pow inv (numbers r).o
  have i : (tw 𝔸 R ((numbers r).o • s.D.h)).obj Y ≅ (tw 𝔸 R ((numbers r).o • β.far.h)).obj Y :=
    Functor.mapIso _ (asIso (sec (s.y ^ (numbers r).o).cen (s.y ^ (numbers r).o).g Y)) ≪≫ twAdd (by simp [s.eq, add_comm]) Y
  suffices k : _ ∧ _ from ⟨(below_congr i.symm).trans k.1, (above_congr i.symm).trans k.2⟩
  have iso {u} (m) := isIso_sec.2 (Same.inverts_tw ((numbers r).o • s.D.h) (isIso_sec.1 (inv.isIso (y := u) m)))
  obtain ⟨u, m, -, roots⟩ | m := s.flat
  · have flat : Same.IsFlat 𝒜 u.g u.cen (β.far.h - s.D.h) := Same.isFlat_of fun n pos => let ⟨p, d, e⟩ := roots n pos
      ⟨p.cen, by rw [s.eq, add_sub_cancel_left, ← e]; exact divides_of d⟩
    exact flat.same s.D.ample β.far.ample (nef_of_mem m) (iso m) θ
  have k := ((numbers r).same { A, c := { R } }).2 (h := s.D.h) s.y.cen s.D.ample (nef_of_mem m) s.y.mem (iso m) θ
  rw [show s.D.h + s.y.g = β.far.h from s.eq.symm] at k; exact k

end Bridge
end FormsAsCovers.Summit.Far.Lift.Wider
