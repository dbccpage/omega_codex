import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.FreeGradedModules
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Pencil
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.RankInHeart
import Gln.GaussianModel.AllRanks.Complexes.RegularityCriteria

noncomputable section

namespace FormsAsCovers.Hall.Angles.Free

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large MvPolynomial

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : V → G}
  [GradedRing (Deg ω)] [Height ω] {r : ℕ} {𝔸 : Axes (Deg ω) r} {R : Type} [Ring R] [BigLength R] {a b d : G}

abbrev Val (R : Type) [Ring R] [BigLength R] := (BigLength.finite R).FullSubcategory

def Reg (ρ d : G) (Y : 𝔸.Large R) : Prop := ∀ b, ∀ j > (0 : ℤ), d ≤ b + ρ → d ≤ b + j • 𝔸.h → Y.hl b j = 0

variable (𝔸) in
class Cells where
  ρ : G
  ρ_nonneg : 0 ≤ ρ
  h_nonneg : 0 ≤ 𝔸.h
  good {R : Type} [Ring R] (W : ModuleCat.{0} R) {a b} : a ≤ b + ρ → 𝔸.Good ((Fr ω a).obj W) b
  generate {R : Type} [Ring R] [BigLength R] {Y : 𝔸.Large R} {d} : Reg ρ d Y → Y.hl d 0 = 0 → ∀ b ≥ d, Y.hl b 0 = 0
  spread {R : Type} [Ring R] [BigLength R] {Y : 𝔸.Large R} {d} :
    (∀ b, d ≤ b + ρ → b ≤ d → ∀ j > 0, Y.hl b j = 0) → ∀ b, d ≤ b + ρ → ∀ j > 0, Y.hl b j = 0

theorem elength_free_eq_card_mul (W : ModuleCat.{0} R) : elen (((Fr ω a).obj W).obj b) = Fintype.card (Mon ω a b) * elen W :=
  (objectLength_congr (partIso ω a b W)).trans (by simp)

theorem cohomologyLength_shift_obj (Y : 𝔸.Mod R) (n : ℤ) (a j) : (Y⟦n⟧).obj.hl a j = Y.obj.hl a (j + n) := by rw [cohomologyLength_congr₂ (FinPart.shiftIso Y n), cohomologyLength_shift₂]

variable [Cells 𝔸]

def Connective (d : G) (Y : 𝔸.Mod R) : Prop := ∀ b, d ≤ b + Cells.ρ 𝔸 → ∀ j > 0, Y.obj.hl b j = 0

variable (𝔸) in
theorem le_add_ρ (l : a ≤ b) : a ≤ b + Cells.ρ 𝔸 := le_add_of_le_of_nonneg l Cells.ρ_nonneg

theorem isFin_free (W : Val R) : isFin _ ((𝔸.of R).obj ((Fr ω a).obj W.obj)) :=
  Grand.GradedComplexes.fin_of_good (g := a) fun n => ⟨Cells.good _ (le_add_ρ 𝔸 (le_add_of_nonneg_right (nsmul_nonneg Cells.h_nonneg n))),
    by rw [elength_free_eq_card_mul]; exact ENNReal.mul_ne_top (by simp) W.2.ne⟩

variable (𝔸 R) in
def O (a : G) : Val R ⥤ 𝔸.Mod R := (isFin _).lift ((BigLength.finite R).ι ⋙ Fr ω a ⋙ 𝔸.of R) isFin_free

instance : (O 𝔸 R a).Additive := ⟨ObjectProperty.hom_ext _ ((BigLength.finite R).ι ⋙ Fr ω a ⋙ 𝔸.of R).map_add⟩

theorem cohomologyLength_O_eq_ite (W : Val R) (l : a ≤ b + Cells.ρ 𝔸) (j) :
    ((O 𝔸 R a).obj W).obj.hl b j = if j = 0 then Fintype.card (Mon ω a b) * elen W.obj else 0 := by
  rw [← elength_free_eq_card_mul]; exact cohomologyLength_of_good₂ (Cells.good _ l) j

theorem cohomologyLength_O_of_ne_zero (W : Val R) (l : a ≤ b + Cells.ρ 𝔸) {j} (n : j ≠ 0) : ((O 𝔸 R a).obj W).obj.hl b j = 0 := by simp [cohomologyLength_O_eq_ite W l, n]

theorem cohomologyLength_O_self (W : Val R) : ((O 𝔸 R a).obj W).obj.hl a 0 = elen W.obj :=
  (cohomologyLength_of_good₂ (Cells.good _ (le_add_ρ 𝔸 le_rfl)) 0).trans (objectLength_congr (asIso (gen ω a W.obj))).symm

variable (𝔸) in
theorem isTri_O {S : ShortComplex (Val R)} (h : S.ShortExact) (a) : IsTri ((O 𝔸 R a).map S.f) ((O 𝔸 R a).map S.g) :=
  FinPart.isTri_iff.2 (𝔸.isTri_of (shortExact_free (h.map_of_exact (BigLength.finite R).ι) a))

variable (𝔸 R) in
def timesO (y : MvPolynomial V ℤ) (a b : G) : O 𝔸 R b ⟶ O 𝔸 R a where
  app W := ObjectProperty.homMk ((𝔸.of R).map ((timesFr ω y a b).app W.obj))
  naturality _ _ f := ObjectProperty.hom_ext _ ((Functor.whiskerRight (timesFr ω y a b) (𝔸.of R)).naturality f.hom)

variable {ι : Type} [Fintype ι] (x : ι → MvPolynomial V ℤ) (d)

variable (𝔸) in
class Spans : Prop where
  out (m) : Finsupp.weight ω m = 𝔸.h → ∃ i, x i = monomial m 1

variable (𝔸) in
def lin (A : Pencil ι (Val R)) : (O 𝔸 R (d + 𝔸.h)).obj A.src ⟶ (O 𝔸 R d).obj A.tgt :=
  ∑ i, (O 𝔸 R _).map (A.map i) ≫ (timesO 𝔸 R (x i) d _).app A.tgt

def corank (F : RankFn (𝔸.Mod R)) (A : Pencil ι (Val R)) : ℝ := F.dim ((O 𝔸 R d).obj A.tgt) - F.r (lin 𝔸 d x A)

structure IsGood (F : RankFn (𝔸.Mod R)) : Prop where
  low (Y : 𝔸.Mod R) : (∀ b ≥ d + 𝔸.h, ∀ j ≥ 0, Y.obj.hl b j = 0) → F.dim Y = 0
  free (a : G) (W : Val R) : d ≤ a + Cells.ρ 𝔸 → a ≤ d → ∀ j < (0 : ℤ), F.dim (((O 𝔸 R a).obj W)⟦j⟧) = 0

structure Presents (B : Pencil ι (Val R)) {Y : 𝔸.Mod R} (p : (O 𝔸 R d).obj B.tgt ⟶ Y) : Prop where
  zero : lin 𝔸 d x B ≫ p = 0
  exact {F} : IsGood d F → corank d x F B = F.r p
  onto {F} : IsGood d F → F.r p = F.dim Y

end FormsAsCovers.Hall.Angles.Free
