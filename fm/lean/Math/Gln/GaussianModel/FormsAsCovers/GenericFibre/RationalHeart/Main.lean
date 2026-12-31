import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.CohomologyLimitFunctor
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.UltrapowerDensity
import Gln.GaussianModel.FormsAsCovers.GenericFibre.Descent.Defs

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits Filter Topology RamanujanBound RamanujanBound.Axes
open GrMod (mapCoefficientsFunctor eval)
open NullSerreQuotient (Q)

variable {G B S : Type} [AddCommGroup G] [Ring B] [SetLike S B] (𝒜 : G → S) {J : Type} [Fintype J] (d : J → G)
  (C : Type*) {C' : Type*} [Category C] [Abelian C] [Length C] [Category C'] [Abelian C'] [Length C']

@[nolint unusedArguments] def Rows (_ : J → G) (C : Type*) [Category C] [Abelian C] := GrMod 𝒜 C

instance : Category (Rows 𝒜 d C) := inferInstanceAs (Category (GrMod 𝒜 C))
instance : Abelian (Rows 𝒜 d C) := inferInstanceAs (Abelian (GrMod 𝒜 C))

instance : SemiLength (Rows 𝒜 d C) where
  len X := ∑ a, len (GrMod.obj X (d a))
  len_nonneg _ := Finset.sum_nonneg fun _ _ => len_nonneg _
  len_add T h := (Finset.sum_congr rfl fun a _ => isAdditive_len.comp (eval 𝒜 C (d a)) T h).trans Finset.sum_add_distrib

abbrev Modules := NullSerreQuotient (Rows 𝒜 d C)

def toModules : GrMod 𝒜 C ⥤ Modules 𝒜 d C := Q (Rows 𝒜 d C)

instance : (toModules 𝒜 d C).Additive := inferInstanceAs (Q (Rows 𝒜 d C)).Additive
instance : PreservesFiniteLimits (toModules 𝒜 d C) := inferInstanceAs (PreservesFiniteLimits (Q (Rows 𝒜 d C)))
instance : PreservesFiniteColimits (toModules 𝒜 d C) := inferInstanceAs (PreservesFiniteColimits (Q (Rows 𝒜 d C)))

def ofRows : Rows 𝒜 d C ⥤ GrMod 𝒜 C := 𝟭 (GrMod 𝒜 C)

instance : (ofRows 𝒜 d C).Additive := ⟨rfl⟩
instance : (ofRows 𝒜 d C).IsEquivalence := inferInstanceAs (𝟭 (GrMod 𝒜 C)).IsEquivalence

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

abbrev Modules.row (a : J) : Modules 𝒜 d C ⥤ C := NullSerreQuotient.lift (ofRows 𝒜 d C ⋙ eval 𝒜 C (d a)) fun _ z =>
  isZero_of_len ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => len_nonneg _).1 z a (Finset.mem_univ a))

variable {C}

instance (T : C ⥤ C') [T.Additive] [Scales T 1] : Scales (ofRows 𝒜 d C ⋙ mapCoefficientsFunctor 𝒜 T ⋙ toModules 𝒜 d C') 1 :=
  ⟨fun _ => (Finset.sum_congr rfl fun _ _ => len_obj T _).trans (Finset.mul_sum ..).symm⟩

abbrev Modules.map (T : C ⥤ C') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] [Scales T 1] : Modules 𝒜 d C ⥤ Modules 𝒜 d C' :=
  NullSerreQuotient.lift (ofRows 𝒜 d C ⋙ mapCoefficientsFunctor 𝒜 T ⋙ toModules 𝒜 d C') fun X z => isZero_of_len (by rw [len_obj (_ ⋙ _), z, mul_zero])

variable {𝒜} [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {A : Type*} [Category.{0} A] [Abelian A] [Linear ℚ A] [SemiLength A] {P : Generators A} {τ : Stability (𝔸.Mod P.R)} (E : Explicit τ)

namespace Explicit

instance : (Limit.map P.embed (hyperfilter ℕ) E.w).IsEquivalence :=
  Limit.isEquivalence _ _ _ (fun _ => P.near_embed) (ε := fun i => (E.w i + 1 : ℝ)⁻¹ * (1 / (i + 1))) (fun _ => by positivity) <|
    squeeze_zero (fun _ => by positivity) (fun i => by
      rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) (mul_inv_le_one_of_le₀ (by linarith) (by positivity)))
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)

def back : Limit (Spaces P.R) (hyperfilter ℕ) E.w ⥤ Limit (Ultra (hyperfilter ℕ) fun _ => A) (hyperfilter ℕ) E.w := (Limit.map P.embed _ E.w).inv

instance : E.back.IsEquivalence := Functor.isEquivalence_inv _
instance : E.back.Additive := Functor.additive_of_preserves_binary_products _

def backIso : E.back ⋙ Limit.map P.embed _ E.w ≅ 𝟭 _ := (Limit.map P.embed _ E.w).asEquivalence.counitIso

instance : Scales E.back 1 := ⟨fun X => by rw [one_mul, ← one_mul (len _), ← len_obj (Limit.map P.embed _ E.w)]; exact len_congr (E.backIso.app X)⟩

def K : 𝔸.Mod P.R ⥤ Modules 𝒜 d (Limit (Ultra (hyperfilter ℕ) fun _ => A) (hyperfilter ℕ) E.w) := (E.limit ⋙ mapCoefficientsFunctor 𝒜 E.back) ⋙ toModules 𝒜 d _

instance : (E.K d).IsHomological := by unfold K; infer_instance

theorem len_row (a X) : len ((Modules.row 𝒜 d _ a).obj ((E.K d).obj X)) = τ.rk 0 ((FinPart.map (𝔸.twist P.R (d a))).obj X) :=
  (len_obj E.back _).trans ((one_mul _).trans (E.len_limit X (d a)))

variable {β : ℝ} {size : ℝ → ℕ} (W : Labels.Twists τ J β size) (e : ∀ a, W.T a = FinPart.map (𝔸.twist P.R (d a)))
  (T : (Ultra (hyperfilter ℕ) fun _ => A) ⥤ C) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] [Scales T 1]

abbrev Φ := Modules.map 𝒜 d (Limit.map T (hyperfilter ℕ) E.w)

include e in
theorem setting (complete : Shear.IsComplete τ) {t t' L} (test : Shear.IsTest τ t L) (wild : IsWild t' L)
    (same : ∀ X, W.Regular X → t' ((E.Φ d T).obj ((E.K d).obj X)) = t X) :
    Setting (E.K d) (E.Φ d T) W t (fun X => len ((Modules.row 𝒜 d _ W.first).obj X)) (fun X => len ((Modules.row 𝒜 d _ W.last).obj X)) t' L := by
  have le (a) (X : Modules 𝒜 d (Limit C (hyperfilter ℕ) E.w)) : |len ((Modules.row 𝒜 d _ a).obj X)| ≤ len X :=
    (abs_of_nonneg (len_nonneg _)).trans_le (Finset.single_le_sum (f := fun a => len ((Modules.row 𝒜 d _ a).obj X)) (fun _ _ => len_nonneg _) (Finset.mem_univ a))
  have row (a) {X} (h : W.Regular X) : len ((Modules.row 𝒜 d _ a).obj ((E.Φ d T).obj ((E.K d).obj X))) = Shear.rank τ ((W.T a).obj X) := by
    rw [Shear.rank_eq_proj, ← τ.rk_eq_proj (Slicing.Between.mono (h.twist a)), e, ← E.len_row]
    exact (len_obj (Limit.map T _ E.w) _).trans (one_mul _)
  exact
    { complete, test, wild
      len_K X := Finset.sum_congr rfl fun a _ => e a ▸ E.len_row d a X
      len_Φ X := (len_obj (E.Φ d T) X).trans (one_mul _)
      r_add := isAdditive_len.comp _
      g_add := isAdditive_len.comp _
      r_le := le _
      g_le := le _
      regular {X} h := ⟨(row _ h).trans ((Shear.rank_additive τ).iso (W.unit.app X)), row _ h, same X h⟩ }

end Explicit
end FormsAsCovers.GenericFibreTheory.Rational
