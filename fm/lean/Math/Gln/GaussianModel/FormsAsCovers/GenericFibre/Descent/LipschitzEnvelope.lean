import Gln.GaussianModel.FormsAsCovers.GenericFibre.Descent.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Defs

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits RamanujanBound FormsAsCovers.Shear.Good ZeroObject

variable {M : Type*} [Category M] [Abelian M] {A B X Y Z : M}

def Subquot (A X : M) : Prop := ∃ (S : M) (i : S ⟶ X) (p : S ⟶ A), Mono i ∧ Epi p

namespace Subquot

theorem refl (X : M) : Subquot X X := ⟨X, 𝟙 X, 𝟙 X, inferInstance, inferInstance⟩
theorem sub (f : X ⟶ Y) [Mono f] : Subquot A X → Subquot A Y := fun ⟨S, i, p, _, e⟩ => ⟨S, i ≫ f, p, inferInstance, e⟩

theorem quot (f : X ⟶ Y) [Epi f] : Subquot A Y → Subquot A X :=
  fun ⟨_, i, p, _, _⟩ => ⟨_, pullback.fst f i, pullback.snd f i ≫ p, inferInstance, inferInstance⟩

theorem sum : Subquot A X → Subquot B Y → Subquot (A ⊞ B) (X ⊞ Y) :=
  fun ⟨_, i, p, _, _⟩ ⟨_, j, q, _, _⟩ => ⟨_, biprod.map i j, biprod.map p q, inferInstance, inferInstance⟩

theorem parts (h : Subquot A Y) (s : Short X Y Z) : ∃ A₁ A₂, Subquot A₁ X ∧ Subquot A₂ Z ∧ Short A₁ A A₂ := by
  obtain ⟨S, i, p, _, _⟩ := h
  obtain ⟨f, g, w, s⟩ := s
  have := s.mono_f
  obtain ⟨l, e⟩ := s.exact.lift' (kernel.ι (i ≫ g) ≫ i) (by simp)
  exact ⟨_, _, ⟨_, l, Abelian.factorThruImage (kernel.ι (i ≫ g) ≫ p), mono_of_mono_fac e, inferInstance⟩,
    ⟨_, Abelian.factorThruCoimage (i ≫ g), _, inferInstance, epi_of_epi_fac (cokernel.π_desc _ (p ≫ cokernel.π (kernel.ι (i ≫ g) ≫ p))
      ((Category.assoc ..).symm.trans (cokernel.condition _)))⟩, _, _, _, shortExact_kernel _⟩

end Subquot

variable [SemiLength M]

theorem exists_envelope {ρ : M → ℝ} {L : ℝ} (p : 0 ≤ L) (sub : ∀ {X Y Z}, Short X Y Z → ρ Y ≤ ρ X + ρ Z) (sum : ∀ X Y, ρ (X ⊞ Y) = ρ X + ρ Y)
    (le : ∀ X, ρ X ≤ L * len X) : ∃ t, IsWild t L ∧ 
      ∀ X c, (∀ A, Subquot A X → ρ A + L * len A ≤ ρ X + L * len X + c) → t X ∈ Set.Icc (-ρ X - c) (-ρ X) := by
  have bound {A X : M} : Subquot A X → ρ A + L * len A ≤ 2 * L * len X := fun ⟨_, i, q, _, _⟩ => by
    linear_combination le A + 2 * L * (len_le_of_epi q).trans (len_le_of_mono i)
  obtain ⟨μ, iff⟩ : ∃ μ : M → ℝ, ∀ {X c}, μ X ≤ c ↔ ∀ A, Subquot A X → ρ A + L * len A ≤ c :=
    ⟨fun X => sSup ((fun A => ρ A + L * len A) '' {A | Subquot A X}), fun {X _} =>
      (csSup_le_iff (s := (fun A => ρ A + L * len A) '' {A | Subquot A X}) ⟨_, Set.forall_mem_image.2 fun A => bound (A := A) (X := X)⟩
        ⟨_, X, Subquot.refl X, rfl⟩).trans Set.forall_mem_image⟩
  have ge {A X} := iff.1 (le_refl (μ X)) A
  have ext {X Y Z} (s : Short X Y Z) : μ Y ≤ μ X + μ Z := iff.2 fun A h => by
    obtain ⟨_, _, x, z, s⟩ := h.parts s
    linear_combination ge x + ge z + sub s + L * s.add isAdditive_len
  have ends {X Y Z} : Short X Y Z → μ X ≤ μ Y ∧ μ Z ≤ μ Y := fun ⟨f, g, _, s⟩ =>
    have := s.mono_f; have := s.epi_g; ⟨iff.2 fun _ h => ge (h.sub f), iff.2 fun _ h => ge (h.quot g)⟩
  refine ⟨fun X => L * len X - μ X, ⟨p, fun s => by linear_combination ext s - L * s.add isAdditive_len, fun X Y => ?_, fun f => ?_⟩,
    fun X c h => ⟨by linarith [iff.2 h], by linarith [ge (.refl X)]⟩⟩
  · have : μ X ≤ μ (X ⊞ Y) - μ Y := iff.2 fun A a => le_sub_comm.1 <| iff.2 fun B b => by
      linear_combination ge (a.sum b) - sum A B - L * len_biprod A B
    rw [len_biprod]; linarith [ext (.biprod X Y)]
  have a := Short.of_mono (kernel.ι f)
  have b : Short _ _ _ := ⟨_, _, _, shortExact_kernel (cokernel.π f)⟩
  have e := Abelian.coimageIsoImage f
  rw [abs_le, isoError]
  constructor <;> linarith [ext a, ext b, (ends a).2, (ends b).1, (ends (.of_mono e.hom)).1, (ends (.of_mono e.inv)).1,
    iff.2 fun _ => bound (X := kernel f), iff.2 fun _ => bound (X := cokernel f), congrArg (L * ·) (len_kernel f), congrArg (L * ·) (len_cokernel f)]

open FormsAsCovers.Blur.Letters in
theorem exists_wild {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r e b : ℕ}
    {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {P : GradedModule₂ 𝒜 R → Prop} {C : ℝ} (o : Rounding 𝔸 P e b C) {t : 𝔸.Mod R → ℝ} (test : IsTest t)
    {ρ : GradedModule₂ 𝒜 R → ℝ} (close : ∀ M, P M → |ρ M + t (o.round M)| ≤ C * o.irr M)
    (sub : ∀ T : ShortComplex (GradedModule₂ 𝒜 R), T.ShortExact → P T.X₁ → P T.X₂ → P T.X₃ → ρ T.X₂ ≤ ρ T.X₁ + ρ T.X₃)
    (sum : ∀ {L M N}, P L → P M → P N → (L ≅ M ⊞ N) → ρ L = ρ M + ρ N)
    (U : M ⥤ GradedModule₂ 𝒜 R) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] (mem : ∀ X, P (U.obj X))
    (near : ∀ {X Y} (f : X ⟶ Y), IsNear 𝔸 b (U.map f) (isoError f)) :
    ∃ t', IsWild t' (6 * C ^ 2) ∧ ∀ X, |t' X - t (o.round (U.obj X))| ≤ 7 * C * o.irr (U.obj X) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts U
  have one := o.one_le; have pC : 0 ≤ C := by linarith
  have step {X Y : M} (f : X ⟶ Y) : |o.irr (U.obj X) - o.irr (U.obj Y)| ≤ C * isoError f ∧
      |t (o.round (U.obj Y)) - t (o.round (U.obj X))| ≤ C * (isoError f + o.irr (U.obj X) + o.irr (U.obj Y)) := by
    obtain ⟨a, K, x, k⟩ := o.near (mem X) (mem Y) (near f)
    exact ⟨a, by rw [test.additive x, add_sub_cancel_left]; exact (test.bound K).trans k⟩
  obtain ⟨t', wild, eq⟩ := exists_envelope (ρ := fun X => ρ (U.obj X)) (L := 6 * C ^ 2) (by positivity)
    (fun ⟨_, _, _, s⟩ => sub _ (s.map_of_exact U) (mem _) (mem _) (mem _)) (fun X Y => sum (mem _) (mem X) (mem Y) (U.mapBiprod X Y)) fun X => by
      have i := isoBiprodZero (X := U.obj 0) (U.map_isZero (isZero_zero M))
      have z : o.irr (U.obj 0) = 0 := by linarith [o.sum (mem 0) (mem 0) i]
      have c := close _ (mem 0)
      obtain ⟨a, k⟩ := step (0 : 0 ⟶ X)
      simp only [z, isoError_eq, len_zero, RamanujanBound.rank_zero] at a k c
      linarith [sum (mem 0) (mem 0) (mem 0) i, le_of_abs_le (close _ (mem X)), neg_le_of_abs_le c, neg_le_of_abs_le k,
        mul_le_mul_of_nonneg_left (neg_le_of_abs_le a) pC, mul_nonneg pC (len_nonneg X), mul_le_mul_of_nonneg_right one (mul_nonneg pC (len_nonneg X))]
  refine ⟨t', wild, fun X => ?_⟩
  obtain ⟨c, c'⟩ := abs_le.1 (close _ (mem X))
  suffices _ from have ⟨a, b⟩ := eq X (6 * C * o.irr (U.obj X)) this; abs_le.2 ⟨by linarith, by linarith⟩
  rintro A ⟨S, i, p, _, _⟩
  obtain ⟨⟨a, k⟩, a', k'⟩ := And.intro (step i) (step p)
  have x := mul_nonneg pC (isoError_nonneg i); have y := mul_nonneg pC (isoError_nonneg p)
  simp only [isoError_eq, rank_of_mono i, rank_of_epi p] at a k a' k' x y
  linarith [le_of_abs_le (close _ (mem A)), le_of_abs_le k, neg_le_of_abs_le k', mul_le_mul_of_nonneg_left (le_of_abs_le a) pC,
    mul_le_mul_of_nonneg_left (neg_le_of_abs_le a') pC, mul_le_mul_of_nonneg_right one x, mul_le_mul_of_nonneg_right one y]

end FormsAsCovers.GenericFibreTheory
