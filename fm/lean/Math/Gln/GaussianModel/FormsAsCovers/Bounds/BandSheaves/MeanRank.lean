import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.RankLift
import Gln.GaussianModel.Ramanujan.Descent.Cone

noncomputable section
namespace FormsAsCovers.Bound.Layers
open CategoryTheory Limits Real RamanujanBound MeasureTheory Hall
open RamanujanBound.Descent (cone toCone tri_cone)

theorem rank_comp_le_of_exact {C : Type*} [Category C] [Abelian C] [SemiLength C] {S : ShortComplex C} (h : S.Exact) {W Y : C}
    (u : W ⟶ S.X₂) (v : S.X₂ ⟶ Y) : rank (u ≫ v) ≤ rank (u ≫ S.g) + rank (S.f ≫ v) := by
  have a := (Glue.within_of_exact h (𝟙 _)).rank_le v
  have b := rank_comp_le_right (kernel.lift S.g (kernel.ι (u ≫ S.g) ≫ u) (by simp)) (kernel.ι S.g ≫ v)
  have c := rank_sylvester (kernel.ι (u ≫ S.g)) (u ≫ v)
  have d := len_kernel (u ≫ S.g)
  simp only [Category.comp_id, kernel.lift_ι_assoc, Category.assoc] at a b
  rw [rank_of_mono (kernel.ι _)] at c
  linarith

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (σ : Stability D) {A B C W Y : D}

def mrank (f : A ⟶ B) : ℝ := (σ.mass A + σ.mass B - σ.mass (cone f)) / 2

theorem mrank_eq {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) : mrank σ f = (σ.mass A + σ.mass B - σ.mass C) / 2 := by
  rw [mrank, σ.mass_iso t.coneIso]

variable [IsTriangulated D]

def rankAt (a : ℝ) (f : A ⟶ B) : ℝ := rank ((cohomology σ.toSlicing a).map f)

theorem rankAt_comp_le (a : ℝ) (f : A ⟶ B) (g : B ⟶ C) : rankAt σ a (f ≫ g) ≤ σ.rk (a + π / 2) B := by
  rw [rankAt, Functor.map_comp, ← len_cohomology]
  exact rank_comp_le_mid ..

theorem integrable_rankAt (f : A ⟶ B) : Integrable (rankAt σ · f) := by
  refine ((σ.integrable_rk B).comp_add_right (π / 2)).mono' (UpperSemicontinuous.measurable fun a c l => ?_).aestronglyMeasurable (.of_forall fun a => ?_)
  · obtain ⟨I, p, i, rfl, e, -⟩ := exists_factor σ a f
    have : Continuous fun a => σ.rk (a + π / 2) I := (σ.continuous_rk I).comp (by fun_prop)
    exact (this.continuousAt.eventually_lt continuousAt_const (e.ge.trans_lt l)).mono fun b => (rankAt_comp_le σ b p i).trans_lt
  · rw [rankAt, norm_of_nonneg (rank_nonneg _)]
    simpa [rankAt] using rankAt_comp_le σ a f (𝟙 _)

theorem rankAt_shift (a : ℝ) (f : A ⟶ B) : rankAt σ a (f⟦(1 : ℤ)⟧') = rankAt σ (a + π) f := by
  have s (I : D) : σ.rk (a + π / 2) (I⟦(1 : ℤ)⟧) = σ.rk (a + π + π / 2) I := by rw [σ.rk_shift]; congr 1; push_cast; ring
  apply le_antisymm
  · obtain ⟨I, p, i, rfl, e, -⟩ := exists_factor σ (a + π) f
    rw [Functor.map_comp]
    exact (rankAt_comp_le ..).trans ((s I).trans e.symm).le
  · obtain ⟨I, p, i, h, e, -⟩ := exists_factor σ a (f⟦(1 : ℤ)⟧')
    let F := shiftFunctor D (1 : ℤ)
    have j := F.objObjPreimageIso I
    have : f = F.preimage (p ≫ j.inv) ≫ F.preimage (j.hom ≫ i) := F.map_injective (by simpa using h.symm)
    exact (this ▸ rankAt_comp_le σ (a + π) _ _).trans ((s _).symm.trans ((σ.rk_iso j).trans e.symm)).le

theorem integral_rankAt (f : A ⟶ B) : ∫ a, rankAt σ a f = 2 * mrank σ f := by
  have key {A B C : D} {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) : (∫ a, rankAt σ a f) + ∫ a, rankAt σ a g = 2 * σ.mass B := by
    rw [← integral_add (integrable_rankAt σ f) (integrable_rankAt σ g), ← σ.integral_rk, ← integral_add_right_eq_self (σ.rk · B) (π / 2)]
    congr with a
    rw [← len_cohomology, len_of_isTri _ t]; rfl
  obtain ⟨h, m⟩ := tri_cone f
  have m' := Pretriangulated.rot_of_distTriang _ m
  have t : IsTri (toCone f) h := isTri_of_mem m'
  have t' : IsTri h (-f⟦(1 : ℤ)⟧') := isTri_of_mem (Pretriangulated.rot_of_distTriang _ m')
  have c := key t'.neg_right
  simp only [neg_neg, rankAt_shift, integral_add_right_eq_self (rankAt σ · f), σ.isNorm.shift] at c
  rw [mrank]
  linarith [key (tri_cone f), key t]

theorem mrank_nonneg (f : A ⟶ B) : 0 ≤ mrank σ f := by rw [mrank]; linarith [σ.isNorm.le₃ (tri_cone f).isExt]

theorem mrank_le (f : A ⟶ B) : mrank σ f ≤ σ.mass A := by rw [mrank]; linarith [σ.isNorm.le_add (tri_cone f).isExt]

theorem mrank_comp_le_left (f : A ⟶ B) (g : B ⟶ C) : mrank σ (f ≫ g) ≤ mrank σ f := by
  have := integral_mono (integrable_rankAt σ (f ≫ g)) (integrable_rankAt σ f) fun a => by
    dsimp only; rw [rankAt, rankAt, Functor.map_comp]; exact rank_comp_le_left (C := σ.Heart a) ..
  linarith [integral_rankAt σ f, integral_rankAt σ (f ≫ g)]

theorem mrank_comp_le_right (f : A ⟶ B) (g : B ⟶ C) : mrank σ (f ≫ g) ≤ mrank σ g := by
  have := integral_mono (integrable_rankAt σ (f ≫ g)) (integrable_rankAt σ g) fun a => by
    dsimp only; rw [rankAt, rankAt, Functor.map_comp]; exact rank_comp_le_right (C := σ.Heart a) ..
  linarith [integral_rankAt σ g, integral_rankAt σ (f ≫ g)]

theorem mrank_comp_le_of_tri {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) (u : W ⟶ B) (v : B ⟶ Y) :
    mrank σ (u ≫ v) ≤ mrank σ (u ≫ g) + mrank σ (f ≫ v) := by
  obtain ⟨h, m⟩ := t
  have := integral_mono (integrable_rankAt σ (u ≫ v)) ((integrable_rankAt σ (u ≫ g)).add (integrable_rankAt σ (f ≫ v))) fun a => by
    have key {H : Type _} [Category H] [Abelian H] [SemiLength H] (F : D ⥤ H) [F.IsHomological] :
        rank (F.map (u ≫ v)) ≤ rank (F.map (u ≫ g)) + rank (F.map (f ≫ v)) := by
      simp only [F.map_comp]; exact rank_comp_le_of_exact (F.map_distinguished_exact _ m) _ _
    exact key (cohomology σ.toSlicing a)
  rw [integral_add' (integrable_rankAt ..) (integrable_rankAt ..)] at this
  simp only [integral_rankAt] at this
  linarith

end FormsAsCovers.Bound.Layers
