import Gln.GaussianModel.FormsAsCovers.GenericFibre.Descent.SemistableFiltration
import Gln.GaussianModel.FormsAsCovers.GenericFibre.Descent.SuperadditiveLowerBound
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.RankLift
import Gln.GaussianModel.FormsAsCovers.ShearedStability.RankBounds.SubobjectBounds
import Gln.GaussianModel.FormsAsCovers.ShearedStability.RankBounds.RankUpperBound
import Gln.GaussianModel.FormsAsCovers.ShearedStability.Slopes

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent FormsAsCovers.Shear.Good
open FormsAsCovers.Labels (Twists margin)
open FormsAsCovers.Shear (InHeart IsTest Steep Slopes)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {M : Type*} [Category M] [Abelian M] [Length M] {σ : Stability D} {J : Type} [Fintype J] {β l b : ℝ}
  {size : ℝ → ℕ} (W : Twists σ J β size) {K : D ⥤ M} [K.IsHomological] {δ t : D → ℝ} {A B X : D}

theorem len_heart (X : σ.Heart (-(π / 2))) : len X = Shear.rank σ X.obj :=
  (congrArg (σ.rk · X.obj) (neg_add_cancel (π / 2))).trans (Shear.rk_heart (Between.mono X.2))

theorem additive_heart (add : TriAdditive δ) : IsAdditive fun X : σ.Heart (-(π / 2)) => δ X.obj := fun _ h => add (Heart.shortExact_iff.1 h).isExt

theorem floor_heart {X : σ.Heart (-(π / 2))} : Floor (fun X : σ.Heart _ => δ X.obj) b X ↔ Shear.Floor σ δ b X.obj := by
  refine ⟨fun h A B s => ?_, fun h A i _ => h ⟨(Heart.shortExact_iff.1 (shortExact_cokernel i)).isExt, A.2.2.mono, (cokernel i).2.1⟩⟩
  obtain ⟨f, g, t⟩ := s.1
  exact h (A := ⟨A, (s.left X.2.1).mono⟩) (ObjectProperty.homMk f) ((Heart.mono_iff t).2 s.3)

section
variable (test : IsTest σ t (margin β))
include test

omit [Fintype J] in
theorem steep_tilt (hl : |l| ≤ 4) : Steep σ (fun X => W.tilt l X + t X) (β / 10) := fun X h => by
  have := ((W.steep.add W.small.1.le (test.mono (by linarith [W.margin_mem.2, W.small.1]))).affine (half_pos W.small.1).le hl
    (right_mem_Ioc.2 one_pos)).mono (β' := β / 10) (by linarith) h
  simp only [Twists.tilt] at this ⊢; linarith

omit [Fintype J] in
theorem regular_of_floor (hl : 1 / 4 ≤ l) (h : InHeart σ X) (f : Shear.Floor σ (fun X => W.tilt l X + t X) 0 X) : W.Regular X :=
  Twists.regular_of_semistable test hl h fun _ _ e a b => neg_zero (G := ℝ) ▸ f ⟨e, a.2, b.1⟩

omit [Fintype J] in
theorem slopes_add (h : Slopes σ (W.tilt 0) (1 / 2) 2 X) : W.Regular X ∧ Slopes σ (fun X => W.tilt 0 X + t X) (2 / 5) 3 X := by
  have ⟨p, q⟩ := W.small
  have zero : IsTest σ (fun _ => 0) (margin β) := by simpa using ((Shear.isTest_rank σ).const_mul 0).mono (b := margin β) (by simpa using W.margin_mem.1.le)
  have reg : W.Regular X := Twists.regular_of_semistable (l := 1 / 2) zero (by norm_num) h.1 fun _ _ e a b => by simpa [Twists.tilt] using h.sub e a b
  refine ⟨reg, h.1, fun {A B} e a b => ?_, fun {A B} e a b => ?_⟩
  · have m := mul_le_mul_of_nonneg_right q (mul_nonneg (pow_pos p 3).le (σ.mass_nonneg A))
    have x := h.sub e a b; have y := test.ge A
    rw [margin] at y; rw [Twists.tilt] at x ⊢
    linarith [(reg.sub e a.2 b.1).mass_le, Shear.rank_nonneg a]
  have c : Shear.Ceil σ (W.tilt 2) 0 B := .quot (fun _ _ s => by simpa [Twists.tilt] using h.quot s.1 (s.left h.1.1) (s.right h.1.2)) e a.2
  have m := Steep.mass_le (by simpa using steep_tilt W zero (l := 2) (by norm_num) : Steep σ (W.tilt 2) (β / 10)) (W.tilt_additive 2)
    ⟨by linarith, by linarith⟩ b (c.floor (W.tilt_additive 2)) c
  have x := h.quot e a b
  rw [Twists.tilt] at x m ⊢
  linarith [test.le B, mul_le_mul_of_nonneg_right W.margin_mem.2 (σ.mass_nonneg B), Shear.rank_nonneg b]

end

variable {W} (len_K : ∀ X, len (K.obj X) = ∑ a, σ.rk 0 ((W.T a).obj X))
include len_K

omit [K.IsHomological] in
theorem len_le_mass (X : D) : len (K.obj X) ≤ Fintype.card J / β * σ.mass X := by
  rw [len_K, div_mul_eq_mul_div, mul_div_assoc, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun a _ => (σ.rk_le_mass ..).trans ((le_div_iff₀' W.small.1).2 (W.mass_twist a X))

omit [K.IsHomological] in
theorem rank_le_len (h : InHeart σ X) : Shear.rank σ X ≤ len (K.obj X) := by
  rw [len_K, ← Shear.rk_heart h]
  exact (σ.rk_iso (W.unit.app X)).ge.trans (Finset.single_le_sum (f := fun a => σ.rk 0 ((W.T a).obj X)) (by simp) (Finset.mem_univ W.first))

theorem le_rank_map (f : A ⟶ B) : len (K.obj A) ≤ RamanujanBound.rank (K.map f) + Fintype.card J / β * σ.mass (cone f) ∧
    len (K.obj B) ≤ RamanujanBound.rank (K.map f) + Fintype.card J / β * σ.mass (cone f) := by
  obtain ⟨g, t⟩ := (tri_cone f).inv
  have := (rank_le_src (K.map g)).trans (len_le_mass len_K _)
  rw [σ.mass_shift] at this
  exact ⟨by linarith [Hall.len_of_isTri K t],
    by linarith [Hall.len_of_isTri K (tri_cone f), (rank_le_tgt (K.map (toCone f))).trans (len_le_mass len_K _)]⟩

theorem exact_of_tri {f : A ⟶ X} {g : X ⟶ B} (t : IsTri f g) (a : σ.below (π / 2) A) :
    (((ShortComplex.mk f g t.zero).map K).Exact ∧ Epi (K.map g)) ∧ (W.Regular B → Mono (K.map f)) := by
  have ex {A X B} {f : A ⟶ X} {g : X ⟶ B} (t : IsTri f g) : ((ShortComplex.mk f g t.zero).map K).Exact := K.map_distinguished_exact _ t.choose_spec
  have zero {X} (n : ℤ) (h : ∀ a, σ.rk 0 (((W.T a).obj X)⟦n⟧) = 0) : IsZero (K.obj (X⟦n⟧)) :=
    isZero_of_len ((len_K _).trans (Finset.sum_eq_zero fun a _ => (σ.rk_iso (((W.T a).commShiftIso n).app X)).trans (h a)))
  exact ⟨⟨ex t, (ex t.rot.choose_spec).epi_f ((zero 1 fun j => σ.rk_of_below ((W.below_twist j a).shift (θ := -(π / 2)) 1)).eq_of_tgt ..)⟩,
    fun r => (ex t.inv.choose_spec).mono_g ((zero (-1) fun j => σ.rk_of_above ((r.twist j).1.shift (θ := π / 2) (-1))).eq_of_src ..)⟩

theorem shortExact_of_tri {f : A ⟶ X} {g : X ⟶ B} (t : IsTri f g) (a : σ.below (π / 2) A) (r : W.Regular B) :
    ((ShortComplex.mk f g t.zero).map K).ShortExact := have h := exact_of_tri len_K t a; .mk' h.1.1 (h.2 r) h.1.2

theorem isRows (test : IsTest σ t (margin β)) (hl : l ∈ Icc (1 / 4) 4) :
    IsRows (C := σ.Heart (-(π / 2))) (ObjectProperty.ι _ ⋙ K) (fun X => W.tilt l X.obj + t X.obj) (Fintype.card J / β * (20 / β)) := by
  have ⟨p, _⟩ := W.small
  have add : TriAdditive fun X => W.tilt l X + t X := fun _ _ _ e => by dsimp only; linarith [W.tilt_additive l e, test.1 e]
  have ex {S : ShortComplex (σ.Heart (-(π / 2)))} (s : S.ShortExact) := exact_of_tri len_K (Heart.shortExact_iff.1 s) S.X₁.2.2.mono
  refine ⟨additive_heart add, by positivity, fun s => (ex s).1,
    fun {S} s f => (ex s).2 (regular_of_floor W test hl.1 (Between.mono S.X₃.2) (floor_heart.1 f)), fun {Y b c} f g => (len_le_mass len_K Y.obj).trans ?_,
    fun Y => (len_heart Y).trans_le (rank_le_len len_K (Between.mono Y.2))⟩
  have y : InHeart σ Y.obj := Between.mono Y.2
  replace f := (floor_heart (δ := fun X => W.tilt l X + t X)).1 f
  replace g := (((floor_heart (δ := fun X => W.tilt l X + t X)).1 (g.floor (additive_heart add))).ceil add).mono (c := c)
  rw [mul_assoc, len_heart]; gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ p]
  linarith [(steep_tilt W test (abs_le.2 ⟨by linarith [hl.1], hl.2⟩)).mass_le add ⟨by linarith, by linarith⟩ y f g, f (.top y.2), g (.bot y.1)]

end FormsAsCovers.GenericFibreTheory
