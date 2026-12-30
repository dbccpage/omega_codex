import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Descent.FixedFibre
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.Basic
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.SpecialFibreAngles

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Finset
open FormsAsCovers.Tests.Mods (tw twAdd twZero res kills_sub kills_quot)
open Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {E I J Q : 𝔸.Mod R} {h g : G} {C c c' : ℝ} {y : Form 𝒜}

theorem Made.trans (a : Made σ E J) (b : Made σ J I) : Made σ E I := by
  induction b with
  | base => exact a
  | iso _ e m => exact m.iso e
  | sum _ _ m n => exact m.sum n
  | sub _ t l m => exact m.sub t l
  | quot _ t l m => exact m.quot t l

theorem size_res [Module ℝ G] (h : G) (y : Form 𝒜) (E : 𝔸.Mod R) : size h (res y E) = loss h y.g y.x E :=
  ((isSize_size h).iso (IsTri.coneIso (f := Shear.sec y.cen y.g E) (g := ObjectProperty.homMk (Y := res y E) (Descent.toCone _))
    (FinPart.isTri_iff.2 (Descent.tri_cone _)))).symm.trans (size_cone_sec h y.g y.cen E)

variable [Module ℝ G] {A : Rich 𝔸}

variable (A h C) in
def IsSmall (g : G) : Prop := Dom A ((20 * C)⁻¹ • h) g

theorem IsSmall.neg (s : IsSmall h C A g) : IsSmall h C A (-g) := ⟨sub_eq_add_neg _ g ▸ s.2, (sub_neg_eq_add _ g).symm ▸ s.1⟩

variable (σ A h C c E I) in
structure IsShare : Prop where
  part : IsPart σ E I
  size_le : size h I ≤ c * size h E
  loss_le {δ : ℝ} {g : G} (s : B) : 0 ≤ δ → δ ≤ 1 → Dom A (δ • h) g → loss h g s I ≤ c * (loss h g s E + δ * size h E)
  kills {z : Form 𝒜} : IsSmall h C A z.g → Kills z (𝟙 E.obj) → Kills z (𝟙 I.obj)

theorem IsShare.mono (p : IsShare σ E I h C c A) (l : c ≤ c') : IsShare σ E I h C c' A :=
  have := size_nonneg h E
  ⟨p.1, p.2.trans (by gcongr), fun {_ g} s a b d => (p.3 s a b d).trans (by have := loss_nonneg h g s E; gcongr), p.4⟩

theorem IsShare.trans (p : IsShare σ E J h C c A) (q : IsShare σ J I h C c' A) (c0 : 0 ≤ c) (c0' : 0 ≤ c') : IsShare σ E I h C (2 * (c' * c)) A := by
  have := size_nonneg h E
  refine ⟨⟨p.1.1.trans q.1.1, q.1.2⟩, by grw [q.2, p.2]; linarith [show 0 ≤ c' * c * size h E by positivity], fun {δ g} s a b d => ?_, fun s k => q.4 s (p.4 s k)⟩
  grw [q.3 s a b d, p.3 s a b d, p.2]
  linarith [mul_nonneg (mul_nonneg c0' c0) (loss_nonneg h g s E)]

namespace IsFrame
variable (F : IsFrame A h C σ)
include F

theorem gentle (s : IsSmall h C A g) : σ.Turns σ.toSlicing (tw g).obj (1 / 20) := by
  have := F.one_le
  convert F.turns (by positivity) s using 1; field_simp

theorem pieces (b : σ.Between (-(π / 4)) (1 / 4) E) (t : IsExt I E Q) (lo : σ.below (1 / 4) I) (hi : σ.above (-(π / 4)) Q) :
    IsShare σ E I h C (145 * C ^ 2) A ∧ IsShare σ E Q h C (145 * C ^ 2) A := by
  have one := F.one_le
  have := size_nonneg h E
  have π₂ := two_le_pi
  have base : IsPart σ E E := ⟨.base, b.mono⟩
  have big : size h I ≤ 144 * C ^ 2 * size h E := by grw [F.le_mass I, mass_sub_le t lo.mono hi, F.mass_le]; exact le_of_eq (by ring)
  have thin {δ : ℝ} {g} (s) (a : 0 ≤ δ) (b d) := (F.cut (g := g) s t lo.mono hi a b d).trans
    (mul_le_mul_of_nonneg_right (show C ≤ 144 * C ^ 2 by nlinarith) (by have := loss_nonneg h g s E; positivity))
  have sq : 1 ≤ C ^ 2 := one_le_pow₀ one
  obtain ⟨i, p, tri⟩ := id t
  refine ⟨.mono ⟨base.sub t lo.mono hi.mono, big, thin, fun s k => kills_sub tri lo ((F.gentle s).above hi) k.tgt⟩ (by linarith),
    base.quot t lo.mono hi.mono, by nlinarith [(isSize_size h).le₃ t], fun {δ g} s a b d => ?_, fun s k => kills_quot tri lo ((F.gentle s).above hi) k.src⟩
  nlinarith [(isSize_loss h g s).le₃ t, thin s a b d, loss_nonneg h g s E, mul_nonneg a this]

theorem exists_image (s : IsSmall h C A y.g) (a : σ.above (-(1 / 10)) E) (b : σ.below (1 / 4) ((tw (-y.g)).obj E)) :
    ∃ I Q K, IsExt I E Q ∧ IsExt ((tw (-y.g)).obj E) I K ∧ σ.Cuts (-(π / 4)) K (res y ((tw (-y.g)).obj E)) Q ∧ Kills y (𝟙 Q.obj) ∧
      ∀ z : Form 𝒜, IsSmall h C A z.g → Kills (y * z) (𝟙 E.obj) → Kills z (𝟙 I.obj) := by
  have π₂ := two_le_pi
  let M := (tw (-y.g)).obj E
  have e : (tw y.g).obj M ≅ E := twAdd E rfl ≪≫ twZero _ (neg_add_cancel _)
  replace a := a.of_iso e.symm
  let f : M ⟶ (tw y.g).obj M := ObjectProperty.homMk (M.obj.times y.cen y.g)
  let q : (tw y.g).obj M ⟶ res y M := ObjectProperty.homMk (Descent.toCone _)
  obtain ⟨I, p, i, eq, -, ti, _, tp⟩ := Slicing.exists_image (θ := -(π / 4)) (f := f) (g := q) (FinPart.isTri_iff.2 (Descent.tri_cone _)) b.mono a.mono
  obtain ⟨j, tk⟩ := tp.inv
  have c := σ.cuts (-(π / 4)) (res y M)
  have lo : σ.below (1 / 4) I := tp.isExt.below₂ b c.below.mono
  replace eq : p.hom ≫ i.hom = M.obj.times y.cen y.g := congr(($eq).hom)
  have dead : Kills y (Descent.toCone (M.obj.times y.cen y.g)) := by
    have : ((𝔸.twist R y.g).obj M.obj).times y.cen y.g = (𝔸.twist R y.g).map (M.obj.times y.cen y.g) :=
      (cancel_mono ((𝔸.twistAdd R y.g y.g _ rfl).hom.app _)).1 ((toTwist_twist ..).trans (twist_map_toTwist ..).symm)
    rw [Kills, comp_times, this, ← Functor.map_comp, (Descent.tri_cone _).zero, Functor.map_zero]
  refine ⟨I, _, _, ti.isExt.of_iso (.refl _) e (.refl _), tp.isExt, c, kills_quot ti lo ((F.gentle s).above c.above) ((dead.right _).right _), fun z s k => ?_⟩
  replace k : Kills (y * z) (𝟙 M.obj) := Tests.Mods.kills_twist_obj.2 k
  rw [kills_mul, Category.id_comp, ← eq] at k
  exact kills_sub ti lo ((F.gentle s).above c.above) (kills_quot (V := (tw y.g).obj M) tk (c.below.shift (θ := 3 * π / 4) (-1)) ((F.gentle s).above a) k)

end IsFrame

variable (σ E) in
structure AreImages (y : ℕ → Form 𝒜) (k : ℕ) (β : ℝ) (I Q : ℕ → 𝔸.Mod R) : Prop where
  zero : I 0 = E
  le : β ≤ 1 / 4
  narrow : ∀ j ≤ k, σ.Between (-(1 / 10)) β (I j)
  quot : ∀ j ≤ k, ∃ T, IsExt (I j) E T ∧ σ.above (-(π / 4)) T ∧ Kills (∏ i ∈ range j, y i) (𝟙 T.obj)
  step : ∀ j < k, IsExt (I (j + 1)) (I j) (Q j) ∧ Kills (y j) (𝟙 (Q j).obj) ∧ ∃ K, σ.Cuts (-(π / 4)) K (res (y j) ((tw (-(y j).g)).obj (I j))) (Q j)
  last : Kills (∏ i ∈ range k, y i) (𝟙 E.obj) → IsZero (I k)

theorem IsFrame.exists_images (F : IsFrame A h C σ) {y : ℕ → Form 𝒜} {d : ℕ → G} {k : ℕ} {β : ℝ} (e : ∀ i, (y i).g = d (i + 1) - d i)
    (s : ∀ i j, i ≤ j → j ≤ k → IsSmall h C A (d j - d i)) (b : σ.Between (-(1 / 10)) β E) (m : β ∈ Set.Icc 0 (1 / 5) := by norm_num) :
    ∃ I Q, AreImages σ E y k (β + 1 / 20) I Q := by
  obtain ⟨_, _⟩ := m
  have π₂ := two_le_pi
  have : Nonempty (𝔸.Mod R) := ⟨E⟩
  choose! img cok ker t₁ t₂ cuts dead rest using fun y X => F.exists_image (y := y) (E := X)
  let I : ℕ → 𝔸.Mod R := Nat.rec E fun j => img (y j)
  have small {j} (l : j < k) := e j ▸ s j (j + 1) j.le_succ l
  have next {j} : d j - d (j + 1) = -(y j).g := by rw [e, neg_sub]
  have main : ∀ j ≤ k, σ.above (-(1 / 10)) (I j) ∧ (∀ i, j ≤ i → i ≤ k → σ.below (β + 1 / 20) ((tw (d j - d i)).obj (I j))) ∧
      (∃ T, IsExt (I j) E T ∧ σ.above (-(π / 4)) T ∧ Kills (∏ i ∈ range j, y i) (𝟙 T.obj)) ∧
      (Kills (∏ i ∈ range k, y i) (𝟙 E.obj) → Kills (∏ i ∈ Ico j k, y i) (𝟙 (I j).obj)) := fun j l => by
    induction j with
    | zero => exact ⟨b.above, fun i x z => neg_sub (d i) _ ▸ (F.gentle (s 0 i x z).neg).below b.below,
        ⟨_, b.below.cuts.isExt, .zero (isZero_zero _), (FinPart.isZero_iff.1 (isZero_zero _)).eq_of_src ..⟩, by rw [range_eq_Ico]; exact id⟩
    | succ j ih =>
    obtain ⟨hi, lo, ⟨T, t, a, kills⟩, all⟩ := ih (by omega)
    have low : σ.below (1 / 4) _ := (next ▸ lo (j + 1) j.le_succ l).mono
    have c := cuts _ _ (small l) hi low
    obtain ⟨T', u, v⟩ := (t₁ _ _ (small l) hi low).assoc t
    refine ⟨(t₁ _ _ (small l) hi low).above₁ hi c.above, fun i x z => ?_, ⟨T', u, v.above₂ c.above a, ?_⟩, fun z => rest _ _ (small l) hi low _ ?_ ?_⟩
    · exact ((t₂ _ _ (small l) hi low).map (tw _)).below₂ ((lo i (by omega) z).of_iso (twAdd _ (by rw [← next, sub_add_sub_cancel])).symm)
        (neg_sub (d i) _ ▸ (F.gentle (s _ i x z).neg).below c.below).mono
    · exact prod_range_succ_comm y j ▸ Tests.Mods.kills_ext (FinPart.isExt_iff.1 v) (dead _ _ (small l) hi low) kills
    · convert s _ _ l le_rfl
      have : (∏ i ∈ range (j + 1), y i).g + (∏ i ∈ Ico (j + 1) k, y i).g = _ := congrArg Form.g (prod_range_mul_prod_Ico y l)
      rw [Tests.Mods.Respects.prod_g e, Tests.Mods.Respects.prod_g e] at this
      rw [eq_sub_of_add_eq' this]; abel
    · rw [← prod_eq_prod_Ico_succ_bot l]; exact all z
  refine ⟨I, fun j => cok (y j) (I j), rfl, by linarith, fun j l => ⟨(main j l).1, ((main j l).2.1 j le_rfl l).of_iso (twZero _ (sub_self _))⟩,
    fun j l => (main j l).2.2.1, fun j l => ?_, fun all => ?_⟩
  · obtain ⟨hi, lo, -⟩ := main j l.le
    have low : σ.below (1 / 4) _ := (next ▸ lo (j + 1) j.le_succ l).mono
    exact ⟨t₁ _ _ (small l) hi low, dead _ _ (small l) hi low, _, cuts _ _ (small l) hi low⟩
  have := (main k le_rfl).2.2.2 all
  rw [Ico_self, prod_empty] at this
  exact FinPart.isZero_iff.2 ((Tests.Mods.avoids_one _).isZero (Tests.Mods.nil_of_kills this))

namespace AreImages
variable {y : ℕ → Form 𝒜} {k j : ℕ} {β : ℝ} {I Q : ℕ → 𝔸.Mod R} (i : AreImages σ E y k β I Q) {τ : 𝔸.Mod R → ℝ}
include i

theorem sum (add : TriAdditive τ) (l : j ≤ k) : ∑ n ∈ range j, τ (Q n) = τ E - τ (I j) := by
  rw [← i.zero, ← sum_range_sub' (τ <| I ·)]
  exact sum_congr rfl fun n m => by linarith [add (i.step n ((mem_range.1 m).trans_le l)).1]

theorem between (l : j < k) : σ.Between (-(π / 4)) β (Q j) :=
  let ⟨t, _, _, c⟩ := i.step j l; ⟨c.above, t.below₃ (i.narrow _ l).below (i.narrow _ l.le).below⟩

theorem sum_mass (l : j ≤ k) : ∑ n ∈ range j, σ.mass (Q n) ≤ 2 * (σ.proj 0 E - σ.proj 0 (I j)) := by
  rw [← i.sum (σ.proj_additive 0) l, mul_sum]
  refine sum_le_sum fun n m => ?_
  have := i.le; have := two_le_pi
  have := σ.mass_mul_cos_le (θ := 0) (w := π / 3) (i.between ((mem_range.1 m).trans_le l)).mono (by angles)
  rw [cos_pi_div_three] at this; linarith

variable (F : IsFrame A h C σ)
include F

theorem sum_size (l : j ≤ k) : ∑ n ∈ range j, size h (Q n) ≤ 2 * C ^ 2 * size h E := by
  have := i.le; have := two_le_pi; have := F.one_le
  grw [sum_le_sum fun n _ => F.le_mass (Q n), ← mul_sum, i.sum_mass l, ← σ.proj_nonneg (θ := 0) (i.narrow j l).mono, le_of_abs_le (Rate.Fast.abs_proj σ 0 E), F.mass_le]
  exact le_of_eq (by ring)

theorem image (l : j ≤ k) : IsShare σ E (I j) h C (145 * C ^ 2) A :=
  have := i.le; have := two_le_pi
  let ⟨_, t, a, _⟩ := i.quot j l; (F.pieces (i.zero ▸ i.narrow 0 k.zero_le).mono t (i.narrow j l).below.mono a).1

theorem cokernel (l : j < k) : IsShare σ E (Q j) h C (2 * (145 * C ^ 2 * (145 * C ^ 2))) A :=
  have := i.le; have := two_le_pi
  (i.image F l.le).trans (F.pieces (i.narrow j l.le).mono (i.step j l).1 (i.narrow _ l).below.mono (i.between l).above).2 (by positivity) (by positivity)

end AreImages
end FormsAsCovers.Summit.Transport
