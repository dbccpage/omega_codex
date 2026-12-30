import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Slices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.ImagesCokernels

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset Transport ZeroObject
open Transport.Frame hiding turns_of_rk
open FormsAsCovers.Shear (tw twAdd twZero)
open FormsAsCovers.Rate (Moves Commutes)
open FormsAsCovers.Rate.Fast (abs_proj)
open FormsAsCovers.Tests.Mods (Avoids avoidsClass res)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {g h : G} {α β δ ε C : ℝ} {X E : 𝔸.Mod R} {z : Fin (r + 1) → ℂ} {y : Axes.Form 𝒜}

theorem turns_of_rk {σ : Stability (𝔸.Mod R)} {F} (pos : 0 < ε) (small : ε ≤ π / 2) (h : ∀ θ X, σ.rk θ (F X) = σ.rk θ X) : σ.Turns σ.toSlicing F ε := by
  have key {u v E} (Q : ℝ → Prop) (k : σ.Between u v E) (near : ∀ s, u ≤ s → s ≤ v → ∃ φ, Q φ ∧ |φ - s| ≤ π / 2 - ε) : (∀ φ, Q φ → σ.rk φ E ≤ 0) → IsZero E := by
    obtain l | l := le_total v u; · exact fun _ => k.isZero l
    refine k.induction (P := fun E => (∀ φ, Q φ → σ.rk φ E ≤ 0) → IsZero E) (w := ε / 2) (by positivity) l (fun s t E a b c _ k z => by_contra fun n => ?_)
      fun _ A _ B t a b z => t.1.isZero (a fun φ m => by linarith [z φ m, σ.rk_cuts (θ := φ) t, σ.rk_nonneg φ B])
        (b fun φ m => by linarith [z φ m, σ.rk_cuts (θ := φ) t, σ.rk_nonneg φ A])
    obtain ⟨φ, m, l⟩ := near s a (b.trans c)
    obtain ⟨_, _⟩ := abs_le.1 l
    exact (σ.proj_pos (θ := φ) (b := t) k.mono n).not_ge (σ.rk_eq_proj (θ := φ) k.mono ▸ z φ m)
  refine ⟨fun θ X k => isZero_hi.1 ?_, fun θ X k => isZero_lo.1 ?_⟩ <;> obtain ⟨_, -, l⟩ := σ.exists_between (F X)
  · exact key (θ + π / 2 ≤ ·) (l.2.between_hi _) (fun s _ _ => ⟨s + π / 2 - ε, by angles, abs_le.2 ⟨by angles, by angles⟩⟩)
      fun φ m => (σ.rk_hi_le ..).trans ((h ..).trans (σ.rk_of_below k m)).le
  · exact key (· + π / 2 ≤ θ) (l.1.between_lo _) (fun s _ _ => ⟨s - π / 2 + ε, by angles, abs_le.2 ⟨by angles, by angles⟩⟩)
      fun φ m => (σ.rk_lo_le ..).trans ((h ..).trans (σ.rk_of_above k m)).le

theorem commutes_res {Θ} (c : Commutes Θ) (y : Axes.Form 𝒜) (X : 𝔸.Mod R) : ∃ (Z : _) (_ : res y X ≅ Z), Nonempty (res y (Θ X) ≅ Θ Z) := by
  let x : (⟨0⟩ : GenericFibreTheory.Rational.Deg 𝒜) ⟶ ⟨y.g⟩ := ⟨y.cen, show y.x ∈ 𝒜 (y.g - 0) by simpa using y.mem⟩
  have e (X : 𝔸.Mod R) : res y X ≅ GenericFibreTheory.Rational.Ordinary.apply [.mk ((Mat_.embedding _).map x)] X := ObjectProperty.isoMk _ <|
    Descent.coneCongr ((isFin _).ι.mapIso ((GenericFibreTheory.Rational.onModIso 𝔸 R _).app X) ≪≫ (𝔸.twistZero R).app _) ((isFin _).ι.mapIso ((GenericFibreTheory.Rational.onModIso 𝔸 R _).app X))
      ((GenericFibreTheory.Rational.onModIso_comm x X).trans ((_ ≫= show (𝔸.mul R y.cen 0 y.g).app X.obj = (𝔸.twistZero R).hom.app _ ≫ X.obj.times y.cen y.g by
        simp [Large.times, toTwist_eq]).trans (Category.assoc ..).symm)) ≪≫ Descent.coneObj _
  exact ⟨_, e X, ⟨e _ ≪≫ (c.apply _ X).some⟩⟩

theorem avoids_iff_res : Avoids y X.obj ↔ IsZero (res y X) := Tests.Mods.avoids_iff.trans (FinPart.isZero_iff (A := res y X)).symm

def torsionSplittingConstantCost (r : ℕ) (C : ℝ) : ℝ := cost r 1 * C * (14 * C + 12 * C ^ 3 * Frame.slope r)

variable [Module ℝ G] {A : Rich 𝔸} (f : IsSharp A h C z σ) (M : Moves 𝒜 .univ) (pos : 0 < δ) (d : Dom A (δ • h) g) (nef : y.g ∈ A.nef)
include f pos d nef

theorem exists_step (small : C * δ ≤ 1 / 100) {s} (unit : ∀ X : 𝔸.Mod R, loss h g s (res y X) = 0) (b : σ.Between α β X) (lo : α ∈ Set.Icc (-(1 / 5)) 0) (hi : β ∈ Set.Icc 0 (1 / 5)) :
    ∃ I Q, IsExt I ((M.on 0).obj X) Q ∧ σ.Between (α - C * δ) (β + 2 * (C * δ)) I ∧ σ.above (-(π / 4)) Q ∧ Avoids y Q.obj ∧
      loss h g s X ≤ cost r 1 * (C * (14 * σ.proj 0 Q + 6 * (C * Frame.slope r * (δ * size h X)))) := by
  have C1 := f.one_le; have := pi_gt_three; have := cost_twist_constant_pos r 1; obtain ⟨⟨_, _⟩, _, _⟩ := And.intro lo hi
  have p : 0 < C * δ := by positivity
  have one : δ ≤ 1 := by nlinarith
  obtain ⟨Θ, comm, same, tri, -⟩ := exists_cone (𝔸 := 𝔸) (R := R) M g s
  have U := turns_of_rk p (by linarith) (f.rk_on M)
  have T := f.turns pos.le d.neg
  set X' := (tw 𝔸 R (-g)).obj X
  have e : (tw 𝔸 R g).obj X' ≅ X := twAdd (neg_add_cancel g) X ≪≫ twZero rfl X
  have t := (tri X').of_iso (.refl _) ((M.onTw g X').symm ≪≫ (M.on 0).mapIso e) (.refl _)
  have c := σ.cuts (-(π / 4)) (Θ X')
  obtain ⟨I, u, v⟩ := t.assoc' c.isExt
  have top : σ.below (1 / 4) (Θ X') := t.below₃ (U.below (T.below b.below)).mono (U.below b.below).mono
  have bot : σ.above (α - 2 * (C * δ) - π) (Θ X') := t.above₃ (U.above (T.above b.above)).mono (U.above b.above).mono
  refine ⟨I, _, v, ⟨v.above₁ (U.above b.above) c.above, u.below₂ (U.below (T.below b.below)).mono c.below.mono⟩, c.above, (spares_cut f (-(π / 4)) (Θ X')).2 nef (avoids_iff_res.2 ?_), ?_⟩
  · obtain ⟨_, i, ⟨j⟩⟩ := commutes_res comm y X'
    exact σ.mass_eq_zero.1 ((σ.mass_nonneg _).antisymm' (by grw [σ.mass_iso j, f.mass_le, same, ← (isSize_loss ..).iso i, unit, mul_zero]))
  have sector := σ.mass_mul_cos_le (θ := -(2 * π / 3)) (w := π / 2 - π / 12) (bot.between_lo (-(π / 4))).mono (by angles)
  have sine : 1 / 6 ≤ sin (π / 12) := (mul_le_sin (by angles) (by angles)).trans_eq' (by field_simp; norm_num)
  have add := σ.proj_additive (-(2 * π / 3))
  have slow := abs_le.1 (abs_tw_le f.ample add (by positivity) (fun X => (abs_proj ..).trans (f.mass_le X)) pos.le one d.neg X)
  have sum := add t
  simp only [f.proj_on, add.iso (twZero rfl _)] at sum
  rw [cos_pi_div_two_sub] at sector
  grw [← (isSize_loss ..).iso e, loss_tw f.ample.nef (d.of_le f.ample.nef one), ← same, f.le_mass]
  gcongr
  linarith [σ.mass_cuts c, add c.isExt, abs_le.1 (abs_proj σ (-(2 * π / 3)) (σ.hi (-(π / 4)) (Θ X'))), mul_le_mul_of_nonneg_left sine (σ.mass_nonneg (σ.lo (-(π / 4)) (Θ X'))),
    Rate.Fast.mass_le_two_mul (θ := 0) (top.between_hi (-(π / 4))).mono]

theorem exists_kill (K0 : 0 < K) (small : K * (C * δ) ≤ 1 / 100) (b : σ.Between (-(1 / 10)) (1 / 10) E) :
    ∃ n I Q, IsExt I ((M.on 0).obj^[n] E) Q ∧ σ.Between (-(1 / 5)) (1 / 5) I ∧ σ.above (-(π / 3)) Q ∧ Avoids y Q.obj ∧
      ∀ s, (∀ X : 𝔸.Mod R, loss h g s (res y X) = 0) → loss h g s I ≤ torsionSplittingConstantCost r C * (size h E / K) := by
  have C1 := f.one_le; have := pi_gt_three; have c0 := cost_twist_constant_pos r 1; have := slope_pos r; have := size_nonneg h E
  have p : 0 < C * δ := by positivity
  have less {n : ℕ} (l : n ≤ K) : 0 ≤ n * (C * δ) ∧ n * (C * δ) ≤ 1 / 100 := ⟨by positivity, by grw [l, small]⟩
  have first : C * δ ≤ 1 / 100 := by simpa using (less K0).2
  have U := turns_of_rk p (by linarith) (f.rk_on M)
  have eq : K * (size h E / K) = size h E := by field_simp
  by_contra! bad
  have main n (l : n ≤ K) : ∃ I Q, IsExt I ((M.on 0).obj^[n] E) Q ∧ σ.Between (-(1 / 10) - n * (C * δ)) (1 / 10 + 2 * (n * (C * δ))) I ∧ σ.above (-(π / 4) - n * (C * δ)) Q ∧
      Avoids y Q.obj ∧ σ.proj 0 I + n * (C * (size h E / K)) ≤ C * size h E := by
    induction n with
    | zero => exact ⟨E, 0, .id_zero E (isZero_zero _), by simpa using b, .zero (isZero_zero _), (avoidsClass y).zero (FinPart.isZero_iff.1 (isZero_zero _)),
        by simpa using (le_of_abs_le (abs_proj σ 0 E)).trans (f.mass_le E)⟩
    | succ n ih =>
    obtain ⟨⟨I, Q, t, i, q, a, le⟩, _, _⟩ := And.intro (ih (by omega)) (less (n := n) (by omega))
    obtain ⟨s, unit, big⟩ := bad n I Q t i.mono q.mono a
    obtain ⟨I', Q', u, i', q', a', loss⟩ := exists_step f M pos d nef first unit i ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    obtain ⟨T, v, w⟩ := u.assoc (t.map (M.on 0))
    push_cast
    refine ⟨I', T, by rwa [Function.iterate_succ_apply'], i'.mono, w.above₂ q'.mono (U.above q).mono, (avoidsClass y).ext₂ (FinPart.isExt_iff.1 w) a'
      (let ⟨_, i, ⟨j⟩⟩ := commutes_res (M.commutes_on 0) y Q; avoids_iff_res.2 (((M.on 0).map_isZero ((avoids_iff_res.1 a).of_iso i.symm)).of_iso j)), ?_⟩
    have sum := σ.proj_additive 0 u
    rw [f.proj_on, (σ.proj_additive 0).iso (twZero rfl _)] at sum
    suffices C * (size h E / K) ≤ σ.proj 0 Q' by linarith
    contrapose! big
    have : δ ≤ (K : ℝ)⁻¹ := by field_simp; nlinarith [mul_nonneg K.cast_nonneg pos.le]
    grw [loss, big, f.le_mass I, Rate.Fast.mass_le_two_mul (θ := 0) i.mono, (le_add_of_nonneg_right (by positivity)).trans le, this, torsionSplittingConstantCost]
    exact le_of_eq (by ring)
  obtain ⟨⟨I, Q, t, i, q, a, le⟩, _, _⟩ := And.intro (main K le_rfl) (less le_rfl)
  obtain ⟨s, -, big⟩ := bad K I Q t i.mono q.mono a
  have zero : IsZero I := σ.mass_eq_zero.1 ((σ.mass_nonneg _).antisymm' (by rw [mul_left_comm, eq] at le; linarith [Rate.Fast.mass_le_two_mul (θ := 0) i.mono]))
  rw [(isSize_loss ..).iso zero.isoZero, (isSize_loss ..).zero] at big
  exact big.not_ge (by unfold torsionSplittingConstantCost; positivity)

end FormsAsCovers.Summit.Far.Long
