import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.ConeRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset Filter Topology Transport
open Transport.Frame hiding IsLimit
open GenericFibreTheory.Rational (Ordinary onMod onModIso matSum)
open FormsAsCovers.Shear (tw)
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Rate (Moves)
open FormsAsCovers.Boundary.Hodge (mulBy)
open FormsAsCovers.Tests.Mods (Avoids avoidsClass)
open RamanujanBound.Axes.Large (comp_times)
open scoped ENNReal Polynomial Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r m : ℕ}
  {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} {R : Type} [Ring R] [BigLength R] {σ σ' : Stability (𝔸.Mod R)} {a g h k : G} {θ ε κ x c w C K : ℝ} {X Y Z E F : 𝔸.Mod R}
  {𝒟 : Set (GrMod 𝒜 (ModuleCat.{0} R) → G → ℝ≥0∞)} {z : Fin (r + 1) → ℂ} {y : Axes.Form 𝒜}

def Spares (A : Rich 𝔸) (F E : 𝔸.Mod R) : Prop := ∀ ⦃y : Axes.Form 𝒜⦄, y.g ∈ A.nef → Avoids y E.obj → Avoids y F.obj

theorem avoids_lo (f : IsSharp A h C z σ) (n : y.g ∈ A.nef) (k : Avoids y X.obj) : Avoids y (σ.lo θ X).obj := by
  have b := σ.below_lo θ X
  have comm {X Y : 𝔸.Mod R} (u : X ⟶ Y) : u ≫ mulBy y Y = mulBy y X ≫ (tw 𝔸 R y.g).map u := ObjectProperty.hom_ext _ (comp_times _)
  obtain ⟨u, e⟩ := (σ.isCut θ X).lift (f.up n b) ((tw 𝔸 R y.g).map (σ.loι θ X) ≫ k.iso.inv)
  replace e : u ≫ σ.loι θ X ≫ mulBy y X = _ := (Category.assoc ..).symm.trans (k.iso.eq_comp_inv.1 e)
  obtain ⟨v, w⟩ := (tw 𝔸 R y.g).map_surjective (u ≫ mulBy y _)
  obtain rfl : v = 𝟙 _ := b.hom_ext ((tw 𝔸 R y.g).map_injective (by rw [Functor.map_comp, w, Category.assoc, ← comm, e, Category.id_comp]))
  exact ((isFin _).ι.mapIso ⟨mulBy y _, u, b.hom_ext ((cancel_mono k.iso.hom).1 (show _ ≫ mulBy y X = _ ≫ mulBy y X by
    rw [Category.assoc, Category.assoc, e, Category.id_comp, comm])), w.symm.trans ((tw 𝔸 R y.g).map_id _)⟩).isIso_hom

theorem spares_cut (f : IsSharp A h C z σ) (θ X) : Spares A (σ.lo θ X) X ∧ Spares A (σ.hi θ X) X :=
  ⟨fun _ => avoids_lo f, fun y m a => (avoidsClass y).ext₂ (FinPart.isExt_iff.1 (σ.isExt θ X)).rot a ((avoidsClass y).shift _ (avoids_lo f m a))⟩

omit [Module ℝ G] in
theorem avoids_biproduct {ι : Type} [Fintype ι] {X : ι → 𝔸.Large R} (a : ∀ i, Avoids y (X i)) : Avoids y (⨁ X) := by
  have (i : ι) : IsIso ((X i).times y.cen y.g) := a i
  refine ⟨∑ i, (𝔸.twist R y.g).map (biproduct.π X i) ≫ inv ((X i).times y.cen y.g) ≫ biproduct.ι X i, ?_, ?_⟩
  · simp only [Preadditive.comp_sum, ← Category.assoc, ← comp_times]; simp
  · simp only [Preadditive.sum_comp, Category.assoc, comp_times (biproduct.ι X _), IsIso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_sum]; simp

theorem Spares.lens (L : Lens A σ θ ε k) : Spares A (L.on X) X := fun y _ a => by
  refine (avoidsClass y).iso (FinPart.shiftIso ..).symm ((avoidsClass y).shift _ ?_)
  induction L.V generalizing X with
  | nil => exact a
  | cons x V ih =>
  have on U : Avoids y (((onMod 𝔸 R).obj U).obj X).obj := (avoidsClass y).iso (matSum (onMod 𝔸 R ⋙ (evaluation _ _).obj X ⋙ (isFin _).ι) U).symm <|
    avoids_biproduct fun i => (avoidsClass y).iso ((isFin _).ι.mapIso ((onModIso 𝔸 R (U.X i)).app X)).symm (a.twist _)
  exact ih (X := Descent.cone (((onMod 𝔸 R).map x.hom).app X)) ((avoidsClass y).ext₂ (FinPart.isExt_iff.1 (Descent.ext_cone _)).rot (on _) ((avoidsClass y).shift _ (on _)))

def IsLimit (A : Rich 𝔸) (𝒟 : Set (GrMod 𝒜 (ModuleCat.{0} R) → G → ℝ≥0∞)) (h : G) (K c : ℝ) (E : 𝔸.Mod R) (P : G → ℝ) : Prop := ∃ (w : ℕ → ℝ) (F : ℕ → 𝔸.Mod R) (x : ℝ),
  (∀ n, Below A h c (w n) (F n) E ∧ IsNearlyRegularComplex A 𝒟 (K • h) (x * (1 / (n + 1)) / w n) (F n) ∧ Spares A (F n) E) ∧ Tendsto (fun n => w n • (F n).obj.chi) (hyperfilter ℕ) (𝓝 P)

theorem exists_light {𝒟 T} (d : ∀ δ ∈ 𝒟, IsDefect T δ) (b : Below A h c w F E) (n : IsNearlyRegularComplex A 𝒟 k (x / w) F) (s : Spares A F E) :
    ∃ w' ≤ 1, ∃ F', Below A h c w' F' E ∧ IsNearlyRegularComplex A 𝒟 k (x / w') F' ∧ Spares A F' E ∧ w' • F'.obj.chi = w • F.obj.chi := by
  obtain ⟨j, l⟩ := pow_unbounded_of_one_lt w one_lt_two
  induction j generalizing w F with
  | zero => exact ⟨w, l.le, F, b, n, s, rfl⟩
  | succ j ih =>
    have t := IsExt.biprod F F; have := b.pos
    obtain ⟨w', l, F', u, v, s, e⟩ := ih (w := w / 2) (F := F ⊞ F) ⟨half_pos b.1, b.2, by grw [(isSize_size h).le_add t, ← b.3]; linarith,
      fun s p q e => by grw [(isSize_loss ..).le_add t, ← b.4 s p q e]; linarith⟩ (fun a m => by
        rw [show x / (w / 2) = x / w + x / w by field_simp; ring]
        refine ⟨tail_iff.1 fun J l => le_trans ?_ (add_le_add (tail_iff.2 (n m).1 J l) (tail_iff.2 (n m).1 J l)),
          fun δ i => ((d δ i).stray_sum (Ordinary.spaces 𝔸 R [] 0) F F a).trans (add_le_add ((n m).2 δ i) ((n m).2 δ i))⟩
        exact (sum_le_sum fun j _ => have := preservesBinaryBiproducts_of_preservesBiproducts (Ordinary.spaces 𝔸 R [] j ⋙ GrMod.eval 𝒜 _ a)
          ((len_congr ((Ordinary.spaces 𝔸 R [] j ⋙ GrMod.eval 𝒜 _ a).mapBiprod F F)).trans (len_biprod ..)).le).trans sum_add_distrib.le)
      (fun y m a => (avoidsClass y).ext₂ (FinPart.isExt_iff.1 t) (s m a) (s m a)) (by rw [pow_succ] at l; linarith)
    exact ⟨w', l, F', u, v, s, e.trans (funext fun g => by simp only [Pi.smul_apply, smul_eq_mul, GenericFibreTheory.Test.additive_chi g t]; ring)⟩

variable (f : IsSharp A h C z σ) (f' : IsSharp A ((m : ℝ) • h) C z σ') (M : Moves 𝒜 .univ) (d : ∀ δ ∈ 𝒟, IsDefect {g | Dom A (κ • h) g} δ)
  (κ0 : 0 < κ) (small : C * κ ≤ 1 / 12) (m1 : (1 : ℝ) ≤ m) (t : IsExt X Y E)
  (seen : ∀ W ∈ [X, Y], Seen A σ 𝒟 (κ • h) ((2 * κ) • h) W ∧ σ.Between (-(2 * π / 3)) (π / 6) W)
include f f' M d κ0 small m1 t seen

set_option maxHeartbeats 800000 in
theorem exists_slices :
    ∃ Q : ℤ × Bool → G → ℝ, ∑ i ∈ near r, Q i = op h (turned z 1 (-(π / 4))) E.obj.chi ∧ ∀ i ∈ near r, op h ((.X - .C 1) ^ (r + 1)) (Q i) = 0 ∧
    ∀ (K T : ℝ) (s : ℕ), 0 ≤ K → K < s → s ≤ T → C * ((r + 5) * (K + s) / m) ≤ 3 / 4 →
      IsLimit A 𝒟 h K (2 * partCostConstant r m C * cost r T) E (op h (.X ^ s * turned z m (angle i)) (Q i)) := by
  have nef := f.ample.nef; have C1 := f.one_le; have := pi_gt_three
  have e0 (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  have e1 (n : ℕ) : (1 / (n + 1) : ℝ) ≤ 1 := div_le_self zero_le_one (by simp)
  choose _ L' c c0 second using fun n i => exists_second (v := (2 * κ) • h) f' d (y := κ / m) (by positivity) (by grw [← m1]; linarith)
    (by rw [smul_smul]; field_simp) (by module) (cos_angle i) (e0 n)
  choose c' c1 far using fun n b => f'.exists_far (𝒟 := 𝒟) (κ := 2 * κ / m) (cos_angle (0, b)) (by cases b <;> simp [angle, abs_le] <;> constructor <;> linarith) (e0 n) (by positivity)
  rw [show (2 * κ / m) • (m : ℝ) • h = (2 * κ) • h by rw [smul_smul]; field_simp] at far
  choose x x0 l l' using fun n => (((near r).eventually_all.2 fun i _ => Hall.Angles.Ordinary.small_mul (c n i) (e0 n)).and
    (eventually_all.2 fun b => Hall.Angles.Ordinary.small_mul (c' n b) (e0 n))).exists_gt
  have neat W w n := (seen W w).1.eventually_isNearlyRegularComplex f d κ0.le small (seen W w).2 (x0 n)
  choose ε ε0 ε1 obj577 obj578 using fun n => (eventually_mem_nhdsWithin.and (((eventually_le_nhds (e0 n)).filter_mono nhdsWithin_le_nhds).and
    ((neat X (by simp) n).and (neat Y (by simp) n)))).exists
  have L n := (f.lens (θ := -(π / 4)) (by simp) (ε0 n) κ0).some
  have w0 n := (L n).pos
  replace second n i := second n i (div_pos (x0 n) (w0 n)).le ((L n).ext t) (obj577 n _) (obj578 n _)
  replace far n b := far n b (div_pos (x0 n) (w0 n)).le ((L n).ext t) (obj577 n _) (obj578 n _)
  have below n := (L n).below f M ((ε1 n).trans (e1 n)) E
  have first g : Tendsto (fun n => (L n).w * ((L n).on E).obj.chi g) (hyperfilter ℕ) (𝓝 (op h (turned z 1 (-(π / 4))) E.obj.chi g)) := by
    rw [← IsSharp.proj_tw (A := A) (C := C) (σ := σ) (by simpa using f), ← tendsto_sub_nhds_zero_iff]
    exact tendsto_of_le fun n => ((L n).euler E g).trans ((mul_comm ..).trans_le (mul_le_mul_of_nonneg_left (ε1 n) (σ.mass_nonneg _)))
  obtain ⟨⟨w, ew⟩, Z, eZ⟩ : (∃ w : ℕ → ℝ, ∀ n, (L n).w = w n) ∧ ∃ Z : ℕ → _, ∀ n, (L n).on E = Z n := ⟨⟨_, fun _ => rfl⟩, _, fun _ => rfl⟩
  have spares n : Spares A (Z n) E := eZ n ▸ .lens (L n)
  simp only [ew, eZ] at w0 second far below first
  clear ew eZ L obj577 obj578 neat ε0 ε1 seen t
  obtain ⟨μ, mass⟩ : ∃ μ, ∀ n, w n * σ'.mass (Z n) ≤ μ := ⟨C * (cost r m * (lensCostConstant r C * size h E)), fun n => by
    have := w0 n; have := cost_twist_constant_pos r m
    grw [f'.mass_le, size_le nef (.refl f'.ample.nef), ← (below n).size]; linarith⟩
  have tmass {K : ℝ} {g} (d : Dom A (K • (m : ℝ) • h) g) n θ : w n * σ'.mass ((tw 𝔸 R g).obj (quadrant σ' θ (Z n))) ≤ C * cost r K * C * μ := by
    have := w0 n; have := cost_twist_constant_pos r K
    grw [f'.mass_tw d, f'.le_mass, quadrant, σ'.mass_hi_le, σ'.mass_lo_le, ← mass n]; linarith
  have chi {K : ℝ} {g} (d : Dom A (K • (m : ℝ) • h) g) (X : 𝔸.Mod R) : |X.obj.chi g| ≤ cost r K * C * σ'.mass X := by
    have := cost_twist_constant_pos r K; grw [abs_chi_le_row, row_le f'.ample.nef d, f'.le_mass, mul_assoc]
  choose K dom using fun g => (f'.ample.eventually g).exists
  have this i g : ∃ q, Tendsto (fun n => w n * (quadrant σ' (angle i) (Z n)).obj.chi g) (hyperfilter ℕ) (𝓝 q) :=
    ((isCompact_closedBall (0 : ℝ) (cost r (K g) * C * μ)).ultrafilter_le_nhds' ((hyperfilter ℕ).map _) (Eventually.of_forall (f := (hyperfilter ℕ).1) fun n => by
      have := w0 n; have := cost_twist_constant_pos r (K g)
      refine mem_closedBall_zero_iff.2 ?_
      grw [norm_eq_abs, abs_mul, abs_of_pos (w0 n), chi (dom g), quadrant, σ'.mass_hi_le, σ'.mass_lo_le, ← mass n]; linarith)).imp fun _ => And.right
  choose Q lim using this
  have lims i : Tendsto (fun n => w n • (quadrant σ' (angle i) (Z n)).obj.chi) (hyperfilter ℕ) (𝓝 (Q i)) := tendsto_pi_nhds.2 (lim i)
  refine ⟨Q, funext fun g => ?_, fun i mem => ⟨tendsto_nhds_unique (((op h _).continuous.tendsto _).comp (lims i))
    (tendsto_const_nhds.congr fun n => by rw [Function.comp_apply, map_smul, op_chi nef, smul_zero]), fun K' T s K0 lt le long => ?_⟩⟩
  · rw [Finset.sum_apply, eq_comm, ← sub_eq_zero]
    refine tendsto_nhds_unique ((first g).sub (tendsto_finsetSum _ fun i _ => lim i g)) (tendsto_of_le (c := cost r (K g) * C * 4 * (μ + 1)) fun n => ?_)
    obtain ⟨N, e, big⟩ := ((sum_quadrant σ' (GenericFibreTheory.Test.additive_chi g) (Z n)).and (eventually_ge_atTop (6 * r + 9))).exists
    have := w0 n; have := cost_twist_constant_pos r (K g)
    have one θ : |(quadrant σ' θ (Z n)).obj.chi g| ≤ cost r (K g) * C * (2 * σ'.rk θ (Z n)) := by
      grw [chi (dom g), Rate.Fast.mass_le_two_mul (θ := θ) (between_quadrant ..).mono, ← σ'.rk_eq_proj (between_quadrant ..).mono, quadrant, σ'.rk_hi_le, σ'.rk_lo_le]
    have two b : w n * ∑ j ∈ Icc (-N : ℤ) N \ Icc (-(6 * r + 9) : ℤ) (6 * r + 9), σ'.rk (angle (j, b)) (Z n) ≤ (μ + 1) * (1 / (n + 1)) := by
      rw [sum_congr rfl fun j _ => by rw [show angle (j, b) = angle (0, b) + j * π by simp [angle]]]
      grw [far n b _ fun j m => by simp at m; grind, add_one_mul, ← mass n, mul_add]
      exact add_le_add (by linarith) (le_of_eq_of_le (by field_simp) (l' n b).le)
    beta_reduce at e
    rw [← mul_sum, ← mul_sub, abs_mul, abs_of_pos (w0 n), ← e, near, sum_product, sum_product, ← sum_sdiff_eq_sub (Icc_subset_Icc (by omega) (by omega)), sum_comm]
    grw [Fintype.sum_bool, abs_add_le, abs_sum_le_sum_abs, abs_sum_le_sum_abs, sum_le_sum fun _ _ => one _, sum_le_sum fun _ _ => one _]
    simp only [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (add_le_add (two true) (two false)) (show 0 ≤ cost r (K g) * C by positivity)]
  obtain ⟨y, l₁, l₂⟩ := exists_ge_ge (C * cost r ((r + 5) * (K' + s) / m) * C * μ) (1 + 2 * (C * cost r (κ / m) * C * μ))
  refine ⟨fun n => w n * (L' n i).w, fun n => (tw 𝔸 R ((s : ℝ) • h)).obj ((L' n i).on (quadrant σ' (angle i) (Z n))), (r + 1 + defectConstantCost r) * y, fun n => ⟨?_, ?_,
    fun _ m a => (Spares.lens (L' n i) m ((spares_cut f' _ _).2 m ((spares_cut f' _ _).1 m (spares n m a)))).twist _⟩, ?_⟩
  · have := (Below.twist nef (.of_abs (x := s) nef ((Nat.abs_cast s).trans_le le)) _).trans
      (((((L' n i).below f' M (e1 n) _).trans (f'.quadrant M (angle i) (Z n))).of_smul nef m1).trans (below n))
    rwa [mul_one, one_mul] at this
  · have p := mul_pos (w0 n) (L' n i).pos; have := w0 n; have := cost_twist_constant_pos r (κ / m)
    rw [mul_assoc, mul_div_assoc]
    refine neat_twist_of_irreg_le d f.ample lt (fun a e => (le_div_iff₀' p).2 ?_) fun δ e => (le_div_iff₀' p).2 ?_
    · replace e : Dom A (((r + 5) * (K' + s) / m) • (m : ℝ) • h) a := by rwa [smul_smul, div_mul_cancel₀ _ (by positivity)]
      grw [mul_assoc, (L' n i).irreg_le (((f'.turns (by positivity) e).between (between_quadrant ..)).mono (by linarith) (by linarith)), mul_left_comm, tmass e, l₁, mul_comm]
    · grw [mul_assoc, second n i δ e, ← l₂, one_add_mul, ← mass n, mul_add]
      exact add_le_add (le_of_eq_of_le (by field_simp) (l n i mem).le) (by linarith)
  refine tendsto_pi_nhds.2 fun g => ?_
  have e := (tendsto_pi_nhds.1 (((op h (turned z m (angle i))).continuous.tendsto _).comp (lims i)) (g + s • h)).add <|
    tendsto_of_le (f := fun n => w n * ((L' n i).w * ((L' n i).on (quadrant σ' (angle i) (Z n))).obj.chi (g + s • h) -
      σ'.proj (angle i) ((tw 𝔸 R (g + s • h)).obj (quadrant σ' (angle i) (Z n)))))
      (c := C * cost r (K (g + s • h)) * C * μ) fun n => by
        have := w0 n
        grw [abs_mul, abs_of_pos this, (L' n i).euler, mul_left_comm, tmass (dom _), mul_comm]
  rw [map_mul]
  convert e using 2
  · simp only [Pi.smul_apply, smul_eq_mul, chi_shift, Function.comp_apply, map_smul, f'.proj_tw, Nat.cast_smul_eq_nsmul]; ring
  · exact (op_pow ..).trans (add_zero _).symm

end FormsAsCovers.Summit.Far.Long
