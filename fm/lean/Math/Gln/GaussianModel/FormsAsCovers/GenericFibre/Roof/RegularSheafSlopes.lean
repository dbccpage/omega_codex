import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.StandardCondition

noncomputable section
namespace FormsAsCovers.GenericFibreTheory.Roofs
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes FormsAsCovers.Shear FormsAsCovers.Labels

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] {E : D} {a b θ w : ℝ} {r : ℕ}

theorem nonpos_of_thin {ζ : D → ℝ} (add : TriAdditive ζ) (l : a ≤ b) (e : σ.Between a b E)
    (h : ∀ w ∈ Ioc (0 : ℝ) 1, ∀ θ ∈ Icc a b, ∀ E, σ.Between (θ - w) θ E → ζ E ≤ 2 * w * σ.mass E) : ζ E ≤ 0 := by
  refine ge_of_tendsto (x := nhdsWithin (0 : ℝ) (Ioi 0)) (f := fun w => 2 * w * σ.mass E)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (Filter.mem_of_superset (Ioc_mem_nhdsGT one_pos) fun w m => ?_)
  exact e.induction (P := fun E => ζ E ≤ 2 * w * σ.mass E) m.1 l (fun s t E _ _ _ _ k => h w m t ⟨by linarith, ‹_›⟩ E k.mono)
    fun _ _ _ _ c p q => by rw [add c.1, σ.mass_cuts c]; linarith

theorem mass_le_proj (e : σ.Between (θ - 1) (θ + 1) E) : σ.mass E ≤ 2 * σ.proj θ E := by
  have := pi_gt_three
  have := σ.mass_mul_cos_le (θ := θ) (w := π / 3) e.mono (by angles)
  rw [cos_pi_div_three] at this; linarith

theorem rank_eq_frame (σ : Stability D) (θ : ℝ) (E : D) : Shear.rank σ E = cos θ * σ.proj θ E + sin θ * σ.proj (θ - π / 2) E := by
  simp only [Shear.rank, Stability.proj, cos_sub_pi_div_two, sin_sub_pi_div_two]
  linear_combination -(σ.Z E).re * cos_sq_add_sin_sq θ

theorem proj_thin (e : σ.Between (θ - w) θ E) (m : w ∈ Ioc 0 1) : σ.proj (θ - π / 2) E ∈ Icc 0 (w * σ.mass E) := by
  have := pi_gt_three; have := m.1; have := m.2
  refine ⟨σ.proj_nonneg e.mono, ?_⟩
  by_cases z : IsZero E
  · rw [(σ.proj_additive _).zero z, σ.mass_zero z, mul_zero]
  obtain ⟨-, t, ⟨p, q⟩, k⟩ := σ.proj_sector e z
  rw [k, show t - (θ - π / 2) = π / 2 - (θ - t) by ring, cos_pi_div_two_sub, mul_comm]
  exact mul_le_mul ((sin_le (by linarith)).trans (by linarith)) (σ.norm_Z_le E) (norm_nonneg _) m.1.le

theorem slopes_of_close (up : ∀ {θ E}, σ.below θ E → σ.below θ (F.obj E)) (low : σ.Lowers σ.toSlicing F.obj 1)
    (close : ∀ θ E, |σ.proj θ E - σ.proj θ (F.obj E)| ≤ 1 / 4 * σ.mass E) (e : σ.Between (-1) 1 E) :
    Slopes σ (fun E => Shear.rank σ (F.obj E)) (1 / 2) 2 E := by
  have := pi_gt_three
  have add := rank_additive σ
  have mid {E} (e : σ.Between (-1) 1 E) : Shear.rank σ E / 2 ≤ Shear.rank σ (F.obj E) ∧ Shear.rank σ (F.obj E) ≤ 2 * Shear.rank σ E := by
    rw [rank_eq_proj]
    constructor <;> linarith [abs_le.1 (close 0 E), mass_le_proj (θ := 0) e.mono, σ.mass_nonneg E]
  have thin {w θ E} (m : w ∈ Ioc (0 : ℝ) 1) (l : θ ∈ Icc (-(π / 2)) (π / 2)) (e : σ.Between (θ - w) θ E) :
      |sin θ * σ.proj (θ - π / 2) E| ≤ w * σ.mass E ∧ 0 ≤ σ.proj (θ - π / 2) (F.obj E) ∧
        cos θ * σ.proj θ E ≤ cos θ * (2 * σ.proj θ (F.obj E)) ∧ cos θ * σ.proj θ (F.obj E) ≤ cos θ * (2 * σ.proj θ E) := by
    have := m.2
    refine ⟨?_, σ.proj_nonneg ⟨(low e.1).mono, (up e.2).mono⟩, ?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg (proj_thin e m).1]; exact (mul_le_of_le_one_left (proj_thin e m).1 (abs_sin_le_one θ)).trans (proj_thin e m).2
    all_goals
      refine mul_le_mul_of_nonneg_left ?_ (cos_nonneg_of_mem_Icc l)
      linarith [abs_le.1 (close θ E), mass_le_proj (θ := θ) e.mono, σ.mass_nonneg E]
  refine ⟨e.mono, fun {A B} t x y => ?_, fun {A B} t x y => ?_⟩
  · have c := σ.isExt 0 A
    have := nonpos_of_thin (ζ := fun E => Shear.rank σ E - 2 * Shear.rank σ (F.obj E)) (fun _ _ _ t => by linarith [add t, add (t.map F)])
      (by angles) (x.2.between_hi 0) fun w m θ l E e => by
      obtain ⟨p, q, k, -⟩ := thin m ⟨by linarith [l.1], l.2⟩ e
      simp only [rank_eq_frame σ θ]
      linarith [abs_le.1 p, mul_nonneg (sin_nonneg_of_nonneg_of_le_pi l.1 (by linarith [l.2])) q]
    linarith [add c, add (c.map F), (mid ((t.above₁ e.1 y.1).between_lo 0).mono).1]
  have c := σ.isExt 0 B
  have := nonpos_of_thin (ζ := fun E => Shear.rank σ (F.obj E) - 2 * Shear.rank σ E) (fun _ _ _ t => by linarith [add t, add (t.map F)])
    (by angles) (y.1.between_lo 0) fun w m θ l E e => by
    obtain ⟨p, q, -, k⟩ := thin m ⟨l.1, by linarith [l.2]⟩ e
    simp only [rank_eq_frame σ θ]
    linarith [abs_le.1 p, mul_nonpos_of_nonpos_of_nonneg (sin_nonpos_of_nonpos_of_neg_pi_le l.2 (by linarith [l.1])) q]
  linarith [add c, add (c.map F), (mid ((t.below₃ x.2 e.2).between_hi 0).mono).2]

theorem mass_biproduct_le (σ : Stability D) : ∀ {n} (A : Fin n → D), σ.mass (⨁ A) ≤ ∑ i, σ.mass (A i)
  | 0, A => (σ.mass_zero ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ nofun))).le
  | n + 1, A => by
    obtain ⟨C, ⟨i⟩⟩ := exists_biprod_of_retract ⟨biprod.lift (biproduct.π A 0) (biproduct.lift fun i : Fin n => biproduct.π A i.succ),
      biprod.desc (biproduct.ι A 0) (biproduct.desc fun i : Fin n => biproduct.ι A i.succ), by
        rw [biprod.lift_desc, biproduct.lift_desc, ← biproduct.total, Fin.sum_univ_succ]⟩
    have := σ.mass_iso i
    rw [σ.mass_biprod, σ.mass_biprod] at this
    rw [Fin.sum_univ_succ]; linarith [mass_biproduct_le σ fun i : Fin n => A i.succ, σ.mass_nonneg C]

theorem mass_twist_le {P : Perfect D r} (pos : P.Positive σ) (slow : σ.Raises σ.toSlicing (P.T (-1)).obj (1 / 2)) (m : a ∈ Icc 0 1) (E : D) :
    σ.mass ((P.T a).obj E) ≤ 2 * (r + 1) * σ.mass E := by
  have := pi_gt_three
  replace slow : σ.Raises σ.toSlicing (P.T (-a)).obj (1 / 2) := (pos.raises slow 1 (by simpa using m.2)).mono
  refine σ.thin_induction (P := fun E => σ.mass ((P.T a).obj E) ≤ 2 * (r + 1) * σ.mass E) one_half_pos (fun θ E e => ?_)
    (fun _ _ _ _ c p q => by rw [σ.mass_cuts c]; linarith [σ.isNorm.le_add (c.1.map (P.T a))]) E
  have k : σ.Between (θ - 1) (θ + 1) ((P.T a).obj E) := ⟨(Perfect.lowers_of_raises slow (neg_add_cancel a) e.1).mono, (pos m.1 e.2).mono⟩
  obtain ⟨s, -, gen⟩ := P.gen_step σ m.1 (zero_add a)
  obtain ⟨Q, q, t⟩ := IsTri.cone (biproduct.desc fun i => (s i).app E)
  have z := gen (q ≫ σ.hiπ (θ - π / 2) Q) (fun j => (pos.raises slow (j + 1) (by push_cast; linarith) e.2).mono (by
    push_cast; nlinarith [j.cast_nonneg (α := ℝ)])) (σ.above_hi ..) fun i => by simpa using biproduct.ι _ i ≫= t.zero_assoc (σ.hiπ (θ - π / 2) Q)
  have b : σ.below (θ + 1 / 2) (⨁ fun _ : Fin (r + 1) => (P.T 0).obj E) := σ.below_iff.2 fun _ h f =>
    biproduct.hom_ext' _ _ fun _ => ((e.2.of_iso (P.unit.app E).symm).perp h le_rfl _).trans comp_zero.symm
  replace z : σ.hiπ (θ - π / 2) Q = 0 := t.cancel_right ((b.shift (θ := θ - π / 2) 1).perp (σ.above_hi ..)) (by simpa)
  have l := σ.rk_le₂ t.isExt θ
  rw [σ.rk_of_below (E := Q) (a := θ - π / 2) (isZero_hi.1 (Perp.isZero fun _ => (σ.above_hi ..).hom_ext (by simp [z]))), σ.rk_eq_proj k.mono] at l
  have s := (σ.rk_le_mass θ _).trans (mass_biproduct_le σ fun _ : Fin (r + 1) => (P.T 0).obj E)
  rw [Finset.sum_const, σ.mass_iso (P.unit.app E), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ, Functor.id_obj] at s
  linarith [mass_le_proj k]

end

theorem exists_slopes (r n : ℕ) [NeZero r] : ∃ v, ∀ s : Scale r, v ≤ s.v → ∀ {G B S : Type} [AddCommGroup G] [Module ℝ G] [DecidableEq G] [Ring B] [SetLike S B]
    [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} (_ : Tests.Ample 𝔸) {R : Type} [Ring R] [Algebra ℚ R] [BigLength R]
    {σ : Stability (𝔸.Mod R)}, Standard s σ → ∀ E, σ.Between (-1) 1 E → Slopes σ (fun E => Shear.rank σ ((tw 𝔸 R (n • 𝔸.h)).obj E)) (1 / 2) 2 E := by
  obtain ⟨N, p, l⟩ := ((Filter.eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (2 * (2 ^ (r + 1) - 1) * (2 * (r + 1)) : ℝ)).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  refine ⟨(r + 1) * N * n + n + 1, fun s big G B S _ _ _ _ _ _ 𝒜 _ 𝔸 A R _ _ _ σ h E e => ?_⟩
  have := s.le; have := pi_gt_three
  have down {m : ℕ} (b : m ≤ s.v) : σ.Raises σ.toSlicing (tw 𝔸 R (-(m • 𝔸.h))).obj s.ε :=
    (show (-m : ℤ) • 𝔸.h = -(m • 𝔸.h) by simp) ▸ (h.turns_twist (n := -m) (by simpa)).1
  have up {g θ E} (k : g ∈ A.nef) : σ.below θ E → σ.below θ ((tw 𝔸 R g).obj E) :=
    A.below (Raises.mono (one_nsmul 𝔸.h ▸ down (m := 1) (by omega) : σ.Raises _ (tw 𝔸 R (-𝔸.h)).obj s.ε)) k
  have nef := nsmul_mem A.mem ((r + 1) * N * n)
  have slow : σ.Raises σ.toSlicing (tw 𝔸 R ((-1 : ℝ) • ((r + 1) * N * n) • 𝔸.h)).obj (1 / 2) := by rw [neg_one_smul]; exact (down (by omega)).mono
  refine slopes_of_close (up (nsmul_mem A.mem n)) (natCast_zsmul 𝔸.h n ▸ ((h.turns_twist (n := n) (by simp; omega)).mono (by linarith)).2) (fun θ E => ?_) e
  have := (perfect R A nef).abs_twist_sub_le (isTest_proj σ θ) (fun a m => mass_twist_le (P := perfect R A nef) (fun _ _ _ p => up (A.nef.smul_mem p nef)) slow m) p E
  rw [perfect_T, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ ((r + 1) * N), inv_smul_smul₀ (by positivity)] at this
  exact this.trans (mul_le_mul_of_nonneg_right l (σ.mass_nonneg E))

theorem slopes_tilt {G B S : Type} [AddCommGroup G] [Module ℝ G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
    {r n : ℕ} {𝔸 : Axes 𝒜 r} {A : Tests.Ample 𝔸} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {σ : Stability (𝔸.Mod R)} {β steps E}
    (fit : (perfect R A (nsmul_mem A.mem n)).Fits σ β steps) {J : Type} (d : J → ℝ) (mem) {first last} (zero : d first = 0) (one : d last = 1)
    (h : Slopes σ (fun E => Shear.rank σ ((tw 𝔸 R (n • 𝔸.h)).obj E)) (1 / 2) 2 E) : Slopes σ ((fit.twists d mem zero one).tilt 0) (1 / 2) 2 E := by
  convert h using 2
  rw [Twists.tilt, Perfect.Fits.twists_T, Perfect.Fits.twists_last, one, perfect_T, one_smul, zero_mul, sub_zero]

end FormsAsCovers.GenericFibreTheory.Roofs
