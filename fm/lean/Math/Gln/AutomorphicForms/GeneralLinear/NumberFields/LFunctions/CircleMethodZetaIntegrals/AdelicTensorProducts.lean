import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.BasicFunctions

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
namespace LocalTensorProducts

def part (v : Place E) (X : Mat r r E) : Mv r v := fun i j => ev v (X i j)
def Off (S : Finset (Place E)) (X : Mat r r E) : Prop := ∀ v ∉ S, ‖part v X‖ ≤ 1

theorem norm_le_iff {v : Place E} {x : Mv r v} {t : ℝ} (ht : 0 ≤ t) : ‖x‖ ≤ t ↔ ∀ i j, ‖x i j‖ ≤ t := by
  simp only [pi_norm_le_iff_of_nonneg ht]

theorem entry_le {v : Place E} (x : Mv r v) (i j : Fin r) : ‖x i j‖ ≤ ‖x‖ := (norm_le_iff (norm_nonneg x)).1 le_rfl i j

theorem exists_finset {P : Place E → Prop} (h : ∀ᶠ v in cofinite, P v) : ∃ S : Finset (Place E), ∀ v ∉ S, P v :=
  ⟨(eventually_cofinite.1 h).toFinset, fun v hv => by simpa using hv⟩

theorem truncatedLocalMatrixCharacter_zero (v : Place E) (x : Mv r v) : truncatedLocalMatrixCharacter v (0 : Mat r r E) x = if ‖x‖ ≤ 1 then 1 else 0 := by
  have : (0 : Mat r r E).map (ev v) = 0 := by ext i j; simp
  simp [truncatedLocalMatrixCharacter, this]

theorem eventually_part (X : Mat r r E) : ∀ᶠ v in cofinite, ‖part v X‖ ≤ 1 := by
  simp only [norm_le_iff zero_le_one, eventually_all]
  exact fun i j => eventually_norm_le _

theorem finprod_eq {S : Finset (Place E)} {b : Place E → ℂ} (X : Mat r r E) (h : ∀ v ∉ S, b v = if ‖part v X‖ ≤ 1 then 1 else 0) :
    ∏ᶠ v, b v = (∏ v ∈ S, b v) * if Off S X then 1 else 0 := by
  split_ifs with ho
  · rw [mul_one]
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    by_contra hS
    exact hv (by rw [h v hS, if_pos (ho v hS)])
  · rw [mul_zero]
    simp only [Off, not_forall] at ho
    obtain ⟨v, hv, hx⟩ := ho
    refine finprod_eq_zero _ v (by rw [h v hv, if_neg hx]) ?_
    refine (S.finite_toSet.union (eventually_part X)).subset fun w hw => ?_
    by_contra hn
    simp only [Set.mem_union, not_or, Finset.mem_coe, Set.mem_compl_iff, not_not, Set.mem_setOf_eq] at hn
    exact hw (by rw [h w hn.1, if_pos hn.2])

theorem mp_curry {X : Type} [MeasureSpace X] [SigmaFinite (volume : Measure X)] (a b : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin a) (Fin b) X) volume volume := by
  have h : MeasurePreserving (MeasurableEquiv.curry (Fin a) (Fin b) X).symm volume volume := by
    refine ⟨(MeasurableEquiv.curry _ _ _).symm.measurable, ?_⟩
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [MeasurableEquiv.map_apply]
    have : (MeasurableEquiv.curry (Fin a) (Fin b) X).symm ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
      ext v; simp [MeasurableEquiv.coe_curry_symm, Prod.forall]
    rw [this, volume_pi_pi]; simp_rw [volume_pi_pi]
    rw [Fintype.prod_prod_type]
  exact h.symm _

theorem volume_unit (v : Place E) : volume {x : Mv r v | ‖x‖ ≤ 1} = 1 := by
  have : {x : Mv r v | ‖x‖ ≤ 1} = Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 1 := by
    ext x; simp [norm_le_iff]
  rw [this, volume_pi_pi]; simp_rw [volume_pi_pi]
  simp [RamanujanBound.Change.volume_ball]

theorem meas_ball (v : Place E) (t : ℝ) : MeasurableSet {x : Mv r v | ‖x‖ ≤ t} :=
  (isClosed_le continuous_norm continuous_const).measurableSet

theorem integral_unit (v : Place E) : ∫ x : Mv r v, (if ‖x‖ ≤ 1 then 1 else 0 : ℂ) = 1 := by
  have := integral_indicator (μ := volume) (f := fun _ => (1 : ℂ)) (meas_ball (r := r) v 1)
  simp only [Set.indicator, Set.mem_setOf_eq] at this
  rw [this]; simp [Measure.real, volume_unit]

def tens (φ : RealMat r r E → ℂ) (S : Finset (Place E)) (a : ∀ v : Place E, Mv r v → ℂ) (X : Mat r r E) : ℂ :=
  φ (realMat X) * ((∏ v ∈ S, a v (part v X)) * if Off S X then 1 else 0)

theorem integral_tens (φ : RealMat r r E → ℂ) (S : Finset (Place E)) (a : ∀ v : Place E, Mv r v → ℂ) :
    ∫ y : Fin r × Fin r → Adele E, tens φ S a (of y.curry) =
      (∏ v ∈ S, ∫ x, a v x) * ∫ y : Fin r × Fin r → Adele E, tens φ ∅ a (of y.curry) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert v S hv ih =>
    obtain ⟨z, hz⟩ := exists_factor (v := v) (G := fun y : Fin r × Fin r → Adele E =>
      φ (realMat (of y.curry)) * ((∏ w ∈ S, a w (part w (of y.curry))) * if Off (insert v S) (of y.curry) then 1 else 0)) (by
        intro x y
        have h1 : realMat (of (Function.curry fun i => adeleAt v (x i) + y i)) = realMat (of y.curry) := by
          funext p; simp [realMat, arch_adeleAt]
        have h2 : ∀ w ≠ v, part w (of (Function.curry fun i => adeleAt v (x i) + y i)) = part w (of y.curry) := by
          intro w hw; funext i j; simp [part, ev_adeleAt_ne hw]
        have h3 : Off (insert v S) (of (Function.curry fun i => adeleAt v (x i) + y i)) ↔ Off (insert v S) (of y.curry) :=
          forall₂_congr fun w hw => by rw [h2 w (fun h => hw (by simp [h]))]
        simp only [h1, h3]
        rw [Finset.prod_congr rfl fun w hw => by rw [h2 w (fun h => hv (h ▸ hw))]])
    have hc : ∀ b : Mv r v → ℂ, ∫ x : Fin r × Fin r → Loc v, b x.curry = ∫ x, b x := fun b =>
      (mp_curry r r).integral_comp' b
    have e1 := hz fun x => a v x.curry
    have e2 := hz fun x => if ‖(x.curry : Mv r v)‖ ≤ 1 then 1 else 0
    rw [hc] at e1
    rw [hc fun x => if ‖x‖ ≤ 1 then 1 else 0, integral_unit, one_mul] at e2
    rw [Finset.prod_insert hv, mul_assoc, ← ih]
    convert e1 using 2
    · funext y; rw [tens, Finset.prod_insert hv]
      have : part v (of y.curry) = Function.curry fun i => ev v (y i) := rfl
      rw [this]; ring
    · rw [← e2]; congr 1; funext y
      have : (Function.curry fun i => ev v (y i)) = part v (of y.curry) := rfl
      rw [this, tens]
      have : Off S (of y.curry) ↔ ‖part v (of y.curry)‖ ≤ 1 ∧ Off (insert v S) (of y.curry) := by
        refine ⟨fun h => ⟨h v hv, fun w hw => h w fun h' => hw (by simp [h'])⟩, fun h w hw => ?_⟩
        by_cases e : w = v
        · subst e; exact h.1
        · exact h.2 w (by simp [e, hw])
      simp only [this]
      by_cases h1 : ‖part v (of y.curry)‖ ≤ 1 <;> simp [h1]

theorem off_empty (X : Mat r r E) : Off ∅ X ↔ ∀ i j, X i j ∈ integral E := by
  simp only [Off, norm_le_iff zero_le_one, mem_integral, Finset.notMem_empty, not_false_eq_true, forall_true_left, part]
  exact ⟨fun h i j v => h v i j, fun h v i j => h i j v⟩

theorem integral_empty (r : ℕ) : ∃ c > (0 : ℝ), ∀ (φ : RealMat r r E → ℂ) (a : ∀ v : Place E, Mv r v → ℂ),
    ∫ y : Fin r × Fin r → Adele E, tens φ ∅ a (of y.curry) = c * ∫ x, φ x := by
  refine ⟨(covol E)⁻¹ ^ (r * r), pow_pos (inv_pos.2 (covol_pos E)) _, fun φ a => ?_⟩
  rw [integral_split_pi]
  have : ∀ p : (Fin r × Fin r → mixedEmbedding.mixedSpace E) × (Fin r × Fin r → Adele E), tens φ ∅ a (of (joinArch p).curry) =
      φ p.1 * (Set.univ.pi fun _ => (integral E : Set (Adele E))).indicator (fun _ => (1 : ℂ)) p.2 := by
    intro p
    have : realMat (of (joinArch p).curry) = p.1 := by funext q; simp [realMat, joinArch, arch_withArch]
    simp [tens, this, off_empty, joinArch, withArch_mem_integral, Set.indicator]
  simp_rw [this]
  rw [integral_prod_mul φ, integral_indicator (MeasurableSet.univ_pi fun _ => isOpen_integral.measurableSet), mul_comm]
  congr 1
  simp [Measure.real, Measure.pi_pi, finVol_integral, ENNReal.toReal_ofReal (inv_pos.2 (covol_pos E)).le]

theorem psi_at {v : Place E} {x : Loc v} (hx : ‖x‖ ≤ 1) : psi (adeleAt v x) = 1 := psi_adeleAt hx

theorem norm_trace_le {v : Place E} {x y : Mv r v} {s t : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ t) : ‖(of x * of y).trace‖ ≤ s * t := by
  have hs := (norm_nonneg _).trans hx
  have ht := (norm_nonneg _).trans hy
  rw [norm_le_iff hs] at hx; rw [norm_le_iff ht] at hy
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, of_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul]; gcongr; exacts [hx _ _, hy _ _]

theorem ft_localMatrixCharacter_zero_of_norm_le_one {v : Place E} {y : Mv r v} (hy : ‖y‖ ≤ 1) : ft (truncatedLocalMatrixCharacter v 0) y = 1 := by
  rw [ft, ← integral_unit (r := r) v]
  congr 1; funext x
  rw [truncatedLocalMatrixCharacter_zero]
  split_ifs with hx
  · rw [psi_at (by simpa using norm_trace_le hx hy)]; simp
  · simp

theorem ev_trace (v : Place E) (Y X : Mat r r E) : ev v (-(Y * X).trace) = -(of (part v X) * of (part v Y)).trace := by
  rw [Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.mul_apply, part]

theorem tens_psi (φ : RealMat r r E → ℂ) {S : Finset (Place E)} (a : ∀ v : Place E, Mv r v → ℂ) {Y : Mat r r E} (hY : Off S Y) (X : Mat r r E) :
    tens φ S a X * psi (-(Y * X).trace) =
      tens (archMatrixCharacterTwist φ (-Y)) S (fun v x => a v x * psi (adeleAt v (-(of x * of (part v Y)).trace))) X := by
  by_cases hX : Off S X
  · have := psi_eq_prod (z := -(Y * X).trace) (S := S) fun v hv => by
      rw [ev_trace]; simpa using norm_trace_le (hX v hv) (hY v hv)
    have h2 : arch (-(Y * X).trace) = ((-Y).map arch * of (realMat X).curry).trace := by
      simp [Matrix.trace, Matrix.mul_apply, realMat]
    rw [this, h2]
    simp only [tens, archMatrixCharacterTwist, if_pos hX, Finset.prod_mul_distrib, ev_trace]
    rw [Circle.coe_mul, show ∀ b : Place E → Circle, ((∏ v ∈ S, b v : Circle) : ℂ) = ∏ v ∈ S, (b v : ℂ) from fun b => map_prod Circle.coeHom b S]
    have : ∀ (v : Place E) (x : Loc v), RankTwoForms.Statement.adeleAt v x = adeleAt v x := fun _ _ => rfl
    simp only [this]; ring
  · simp [tens, hX]

theorem step_uniform {v : Place E} {Ψ : Mv r v → ℂ} (h : IsStep Ψ) :
    ∃ ε > (0 : ℝ), (∀ x u, ‖u‖ < ε → Ψ (x + u) = Ψ x) ∧ ∀ x, Ψ x ≠ 0 → ‖x‖ * ε ≤ 1 := by
  obtain ⟨δ, hδ, H⟩ := lebesgue_number_lemma_of_metric (c := fun z : ℂ => Ψ ⁻¹' {z}) h.2.isCompact (fun z => h.1 _)
    fun x _ => Set.mem_iUnion.2 ⟨Ψ x, rfl⟩
  obtain ⟨R, hR, hb⟩ := h.2.isCompact.isBounded.exists_pos_norm_le
  have key : ∀ x y, x ∈ tsupport Ψ → dist y x < δ → Ψ y = Ψ x := fun x y hx hd => by
    obtain ⟨z, hz⟩ := H x hx
    exact (hz hd).trans (hz (Metric.mem_ball_self hδ)).symm
  refine ⟨min δ R⁻¹, by positivity, fun x u hu => ?_, fun x hx => ?_⟩
  · have hu' := hu.trans_le (min_le_left _ _)
    by_cases h1 : x ∈ tsupport Ψ
    · exact key _ _ h1 (by simpa using hu')
    by_cases h2 : x + u ∈ tsupport Ψ
    · exact (key _ _ h2 (by simpa using hu')).symm
    rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
  · calc _ ≤ R * R⁻¹ := by gcongr; exacts [hb x (subset_tsupport _ hx), min_le_right _ _]
      _ = 1 := mul_inv_cancel₀ hR.ne'

theorem bruhat_tens {φ : RealMat r r E → ℂ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) (S : Finset (Place E))
    {a : ∀ v : Place E, Mv r v → ℂ} (ha : ∀ v, IsStep (a v)) : IsBruhat (tens φ S a) := by
  choose ε hε hinv hsupp using fun v => step_uniform (ha v)
  obtain ⟨N, hN, hlt⟩ := exists_nat_small S hε
  refine Bruhat.of_slices hN (fun y hy p => mem_integral.2 fun v => ?_) (fun y u hu => ?_) fun y => ?_
  · simp only [tens, ne_eq, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, ite_eq_right_iff, one_ne_zero, imp_false, not_not, not_exists,
      not_and] at hy
    have hle : ‖ev v (y p)‖ ≤ ‖part v (of y.curry)‖ := entry_le (part v (of y.curry)) p.1 p.2
    rw [map_mul, map_natCast, norm_mul]
    by_cases hv : v ∈ S
    · calc _ ≤ ε v * ‖part v (of y.curry)‖ := by gcongr; exacts [(hε v).le, (hlt v hv).le]
        _ ≤ 1 := by rw [mul_comm]; exact hsupp v _ (hy.2.1 v hv)
    · exact mul_le_one₀ (norm_nat_le v N) (norm_nonneg _) (hle.trans (hy.2.2 v hv))
  · have e1 : realMat (of (y + u).curry) = realMat (of y.curry) := by
      funext p; simpa [realMat] using (hu p).1
    have e2 : ∀ v, part v (of (y + u).curry) = part v (of y.curry) + part v (of u.curry) := by
      intro v; funext i j; simp [part]
    have e3 : ∀ v, ‖part v (of u.curry)‖ ≤ ‖(N : Loc v)‖ := fun v =>
      (norm_le_iff (norm_nonneg _)).2 fun i j => mem_multiples.1 (hu (i, j)).2 v
    have e4 : Off S (of (y + u).curry) ↔ Off S (of y.curry) := forall₂_congr fun v _ => by
      have := (e3 v).trans (norm_nat_le v N)
      rw [e2]
      refine ⟨fun h => ?_, fun h => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h this)⟩
      have h' := IsUltrametricDist.norm_add_le_max (part v (of y.curry) + part v (of u.curry)) (-part v (of u.curry))
      rw [add_neg_cancel_right, norm_neg] at h'
      exact h'.trans (max_le h this)
    simp only [tens, e1, e4]
    rw [Finset.prod_congr rfl fun v hv => by rw [e2, hinv v _ _ ((e3 v).trans_lt (hlt v hv))]]
  · refine ⟨((∏ v ∈ S, a v (part v (of y.curry))) * if Off S (of y.curry) then 1 else 0) • h2.toSchwartzMap h1, fun u => ?_⟩
    have e1 : realMat (of (Function.curry fun i => withArch (u i) (y i))) = u := by
      funext p; simp [realMat, arch_withArch]
    have e2 : ∀ v, part v (of (Function.curry fun i => withArch (u i) (y i))) = part v (of y.curry) := fun v => rfl
    simp only [tens, e1, Off, e2]
    exact mul_comm _ _

end LocalTensorProducts
open LocalTensorProducts

theorem s_tensor : St_tensor E := by
  intro r
  obtain ⟨c, hc, H⟩ := integral_empty (E := E) r
  refine ⟨c, hc, fun φ Ψ Φ hφ hΨ hcof hΦ => ?_⟩
  have key : ∀ S : Finset (Place E), (∀ v ∉ S, Ψ v = truncatedLocalMatrixCharacter v 0) → Φ = tens φ S Ψ := fun S hS => by
    funext X
    rw [hΦ, tens]
    congr 1
    exact finprod_eq X fun v hv => by rw [hS v hv, truncatedLocalMatrixCharacter_zero]; rfl
  refine ⟨?_, fun Y => ?_⟩
  · obtain ⟨S, hS⟩ := exists_finset hcof
    rw [key S hS]
    exact bruhat_tens hφ.1 hφ.2.1 _ hΨ
  · obtain ⟨S, hS⟩ := exists_finset (hcof.and (eventually_part Y))
    rw [Grand.Edge.hat_eq, key S fun v hv => (hS v hv).1]
    simp_rw [tens_psi φ Ψ fun v hv => (hS v hv).2]
    rw [integral_tens, H, mul_comm]
    congr 1
    refine (finprod_eq_prod_of_mulSupport_subset (fun v => ft (Ψ v) (part v Y)) fun v hv => ?_).symm
    by_contra h'
    exact hv (by simp only [(hS v h').1]; exact ft_localMatrixCharacter_zero_of_norm_le_one (hS v h').2)

end GeneralLinearForms.Arcs
