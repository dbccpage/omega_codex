import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.WhittakerFunctional
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.LevelSubgroup
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.LowerBlockSupport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5e_sharp
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF}

def RankOneClosedBall (x : LocalCorrespondence.LF) (r : ℝ) : Set (Fin 1 → x.K) := Metric.closedBall 0 r

theorem mem_rankOneClosedBall {r : ℝ} (hr : 0 ≤ r) {v : Fin 1 → x.K} : v ∈ RankOneClosedBall x r ↔ ‖v 0‖ ≤ r := by
  rw [RankOneClosedBall, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr]
  exact ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩

theorem isCompact_rankOneClosedBall (r : ℝ) : IsCompact (RankOneClosedBall x r) := isCompact_closedBall _ _

theorem isOpen_rankOneClosedBall {r : ℝ} (hr : r ≠ 0) : IsOpen (RankOneClosedBall x r) := IsUltrametricDist.isOpen_closedBall _ hr

theorem measurableSet_rankOneClosedBall (r : ℝ) : MeasurableSet (RankOneClosedBall x r) := (isCompact_rankOneClosedBall r).isClosed.measurableSet

theorem ind_lc {r : ℝ} (hr : r ≠ 0) : IsLocallyConstant ((RankOneClosedBall x r).indicator fun _ => (1 : ℂ)) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun v => ?_
  by_cases h : v ∈ RankOneClosedBall x r
  · exact ⟨RankOneClosedBall x r, isOpen_rankOneClosedBall hr, h, fun w hw => by simp [h, hw]⟩
  · exact ⟨(RankOneClosedBall x r)ᶜ, (isCompact_rankOneClosedBall r).isClosed.isOpen_compl, h, fun w hw => by
      simp [h, Set.indicator_of_notMem hw]⟩

theorem ind_supp (r : ℝ) : HasCompactSupport ((RankOneClosedBall x r).indicator fun _ => (1 : ℂ)) :=
  HasCompactSupport.intro (isCompact_rankOneClosedBall r) fun _ hv => Set.indicator_of_notMem hv _

def vol (D : LocalCorrespondence.Ms x) (r : ℝ) : ℂ := ((mu D (Fin 1)).real (RankOneClosedBall x r) : ℂ)

theorem vol_ne (D : LocalCorrespondence.Ms x) {r : ℝ} (hr : 0 < r) : vol D r ≠ 0 := by
  have : D.dx.IsAddHaarMeasure := D.haar
  unfold vol
  rw [Complex.ofReal_ne_zero, measureReal_def, ENNReal.toReal_ne_zero]
  exact ⟨((isOpen_rankOneClosedBall hr.ne').measure_pos _ ⟨0, (mem_rankOneClosedBall hr.le).2 (by simpa using hr.le)⟩).ne',
    (isCompact_rankOneClosedBall r).measure_lt_top.ne⟩

theorem int_ind (D : LocalCorrespondence.Ms x) (r : ℝ) (c : ℂ) : ∫ v, (RankOneClosedBall x r).indicator (fun _ => c) v ∂mu D (Fin 1) = vol D r * c := by
  rw [integral_indicator_const _ (measurableSet_rankOneClosedBall r), Complex.real_smul]
  rfl

theorem int_psi (D : LocalCorrespondence.Ms x) (hψ : PsiUnr D.ψ) {r₀ : x.K} (hr : r₀ ≠ 0) (z : Fin 1 → x.K) :
    (∫ v, (RankOneClosedBall x ‖r₀‖).indicator (fun _ => (1 : ℂ)) v * (D.ψ (-(∑ i, v i * z i)) : ℂ) ∂mu D (Fin 1)) =
      (RankOneClosedBall x ‖r₀‖⁻¹).indicator (fun _ => vol D ‖r₀‖) z := by
  have : D.dx.IsAddHaarMeasure := D.haar
  have hn : 0 < ‖r₀‖ := norm_pos_iff.2 hr
  by_cases h : z ∈ RankOneClosedBall x ‖r₀‖⁻¹
  · rw [Set.indicator_of_mem h]
    have hz : ‖z 0‖ ≤ ‖r₀‖⁻¹ := (mem_rankOneClosedBall (inv_nonneg.2 hn.le)).1 h
    have e : ∀ v, (RankOneClosedBall x ‖r₀‖).indicator (fun _ => (1 : ℂ)) v * (D.ψ (-(∑ i, v i * z i)) : ℂ) =
        (RankOneClosedBall x ‖r₀‖).indicator (fun _ => (1 : ℂ)) v := fun v => by
      by_cases hv : v ∈ RankOneClosedBall x ‖r₀‖
      · have h1 : ‖-(∑ i, v i * z i)‖ ≤ 1 := by
          rw [Fin.sum_univ_one, norm_neg, norm_mul]
          calc ‖v 0‖ * ‖z 0‖ ≤ ‖r₀‖ * ‖r₀‖⁻¹ :=
                mul_le_mul ((mem_rankOneClosedBall hn.le).1 hv) hz (norm_nonneg _) hn.le
            _ = 1 := mul_inv_cancel₀ hn.ne'
        rw [hψ.1 _ h1, Circle.coe_one, mul_one]
      · simp [hv]
    simp only [e]
    rw [int_ind, mul_one]
  · rw [Set.indicator_of_notMem h]
    obtain ⟨b, hb, hb1⟩ := hψ.2
    have hz : ‖r₀‖⁻¹ < ‖z 0‖ := not_le.1 fun e => h ((mem_rankOneClosedBall (inv_nonneg.2 hn.le)).2 e)
    have hz0 : z 0 ≠ 0 := norm_pos_iff.1 (lt_trans (inv_pos.2 hn) hz)
    have h1 : 1 < ‖r₀ * z 0‖ := by
      rw [norm_mul]
      calc (1 : ℝ) = ‖r₀‖ * ‖r₀‖⁻¹ := (mul_inv_cancel₀ hn.ne').symm
        _ < _ := (mul_lt_mul_iff_right₀ hn).2 hz
    have h2 : (x.q : ℝ) ≤ ‖r₀‖ * ‖z 0‖ := by
      rw [← norm_mul]
      exact (SymplecticTransfer.one_lt_norm_iff _).1 h1
    let v₀ : Fin 1 → x.K := fun _ => -(b / z 0)
    have hv₀ : ‖v₀ 0‖ ≤ ‖r₀‖ := by
      show ‖-(b / z 0)‖ ≤ _
      rw [norm_neg, norm_div, div_le_iff₀ (norm_pos_iff.2 hz0)]
      exact hb.trans h2
    set f : (Fin 1 → x.K) → ℂ := fun v =>
      (RankOneClosedBall x ‖r₀‖).indicator (fun _ => (1 : ℂ)) v * (D.ψ (-(∑ i, v i * z i)) : ℂ) with hf
    have he : ∀ v, f (v₀ + v) = (D.ψ b : ℂ) * f v := fun v => by
      have e1 : v₀ + v ∈ RankOneClosedBall x ‖r₀‖ ↔ v ∈ RankOneClosedBall x ‖r₀‖ := by
        rw [mem_rankOneClosedBall hn.le, mem_rankOneClosedBall hn.le]
        exact ⟨fun l => by simpa using SymplecticTransfer.norm_sub_le_of_le_local l hv₀, fun l => SymplecticTransfer.norm_add_le_of_le_local hv₀ l⟩
      have e2 : -(∑ i, (v₀ + v) i * z i) = b + -(∑ i, v i * z i) := by
        simp only [Fin.sum_univ_one, Pi.add_apply, v₀]
        field_simp
        ring
      simp only [f, Set.indicator_apply, e1, e2, AddChar.map_add_eq_mul, Circle.coe_mul]
      split_ifs <;> ring
    have t := integral_add_left_eq_self (μ := mu D (Fin 1)) f v₀
    simp only [he] at t
    rw [integral_const_mul] at t
    have ne : (D.ψ b : ℂ) ≠ 1 := fun e => hb1 (Circle.ext e)
    have : ((D.ψ b : ℂ) - 1) * ∫ v, f v ∂mu D (Fin 1) = 0 := by rw [sub_mul, t, one_mul, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ne)

theorem avg {V : Type} [AddCommGroup V] [Module ℂ V] (D : LocalCorrespondence.Ms x) {f : (Fin 1 → x.K) → V} (hf : IsLocallyConstant f)
    (r : ℝ) : ∃ w ∈ Submodule.span ℂ (f '' RankOneClosedBall x r), ∀ ℓ : V →ₗ[ℂ] ℂ,
      ∫ z, (RankOneClosedBall x r).indicator (fun z => ℓ (f z)) z ∂mu D (Fin 1) = ℓ w := by
  have : D.dx.IsAddHaarMeasure := D.haar
  have : CompactSpace (RankOneClosedBall x r) := isCompact_iff_compactSpace.1 (isCompact_rankOneClosedBall r)
  have hfin : (f '' RankOneClosedBall x r).Finite := by
    rw [Set.image_eq_range]
    exact (hf.comp_continuous continuous_subtype_val).range_finite
  have hm : ∀ y, MeasurableSet (RankOneClosedBall x r ∩ f ⁻¹' {y}) := fun y => (measurableSet_rankOneClosedBall r).inter (hf.isOpen_fiber y).measurableSet
  refine ⟨∑ y ∈ hfin.toFinset, ((mu D (Fin 1)).real (RankOneClosedBall x r ∩ f ⁻¹' {y}) : ℂ) • y,
    Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span (hfin.mem_toFinset.1 hy)),
    fun ℓ => ?_⟩
  have e : ∀ z, (RankOneClosedBall x r).indicator (fun z => ℓ (f z)) z =
      ∑ y ∈ hfin.toFinset, (RankOneClosedBall x r ∩ f ⁻¹' {y}).indicator (fun _ => ℓ y) z := fun z => by
    by_cases hz : z ∈ RankOneClosedBall x r
    · rw [Set.indicator_of_mem hz, Finset.sum_eq_single (f z)]
      · simp [hz]
      · intro y _ hy
        exact Set.indicator_of_notMem (fun h => hy h.2.symm) _
      · intro h
        exact absurd (hfin.mem_toFinset.2 ⟨z, hz, rfl⟩) h
    · rw [Set.indicator_of_notMem hz]
      exact (Finset.sum_eq_zero fun y _ => Set.indicator_of_notMem (fun h => hz h.1) _).symm
  simp only [e]
  rw [integral_finsetSum, map_sum]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_indicator_const _ (hm y), Complex.real_smul, map_smul, smul_eq_mul]
  · exact fun y _ => (integrableOn_const
      (ne_top_of_le_ne_top (isCompact_rankOneClosedBall r).measure_lt_top.ne (measure_mono Set.inter_subset_left))).integrable_indicator (hm y)

end ArtinGaloisProofs.a5e_sharp
