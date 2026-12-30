import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GodementJacquet
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetLocal.AbsoluteConvergence
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical Topology
noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace
namespace ArtinGaloisProofs.z6conv
open ArtinGaloisProofs.LaurentPolynomialValue (P mu tr tr_eq tr_add tr_cont box mem_box box_compact ann ann_open)
variable {x : LF} {n : ℕ}

theorem per_supp {φ : P x n → ℂ} (h1 : IsLocallyConstant φ) (h2 : HasCompactSupport φ) :
    ∃ r R : ℝ, 0 < r ∧ 1 ≤ R ∧ (∀ l, ∀ h ∈ box x n r, φ (l + h) = φ l) ∧ ∀ l, φ l ≠ 0 → l ∈ box x n R := by
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric h2 (c := fun c : ℂ => φ ⁻¹' {c})
    (fun c => h1.isOpen_fiber c) (fun l _ => Set.mem_iUnion.2 ⟨φ l, rfl⟩)
  obtain ⟨R, hR⟩ := h2.isBounded.subset_closedBall 0
  refine ⟨δ / 2, max R 1, half_pos hδ, le_max_right _ _, fun l h hh => ?_, fun l hl => ?_⟩
  · have hn : ‖h‖ < δ := lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hδ).le).2 fun i =>
      (pi_norm_le_iff_of_nonneg (half_pos hδ).le).2 fun j => mem_box.1 hh i j) (half_lt_self hδ)
    have key : ∀ a b : P x n, a ∈ tsupport φ → ‖b - a‖ < δ → φ b = φ a := fun a b ha hb => by
      obtain ⟨c, hc⟩ := hcov a ha
      have ea : φ a = c := hc (Metric.mem_ball_self hδ)
      have eb : φ b = c := hc (by simpa [Metric.mem_ball, dist_eq_norm] using hb)
      rw [ea, eb]
    by_cases hl : l ∈ tsupport φ
    · exact key l _ hl (by simpa using hn)
    by_cases hl' : l + h ∈ tsupport φ
    · exact (key _ l hl' (by simpa using hn)).symm
    rw [image_eq_zero_of_notMem_tsupport hl, image_eq_zero_of_notMem_tsupport hl']
  · have := mem_closedBall_zero_iff.1 (hR (subset_tsupport _ hl))
    exact mem_box.2 fun i j => ((norm_le_pi_norm (l i) j).trans ((norm_le_pi_norm l i).trans this)).trans (le_max_left _ _)

theorem ann_bdd (D : Ms x) {r : ℝ} (hr : 0 < r) : ∃ S : ℝ, ∀ w ∈ ann (n := n) D r, w ∈ box x n S := by
  obtain ⟨c, -, y, -, hy⟩ := SymplecticTransfer.exists_conductor (F := x.F) (v := x.v) D.ψ D.cont D.ne
  refine ⟨‖y‖ / r, fun w hw => mem_box.2 fun i j => ?_⟩
  by_cases h0 : w i j = 0
  · rw [h0, norm_zero]; positivity
  let l : P x n := fun a b => if a = j ∧ b = i then y / w i j else 0
  have e : tr w l = y := by
    rw [tr_eq, Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp [l, mul_div_cancel₀ _ h0]
    · intro b _ hb; simp [l, hb]
    · simp
    · intro a _ ha; simp [l, ha]
    · simp
  by_contra hc
  refine hy ?_
  rw [← e]
  refine hw l (mem_box.2 fun a b => ?_)
  simp only [l]
  split_ifs with hab
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]
    exact ((div_lt_iff₀ hr).1 (not_le.1 hc)).le.trans_eq (mul_comm _ _)
  · simpa using hr.le

theorem isSchwartzVanishing_godementJacquetFourier (D : Ms x) {φ : Fn x n} (hφ : IsSchwartzVanishingIf false φ) : IsSchwartzVanishingIf false (godementJacquetFourier D φ) := by
  obtain ⟨r, R, hr, hR, hper, hsupp⟩ := per_supp (x := x) (n := n) (φ := φ) hφ.1.1 hφ.1.2
  obtain ⟨S, hS⟩ := ann_bdd (n := n) D hr
  let g : P x n → ℂ := fun u => ∫ l : P x n, (φ : P x n → ℂ) l * (D.ψ (tr u l) : ℂ) ∂mu D n
  refine ⟨⟨?_, ?_⟩, by simp⟩
  · show IsLocallyConstant g
    refine (IsLocallyConstant.iff_eventually_eq g).2 fun u => ?_
    have hn : (fun u' : P x n => u' - u) ⁻¹' ann D R ∈ 𝓝 u :=
      ((ann_open D (one_pos.trans_le hR)).preimage (continuous_id.sub continuous_const)).mem_nhds
        (show u - u ∈ ann D R from fun l _ => by simp [tr_eq])
    filter_upwards [hn] with u' hu'
    refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
    by_cases hl : φ l = 0
    · show φ l * _ = φ l * _
      rw [hl, zero_mul, zero_mul]
    have e : tr u' l = tr (u' - u) l + tr u l := by rw [ArtinGaloisProofs.LaurentPolynomialValue.tr_sub, sub_add_cancel]
    show φ l * _ = φ l * _
    rw [e, AddChar.map_add_eq_mul, hu' l (hsupp l hl), one_mul]
  · show HasCompactSupport g
    refine HasCompactSupport.intro (box_compact S) fun u hu => ?_
    by_contra hg
    refine hu (hS u fun h hh => ?_)
    let F : P x n → ℂ := fun l => (φ : P x n → ℂ) l * (D.ψ (tr u l) : ℂ)
    have t : ∀ l, F (h + l) = (D.ψ (tr u h) : ℂ) * F l := fun l => by
      simp only [F]
      rw [add_comm h l, hper l h hh, tr_add, AddChar.map_add_eq_mul, Circle.coe_mul]
      ring
    have i := integral_add_left_eq_self (μ := mu D n) F h
    simp only [t, integral_const_mul] at i
    have : (D.ψ (tr u h) : ℂ) = 1 := mul_right_cancel₀ (b := ∫ l, F l ∂mu D n) hg (by rw [i, one_mul])
    exact Circle.coe_eq_one.1 this

end ArtinGaloisProofs.z6conv
