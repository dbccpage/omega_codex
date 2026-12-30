import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanFactor.CompactBall
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Unfolding.Periodisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldingAdelicSplitting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor (isClopen_VV_of_modulus)

attribute [-instance] RamanujanSelberg.instMeasurableSpaceForallBlkAd

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem add_mem_adelicBlockSet (B : AdeleComponentProperties k) (S : Finset (Pl k)) (M : (Ad k)ˣ) {X Y : Blk (i + l) l → Ad k} (hX : X ∈ AdelicBlockBox S M) (hY : Y ∈ AdelicBlockBox S M) : X + Y ∈ AdelicBlockBox S M := fun p v => by
  rw [Pi.add_apply, map_add]; exact (((B.nrm v _).2.2 _).2).trans (max_le (hX p v) (hY p v))
theorem neg_mem_adelicBlockSet (S : Finset (Pl k)) (M : (Ad k)ˣ) {X : Blk (i + l) l → Ad k} (hX : X ∈ AdelicBlockBox S M) : -X ∈ AdelicBlockBox S M := fun p v => by
  rw [Pi.neg_apply, map_neg, norm_neg]; exact hX p v
theorem zero_mem_adelicBlockSet (S : Finset (Pl k)) (M : (Ad k)ˣ) : (0 : Blk (i + l) l → Ad k) ∈ AdelicBlockBox S M := fun p v => by
  simp only [Pi.zero_apply, map_zero, norm_zero]; split_ifs <;> positivity
def rr (ξ : Blk (i + l) l → k) : Blk (i + l) l → Ad k := fun p => algebraMap k (Ad k) (ξ p)
theorem mem_mV (B : AdeleComponentProperties k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (μ : Blk (i + l) l → k) : μ ∈ mV i l S M ↔ rr μ ∈ AdelicBlockBox S M := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem x hx => exact hx
    | zero => have : rr (0 : Blk (i + l) l → k) = 0 := by funext p; simp [rr]
              rw [this]; exact zero_mem_adelicBlockSet S M
    | add x y _ _ hx hy => have : rr (x + y) = rr x + rr y := by funext p; simp [rr]
                           rw [this]; exact add_mem_adelicBlockSet B S M hx hy
    | neg x _ hx => have : rr (-x) = -rr x := by funext p; simp [rr]
                    rw [this]; exact neg_mem_adelicBlockSet S M hx
  · intro h; exact AddSubgroup.subset_closure h
theorem approx (B : AdeleComponentProperties k) (hsa : St_sa) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : IsModulus₂ S M) (x : Ad k) : ∃ η : k, ∀ v, ‖pv v (x - algebraMap k (Ad k) η)‖ ≤ if v ∈ S then ‖pv v M.val‖ else 1 := by
  obtain ⟨N, N0, hN⟩ := B.den (M⁻¹).val
  have Nk : (N : k) ≠ 0 := Nat.cast_ne_zero.2 N0
  obtain ⟨ξ, hξ, _⟩ := (hsa k).1 (algebraMap k (Ad k) (N : k)⁻¹ * x)
  refine ⟨-((N : k) * ξ), fun v => ?_⟩
  have e : x - algebraMap k (Ad k) (-((N : k) * ξ)) = (N : Ad k) * (algebraMap k (Ad k) ξ + algebraMap k (Ad k) (N : k)⁻¹ * x) := by
    have h1 : (N : Ad k) = algebraMap k (Ad k) (N : k) := (map_natCast _ N).symm
    rw [h1, mul_add, ← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ Nk, map_one, one_mul, map_neg]; ring
  have h1 : ‖pv v (N : Ad k)‖ ≤ ‖pv v M.val‖ := by
    have h2 := hN v
    rw [map_mul, norm_mul] at h2
    have h3 : ‖pv v (M⁻¹).val‖ * ‖pv v M.val‖ = 1 := by rw [← norm_mul, ← map_mul, Units.inv_mul, map_one, norm_one]
    have h4 : 0 ≤ ‖pv v M.val‖ := norm_nonneg _
    calc ‖pv v (N : Ad k)‖ = ‖pv v (N : Ad k)‖ * (‖pv v (M⁻¹).val‖ * ‖pv v M.val‖) := by rw [h3, mul_one]
      _ = (‖pv v (N : Ad k)‖ * ‖pv v (M⁻¹).val‖) * ‖pv v M.val‖ := by ring
      _ ≤ 1 * ‖pv v M.val‖ := mul_le_mul_of_nonneg_right h2 h4
      _ = _ := one_mul _
  have h5 : ‖pv v (x - algebraMap k (Ad k) (-((N : k) * ξ)))‖ ≤ ‖pv v M.val‖ := by
    rw [e, map_mul, norm_mul]
    calc _ ≤ ‖pv v M.val‖ * 1 := mul_le_mul h1 (hξ.2 v) (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_one _
  split_ifs with hv
  · exact h5
  · rw [hM.2.2 v (by simpa using hv)] at h5; exact h5

variable [AdeleTopologyProperties k]

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_sa → AdelicAnalysis.St_mu → AdelicAnalysis.St_avg → St_split := by
  intro _ hb _ hsa _ ha k _ _ _ i l S M H hM hH
  have B := hb k
  have A := ha k (Blk (i + l) l)
  haveI := A.haar
  have mV' : MeasurableSet (AdelicBlockBox S M : Set (Blk (i + l) l → Ad k)) := (isClopen_VV_of_modulus hb S M hM).isClosed.measurableSet
  obtain ⟨As, hAs⟩ : ∃ As : ((Blk (i + l) l → k) ⧸ mV i l S M) → Set (Blk (i + l) l → Ad k), ∀ y, As y = (fun Z => -rr y.out + Z) ⁻¹' AdelicBlockBox S M := ⟨_, fun _ => rfl⟩
  have mA : ∀ y, MeasurableSet (As y) := fun y => by rw [hAs]; exact (continuous_const.add continuous_id).measurable mV'
  have dis : Pairwise (Function.onFun Disjoint As) := by
    intro y y' hne
    rw [Function.onFun, Set.disjoint_left]
    intro Z h1 h2
    rw [hAs] at h1 h2
    apply hne
    have h3 : rr (-y.out + y'.out) ∈ AdelicBlockBox S M := by
      have : rr (-y.out + y'.out) = (-rr y.out + Z) + -(-rr y'.out + Z) := by funext p; simp [rr]
      rw [this]; exact add_mem_adelicBlockSet B S M h1 (neg_mem_adelicBlockSet S M h2)
    rw [← QuotientAddGroup.out_eq' y, ← QuotientAddGroup.out_eq' y', QuotientAddGroup.eq]
    exact (mem_mV B S M _).2 h3
  have cov : ⋃ y, As y = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro Z
    choose η hη using fun p => approx B hsa S M hM (Z p)
    rw [Set.mem_iUnion]
    refine ⟨(QuotientAddGroup.mk η : (Blk (i + l) l → k) ⧸ mV i l S M), ?_⟩
    rw [hAs]
    obtain ⟨μ, hμ⟩ := QuotientAddGroup.mk_out_eq_add (mV i l S M) η
    have h1 : rr μ.1 ∈ AdelicBlockBox S M := (mem_mV B S M _).1 μ.2
    have h2 : (fun p => Z p - algebraMap k (Ad k) (η p)) ∈ AdelicBlockBox S M := fun p v => hη p v
    have : -rr (QuotientAddGroup.mk η : (Blk (i + l) l → k) ⧸ mV i l S M).out + Z = (fun p => Z p - algebraMap k (Ad k) (η p)) + -rr μ.1 := by
      rw [hμ]; funext p; simp [rr]; ring
    show -rr _ + Z ∈ AdelicBlockBox S M
    rw [this]; exact add_mem_adelicBlockSet B S M h2 (neg_mem_adelicBlockSet S M h1)
  haveI : Countable k := GeneralLinearForms.Proofs₂.PoissonUnfolding.cnt
  haveI : Countable ((Blk (i + l) l → k) ⧸ mV i l S M) := (QuotientAddGroup.mk_surjective (s := mV i l S M)).countable
  have hs := hasSum_integral_iUnion (μ := muP k (Blk (i + l) l)) (f := H) mA dis (by rw [cov]; exact hH.integrableOn)
  rw [cov, Measure.restrict_univ] at hs
  refine hs.congr_fun ?_ |> fun h => h
  intro y
  calc ∫ X in AdelicBlockBox S M, H ((fun p => algebraMap k (Ad k) (y.out p)) + X) ∂muP k _ = ∫ X, (AdelicBlockBox S M).indicator (fun X => H (rr y.out + X)) X ∂muP k _ := (integral_indicator mV').symm
    _ = ∫ X, (As y).indicator H (rr y.out + X) ∂muP k _ := by
        refine integral_congr_ae (Eventually.of_forall fun X => ?_)
        have : rr y.out + X ∈ As y ↔ X ∈ AdelicBlockBox S M := by rw [hAs]; simp
        by_cases hX : X ∈ AdelicBlockBox S M
        · simp only [Set.indicator_of_mem hX, Set.indicator_of_mem (this.2 hX)]
        · simp only [Set.indicator_of_notMem hX, Set.indicator_of_notMem (fun h => hX (this.1 h))]
    _ = ∫ Z, (As y).indicator H Z ∂muP k _ := integral_add_left_eq_self _ _
    _ = ∫ Z in As y, H Z ∂muP k _ := integral_indicator (mA y)

end GeneralLinearForms.Proofs₂.UnfoldingAdelicSplitting
