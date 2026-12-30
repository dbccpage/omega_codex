import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.LowerBlockSupport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5x_iter
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {r : ℕ}

def VectorClosedBall (x : LocalCorrespondence.LF) (r : ℕ) (R : ℝ) : Set (Fin r → x.K) := Metric.closedBall 0 R

theorem mem_vectorClosedBall {R : ℝ} (hR : 0 ≤ R) {v : Fin r → x.K} : v ∈ VectorClosedBall x r R ↔ ∀ i, ‖v i‖ ≤ R := by
  rw [VectorClosedBall, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR]

theorem set_eq (R : ℝ) (hR : 0 ≤ R) : {z : Fin r → x.K | ∀ i, ‖z i‖ ≤ R} = VectorClosedBall x r R :=
  Set.ext fun _ => (mem_vectorClosedBall hR).symm

theorem isCompact_vectorClosedBall (R : ℝ) : IsCompact (VectorClosedBall x r R) := isCompact_closedBall _ _

theorem isOpen_vectorClosedBall {R : ℝ} (hR : R ≠ 0) : IsOpen (VectorClosedBall x r R) := IsUltrametricDist.isOpen_closedBall _ hR

theorem measurableSet_vectorClosedBall (R : ℝ) : MeasurableSet (VectorClosedBall x r R) := (isCompact_vectorClosedBall R).isClosed.measurableSet

theorem ind_lc {R : ℝ} (hR : R ≠ 0) : IsLocallyConstant ((VectorClosedBall x r R).indicator fun _ => (1 : ℂ)) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun v => ?_
  by_cases h : v ∈ VectorClosedBall x r R
  · exact ⟨VectorClosedBall x r R, isOpen_vectorClosedBall hR, h, fun w hw => by simp [h, hw]⟩
  · exact ⟨(VectorClosedBall x r R)ᶜ, (isCompact_vectorClosedBall R).isClosed.isOpen_compl, h, fun w hw => by
      simp [h, Set.indicator_of_notMem hw]⟩

theorem ind_supp (R : ℝ) : HasCompactSupport ((VectorClosedBall x r R).indicator fun _ => (1 : ℂ)) :=
  HasCompactSupport.intro (isCompact_vectorClosedBall R) fun _ hv => Set.indicator_of_notMem hv _

def vol (D : LocalCorrespondence.Ms x) (r : ℕ) (R : ℝ) : ℂ := ((mu D (Fin r)).real (VectorClosedBall x r R) : ℂ)

theorem vol_ne (D : LocalCorrespondence.Ms x) {R : ℝ} (hR : 0 < R) : vol D r R ≠ 0 := by
  have : D.dx.IsAddHaarMeasure := D.haar
  unfold vol
  rw [Complex.ofReal_ne_zero, measureReal_def, ENNReal.toReal_ne_zero]
  exact ⟨((isOpen_vectorClosedBall hR.ne').measure_pos _ ⟨0, (mem_vectorClosedBall hR.le).2 fun i => by simpa using hR.le⟩).ne',
    (isCompact_vectorClosedBall R).measure_lt_top.ne⟩

theorem int_ind (D : LocalCorrespondence.Ms x) (R : ℝ) (c : ℂ) :
    ∫ v, (VectorClosedBall x r R).indicator (fun _ => c) v ∂mu D (Fin r) = vol D r R * c := by
  rw [integral_indicator_const _ (measurableSet_vectorClosedBall R), Complex.real_smul]
  rfl

theorem int_isom (D : LocalCorrespondence.Ms x) {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) {f : (Fin r → x.K) → ℂ}
    (hf : ∀ z w, z ∈ VectorClosedBall x r R → ‖w‖ ≤ ε → f (z + w) = f z) (T : (Fin r → x.K) → Fin r → x.K)
    (hT : ∀ z ∈ VectorClosedBall x r R, T z ∈ VectorClosedBall x r R)
    (hiso : ∀ z ∈ VectorClosedBall x r R, ∀ w ∈ VectorClosedBall x r R, ‖T z - T w‖ = ‖z - w‖) :
    ∫ z in VectorClosedBall x r R, f (T z) ∂mu D (Fin r) = ∫ z in VectorClosedBall x r R, f z ∂mu D (Fin r) := by
  have : D.dx.IsAddHaarMeasure := D.haar
  set μ := mu D (Fin r) with hμ
  let cls : (Fin r → x.K) → Set (Fin r → x.K) := fun z => Metric.closedBall z ε
  have mem : ∀ {z w}, w ∈ cls z ↔ ‖w - z‖ ≤ ε := fun {z w} => mem_closedBall_iff_norm
  have ceq : ∀ {z w}, cls z = cls w ↔ ‖z - w‖ ≤ ε := fun {z w} =>
    ⟨fun h => mem.1 (h ▸ Metric.mem_closedBall_self hε.le : z ∈ cls w), fun h =>
      (IsUltrametricDist.closedBall_eq_of_mem (mem.2 h)).symm⟩
  obtain ⟨t, htB, htf, hcov⟩ := (isCompact_vectorClosedBall (x := x) (r := r) R).finite_cover_balls hε
  have fin : (cls '' VectorClosedBall x r R).Finite := by
    refine (htf.image cls).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 (hcov hz)
    exact ⟨s, hs, (ceq.2 (mem.1 (Metric.ball_subset_closedBall hzs))).symm⟩
  choose! rep hrep hcl using fun C (hC : C ∈ cls '' VectorClosedBall x r R) => hC
  have sub : ∀ {z}, z ∈ VectorClosedBall x r R → cls z ⊆ VectorClosedBall x r R := fun {z} hz => by
    intro w hw
    have h1 : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz
    have h2 := (IsUltrametricDist.norm_add_le_max (w - z) z).trans (max_le ((mem.1 hw).trans hεR) h1)
    rw [sub_add_cancel] at h2
    exact mem_closedBall_zero_iff.2 h2
  have key : ∀ h : (Fin r → x.K) → ℂ, (∀ z ∈ VectorClosedBall x r R, ∀ w ∈ VectorClosedBall x r R, ‖z - w‖ ≤ ε → h z = h w) →
      ∫ z in VectorClosedBall x r R, h z ∂μ = ((μ.real (Metric.closedBall 0 ε) : ℝ) : ℂ) * ∑ C ∈ fin.toFinset, h (rep C) := by
    intro h hh
    rw [← integral_indicator (measurableSet_vectorClosedBall R)]
    have e : ∀ z, (VectorClosedBall x r R).indicator h z = ∑ C ∈ fin.toFinset, C.indicator (fun _ => h (rep C)) z := fun z => by
      by_cases hz : z ∈ VectorClosedBall x r R
      · have hC : cls z ∈ cls '' VectorClosedBall x r R := ⟨z, hz, rfl⟩
        rw [Set.indicator_of_mem hz, Finset.sum_eq_single (cls z)]
        · rw [Set.indicator_of_mem (Metric.mem_closedBall_self hε.le)]
          exact hh z hz _ (hrep _ hC) (ceq.1 (hcl _ hC).symm)
        · intro C hC' hne
          refine Set.indicator_of_notMem (fun hzC => hne ?_) _
          have hC'' := fin.mem_toFinset.1 hC'
          rw [← hcl C hC''] at hzC ⊢
          exact (ceq.2 (mem.1 hzC)).symm
        · exact fun h' => absurd (fin.mem_toFinset.2 hC) h'
      · rw [Set.indicator_of_notMem hz]
        refine (Finset.sum_eq_zero fun C hC => Set.indicator_of_notMem (fun hzC => hz ?_) _).symm
        have hC' := fin.mem_toFinset.1 hC
        rw [← hcl C hC'] at hzC
        exact sub (hrep C hC') hzC
    simp only [e]
    rw [integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun C hC => ?_
      have hC' := fin.mem_toFinset.1 hC
      have hv : μ C = μ (Metric.closedBall 0 ε) := by
        conv_lhs => rw [← hcl C hC']
        have e1 : cls (rep C) = (fun w => -rep C + w) ⁻¹' Metric.closedBall 0 ε := by
          ext w
          simp [cls, dist_eq_norm, sub_eq_neg_add]
        rw [e1, measure_preimage_add]
      rw [integral_indicator_const _ (by rw [← hcl C hC']; exact measurableSet_closedBall), Complex.real_smul,
        measureReal_def, hv, ← measureReal_def]
    · intro C hC
      have hC' := fin.mem_toFinset.1 hC
      refine (integrableOn_const (ne_top_of_le_ne_top (isCompact_vectorClosedBall (x := x) (r := r) R).measure_lt_top.ne
        (measure_mono ?_))).integrable_indicator (by rw [← hcl C hC']; exact measurableSet_closedBall)
      rw [← hcl C hC']
      exact sub (hrep C hC')
  have hf' : ∀ z ∈ VectorClosedBall x r R, ∀ w ∈ VectorClosedBall x r R, ‖z - w‖ ≤ ε → f z = f w := fun z _ w hw h => by
    simpa using hf w (z - w) hw h
  rw [key _ (fun z hz w hw h => hf' _ (hT z hz) _ (hT w hw) ((hiso z hz w hw).le.trans h)), key f hf']
  refine congrArg _ ?_
  have maps : ∀ C ∈ fin.toFinset, cls (T (rep C)) ∈ fin.toFinset := fun C hC =>
    fin.mem_toFinset.2 ⟨_, hT _ (hrep C (fin.mem_toFinset.1 hC)), rfl⟩
  have inj : ∀ C ∈ fin.toFinset, ∀ C' ∈ fin.toFinset, cls (T (rep C)) = cls (T (rep C')) → C = C' := by
    intro C hC C' hC' h
    have a := fin.mem_toFinset.1 hC
    have b := fin.mem_toFinset.1 hC'
    rw [← hcl C a, ← hcl C' b, ceq, ← hiso _ (hrep C a) _ (hrep C' b)]
    exact ceq.1 h
  refine Finset.sum_bij (fun C _ => cls (T (rep C))) maps (fun a ha b hb => inj a ha b hb) (fun C hC => ?_)
    fun C hC => ?_
  · obtain ⟨C', hC', e⟩ := Finset.surj_on_of_inj_on_of_card_le (fun C _ => cls (T (rep C))) maps
      (fun a b ha hb => inj a ha b hb) le_rfl C hC
    exact ⟨C', hC', e.symm⟩
  · have a := fin.mem_toFinset.1 hC
    have b := fin.mem_toFinset.1 (maps C hC)
    exact hf' _ (hT _ (hrep C a)) _ (hrep _ b) (ceq.1 (hcl _ b).symm)

theorem level (D : LocalCorrespondence.Ms x) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ b, ‖b‖ ≤ ρ → D.ψ b = 1) ∧ ∃ b, ‖b‖ ≤ ρ * x.q ∧ D.ψ b ≠ 1 := by
  obtain ⟨c, h1, b, h2, h3⟩ := SymplecticTransfer.exists_conductor (F := x.F) (v := x.v) D.ψ D.cont D.ne
  refine ⟨SymplecticTransfer.qv x.v ^ c, zpow_pos (SymplecticTransfer.residueCard_pos₃ x.v) c, h1, b, ?_, h3⟩
  rw [zpow_add₀ (SymplecticTransfer.residueCard_ne_zero₄ x.v), zpow_one] at h2
  exact h2

theorem int_psi (D : LocalCorrespondence.Ms x) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ∀ b, ‖b‖ ≤ ρ → D.ψ b = 1)
    (h2 : ∃ b, ‖b‖ ≤ ρ * x.q ∧ D.ψ b ≠ 1) (l : ℕ) (z : Fin r → x.K) :
    (∫ v, (VectorClosedBall x r (ρ / (x.q : ℝ) ^ l)).indicator (fun _ => (1 : ℂ)) v * (D.ψ (-(∑ i, v i * z i)) : ℂ) ∂mu D (Fin r)) =
      (VectorClosedBall x r ((x.q : ℝ) ^ l)).indicator (fun _ => vol D r (ρ / (x.q : ℝ) ^ l)) z := by
  have : D.dx.IsAddHaarMeasure := D.haar
  have hq : 0 < (x.q : ℝ) := SymplecticTransfer.residueCard_pos₃ x.v
  have hT : 0 < (x.q : ℝ) ^ l := pow_pos hq l
  set s : ℝ := ρ / (x.q : ℝ) ^ l with hsdef
  have hs : 0 < s := div_pos hρ hT
  by_cases h : z ∈ VectorClosedBall x r ((x.q : ℝ) ^ l)
  · rw [Set.indicator_of_mem h]
    have e : ∀ v, (VectorClosedBall x r s).indicator (fun _ => (1 : ℂ)) v * (D.ψ (-(∑ i, v i * z i)) : ℂ) =
        (VectorClosedBall x r s).indicator (fun _ => (1 : ℂ)) v := fun v => by
      by_cases hv : v ∈ VectorClosedBall x r s
      · rw [h1, Circle.coe_one, mul_one]
        rw [norm_neg]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ.le fun i _ => ?_
        rw [norm_mul]
        calc ‖v i‖ * ‖z i‖ ≤ s * (x.q : ℝ) ^ l :=
              mul_le_mul ((mem_vectorClosedBall hs.le).1 hv i) ((mem_vectorClosedBall hT.le).1 h i) (norm_nonneg _) hs.le
          _ = ρ := div_mul_cancel₀ _ hT.ne'
      · simp [hv]
    simp only [e]
    rw [int_ind, mul_one]
  · rw [Set.indicator_of_notMem h]
    obtain ⟨i, hi⟩ := not_forall.1 (fun e => h ((mem_vectorClosedBall hT.le).2 e))
    rw [not_le] at hi
    obtain ⟨b, hb, hb1⟩ := h2
    have hz0 : z i ≠ 0 := norm_pos_iff.1 (hT.trans hi)
    obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow (F := x.F) (v := x.v) hz0
    have hk' : (x.q : ℝ) ^ (l + 1) ≤ ‖z i‖ := by
      refine not_lt.1 fun e => hi.not_ge ?_
      have := (SymplecticTransfer.norm_lt_zpow_iff (F := x.F) (v := x.v) (z i) (l : ℤ)).1 (by
        rw [← Nat.cast_succ, zpow_natCast]; exact e)
      rwa [zpow_natCast] at this
    let v₀ : Fin r → x.K := Pi.single i (-(b / z i))
    have hv₀ : ∀ j, ‖v₀ j‖ ≤ s := fun j => by
      by_cases hj : j = i
      · subst hj
        simp only [v₀, Pi.single_eq_same, norm_neg, norm_div]
        rw [div_le_iff₀ (norm_pos_iff.2 hz0)]
        refine hb.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hk' hs.le))
        rw [hsdef, pow_succ]
        field_simp
      · simp [v₀, hj, hs.le]
    set f : (Fin r → x.K) → ℂ := fun v =>
      (VectorClosedBall x r s).indicator (fun _ => (1 : ℂ)) v * (D.ψ (-(∑ i, v i * z i)) : ℂ) with hf
    have he : ∀ v, f (v₀ + v) = (D.ψ b : ℂ) * f v := fun v => by
      have e1 : v₀ + v ∈ VectorClosedBall x r s ↔ v ∈ VectorClosedBall x r s := by
        rw [mem_vectorClosedBall hs.le, mem_vectorClosedBall hs.le]
        exact ⟨fun hh j => by simpa using SymplecticTransfer.norm_sub_le_of_le_local (hh j) (hv₀ j), fun hh j => SymplecticTransfer.norm_add_le_of_le_local (hv₀ j) (hh j)⟩
      have e0 : ∑ j, v₀ j * z j = -b := by
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [v₀, hj]) (by simp)]
        simp only [v₀, Pi.single_eq_same]
        field_simp
      have e2 : -(∑ j, (v₀ + v) j * z j) = b + -(∑ j, v j * z j) := by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, e0]
        ring
      simp only [f, Set.indicator_apply, e1, e2, AddChar.map_add_eq_mul, Circle.coe_mul]
      split_ifs <;> ring
    have t := integral_add_left_eq_self (μ := mu D (Fin r)) f v₀
    simp only [he] at t
    rw [integral_const_mul] at t
    have ne : (D.ψ b : ℂ) ≠ 1 := fun e => hb1 (Circle.ext e)
    have : ((D.ψ b : ℂ) - 1) * ∫ v, f v ∂mu D (Fin r) = 0 := by rw [sub_mul, t, one_mul, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ne)

end ArtinGaloisProofs.a5x_iter
