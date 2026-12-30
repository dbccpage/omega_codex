import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
set_option linter.all false
open MeasureTheory Matrix Metric SymplecticTransfer
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.SplitInversionFormula
variable {x : LocalCorrespondence.LF} {m : ℕ}
local instance instBorelSpaceK_artinConjecture_1 : BorelSpace x.K := ⟨rfl⟩
local instance instBorelSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩
abbrev Mx (x : LocalCorrespondence.LF) (m : ℕ) : Type := Fin m → Fin m → x.K
local instance (priority := high) msV : MeasurableSpace (Fin m → x.K) := MeasurableSpace.pi
local instance (priority := high) msM : MeasurableSpace (Mx x m) := MeasurableSpace.pi
def e0 (x : LocalCorrespondence.LF) (m : ℕ) : Mx x m := (1 : Matrix (Fin m) (Fin m) x.K)
def mu (D : LocalCorrespondence.Ms x) (m : ℕ) : Measure (Mx x m) := Measure.pi fun _ => Measure.pi fun _ => D.dx
theorem mu_trans (D : LocalCorrespondence.Ms x) (s : Mx x m) (S : Set (Mx x m)) : mu D m ((fun f => f - s) ⁻¹' S) = mu D m S := by
  have := D.haar
  have : ∀ _i : Fin m, (Measure.pi fun _ : Fin m => D.dx).IsAddHaarMeasure := fun _ => inferInstance
  simp only [mu, sub_eq_neg_add]
  exact measure_preimage_add _ _ _
def Lat (x : LocalCorrespondence.LF) (m : ℕ) (r : ℝ) : Set (Mx x m) := {f | ∀ i j, ‖f i j‖ ≤ r}
theorem Lat_pi (r : ℝ) : Lat x m r = Set.univ.pi fun _ => Set.univ.pi fun _ => closedBall (0 : x.K) r := by
  ext f; simp [Lat, Set.mem_pi]
theorem mu_Lat (D : LocalCorrespondence.Ms x) (r : ℝ) : mu D m (Lat x m r) = D.dx (closedBall 0 r) ^ (m * m) := by
  have := D.haar
  rw [Lat_pi, mu, Measure.pi_pi]
  simp only [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
theorem Lat_add {r : ℝ} {f g : Mx x m} (hf : f ∈ Lat x m r) (hg : g ∈ Lat x m r) : f + g ∈ Lat x m r :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf i j) (hg i j))
theorem Lat_neg {r : ℝ} {f : Mx x m} (hf : f ∈ Lat x m r) : -f ∈ Lat x m r := fun i j => by simpa using hf i j
theorem Lat_mul {r : ℝ} {A : Matrix (Fin m) (Fin m) x.K} (hA : IsIntegralMatrix₃ x.v A) {f : Mx x m} (hf : f ∈ Lat x m r)
    (hr : 0 ≤ r) : (A * of f : Matrix (Fin m) (Fin m) x.K) ∈ Lat x m r := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun k _ => ?_
  rw [norm_mul]; exact (mul_le_mul (hA i k) (hf k j) (norm_nonneg _) zero_le_one).trans (one_mul r).le
def Kim (x : LocalCorrespondence.LF) (m : ℕ) : Set (Mx x m) := {f | f ∈ Lat x m 1 ∧ ‖(of f).det‖ = 1}
theorem mem_integralGL_iff_val_mem_image {g : x.G m} : g ∈ RamanujanSelberg.KO x.v m ↔ (g.val : Mx x m) ∈ Kim x m := by
  rw [LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL, mem_integralGL_iff_norm_det]; rfl
def vf (k : RamanujanSelberg.KO x.v m) : Mx x m := k.1.val
theorem vf_cont : Continuous (vf : RamanujanSelberg.KO x.v m → Mx x m) := (Units.continuous_val (M := Matrix (Fin m) (Fin m) x.K)).comp continuous_subtype_val

theorem prop (D : LocalCorrespondence.Ms x) {r : ℝ} (hr : 0 < r) {S : Set (Mx x m)} (hS : S ⊆ Kim x m)
    (hadd : ∀ s ∈ S, ∀ f ∈ Lat x m r, s + f ∈ S) :
    D.dk m (vf ⁻¹' S) * mu D m (Lat x m r) = mu D m S * D.dk m {k | vf k - e0 x m ∈ Lat x m r} := by
  have := D.haar
  have := D.haarK m
  let cs : Mx x m → Set (Mx x m) := fun s => {f | f - s ∈ Lat x m r}
  have hopen : IsOpen (Lat x m r) := by
    rw [Lat_pi]
    exact isOpen_set_pi Set.finite_univ fun _ _ =>
      isOpen_set_pi Set.finite_univ fun _ _ => IsUltrametricDist.isOpen_closedBall _ hr.ne'
  have hcs : ∀ s, IsOpen (cs s) := fun s => hopen.preimage (continuous_id.sub continuous_const)
  have h0 : ∀ s, s ∈ cs s := fun s i j => by simp [hr.le]
  have heq : ∀ s s', (cs s ∩ cs s').Nonempty → cs s = cs s' := by
    rintro s s' ⟨f, hf, hf'⟩
    ext g
    constructor <;> intro hg
    · have := Lat_add (Lat_add hg (Lat_neg hf)) hf'
      show g - s' ∈ Lat x m r
      rwa [show g - s + -(f - s) + (f - s') = g - s' by abel] at this
    · have := Lat_add (Lat_add hg (Lat_neg hf')) hf
      show g - s ∈ Lat x m r
      rwa [show g - s' + -(f - s') + (f - s) = g - s by abel] at this
  have hsub : ∀ s ∈ S, cs s ⊆ S := fun s hs f hf => by simpa using hadd s hs _ hf
  have hfin : (cs '' S).Finite := by
    have hc : IsCompact (Lat x m 1) := by
      rw [Lat_pi]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    obtain ⟨R, hR⟩ := hc.elim_finite_subcover cs hcs fun f _ => Set.mem_iUnion.2 ⟨f, h0 f⟩
    refine (R.finite_toSet.image cs).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨f, hf, hsf⟩ := Set.mem_iUnion₂.1 (hR (hS hs).1)
    exact ⟨f, hf, (heq s f ⟨s, h0 s, hsf⟩).symm⟩
  have hU : S = ⋃ C ∈ hfin.toFinset, C := by
    ext f; simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_image, exists_prop]
    exact ⟨fun hf => ⟨_, ⟨f, hf, rfl⟩, h0 f⟩, fun ⟨_, ⟨s, hs, rfl⟩, hf⟩ => hsub s hs hf⟩
  have hd : (hfin.toFinset : Set (Set (Mx x m))).PairwiseDisjoint id := by
    intro C hC C' hC' hne
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hC hC'
    obtain ⟨s, -, rfl⟩ := hC; obtain ⟨s', -, rfl⟩ := hC'
    refine Set.disjoint_left.2 fun f hf hf' => hne (heq s s' ⟨f, hf, hf'⟩)
  have e1 : ∀ C ∈ hfin.toFinset, mu D m C = mu D m (Lat x m r) := by
    intro C hC; simp only [Set.Finite.mem_toFinset] at hC; obtain ⟨s, -, rfl⟩ := hC
    show mu D m ((fun f => f - s) ⁻¹' Lat x m r) = _
    exact mu_trans D _ _
  have e2 : ∀ C ∈ hfin.toFinset, D.dk m (vf ⁻¹' C) =
      D.dk m {k | vf k - e0 x m ∈ Lat x m r} := by
    intro C hC; simp only [Set.Finite.mem_toFinset] at hC; obtain ⟨s, hs, rfl⟩ := hC
    have hs' := hS hs
    have dne : (of s).det ≠ 0 := fun e => by simpa [e] using hs'.2
    let g : RamanujanSelberg.KO x.v m := ⟨GeneralLinearGroup.mkOfDetNeZero (of s) dne, mem_integralGL_iff_val_mem_image.2 hs'⟩
    rw [← measure_preimage_mul (D.dk m) g⁻¹ {k | vf k - e0 x m ∈ Lat x m r}]
    congr 1; ext k
    have hk : IsIntegralMatrix₃ x.v g.1.val ∧ IsIntegralMatrix₃ x.v (g.1⁻¹).val := mem_integralGLSubgroup.1 (LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL x m ▸ g.2)
    show vf k - s ∈ Lat x m r ↔ ((g⁻¹).1.val * k.1.val - 1 : Matrix (Fin m) (Fin m) x.K) ∈ Lat x m r
    constructor <;> intro h
    · have := Lat_mul hk.2 h hr.le
      show ((g.1⁻¹).val * k.1.val - 1 : Matrix (Fin m) (Fin m) x.K) ∈ _
      rwa [show of (vf k - s) = k.1.val - g.1.val from rfl, Matrix.mul_sub, Units.inv_mul] at this
    · have := Lat_mul (f := ((g.1⁻¹).val * k.1.val - 1 : Matrix (Fin m) (Fin m) x.K)) hk.1 h hr.le
      rwa [show (of ((g.1⁻¹).val * k.1.val - 1 : Matrix (Fin m) (Fin m) x.K) : Matrix (Fin m) (Fin m) x.K) =
        (g.1⁻¹).val * k.1.val - 1 from rfl, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Units.mul_inv,
        Matrix.one_mul] at this
  have hm : ∀ C ∈ hfin.toFinset, MeasurableSet C := by
    intro C hC; simp only [Set.Finite.mem_toFinset] at hC; obtain ⟨s, -, rfl⟩ := hC
    exact (hcs s).measurableSet
  rw [hU, Set.preimage_iUnion₂, measure_biUnion_finset, show (⋃ C ∈ hfin.toFinset, C) = ⋃ C ∈ hfin.toFinset, id C from rfl, measure_biUnion_finset (μ := mu D m) hd hm, show (∑ p ∈ hfin.toFinset, mu D m (id p)) = ∑ p ∈ hfin.toFinset, mu D m p from rfl, Finset.sum_congr rfl e1,
    Finset.sum_congr rfl e2]
  · simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  · exact fun C hC C' hC' hne => (hd hC hC' hne).preimage vf
  · exact fun C hC => (hm C hC).preimage vf_cont.measurable

theorem norm_lt_iff (a : x.K) : ‖a‖ < 1 ↔ ‖a‖ ≤ (qv x.v)⁻¹ := SymplecticTransfer.norm_lt_one_iff a
theorem mu_Kim (D : LocalCorrespondence.Ms x) (m : ℕ) : mu D m (Kim x m) =
    D.dx (closedBall 0 1) ^ (m * m) * ENNReal.ofReal (∏ i : Fin m, (1 - (qv x.v)⁻¹ ^ (i.val + 1))) := by
  classical
  have := D.haar
  let O := x.v.adicCompletionIntegers x.F
  let κ := IsLocalRing.ResidueField O
  have hq : (Nat.card κ : ℝ) = qv x.v := by rw [show Nat.card κ = _ from AutomorphyLiftingStatement.card_res x.v]; rfl
  have hκ : Finite κ := Nat.finite_of_card_ne_zero fun h => (residueCard_ne_zero₄ x.v) (by rw [← hq, h]; simp)
  letI := Fintype.ofFinite κ
  have hmax : ∀ z : O, IsLocalRing.residue O z = 0 ↔ ‖(z : x.K)‖ ≤ (qv x.v)⁻¹ := by
    intro z
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← norm_lt_iff]
    constructor
    · intro hu
      refine ((SymplecticTransfer.mem_int_iff _).1 z.2).lt_of_ne fun h1 => hu ?_
      exact IsUnit.of_mul_eq_one (⟨(z : x.K)⁻¹, (SymplecticTransfer.mem_int_iff _).2 (by rw [norm_inv, h1, inv_one])⟩ : O)
        (Subtype.ext (mul_inv_cancel₀ fun h0 => by simp [h0] at h1))
    · rintro hlt ⟨u, rfl⟩
      have h3 := congrArg (fun w : O => ‖(w : x.K)‖) u.mul_inv
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one, norm_mul, norm_one] at h3
      have := (SymplecticTransfer.mem_int_iff _).1 ((u⁻¹ : Oˣ) : O).2
      nlinarith [norm_nonneg ((u : O) : x.K)]
  have hsurj := IsLocalRing.residue_surjective (R := O)
  choose sec hsec using hsurj
  let rep : GL (Fin m) κ → Mx x m := fun A i j => (sec (A.val i j) : x.K)
  let cs : GL (Fin m) κ → Set (Mx x m) := fun A => {f | f - rep A ∈ Lat x m (qv x.v)⁻¹}
  have hle : (qv x.v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_lt_residueCard₇ x.v).le
  have key : ∀ A f, f ∈ cs A ↔ ∃ h : f ∈ Lat x m 1,
      (of fun i j => (⟨f i j, (SymplecticTransfer.mem_int_iff _).2 (h i j)⟩ : O)).map (IsLocalRing.residue O) = A.val := by
    intro A f
    constructor
    · intro hf
      have h : f ∈ Lat x m 1 := fun i j => by
        have := norm_add_le_of_le_local ((hf i j).trans hle) ((SymplecticTransfer.mem_int_iff _).1 (sec (A.val i j)).2)
        simpa [rep] using this
      refine ⟨h, Matrix.ext fun i j => ?_⟩
      rw [Matrix.map_apply, ← hsec (A.val i j), ← sub_eq_zero, ← map_sub, hmax]
      exact hf i j
    · rintro ⟨h, e⟩ i j
      have := congrFun (congrFun e i) j
      rw [Matrix.map_apply, ← hsec (A.val i j), ← sub_eq_zero, ← map_sub, hmax] at this
      exact this
  have hU : Kim x m = ⋃ A ∈ (Finset.univ : Finset (GL (Fin m) κ)), cs A := by
    ext f; simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, key]
    constructor
    · rintro ⟨h, hd⟩
      set M := of fun i j => (⟨f i j, (SymplecticTransfer.mem_int_iff _).2 (h i j)⟩ : O)
      have hn : ‖((M.det : O) : x.K)‖ = 1 := by rw [← hd]; congr 1; exact O.subtype.map_det M
      refine ⟨GeneralLinearGroup.mkOfDetNeZero (M.map (IsLocalRing.residue O)) ?_, h, rfl⟩
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ne_eq, hmax, hn]
      exact not_le.2 (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ x.v))
    · rintro ⟨A, h, e⟩
      set M := of fun i j => (⟨f i j, (SymplecticTransfer.mem_int_iff _).2 (h i j)⟩ : O)
      refine ⟨h, ?_⟩
      have hA : IsLocalRing.residue O M.det ≠ 0 := by
        rw [RingHom.map_det, RingHom.mapMatrix_apply, e]; exact ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
      rw [ne_eq, hmax, ← norm_lt_iff, not_lt] at hA
      rw [show (of f).det = ((M.det : O) : x.K) from (O.subtype.map_det M).symm]
      exact le_antisymm ((SymplecticTransfer.mem_int_iff _).1 M.det.2) hA
  have hd : ((Finset.univ : Finset (GL (Fin m) κ)) : Set (GL (Fin m) κ)).PairwiseDisjoint cs :=
    fun A _ B _ hne => Set.disjoint_left.2 fun f hf hf' => hne (Units.ext
      (by obtain ⟨h, e⟩ := (key A f).1 hf; obtain ⟨h', e'⟩ := (key B f).1 hf'; exact e.symm.trans e'))
  have hopen : MeasurableSet (Lat x m (qv x.v)⁻¹) := by
    rw [Lat_pi]
    exact MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_closedBall (x := (0 : x.K)) (ε := (qv x.v)⁻¹)
  have e1 : ∀ A, mu D m (cs A) = mu D m (Lat x m (qv x.v)⁻¹) := fun A => by
    show mu D m ((fun f => f - rep A) ⁻¹' _) = _
    exact mu_trans D _ _
  rw [hU, measure_biUnion_finset hd fun A _ => (measurable_id.sub_const _) hopen]
  simp only [e1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mu_Lat]
  have hb : D.dx (closedBall (0 : x.K) (qv x.v)⁻¹) = ENNReal.ofReal (qv x.v)⁻¹ * D.dx (closedBall 0 1) := by
    simpa [closedBall, dist_zero_right] using SymplecticTransfer.addHaar_ball_residueCard_zpow D.dx (-1)
  rw [hb, mul_pow, ← mul_assoc, mul_comm (D.dx _ ^ _), ← ENNReal.ofReal_pow (inv_nonneg.2 (residueCard_pos₃ x.v).le),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 2
  rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field, ← Nat.card_eq_fintype_card, Nat.cast_prod]
  have e3 : ∀ i : Fin m, (((Nat.card κ) ^ m - (Nat.card κ) ^ (i : ℕ) : ℕ) : ℝ) =
      qv x.v ^ m * (1 - (qv x.v)⁻¹ ^ (m - i)) := fun i => by
    rw [Nat.cast_sub (Nat.pow_le_pow_right Nat.card_pos i.isLt.le)]
    push_cast; rw [hq]
    conv_rhs => rw [mul_sub, mul_one, inv_pow, ← pow_sub₀ _ (residueCard_ne_zero₄ x.v) (by omega), Nat.sub_sub_self i.isLt.le]
  simp only [e3, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    inv_pow _ (m * m)]
  rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ (residueCard_ne_zero₄ x.v)), one_mul]
  exact Fintype.prod_equiv Fin.revPerm _ _ fun i => by simp only [Fin.revPerm_apply, Fin.val_rev]; congr 2; omega
end ArtinGaloisProofs.SplitInversionFormula
