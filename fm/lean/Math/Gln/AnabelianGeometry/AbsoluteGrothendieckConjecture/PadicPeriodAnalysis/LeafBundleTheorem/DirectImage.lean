import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.IsogenyComponents

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def regularRepMatrix (Y : leafFunctionData S L) (j : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin S.g) Cp)) :
    Matrix (Fin n × (Fin S.h → Fin (p ^ j))) (Fin n × (Fin S.h → Fin (p ^ j))) (MvPowerSeries (Fin S.g) Cp) :=
  fun ik kν => isogenyComponents Y j (M ik.1 kν.1 * Y.ua (latticeModPowRep S.h j kν.2)) ik.2

theorem isogenyComponents_add (hW : W4Norm S) (j : ℕ) {g g' : MvPowerSeries (Fin S.g) Cp}
    (hg : ∀ κ, isogenyComponents Y j g κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) (hge : g = isogenyRecombine Y j (isogenyComponents Y j g))
    (hg' : ∀ κ, isogenyComponents Y j g' κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) (hge' : g' = isogenyRecombine Y j (isogenyComponents Y j g')) :
    isogenyComponents Y j (g + g') = isogenyComponents Y j g + isogenyComponents Y j g' := by
  conv_lhs => rw [hge, hge', isogenyRecombine_add]
  exact isogenyComponents_dec hW j _ fun κ => add_mem (hg κ) (hg' κ)

theorem isogenyRecombine_zero (j : ℕ) : isogenyRecombine Y j (fun _ => 0) = 0 := by
  simp only [isogenyRecombine]
  refine Finset.sum_eq_zero fun κ _ => ?_
  rw [show (0 : MvPowerSeries (Fin S.g) Cp) = C 0 from (map_zero _).symm, subst_isogenyIterate_C, map_zero, mul_zero]

theorem isogenyRecombine_sum (j : ℕ) {ι : Type*} (s : Finset ι)
    (h : ι → (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    isogenyRecombine Y j (fun κ => ∑ x ∈ s, h x κ) = ∑ x ∈ s, isogenyRecombine Y j (h x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isogenyRecombine_zero (Y := Y) j
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, isogenyRecombine_add]
    congr 1
    funext κ
    rw [Pi.add_apply, Finset.sum_insert ha]

theorem regularRepMatrix_entry (j : ℕ) {m : ℕ} (M : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin S.g) Cp))
    (w : Fin m × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) (i : Fin m) (κ : Fin S.h → Fin (p ^ j)) :
    (regularRepMatrix Y j M).mulVec w (i, κ) =
      ∑ k, ∑ ν, isogenyComponents Y j (M i k * Y.ua (latticeModPowRep S.h j ν)) κ * w (k, ν) := by
  show ∑ x, regularRepMatrix Y j M (i, κ) x * w x = _
  rw [Fintype.sum_prod_type]
  rfl

theorem mulVec_directImageSection_apply (j : ℕ) {m : ℕ} (M : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin S.g) Cp))
    (w : Fin m × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) (i : Fin m) :
    M.mulVec (sectionFromDirectImage Y j w) i =
      ∑ k, ∑ ν, subst (S.powerSeriesFamilyIterate L.pp j) (w (k, ν)) * (M i k * Y.ua (latticeModPowRep S.h j ν)) := by
  show ∑ k, M i k * sectionFromDirectImage Y j w k = _
  refine Finset.sum_congr rfl fun k _ => ?_
  show M i k * ∑ ν, Y.ua (latticeModPowRep S.h j ν) * subst (S.powerSeriesFamilyIterate L.pp j) (w (k, ν)) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

theorem regularRepMatrix_mulVec (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) {m : ℕ} (M : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin S.g) Cp))
    (hM : ∀ i k, M i k ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n))
    (w : Fin m × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp)
    (hw : ∀ x, w x ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) (i : Fin m) (κ : Fin S.h → Fin (p ^ j)) :
    (regularRepMatrix Y j M).mulVec w (i, κ) = isogenyComponents Y j (M.mulVec (sectionFromDirectImage Y j w) i) κ := by
  obtain ⟨C, hC⟩ := isogenyComponents_exists hW j n hjn hr
  have h0 : 0 < Y.rho L.n0 := (radii_pos' (Y.rho_mem _)).1
  have hg : ∀ k (ν : Fin S.h → Fin (p ^ j)), M i k * Y.ua (latticeModPowRep S.h j ν) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
    fun k ν => Subring.mul_mem _ (hM i k) (ua_mem_tateAlgebraEqualRadius (Y.rho_mem _) (natCast_vector_mem_lat_zero (S := S) _))
  have hterm : ∀ k ν, subst (S.powerSeriesFamilyIterate L.pp j) (w (k, ν)) * (M i k * Y.ua (latticeModPowRep S.h j ν)) =
      isogenyRecombine Y j (fun κ' => isogenyComponents Y j (M i k * Y.ua (latticeModPowRep S.h j ν)) κ' * w (k, ν)) := by
    intro k ν
    have he := (hC _ (hg k ν)).2.2
    calc subst (S.powerSeriesFamilyIterate L.pp j) (w (k, ν)) * (M i k * Y.ua (latticeModPowRep S.h j ν))
        = subst (S.powerSeriesFamilyIterate L.pp j) (w (k, ν)) *
            isogenyRecombine Y j (isogenyComponents Y j (M i k * Y.ua (latticeModPowRep S.h j ν))) := congrArg _ he
      _ = _ := by
          rw [subst_iterate_mul_isogenyRecombine]
          congr 1
          funext κ'
          ring
  have hmem : ∀ κ', (∑ k, ∑ ν, isogenyComponents Y j (M i k * Y.ua (latticeModPowRep S.h j ν)) κ' * w (k, ν)) ∈
      tateAlgebraEqualRadius Cp S.g (Y.rho L.n0) := fun κ' =>
    Subring.sum_mem _ fun k _ => Subring.sum_mem _ fun ν _ =>
      Subring.mul_mem _ (mem_tateAlgebraEqualRadius_of_radius_le h0 hr ((hC _ (hg k ν)).1 κ')) (hw _)
  rw [regularRepMatrix_entry, mulVec_directImageSection_apply]
  have hsum : (∑ k, ∑ ν, subst (S.powerSeriesFamilyIterate L.pp j) (w (k, ν)) * (M i k * Y.ua (latticeModPowRep S.h j ν))) =
      isogenyRecombine Y j (fun κ' => ∑ k, ∑ ν, isogenyComponents Y j (M i k * Y.ua (latticeModPowRep S.h j ν)) κ' * w (k, ν)) := by
    rw [isogenyRecombine_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [isogenyRecombine_sum]
    exact Finset.sum_congr rfl fun ν _ => hterm k ν
  rw [hsum, isogenyComponents_dec hW j _ hmem]

theorem regularRepMatrix_mul (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) {m : ℕ} (M M' : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin S.g) Cp))
    (hM : ∀ i k, M i k ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (hM' : ∀ i k, M' i k ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    regularRepMatrix Y j M * regularRepMatrix Y j M' = regularRepMatrix Y j (M * M') := by
  obtain ⟨C, hC⟩ := isogenyComponents_exists hW j n hjn hr
  have h0 : 0 < Y.rho L.n0 := (radii_pos' (Y.rho_mem _)).1
  have hua : ∀ ν : Fin S.h → Fin (p ^ j), Y.ua (latticeModPowRep S.h j ν) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
    fun ν => ua_mem_tateAlgebraEqualRadius (Y.rho_mem _) (natCast_vector_mem_lat_zero (S := S) _)
  refine Matrix.ext fun ik kν => ?_
  obtain ⟨i, κ⟩ := ik
  obtain ⟨k, ν⟩ := kν
  set col : Fin m × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp :=
    fun x => regularRepMatrix Y j M' x (k, ν) with hcol
  have hcolmem : ∀ x, col x ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0) := fun x =>
    mem_tateAlgebraEqualRadius_of_radius_le h0 hr ((hC _ (Subring.mul_mem _ (hM' x.1 k) (hua ν))).1 x.2)
  have hmul : (regularRepMatrix Y j M * regularRepMatrix Y j M') (i, κ) (k, ν) = (regularRepMatrix Y j M).mulVec col (i, κ) := rfl
  rw [hmul, regularRepMatrix_mulVec hW j n hjn hr M hM col hcolmem]
  have hphi : sectionFromDirectImage Y j col = fun l => M' l k * Y.ua (latticeModPowRep S.h j ν) := by
    funext l
    exact ((hC _ (Subring.mul_mem _ (hM' l k) (hua ν))).2.2).symm
  rw [hphi]
  show isogenyComponents Y j (∑ l, M i l * (M' l k * Y.ua (latticeModPowRep S.h j ν))) κ =
    isogenyComponents Y j ((M * M') i k * Y.ua (latticeModPowRep S.h j ν)) κ
  rw [Matrix.mul_apply, Finset.sum_mul]
  simp only [mul_assoc]

theorem representativeCarry_zero_left (j : ℕ) (ν : Fin S.h → Fin (p ^ j)) : representativeCarry S.h j 0 ν = 0 := by
  funext i
  simp only [representativeCarry, Pi.zero_apply, Fin.val_zero, zero_add]
  rw [Nat.div_eq_of_lt (ν i).2]
  simp

theorem isogenyComponents_mul_ua_diag (hW : W4Norm S) (j : ℕ) {g : MvPowerSeries (Fin S.g) Cp}
    (hg : ∀ κ, isogenyComponents Y j g κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) (hge : g = isogenyRecombine Y j (isogenyComponents Y j g))
    (ν : Fin S.h → Fin (p ^ j)) :
    isogenyComponents Y j (g * Y.ua (latticeModPowRep S.h j ν)) ν = isogenyComponents Y j g 0 := by
  conv_lhs => rw [hge]
  rw [isogenyComponents_recombine_mul_ua hW j _ hg ν]
  simp only [sub_self, representativeCarry_zero_left, Y.unit_zero₂, one_mul]

theorem regularRepMatrix_trace (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) {m : ℕ} (M : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin S.g) Cp))
    (hM : ∀ i k, M i k ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    (regularRepMatrix Y j M).trace =
      (Fintype.card (Fin S.h → Fin (p ^ j)) : MvPowerSeries (Fin S.g) Cp) * isogenyComponents Y j M.trace 0 := by
  obtain ⟨C, hC⟩ := isogenyComponents_exists hW j n hjn hr
  have h0 : 0 < Y.rho L.n0 := (radii_pos' (Y.rho_mem _)).1
  have hcm : ∀ i κ, isogenyComponents Y j (M i i) κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0) :=
    fun i κ => mem_tateAlgebraEqualRadius_of_radius_le h0 hr ((hC _ (hM i i)).1 κ)
  have htr : isogenyComponents Y j M.trace = ∑ i, isogenyComponents Y j (M i i) := by
    have h1 : M.trace = isogenyRecombine Y j (fun κ => ∑ i, isogenyComponents Y j (M i i) κ) := by
      rw [isogenyRecombine_sum]
      exact Finset.sum_congr rfl fun i _ => (hC _ (hM i i)).2.2
    rw [h1, isogenyComponents_dec hW j _ fun κ => Subring.sum_mem _ fun i _ => hcm i κ]
    funext κ
    rw [Finset.sum_apply]
  rw [htr, Finset.sum_apply]
  show ∑ x, regularRepMatrix Y j M x x = _
  rw [Fintype.sum_prod_type]
  simp only [regularRepMatrix]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun ν _ => isogenyComponents_mul_ua_diag hW j (hcm i) (hC _ (hM i i)).2.2 ν]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem latticeModPowRep_zero (j : ℕ) : latticeModPowRep S.h j (0 : Fin S.h → Fin (p ^ j)) = 0 := by
  funext i; simp [latticeModPowRep]

open Classical in
theorem isogenyComponents_C (hW : W4Norm S) (j : ℕ) (c : Cp) :
    isogenyComponents Y j (C c) = fun κ => if κ = 0 then C c else 0 := by
  have hd : isogenyRecombine Y j (fun κ => if κ = 0 then (C c : MvPowerSeries (Fin S.g) Cp) else 0) = C c := by
    simp only [isogenyRecombine]
    rw [Finset.sum_eq_single 0]
    · rw [if_pos rfl, subst_isogenyIterate_C, latticeModPowRep_zero, Y.unit_zero₂, one_mul]
    · intro κ _ hκ
      rw [if_neg hκ, show (0 : MvPowerSeries (Fin S.g) Cp) = C 0 from (map_zero _).symm, subst_isogenyIterate_C,
        map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [← hd]
  refine isogenyComponents_dec hW j _ fun κ => ?_
  split_ifs
  · exact MvPowerSeries.isRestricted_C _ _
  · exact zero_mem _

theorem regularRepMatrix_e_trace (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) :
    (regularRepMatrix Y j (N.B.e (Y.rho n))).trace =
      ((Fintype.card (Fin S.h → Fin (p ^ j)) * N.B.m : ℕ) : MvPowerSeries (Fin S.g) Cp) := by
  rw [regularRepMatrix_trace hW j n hjn hr _ (N.B.e_mem _ (Y.rho_mem n)), N.B.e_rank _ (Y.rho_mem n)]
  have : ((N.B.m : ℕ) : MvPowerSeries (Fin S.g) Cp) = C (N.B.m : Cp) := by simp
  rw [this, isogenyComponents_C hW j]
  simp only [if_pos rfl]
  push_cast
  simp

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
