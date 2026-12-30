import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.DirectImage

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem subst_powerSeriesFamilyIterate_sum (j : ℕ) {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin S.g) Cp) :
    subst (S.powerSeriesFamilyIterate L.pp j) (∑ x ∈ s, f x) = ∑ x ∈ s, subst (S.powerSeriesFamilyIterate L.pp j) (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (0 : MvPowerSeries (Fin S.g) Cp) = MvPowerSeries.C 0 from (map_zero (MvPowerSeries.C (σ := Fin S.g) (R := Cp))).symm, subst_isogenyIterate_C]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, subst_isogenyIterate_add, ih]

theorem isogenyRecombine_ite_eq_one (j : ℕ) :
    isogenyRecombine Y j (fun κ => if κ = 0 then (1 : MvPowerSeries (Fin S.g) Cp) else 0) = 1 := by
  simp only [isogenyRecombine]
  rw [Finset.sum_eq_single 0]
  · rw [if_pos rfl, show (1 : MvPowerSeries (Fin S.g) Cp) = MvPowerSeries.C 1 from (map_one _).symm, subst_isogenyIterate_C,
      latticeModPowRep_zero, Y.unit_zero₂, one_mul]
  · intro κ _ hκ
    rw [if_neg hκ, show (0 : MvPowerSeries (Fin S.g) Cp) = MvPowerSeries.C 0 from (map_zero (MvPowerSeries.C (σ := Fin S.g) (R := Cp))).symm, subst_isogenyIterate_C,
      map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem isogenyRecombine_mul (j : ℕ) (h h' : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    isogenyRecombine Y j h * isogenyRecombine Y j h' =
      isogenyRecombine Y j (fun κ => ∑ ν, h' ν * (Y.ua (representativeCarry S.h j (κ - ν) ν) * h (κ - ν))) := by
  rw [isogenyRecombine_sum j Finset.univ (fun ν κ => h' ν * (Y.ua (representativeCarry S.h j (κ - ν) ν) * h (κ - ν)))]
  conv_lhs => rw [show isogenyRecombine Y j h' = ∑ ν, Y.ua (latticeModPowRep S.h j ν) * subst (S.powerSeriesFamilyIterate L.pp j) (h' ν) from rfl]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← subst_iterate_mul_isogenyRecombine, ← isogenyRecombine_mul_ua]
  ring

variable (Y) in
def decomposableSubring (j : ℕ) : Subring (MvPowerSeries (Fin S.g) Cp) where
  carrier := {g | ∃ h : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp,
    (∀ κ, h κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) ∧ g = isogenyRecombine Y j h}
  zero_mem' := ⟨fun _ => 0, fun _ => zero_mem _, (isogenyRecombine_zero j).symm⟩
  one_mem' := ⟨fun κ => if κ = 0 then 1 else 0, fun κ => by dsimp only; split_ifs <;> simp, (isogenyRecombine_ite_eq_one j).symm⟩
  add_mem' := by
    rintro _ _ ⟨h, hh, rfl⟩ ⟨h', hh', rfl⟩
    exact ⟨h + h', fun κ => add_mem (hh κ) (hh' κ), isogenyRecombine_add j h h'⟩
  neg_mem' := by
    rintro _ ⟨h, hh, rfl⟩
    refine ⟨-h, fun κ => neg_mem (hh κ), ?_⟩
    have := isogenyRecombine_sub (Y := Y) j (fun _ => 0) h
    rw [isogenyRecombine_zero, zero_sub] at this
    rw [this]
    congr 1
    funext κ
    simp
  mul_mem' := by
    rintro _ _ ⟨h, hh, rfl⟩ ⟨h', hh', rfl⟩
    refine ⟨_, fun κ => ?_, isogenyRecombine_mul j h h'⟩
    refine Subring.sum_mem _ fun ν _ => Subring.mul_mem _ (hh' ν) (Subring.mul_mem _ ?_ (hh _))
    exact ua_mem_tateAlgebraEqualRadius (Y.rho_mem _) (natCast_vector_mem_lat_zero (S := S) _)

theorem isogenyComponents_spec (hW : W4Norm S) (j : ℕ) {g : MvPowerSeries (Fin S.g) Cp}
    (hg : g ∈ decomposableSubring Y j) :
    (∀ κ, isogenyComponents Y j g κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) ∧ g = isogenyRecombine Y j (isogenyComponents Y j g) := by
  obtain ⟨h, hh, rfl⟩ := hg
  rw [isogenyComponents_dec hW j h hh]
  exact ⟨hh, rfl⟩

theorem ua_mem_decomposableSubring (j : ℕ) (ν : Fin S.h → Fin (p ^ j)) :
    Y.ua (latticeModPowRep S.h j ν) ∈ decomposableSubring Y j := by
  refine ⟨fun κ => if κ = ν then 1 else 0, fun κ => by dsimp only; split_ifs <;> simp, ?_⟩
  simp only [isogenyRecombine]
  rw [Finset.sum_eq_single ν]
  · rw [if_pos rfl, show (1 : MvPowerSeries (Fin S.g) Cp) = MvPowerSeries.C 1 from (map_one _).symm, subst_isogenyIterate_C,
      map_one, mul_one]
  · intro κ _ hκ
    rw [if_neg hκ, show (0 : MvPowerSeries (Fin S.g) Cp) = MvPowerSeries.C 0 from (map_zero (MvPowerSeries.C (σ := Fin S.g) (R := Cp))).symm, subst_isogenyIterate_C,
      map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem subst_iterate_mem_decomposableSubring (j : ℕ) {c : MvPowerSeries (Fin S.g) Cp} (hc : c ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) :
    subst (S.powerSeriesFamilyIterate L.pp j) c ∈ decomposableSubring Y j := by
  refine ⟨fun κ => if κ = 0 then c else 0, fun κ => by dsimp only; split_ifs; exacts [hc, zero_mem _], ?_⟩
  simp only [isogenyRecombine]
  rw [Finset.sum_eq_single 0]
  · rw [if_pos rfl, latticeModPowRep_zero, Y.unit_zero₂, one_mul]
  · intro κ _ hκ
    rw [if_neg hκ, show (0 : MvPowerSeries (Fin S.g) Cp) = MvPowerSeries.C 0 from (map_zero (MvPowerSeries.C (σ := Fin S.g) (R := Cp))).symm, subst_isogenyIterate_C,
      map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem tate_mem (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n) (hr : Y.rho L.n0 ≤ Y.rk (n - j))
    {g : MvPowerSeries (Fin S.g) Cp} (hg : g ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) : g ∈ decomposableSubring Y j := by
  obtain ⟨C, hC⟩ := isogenyComponents_exists hW j n hjn hr
  have h0 : 0 < Y.rho L.n0 := (radii_pos' (Y.rho_mem _)).1
  exact ⟨isogenyComponents Y j g, fun κ => mem_tateAlgebraEqualRadius_of_radius_le h0 hr ((hC g hg).1 κ), (hC g hg).2.2⟩

theorem exists_level_le_rk_sub (j : ℕ) {r : ℝ} (hr : r < 1) : ∃ n, L.n0 + j ≤ n ∧ r ≤ Y.rk (n - j) := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (Y.rk_tend.eventually (lt_mem_nhds hr))
  refine ⟨M + L.n0 + j, by omega, ?_⟩
  exact (hM _ (by omega)).le

theorem directImageSection_apply (j : ℕ) {m : ℕ} (w : Fin m × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp)
    (i : Fin m) : sectionFromDirectImage Y j w i = isogenyRecombine Y j (fun κ => w (i, κ)) := rfl

theorem directImageSection_injective (hW : W4Norm S) (j : ℕ) {m : ℕ}
    {w w' : Fin m × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hw : ∀ x, w x ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) (hw' : ∀ x, w' x ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0))
    (he : sectionFromDirectImage Y j w = sectionFromDirectImage Y j w') : w = w' := by
  funext x
  obtain ⟨i, κ⟩ := x
  have h := congrFun he i
  rw [directImageSection_apply, directImageSection_apply] at h
  have := isogenyRecombine_inj hW j (fun κ => hw (i, κ)) (fun κ => hw' (i, κ)) h
  exact congrFun this κ

theorem phi_regMat (hW : W4Norm S) (j : ℕ) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin S.g) Cp)) (hM : ∀ i k, M i k ∈ decomposableSubring Y j)
    (w : Fin m × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    sectionFromDirectImage Y j ((regularRepMatrix Y j M).mulVec w) = M.mulVec (sectionFromDirectImage Y j w) := by
  funext i
  rw [mulVec_directImageSection_apply]
  show ∑ κ, Y.ua (latticeModPowRep S.h j κ) * subst (S.powerSeriesFamilyIterate L.pp j) ((regularRepMatrix Y j M).mulVec w (i, κ)) = _
  simp_rw [regularRepMatrix_entry, subst_powerSeriesFamilyIterate_sum, subst_isogenyIterate_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hg := (isogenyComponents_spec hW j (Subring.mul_mem _ (hM i k) (ua_mem_decomposableSubring (Y := Y) j ν))).2
  conv_rhs => rw [hg]
  simp only [isogenyRecombine, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  ring

theorem regMat_mul (hW : W4Norm S) (j : ℕ) {m : ℕ}
    (M M' : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin S.g) Cp))
    (hM : ∀ i k, M i k ∈ decomposableSubring Y j) (hM' : ∀ i k, M' i k ∈ decomposableSubring Y j) :
    regularRepMatrix Y j M * regularRepMatrix Y j M' = regularRepMatrix Y j (M * M') := by
  have hent : ∀ (A : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin S.g) Cp)), (∀ i k, A i k ∈ decomposableSubring Y j) →
      ∀ x y, regularRepMatrix Y j A x y ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0) := fun A hA x y =>
    (isogenyComponents_spec hW j (Subring.mul_mem _ (hA x.1 y.1) (ua_mem_decomposableSubring (Y := Y) j y.2))).1 x.2
  have hMM : ∀ i k, (M * M') i k ∈ decomposableSubring Y j := fun i k => by
    rw [Matrix.mul_apply]
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hM i l) (hM' l k)
  refine Matrix.ext fun x y => ?_
  have hcol : ∀ (A : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin S.g) Cp)), (∀ i k, A i k ∈ decomposableSubring Y j) →
      sectionFromDirectImage Y j (fun z => regularRepMatrix Y j A z y) = fun l => A l y.1 * Y.ua (latticeModPowRep S.h j y.2) := by
    intro A hA
    funext l
    rw [directImageSection_apply]
    exact ((isogenyComponents_spec hW j (Subring.mul_mem _ (hA l y.1) (ua_mem_decomposableSubring (Y := Y) j y.2))).2).symm
  have h1 : (fun z => (regularRepMatrix Y j M * regularRepMatrix Y j M') z y) =
      (regularRepMatrix Y j M).mulVec (fun z => regularRepMatrix Y j M' z y) := rfl
  have key : (fun z => (regularRepMatrix Y j M * regularRepMatrix Y j M') z y) = fun z => regularRepMatrix Y j (M * M') z y := by
    refine directImageSection_injective hW j (fun z => ?_) (fun z => hent _ hMM z y) ?_
    · show (regularRepMatrix Y j M).mulVec (fun z => regularRepMatrix Y j M' z y) z ∈ _
      exact Subring.sum_mem _ fun z' _ => Subring.mul_mem _ (hent M hM z z') (hent M' hM' z' y)
    · rw [h1, phi_regMat hW j M hM, hcol M' hM', hcol (M * M') hMM]
      funext l
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  exact congrFun key x

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
