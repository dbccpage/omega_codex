import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries Filter
variable {p : ℕ} [Fact p.Prime] {σ n : Type} [Fintype n] [DecidableEq n]
theorem in_lat (S : Set (Matrix n n ℂ_[p])) (f : S.Finite) (N : ℕ) (h : ∀ l : List S, l.length = N + 1 → ∀ i j, ‖(l.map (↑) : List (Matrix n n ℂ_[p])).prod i j‖ ≤ 1) :
    ∃ P : GL n ℂ_[p], ∀ A ∈ S, ∀ i j, ‖(P⁻¹.1 * A * P.1) i j‖ ≤ 1 := by
  have := f.to_subtype
  let O : ValuationSubring ℂ_[p] := NormedField.valuation.valuationSubring
  let L := Submodule.span O (Set.image2 (fun (l : List S) j => (l.map (↑) : List (Matrix n n ℂ_[p])).prod *ᵥ Pi.single j 1) {l | l.length ≤ N} Set.univ)
  have e : ∀ j, Pi.single j 1 ∈ L := fun j => Submodule.subset_span ⟨[], N.zero_le, j, trivial, one_mulVec _⟩
  have : L.IsLattice ℂ_[p] := ⟨Submodule.fg_span ((List.finite_length_le S N).image2 _ Set.finite_univ), top_unique ((Pi.basisFun _ n).span_eq.ge.trans
    (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; simpa using e j)))⟩
  have : Module.Flat O L := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  have : Module.Free O L := Module.free_of_flat_of_isLocalRing
  let b := (Module.Free.chooseBasis O L).reindex (((Module.Free.chooseBasis O L).extendOfIsLattice ℂ_[p]).indexEquiv (Pi.basisFun _ n))
  have := (Pi.basisFun _ n).invertibleToMatrix (b.extendOfIsLattice ℂ_[p])
  refine ⟨unitOfInvertible ((Pi.basisFun _ n).toMatrix (b.extendOfIsLattice ℂ_[p])), fun A m i j => ?_⟩
  have k : ∀ v ∈ L, A *ᵥ v ∈ L := fun v u => (Submodule.span_le (p := L.comap (A.mulVecLin.restrictScalars O))).2 (by
    rintro _ ⟨l, x, j, -, rfl⟩
    show A *ᵥ _ ∈ L
    rw [mulVec_mulVec]
    obtain x | x := (show l.length ≤ N from x).eq_or_lt
    · rw [mulVec_single_one, pi_eq_sum_univ' (col _ _)]
      exact sum_mem fun i _ => L.smul_mem (⟨_, h (⟨A, m⟩ :: l) (by simp [x]) i j⟩ : O) (e i)
    · exact Submodule.subset_span ⟨⟨A, m⟩ :: l, x, j, trivial, rfl⟩) u
  rw [mul_assoc, (Units.inv_mul_eq_iff_eq_mul _).2 (show _ = _ * of fun i j => (b.repr ⟨_, k _ (b j).2⟩ i : ℂ_[p]) from Matrix.ext fun i j => by
    have := congrArg (·.1 i) (b.sum_repr ⟨_, k _ (b j).2⟩).symm
    rw [Submodule.coe_sum, Finset.sum_apply] at this
    simp only [mul_apply, val_unitOfInvertible, Module.Basis.toMatrix_apply, Pi.basisFun_repr, Module.Basis.extendOfIsLattice_apply, of_apply]
    exact this.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _))]
  exact (b.repr _ i).2
variable {Y : Fr p}
theorem in_tr (an : LogarithmConvergenceBounds) (r : Y.Q →* Matrix n n ℂ_[p]) (c : ∀ k l, IsLocallyConstant fun q => r q k l) : ∃ P : GL n ℂ_[p], ∀ q k l, ‖(P⁻¹.1 * r q * P.1 - 1) k l‖ < 1 := by
  have d : ∀ (l : List Y.Q) i j y, IteratedDifference₂ l (r · i j) y = ((l.reverse.map (r · - 1)).prod * r y) i j := fun l => by
    induction l with
    | nil => simp [IteratedDifference₂]
    | cons a l h => simp [IteratedDifference₂, h, mul_assoc, sub_mul, mul_sub]
  have o : IsOpen (r.ker : Set Y.Q) := by
    convert isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l => (c k l).isOpen_fiber ((1 : Matrix n n ℂ_[p]) k l)
    exact Set.ext fun q => by simp only [Set.mem_iInter]; exact Matrix.ext_iff.symm
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨N, h⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => show ∀ᶠ N : ℕ in atTop, ∀ l : List Y.Q, l.length = N + 1 → ‖IteratedDifference₂ l (r · i j) 1‖ ≤ ‖(p : ℂ_[p])‖ by
    obtain ⟨M, δ, x, -, y⟩ := ((an p Y).2 r.ker 1 o).1 _ ⟨(c i j).continuous, fun l e u => funext fun y => by
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 e
      simp [d, show r a = 1 from u a (by simp)]⟩
    by_cases z : 0 ≤ δ
    · exact ((((tendsto_pow_atTop_nhds_zero_of_lt_one z x).comp (tendsto_add_atTop_nat 1)).const_mul M).eventually_le_const (by simpa using p0)).mono fun N u l e =>
        (y l 1).trans (e ▸ u)
    obtain rfl : M = 0 := by
      have := (norm_nonneg _).trans (y [] 1)
      have := (norm_nonneg _).trans (y [1] 1)
      simp only [List.length_nil, pow_zero, mul_one, List.length_singleton, pow_one] at *
      nlinarith
    exact .of_forall fun N l _ => (y l 1).trans (by simp)).exists
  obtain ⟨w, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) N.succ_pos
  have w0 : w ≠ 0 := fun z => p0 (by simp [← e, z])
  have w1 : ‖w‖ < 1 := lt_of_pow_lt_pow_left₀ N.succ zero_le_one (by
    rw [← norm_pow, e, one_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one)
  obtain ⟨P, u⟩ := in_lat (Set.range fun q => w⁻¹ • (r q - 1)) (by
    rw [Set.range_comp' (fun A => w⁻¹ • (A - 1)) r]
    exact ((Set.Finite.pi' fun k => Set.Finite.pi' fun l => (c k l).range_finite).subset (by rintro _ ⟨q, rfl⟩ k l; exact ⟨q, rfl⟩)).image _) N fun l x i j => by
      obtain ⟨l, rfl⟩ := (Set.rangeFactorization_surjective.list_map.comp List.reverse_surjective) l
      have := h i j l (by simpa using x)
      rw [d, map_one, mul_one] at this
      rw [Function.comp, List.map_map]
      show ‖(List.map ((w⁻¹ • ·) ∘ (r · - 1)) l.reverse).prod i j‖ ≤ 1
      rw [← List.map_map, ← List.smul_prod, Matrix.smul_apply, norm_smul, show List.length _ = N + 1 by simpa using x,
        inv_pow, e, norm_inv]
      exact inv_mul_le_one_of_le₀ this (norm_nonneg _)
  refine ⟨P, fun q k l => ?_⟩
  rw [show P⁻¹.1 * r q * P.1 - 1 = w • (P⁻¹.1 * w⁻¹ • (r q - 1) * P.1) by simp [smul_smul, w0, mul_sub, sub_mul], Matrix.smul_apply, norm_smul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) w1 (u _ ⟨q, rfl⟩ k l)
end ProPGrothendieck.SurfaceGroupOuterActions.M
