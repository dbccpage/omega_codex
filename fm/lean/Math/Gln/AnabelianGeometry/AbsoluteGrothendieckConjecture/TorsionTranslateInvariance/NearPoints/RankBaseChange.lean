import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement

namespace AbsoluteGrothendieck.W72.Step
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}

theorem constantCoeff_expSeries_scaled (y : CC) : PowerSeries.constantCoeff (es y) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, es, PowerSeries.coeff_rescale]
  simp
theorem coeff_one_expSeries_scaled (y : CC) : PowerSeries.coeff 1 (es y) = y := by
  rw [es, PowerSeries.coeff_rescale]
  simp
theorem expSeries_scaled_ne_zero (y : CC) : es y ≠ 0 := (expSeriesUnit y).ne_zero

def st_d (β : (Fin h → ℤ_[p]) → CC) (δ : Fin R → Fin h → ℤ_[p]) :
    (Fin R → PowerSeries CC) →ₗ[PowerSeries CC] PowerSeries CC where
  toFun := dd β δ
  map_add' := fun v w => by simp [dd, add_mul, Finset.sum_add_distrib]
  map_smul' := fun c v => by simp [dd, Finset.mul_sum, mul_assoc]
def st_ev : (Fin R → PowerSeries CC) →ₗ[CC] (Fin R → CC) where
  toFun := ev0
  map_add' := fun v w => by ext r; simp [ev0]
  map_smul' := fun c v => by ext r; simp [ev0]

theorem st_lam (β : (Fin h → ℤ_[p]) → CC) (δ : Fin R → Fin h → ℤ_[p]) (w : Fin R → PowerSeries CC) :
    PowerSeries.coeff 1 (dd β δ w) = ∑ r, ev0 w r * β (δ r) := by
  rw [dd, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [constantCoeff_expSeries_scaled, coeff_one_expSeries_scaled, ev0, PowerSeries.coeff_one]

variable {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {δ : Fin R → Fin h → ℤ_[p]}
  {x : Fin R → CC} {w : Fin R → Fin R → PowerSeries CC} {i0 : Fin R}

theorem st_notin (h0 : dd β δ (w i0) = PowerSeries.X) (h1 : ∀ i, i ≠ i0 → dd β δ (w i) = 0)
    {S : Set (Fin R → CC)} (hS : ∀ v ∈ S, ∃ i, i ≠ i0 ∧ v = ev0 (w i)) : ev0 (w i0) ∉ Submodule.span CC S := by
  intro hm
  have : ∀ v ∈ Submodule.span CC S, ∑ r, v r * β (δ r) = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨i, hi, rfl⟩ := hS v hv; rw [← st_lam, h1 i hi, map_zero]
    | zero => simp
    | add u v _ _ hu hv => simp [add_mul, Finset.sum_add_distrib, hu, hv]
    | smul c v _ hv => simp [mul_assoc, ← Finset.mul_sum, hv]
  have h2 := this _ hm
  rw [← st_lam, h0] at h2
  simp at h2

theorem linearIndependent_exp_smul (hd : (Matrix.of w).det ≠ 0) (u : Fin R → CC) : LinearIndependent CC fun i => es (u i) • w i := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 : LinearIndependent (PowerSeries CC) w := Matrix.linearIndependent_rows_of_det_ne_zero hd
  have h2 := Fintype.linearIndependent_iff.mp h1 (fun i => PowerSeries.C (g i) * es (u i)) (by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul, ← PowerSeries.algebraMap_eq, algebraMap_smul]) i
  simpa [expSeries_scaled_ne_zero] using h2

open Classical in
theorem eq_span_exp_smul_of_eqv (hE : EigBasis p β T x w) (h0 : dd β δ (w i0) = PowerSeries.X)
    (h1 : ∀ i, i ≠ i0 → dd β δ (w i) = 0) (y : CC) :
    KK β T δ y = Submodule.span CC ((fun i => es (y - x i) • w i) ''
      ((Finset.univ.filter fun i => i ≠ i0 ∧ Eqv β (x i) y : Finset (Fin R)) : Set (Fin R))) := by
  obtain ⟨-, -, -, -, hy⟩ := hE
  obtain ⟨e1, e2, -⟩ := hy y
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro v ⟨hv, hv0⟩
    have h2 : v ∈ Submodule.span CC ((fun i => es (y - x i) • w i) ''
        ((Finset.univ.filter fun i => Eqv β (x i) y : Finset (Fin R)) : Set (Fin R))) := by
      have := (e2 v).mpr hv
      rw [e1] at this
      convert this using 2
      ext u; simp [eq_comm]
    obtain ⟨g, hg⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' CC).mp h2
    have h3 : ∀ i, st_d β δ (g i • es (y - x i) • w i) =
        if i = i0 then PowerSeries.C (g i) * (es (y - x i) * PowerSeries.X) else 0 := by
      intro i
      rw [← algebraMap_smul (PowerSeries CC), map_smul, map_smul, PowerSeries.algebraMap_eq]
      split_ifs with hi
      · subst hi; exact congrArg (fun t => _ * (_ * t)) h0
      · have : st_d β δ (w i) = 0 := h1 i hi
        simp [this]
    have h4 : st_d β δ v = 0 := hv0
    rw [← hg, map_sum, Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_ite_eq'] at h4
    rw [SetLike.mem_coe, ← hg]
    refine Submodule.sum_mem _ fun i hi => ?_
    by_cases hi0 : i = i0
    · subst hi0
      rw [if_pos hi] at h4
      have : g i = 0 := by simpa [expSeries_scaled_ne_zero, PowerSeries.X_ne_zero] using h4
      simp [this]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simpa [hi0] using hi, rfl⟩)
  · rintro v ⟨i, hi, rfl⟩
    have hi' : i ≠ i0 ∧ Eqv β (x i) y := by simpa using hi
    refine ⟨(e2 _).mp (e1 ▸ Submodule.subset_span ⟨i, hi'.2, rfl⟩), ?_⟩
    show st_d β δ _ = 0
    have : st_d β δ (w i) = 0 := h1 i hi'.1
    rw [map_smul, this, smul_zero]

open Classical in
theorem st_dim (hE : EigBasis p β T x w) (h0 : dd β δ (w i0) = PowerSeries.X)
    (h1 : ∀ i, i ≠ i0 → dd β δ (w i) = 0) (y : CC) :
    Module.finrank CC (KK β T δ y) = (Finset.univ.filter fun i => i ≠ i0 ∧ Eqv β (x i) y).card ∧
    Module.finrank CC (KernelEigensectionsVanishingAtZero β T δ y) +
      Module.finrank CC (Submodule.span CC {v | ∃ i, (i ≠ i0 ∧ Eqv β (x i) y) ∧ v = ev0 (w i)}) =
      (Finset.univ.filter fun i => i ≠ i0 ∧ Eqv β (x i) y).card := by
  set S := (Finset.univ.filter fun i => i ≠ i0 ∧ Eqv β (x i) y) with hS
  have hK := eq_span_exp_smul_of_eqv hE h0 h1 y
  have a1 : Module.finrank CC (KK β T δ y) = S.card := by
    have hl := (linearIndependent_exp_smul hE.2.1 fun i => y - x i).comp (Subtype.val : S → Fin R) Subtype.val_injective
    rw [hK, Set.image_eq_range]
    exact (finrank_span_eq_card hl).trans (Fintype.card_coe S)
  refine ⟨a1, ?_⟩
  haveI : FiniteDimensional CC (KK β T δ y) := by
    rw [hK]; exact FiniteDimensional.span_of_finite _ ((Finset.finite_toSet _).image _)
  have a2 := LinearMap.finrank_range_add_finrank_ker (st_ev.domRestrict (KK β T δ y))
  have a3 : LinearMap.range (st_ev.domRestrict (KK β T δ y)) =
      Submodule.span CC {v | ∃ i, (i ≠ i0 ∧ Eqv β (x i) y) ∧ v = ev0 (w i)} := by
    rw [LinearMap.range_domRestrict, hK, Submodule.map_span, Set.image_image]
    congr 1
    have : ∀ i, st_ev (es (y - x i) • w i) = ev0 (w i) := fun i => by
      ext r; simp [st_ev, ev0, constantCoeff_expSeries_scaled]
    ext v; simp [this, eq_comm]
  have a4 : KernelEigensectionsVanishingAtZero β T δ y = (LinearMap.ker (st_ev.domRestrict (KK β T δ y))).map (KK β T δ y).subtype := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro v ⟨hv, hv0⟩
      exact ⟨⟨v, hv⟩, funext hv0, rfl⟩
    · rintro v ⟨u, hu, rfl⟩
      exact Submodule.subset_span ⟨u.2, fun r => congrFun (LinearMap.mem_ker.mp hu) r⟩
  rw [a4, Submodule.finrank_map_subtype_eq, ← a3, add_comm, a2, a1]

theorem map_expSeries_scaled {CC' : Type} [NontriviallyNormedField CC'] [CharZero CC'] (φ : CC →+* CC') (y : CC) :
    PowerSeries.map φ (es y) = es (φ y) := by
  ext n
  simp [es, PowerSeries.coeff_rescale]

theorem map_restriction_eq {CC' : Type} [NontriviallyNormedField CC'] [CharZero CC'] (φ : CC →+* CC')
    (io : ℂ_[p] →+* CC) (io' : ℂ_[p] →+* CC') (hio : ∀ a, φ (io a) = io' a) (β : (Fin h → ℤ_[p]) → CC)
    (f : padicComplexPowerSeries p h) : PowerSeries.map φ (onS io β f) = onS io' (fun a => φ (β a)) f := by
  have hs : MvPowerSeries.HasSubst (fun i : Fin h => es (β (Pi.single i 1)) - 1) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      show PowerSeries.constantCoeff _ = 0
      simp [constantCoeff_expSeries_scaled]
  have h1 := MvPowerSeries.map_subst (h := φ) hs (MvPowerSeries.map io f)
  have h2 : MvPowerSeries.map φ (MvPowerSeries.map io f) = MvPowerSeries.map io' f := by
    ext I; simp [hio]
  rw [h2] at h1
  refine h1.trans ?_
  unfold onS
  congr 1
  funext i
  show PowerSeries.map φ _ = _
  rw [map_sub, map_one, map_expSeries_scaled]

theorem st_rank_map {CC' : Type} [Field CC'] (φ : CC →+* CC') (S : Set (Fin R → CC)) :
    Module.finrank CC (Submodule.span CC S) ≤
      Module.finrank CC' (Submodule.span CC' ((fun v r => φ (v r)) '' S)) := by
  obtain ⟨b, hb, hs, hl⟩ := exists_linearIndependent CC S
  haveI : Finite b := hl.finite
  haveI := Fintype.ofFinite b
  letI : Algebra CC CC' := φ.toAlgebra
  have h1 : LinearIndependent CC' fun i : b => algebraMap CC CC' ∘ (i : Fin R → CC) :=
    linearIndependent_algebraMap_comp_iff.mpr hl
  rw [← hs, ← Subtype.range_val (s := b), finrank_span_eq_card hl, ← finrank_span_eq_card h1]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨i, hb i.2, rfl⟩
end
end AbsoluteGrothendieck.W72.Step
