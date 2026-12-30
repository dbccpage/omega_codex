import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.IterateBounds

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {h R f : ℕ}
  {F : Subfield CC} {T T' e : Matrix (Fin R) (Fin R) (PowerSeries CC)}
  {d : Fin R → PowerSeries CC} {w : Fin f → Fin R → PowerSeries CC}

def discEigenvectors (β : (Fin h → ℤ_[p]) → CC) (r : ℝ) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) :
    Set (Fin R → PowerSeries CC) :=
  {u | (∀ i, IsHolomorphicOverRadius β r (u i)) ∧ ∃ x : CC, ∀ i, L0.ThetaConnection T u i = (1 + C x * X) * u i}

theorem e1_comb (hD : RowsToColumnsTransfer p) (hE : HolomorphicEigenvectorExpansion p) (L : LeafModule₂ p CC 0 h R f) (hL : LeafAlmostInvariantDescent.Lin io L.β) (hw : L.w = Fin.cons 1 0)
    (eT : ∀ i j, L.T i j = oneVariableSeriesEquiv CC (T i j)) (ed : ∀ i, L.d i = oneVariableSeriesEquiv CC (d i))
    (eρ : ∀ k i, L.ρ k i = oneVariableSeriesEquiv CC (w k i)) (hT : ∀ i j, Hol (L.β 0) (T i j)) (hdh : ∀ i, Hol (L.β 0) (d i))
    (hP : IsGradedKernelProjector F (L.β 0) T d w T' e) (hd : ∀ k, d ⬝ᵥ w k = 0)
    (hA : ∀ μ r0 : ℝ, 0 < μ → ∃ (Γ : Finset CC) (r : Fin (0 + 1) → ℝ), (∀ i, r0 ≤ r i) ∧ Gen L.β r ∧ L.Acts r Γ μ)
    {v : ℕ → Fin R → PowerSeries CC} (hv : ∀ j, (∀ i, Hol (L.β 0) (v j i)) ∧ e *ᵥ v j = v j ∧
      (X : PowerSeries CC) • v (j + 1) = L0.ThetaConnection T' (v j) - v j)
    (hc : holomorphicClosureProperties (L.β 0)) {s : ℝ} (hs : 0 < s) (hG : Gen L.β fun _ => s) :
    v 0 ∈ Submodule.span (holomorphicOnRadiusSubring hc s hs) (discEigenvectors (L.β 0) s T') := by
  have om0 : 0 < expConvergenceRadius p := by
    obtain ⟨Ξ, S⟩ := Set_exists (io := io) (β := L.β) (r := fun _ => s) hL.1 (fun i => (hL.2 i).2) fun _ => hs
    obtain ⟨ξ, hξ, -⟩ := S.rep 0 0
    exact lt_of_le_of_lt (mul_nonneg hs.le (norm_nonneg _)) hξ.2
  have hμ : 0 < expConvergenceRadius p / (2 * s) := by positivity
  obtain ⟨Γ, r, hr, hG1, hA1⟩ := hA _ (max s (expConvergenceRadius p / (2 * s))⁻¹) hμ
  obtain ⟨Γ', K, hK⟩ := e1_bound hD L hL hw eT ed eρ hT hdh hP hd hv hG1
    ((inv_le_iff_one_le_mul₀' hμ).mp ((le_max_right _ _).trans (hr 0))) hA1
  have r0 := (hG1 0).1
  have hol : ∀ g, Hol (L.β 0) g → oneVariableSeriesEquiv CC g ∈ HolomorphicFunctions L.β r := fun g hg => (oneVariableSeriesEquiv_mem_holomorphic_iff _ _ r0.le g).mpr (hg _ r0)
  have one : ∀ i j, Hol (L.β 0) ((1 : Matrix (Fin R) (Fin R) (PowerSeries CC)) i j) := fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [(holomorphicSubring hc).one_mem, (holomorphicSubring hc).zero_mem]
  have mv : ∀ (A : Matrix (Fin R) (Fin R) (PowerSeries CC)) (z : Fin R → PowerSeries CC) i,
      (A.map (oneVariableSeriesEquiv CC) *ᵥ fun l => oneVariableSeriesEquiv CC (z l)) i = oneVariableSeriesEquiv CC ((A *ᵥ z) i) := fun A z i => by
    simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
  have th : ∀ (z : Fin R → PowerSeries CC) i, WeightedEulerOperator (Fin.cons 1 0) (oneVariableSeriesEquiv CC (z i)) +
      ((T' - 1).map (oneVariableSeriesEquiv CC) *ᵥ fun l => oneVariableSeriesEquiv CC (z l)) i = oneVariableSeriesEquiv CC (L0.ThetaConnection T' z i - z i) := fun z i => by
    rw [mv, ← oneVariableSeriesEquiv_X_mul_derivative _ rfl, ← map_add, sub_mulVec, one_mulVec, L0.ThetaConnection, Pi.sub_apply, add_sub_assoc]
  obtain ⟨q, w', x, a, h1, h2⟩ := hE CC io 0 h R R L.β (fun _ => s) r _ K Γ' ((T' - 1).map (oneVariableSeriesEquiv CC))
    ((1 - e).map (oneVariableSeriesEquiv CC)) (fun j i => oneVariableSeriesEquiv CC (v j i)) zero_le_one hL hG hG1
    (fun i => (le_max_left _ _).trans (hr i)) hμ (by field_simp; linarith)
    (fun i j => hol _ ((holomorphicSubring hc).sub_mem (hP.hol i j).1 (one i j)))
    (fun i j => hol _ ((holomorphicSubring hc).sub_mem (one i j) (hP.hol i j).2))
    (fun j i => by rw [th, ← oneVariableSeriesEquiv_X, ← map_mul]; exact congrArg _ (congrFun (hv j).2.2 i))
    (fun j => funext fun i => by rw [mv, sub_mulVec, one_mulVec, (hv j).2.1, sub_self]; simp) hK
  have back : ∀ g ∈ HolomorphicFunctions L.β (fun _ => s), IsHolomorphicOverRadius (L.β 0) s ((oneVariableSeriesEquiv CC).symm g) := fun g hg =>
    (oneVariableSeriesEquiv_mem_holomorphic_iff L.β (fun _ => s) hs.le _).mp (by rwa [RingEquiv.apply_symm_apply])
  have h3 : v 0 = ∑ j, (⟨(oneVariableSeriesEquiv CC).symm (a j), back _ (h1 j).2.1⟩ : holomorphicOnRadiusSubring hc s hs) •
      fun i => (oneVariableSeriesEquiv CC).symm (w' j i) := funext fun i => (oneVariableSeriesEquiv CC).injective (by
    have := congrFun h2 i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [this, Finset.sum_apply, Pi.smul_apply, Subring.smul_def, smul_eq_mul, map_sum, map_mul,
      RingEquiv.apply_symm_apply])
  rw [h3]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun i => back _ ((h1 j).2.2.1 i), x j, fun i => ?_⟩)
  have h4 := th (fun i => (oneVariableSeriesEquiv CC).symm (w' j i)) i
  simp only [RingEquiv.apply_symm_apply] at h4
  rw [(h1 j).2.2.2.2 i] at h4
  refine (oneVariableSeriesEquiv CC).injective ?_
  simp only [map_sub, map_mul, map_add, map_one, oneVariableSeriesEquiv_C, oneVariableSeriesEquiv_X, RingEquiv.apply_symm_apply] at h4 ⊢
  linear_combination -h4

theorem e1_split (hE : E1_Cut p) {β : (Fin h → ℤ_[p]) → CC} (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : W72.Lin io β)
    (hc : holomorphicClosureProperties β) (hP : IsGradedKernelProjector F β T d w T' e)
    (hI : ∀ r0 : ℝ, ∃ (s : ℝ) (hs : 0 < s), r0 ≤ s ∧ ∀ c g : Fin R → PowerSeries CC, (∀ i, Hol β (c i)) →
      (∀ i, Hol β (g i)) → L0.ThetaConnection T' c - c = (X : PowerSeries CC) • g →
      e *ᵥ c ∈ Submodule.span (holomorphicOnRadiusSubring hc s hs) (discEigenvectors β s T')) : ∃ x u, Split p β T' x u := by
  classical
  refine hE CC io h R β T' hio hβ (fun i j => (hP.hol i j).1) hP.bq fun r0 => ?_
  obtain ⟨s, hs, hr, h1⟩ := hI r0
  obtain ⟨C0, hC0, hC⟩ := hP.bq
  obtain ⟨x, w0, hw, hw0, -, -, hrest⟩ := hP.rest
  have rest : ∀ z : Fin R → PowerSeries CC, (∃ (a : Fin f → PowerSeries CC) (b : PowerSeries CC),
      (∀ k, Hol β (a k)) ∧ Hol β b ∧ z = ∑ k, a k • w k + b • w0) →
      z ∈ Submodule.span (holomorphicOnRadiusSubring hc s hs) (discEigenvectors β s T') := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (⟨a k, ha k s hs⟩ : holomorphicOnRadiusSubring hc s hs)
      (Submodule.subset_span ⟨fun i => (hw k).1 i s hs, _, (hw k).2⟩))
      (Submodule.smul_mem _ (⟨b, hb s hs⟩ : holomorphicOnRadiusSubring hc s hs) (Submodule.subset_span ⟨fun i => hw0.1 i s hs, _, hw0.2⟩))
  have sg : ∀ k i : Fin R, Hol β ((Pi.single k 1 : Fin R → PowerSeries CC) i) := fun k i => by
    rw [Pi.single_apply]
    split_ifs
    exacts [(holomorphicSubring hc).one_mem, (holomorphicSubring hc).zero_mem]
  have m1 : ∀ k, (fun i => T' i k) ∈ Submodule.span (holomorphicOnRadiusSubring hc s hs) (discEigenvectors β s T') := fun k => by
    have a1 := h1 (fun i => T' i k) (fun i => derivative (R := CC) (T' i k) - C0 i k) (fun i => (hP.hol i k).1)
      (fun i => (holomorphicSubring hc).sub_mem (hol_deriv hc (hP.hol i k).1) (hC0 i k)) (funext fun i => by
        rw [Matrix.sub_mul, Matrix.one_mul] at hC
        have := congrFun (congrFun hC i) k
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
          smul_eq_mul] at this
        simp only [L0.ThetaConnection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
        linear_combination -this)
    convert Submodule.add_mem _ a1 (rest _ (hrest k).1) using 1
    funext i
    rw [Matrix.sub_mul, Matrix.one_mul]
    simp [Matrix.mul_apply, mulVec, dotProduct]
  have m2 : ∀ k, (Pi.single k X : Fin R → PowerSeries CC) ∈ Submodule.span (holomorphicOnRadiusSubring hc s hs) (discEigenvectors β s T') :=
    fun k => by
    have a1 := h1 ((X : PowerSeries CC) • (Pi.single k 1 : Fin R → PowerSeries CC)) (L0.ThetaConnection T' (Pi.single k 1))
      (fun i => by
        rw [Pi.smul_apply, smul_eq_mul]
        exact (holomorphicSubring hc).mul_mem (hol_X hc.zero) (sg k i))
      (e1_Th_hol hc (fun i j => (hP.hol i j).1) (sg k)) (by rw [e1_Th_X, add_sub_cancel_left])
    convert Submodule.add_mem _ a1 (rest _ (hrest k).2) using 1
    funext i
    simp [mulVec_smul, Matrix.one_apply, Pi.single_apply, mul_sub]
  choose S1 hS1 n1 using fun k => Submodule.mem_span_finite_of_mem_span (m1 k)
  choose S2 hS2 n2 using fun k => Submodule.mem_span_finite_of_mem_span (m2 k)
  let S := Finset.univ.biUnion fun k => S1 k ∪ S2 k
  have hS : ∀ u : S, u.1 ∈ discEigenvectors β s T' := fun u => by
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp u.2
    exact (Finset.mem_union.mp hk).elim (fun a => hS1 k a) fun a => hS2 k a
  choose y hy using fun u : S => (hS u).2
  have fin : ∀ (z : Fin R → PowerSeries CC) (S' : Finset (Fin R → PowerSeries CC)), S' ⊆ S →
      z ∈ Submodule.span (holomorphicOnRadiusSubring hc s hs) (S' : Set (Fin R → PowerSeries CC)) →
      ∃ a : Fin S.card → PowerSeries CC, (∀ j, IsHolomorphicOverRadius β s (a j)) ∧ z = ∑ j, a j • (S.equivFin.symm j).1 :=
    fun z S' h2 h3 => by
    have h4 : z ∈ Submodule.span (holomorphicOnRadiusSubring hc s hs) (Set.range fun j => (S.equivFin.symm j).1) :=
      Submodule.span_mono (by intro u hu; exact ⟨S.equivFin ⟨u, h2 hu⟩, by simp⟩) h3
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h4
    exact ⟨fun j => a j, fun j => (a j).2, ha.symm⟩
  exact ⟨s, hr, S.card, fun j => (S.equivFin.symm j).1, fun j => y _, fun j => ⟨(hS _).1, hy _⟩, fun k =>
    ⟨fin _ _ (fun u hu => Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_union_left _ hu⟩) (n1 k),
     fin _ _ (fun u hu => Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_union_right _ hu⟩) (n2 k)⟩⟩

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
