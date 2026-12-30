import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.Basis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.Eigensections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.Basis


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

theorem exists_eigencycle_basis_modulo_cusp_atEveryPrime {n N : ℕ} {w : Fin N → Fin R → IteratedPowerSeries D.K} {xs : Fin N → D.K} (hw : ∀ j, w j ∈ levelEigensectionsModuloAtEveryPrime D n (xs j))
    (ho : ∀ j, xs j ≠ D.x → ∀ v ∈ levelEigensectionsModuloAtEveryPrime D n D.x, bP D.Bm v (w j) = 0)
    (hZ : ∀ η ∈ D.Z, ∃ f : Fin N → IteratedPowerSeries D.K,
      wedgeRightLinearMap D.cu ((PowerSeries.X : IteratedPowerSeries D.K) • η) = wedgeRightLinearMap D.cu (∑ j, f j • w j)) :
    ∃ (k : ℕ) (e : Fin k → Fin R → IteratedPowerSeries D.K), (∀ i, e i ∈ levelEigensectionsModuloAtEveryPrime D n D.x) ∧
      (∀ v ∈ levelEigensectionsModuloAtEveryPrime D n D.x, ∃ f : Fin k → TT D.K (D.ρ n), wedgeRightLinearMap D.cu v = wedgeRightLinearMap D.cu (∑ i, f i • e i)) ∧
      ∀ f : Fin k → TT D.K (D.ρ n), wedgeRightLinearMap D.cu (∑ i, f i • e i) = 0 → f = 0 := by
  have := fr_TT_pid_atEveryPrime D.toPBAtEveryPrime n
  have hb : ∀ v ∈ levelEigensectionsModuloAtEveryPrime D n D.x, ∀ j, ∃ c : TT D.K (D.ρ n),
      bP D.Bm v (w j) = PowerSeries.X * PowerSeries.C (c : PowerSeries D.K) := by
    intro v hv j
    by_cases hj : xs j = D.x
    · exact gram_exists_bP_eq_X_mul_C₂_atEveryPrime D hv (hj ▸ hw j)
    · exact ⟨0, by rw [ho j hj v hv]; simp⟩
  have hc : ∀ c : PowerSeries D.K, PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C c : IteratedPowerSeries D.K) = c := by
    intro c; rw [PowerSeries.coeff_succ_X_mul]; simp
  let Φ : levelEigensectionsModuloAtEveryPrime D n D.x →ₗ[TT D.K (D.ρ n)] (Fin N → TT D.K (D.ρ n)) :=
    { toFun := fun v j => ⟨PowerSeries.coeff 1 (bP D.Bm v.1 (w j)), by
        obtain ⟨c, e⟩ := hb v.1 v.2 j
        rw [e, hc]; exact c.2⟩
      map_add' := fun g g' => by funext q; apply Subtype.ext; simp [bP_add_left_atEveryPrime]
      map_smul' := fun f g => by
        funext q; apply Subtype.ext
        change PowerSeries.coeff _ (bP D.Bm (f • g.1) _) = f.1 * _
        rw [tateAlgebra_smul_eq_C_smul_atEveryPrime, bP_smul_left_atEveryPrime, PowerSeries.coeff_C_mul] }
  have hk : ∀ v : levelEigensectionsModuloAtEveryPrime D n D.x, Φ v = 0 ↔ wedgeRightLinearMap D.cu v.1 = 0 := by
    intro v
    constructor
    · intro h0
      have h1 : ∀ j, bP D.Bm v.1 (w j) = 0 := fun j => by
        obtain ⟨c, e⟩ := hb v.1 v.2 j
        have h2 : PowerSeries.coeff 1 (bP D.Bm v.1 (w j)) = 0 := congrArg Subtype.val (congrFun h0 j)
        rw [e, hc] at h2
        rw [e, h2, map_zero, mul_zero]
      funext q
      obtain ⟨η, hη, h2⟩ := D.D2 q
      obtain ⟨f, hf⟩ := hZ η hη
      have h3 := bP_congr_right_of_wedgeMap_eq_atEveryPrime D v.2.2.2 hf
      rw [fr_b_smul, fr_b_right, h2 _ v.2.2.2] at h3
      simp only [h1, mul_zero, Finset.sum_const_zero] at h3
      exact (mul_eq_zero.1 h3).resolve_left (io2_ne_zero_atEveryPrime D PowerSeries.X_ne_zero)
    · intro h0
      funext j; apply Subtype.ext
      change PowerSeries.coeff 1 (bP D.Bm v.1 (w j)) = 0
      rw [bP_congr_left_of_wedgeMap_eq_atEveryPrime D (hw j).2.2 (v' := 0) (by rw [h0, map_zero])]; simp [bP]
  obtain ⟨k, ⟨b⟩⟩ := fr_pid (LinearMap.range Φ).subtype Subtype.val_injective
  choose e he using fun i => (b i).2
  have hs : ∀ f : Fin k → TT D.K (D.ρ n), Φ (∑ i, f i • e i) = (∑ i, f i • b i).1 := fun f => by
    simp only [map_sum, map_smul, he, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  have hs' : ∀ f : Fin k → TT D.K (D.ρ n), (∑ i, f i • e i).1 = ∑ i, f i • (e i).1 := fun f => by
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  refine ⟨k, fun i => (e i).1, fun i => (e i).2, fun v hv => ?_, fun f hf => ?_⟩
  · refine ⟨fun i => b.repr ⟨Φ ⟨v, hv⟩, _, rfl⟩ i, ?_⟩
    have h1 := (hk (⟨v, hv⟩ - ∑ i, b.repr ⟨Φ ⟨v, hv⟩, _, rfl⟩ i • e i)).1 (by rw [map_sub, hs, b.sum_repr, sub_self])
    rwa [Submodule.coe_sub, hs', map_sub, sub_eq_zero] at h1
  · have h1 := (hk (∑ i, f i • e i)).2 (by rw [hs', hf])
    rw [hs] at h1
    funext i
    exact Fintype.linearIndependent_iff.1 b.linearIndependent f (Subtype.ext h1) i

open Classical in
theorem exists_class_projection_atEveryPrime {n N k : ℕ} {w : Fin N → Fin R → IteratedPowerSeries D.K} {xs : Fin N → D.K} (hw : ∀ j, w j ∈ levelEigensectionsModuloAtEveryPrime D n (xs j))
    (ho : ∀ j, xs j ≠ D.x → ∀ v ∈ levelEigensectionsModuloAtEveryPrime D n D.x, bP D.Bm v (w j) = 0) {e : Fin k → Fin R → IteratedPowerSeries D.K}
    (h2 : ∀ v ∈ levelEigensectionsModuloAtEveryPrime D n D.x, ∃ f : Fin k → TT D.K (D.ρ n), wedgeRightLinearMap D.cu v = wedgeRightLinearMap D.cu (∑ i, f i • e i))
    {η : Fin R → IteratedPowerSeries D.K} {φ : Fin N → IteratedPowerSeries D.K} (hφ : ∀ j, φ j ∈ frAAtEveryPrime D.toPBAtEveryPrime n)
    (hη : wedgeRightLinearMap D.cu η = wedgeRightLinearMap D.cu (∑ j, φ j • w j)) :
    ∃ μ : Fin k → IteratedPowerSeries D.K, (∀ i, μ i ∈ frAAtEveryPrime D.toPBAtEveryPrime n) ∧
      (∀ v ∈ levelEigensectionsModuloAtEveryPrime D n D.x, bP D.Bm v η = bP D.Bm v (∑ i, μ i • e i)) ∧
      wedgeRightLinearMap D.cu (∑ i, μ i • e i) =
        wedgeRightLinearMap D.cu (∑ j ∈ Finset.univ.filter (fun j => xs j = D.x), φ j • w j) := by
  have : ∀ j, ∃ f : Fin k → TT D.K (D.ρ n), xs j = D.x → wedgeRightLinearMap D.cu (w j) = wedgeRightLinearMap D.cu (∑ i, f i • e i) := by
    intro j
    by_cases h3 : xs j = D.x
    · obtain ⟨f, hf⟩ := h2 (w j) (h3 ▸ hw j)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h4 => absurd h4 h3⟩
  choose f hf using this
  have e3 : wedgeRightLinearMap D.cu (∑ i, (∑ j ∈ Finset.univ.filter (fun j => xs j = D.x),
      φ j * PowerSeries.C (f j i : PowerSeries D.K)) • e i) =
      wedgeRightLinearMap D.cu (∑ j ∈ Finset.univ.filter (fun j => xs j = D.x), φ j • w j) := by
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_smul, hf j (Finset.mem_filter.1 hj).2, ← map_smul, Finset.smul_sum]
    simp only [tateAlgebra_smul_eq_C_smul_atEveryPrime, mul_smul]
  refine ⟨_, fun i => sum_mem fun j _ => mul_mem (hφ j) (fr_C_A_atEveryPrime _ _), fun v hv => ?_, e3⟩
  rw [bP_congr_right_of_wedgeMap_eq_atEveryPrime D hv.2.2 e3, bP_congr_right_of_wedgeMap_eq_atEveryPrime D hv.2.2 hη, fr_b_right, fr_b_right, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rfl
  · rw [ho j hj v hv, mul_zero]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
