import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Rank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Basis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Decomposition
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.Surjectivity


namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PDcAtEveryPrime p h R)

theorem exists_eigensection_res0_eq_atEveryPrime {xb wb} (hB : EigBasis p D.β (D.T.map restrictYZero) xb wb) {n N : ℕ} {w : Fin N → Fin R → IteratedPowerSeries D.K}
    {xs : Fin N → D.K} (hw : ∀ j, w j ∈ eigensectionSubmoduleAtEveryPrime D n (xs j) False)
    (hr : ∀ j, (fun r => restrictYZero (w j r)) ∈ Eig D.β (D.T.map restrictYZero) (xs j)) (hx : ∀ j, Eqv D.β D.x (xs j) → xs j = D.x)
    {f : Fin R → Fin N → IteratedPowerSeries D.K}
    (hf : ∀ k r, (if r = k then (PowerSeries.X : IteratedPowerSeries D.K) else 0) = ∑ j, f k j * w j r)
    {u : Fin R → PowerSeries D.K} (hu : u ∈ Eig D.β (D.T.map restrictYZero) D.x) :
    ∃ v ∈ eigensectionSubmoduleAtEveryPrime D n D.x False, (fun r => restrictYZero (v r)) = u := by
  classical
  have h1 := eq_sum_filter_coeff_one_smul_atEveryPrime D.toPBAtEveryPrime hB hu hr hx (fun j => ∑ k, u k * restrictYZero (f k j)) (by
    funext r
    have e : ∀ k, ∑ j, restrictYZero (f k j) * restrictYZero (w j r) = if r = k then PowerSeries.X else 0 := by
      intro k
      have := congrArg restrictYZero (hf k r)
      rw [map_sum] at this
      simp only [map_mul] at this
      rw [← this]; split_ifs
      · exact fr_res_X
      · exact map_zero _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, e]
    simp [mul_comm])
  refine ⟨∑ j ∈ Finset.univ.filter (fun j => xs j = D.x), (⟨PowerSeries.C (PowerSeries.coeff 1
    (∑ k, u k * restrictYZero (f k j))), fr_C_TT (D.ρ_pos n) _⟩ : TT D.K (D.ρ n)) • w j,
    Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ((Finset.mem_filter.1 hj).2 ▸ hw j), ?_⟩
  refine Eq.trans ?_ h1.symm
  funext r
  simp only [Finset.sum_apply, TT_smul_eq_C_smul_atEveryPrime, Pi.smul_apply, smul_eq_mul, PowerSeries.smul_eq_C_mul]
  rw [map_sum]
  simp only [map_mul, fr_res_C, PowerSeries.constantCoeff_C]

theorem exists_eig_dd_ne_zero_atEveryPrime {xb wb} (hB : EigBasis p D.β (D.T.map restrictYZero) xb wb) (hx : Eqv D.β 0 D.x) :
    ∃ u ∈ Eig D.β (D.T.map restrictYZero) D.x, dd D.β D.δ u ≠ 0 := by
  obtain ⟨w, hw, hd⟩ := D.w0
  obtain ⟨c, hc, e⟩ := fr_eig_co hB ((((hB.2.2.2.2 0).2.1) w).2 hw)
  refine ⟨es D.x • w, ?_, ?_⟩
  · rw [e, Finset.smul_sum, (hB.2.2.2.2 D.x).1]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : Eqv D.β (xb i) 0
    · rw [← mul_smul, mul_left_comm, ← expSeries_add₅, ← PowerSeries.smul_eq_C_mul, smul_assoc, zero_sub, ← sub_eq_add_neg]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, fr_eqv_trans_atEveryPrime D.toPBAtEveryPrime hi hx, rfl⟩)
    · rw [hc i hi]; simp
  · have : dd D.β D.δ (es D.x • w) = es D.x * dd D.β D.δ w := by simp [dd, Finset.mul_sum, mul_assoc]
    rw [this, hd]
    exact mul_ne_zero (expSeries_ne_zero _) PowerSeries.X_ne_zero

theorem exists_cycle_res0_eq_atEveryPrime {xb wb} (hB : EigBasis p D.β (D.T.map restrictYZero) xb wb) {n : ℕ}
    (hl : ∀ u ∈ Eig D.β (D.T.map restrictYZero) D.x, ∃ v ∈ eigensectionSubmoduleAtEveryPrime D n D.x False, (fun r => restrictYZero (v r)) = u)
    (h0 : ¬ Eqv D.β 0 D.x → ∀ v ∈ eigensectionSubmoduleAtEveryPrime D n D.x False, D.d v = 0)
    {u : Fin R → PowerSeries D.K} (hu : u ∈ Eig D.β (D.T.map restrictYZero) D.x) (hd : dd D.β D.δ u = 0) :
    ∃ v ∈ eigensectionSubmoduleAtEveryPrime D n D.x True, (fun r => restrictYZero (v r)) = u := by
  obtain ⟨v, hv, rfl⟩ := hl u hu
  by_cases hx : Eqv D.β 0 D.x
  · obtain ⟨z, -, -, hdec⟩ := eigensections_eq_cycles_add_smul_atEveryPrime D n D.x
    have e : ∀ (f : TT D.K (D.ρ n)), ∀ κ ∈ eigensectionSubmoduleAtEveryPrime D n D.x True, restrictYZero (D.d (κ + f • z)) =
        PowerSeries.C (PowerSeries.constantCoeff (f : PowerSeries D.K)) * restrictYZero (D.d z) := by
      intro f κ hκ
      have h2 : D.d (κ + f • z) = D.d κ + D.d (f • z) := fr_d_add _ _
      rw [h2, hκ.2.2 trivial, zero_add, d_TT_smul_atEveryPrime, map_mul, fr_res_C]
    obtain ⟨u', hu', hd'⟩ := exists_eig_dd_ne_zero_atEveryPrime D hB hx
    obtain ⟨v', hv', rfl⟩ := hl u' hu'
    obtain ⟨f', κ', hκ', rfl⟩ := hdec v' hv'
    obtain ⟨f, κ, hκ, rfl⟩ := hdec v hv
    rw [dd_res0_eq_res0_d_atEveryPrime, e _ _ hκ'] at hd'
    rw [dd_res0_eq_res0_d_atEveryPrime, e _ _ hκ] at hd
    have h3 := (mul_eq_zero.1 hd).resolve_right (right_ne_zero_of_mul hd')
    refine ⟨κ, hκ, funext fun r => ?_⟩
    rw [TT_smul_eq_C_smul_atEveryPrime, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, fr_res_C, h3, zero_mul, add_zero]
  · exact ⟨v, ⟨hv.1, hv.2.1, fun _ => h0 hx v hv⟩, rfl⟩

theorem eigensection_cycles_rank_eq_atEveryPrime {n k : ℕ} {b : Fin k → Fin R → IteratedPowerSeries D.K} (h1 : ∀ i, (fun r => restrictYZero (b i r)) ∈ D.Kx)
    (h2 : ∀ w ∈ eigensectionSubmoduleAtEveryPrime D n D.x True, ∃ f : Fin k → TT D.K (D.ρ n), w = ∑ i, f i • b i)
    (h3 : LinearIndependent D.K (fun i => fun r => restrictYZero (b i r)))
    (hl : ∀ u ∈ Eig D.β (D.T.map restrictYZero) D.x, dd D.β D.δ u = 0 → ∃ v ∈ eigensectionSubmoduleAtEveryPrime D n D.x True, (fun r => restrictYZero (v r)) = u) :
    k = D.m := by
  have e : D.Kx = Submodule.span D.K (Set.range fun i => fun r => restrictYZero (b i r)) := by
    refine le_antisymm (Submodule.span_le.2 fun u hu => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨v, hv, rfl⟩ := hl u (Submodule.subset_span hu.1) hu.2
      obtain ⟨f, rfl⟩ := h2 v hv
      rw [res0_sum_smul_atEveryPrime]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩; exact h1 i
  rw [PDcAtEveryPrime.m, e, finrank_span_eq_card h3, Fintype.card_fin]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
