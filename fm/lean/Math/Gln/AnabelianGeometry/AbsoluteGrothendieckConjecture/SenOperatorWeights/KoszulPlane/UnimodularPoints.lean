import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.GradedCover
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.FibreLinearAlgebra

namespace AbsoluteGrothendieck.OpenSubgroupModule.Kos2
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} {L : LeafModule₂ p CC m h R f}

theorem k2_N_iff (x : Fin R → PS m CC) : x ∈ k2_N L ↔ ∃ q : Fin f → PS m CC, ∀ r, x r = ∑ j, q j * L.ρ j r := by
  rw [k2_N, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun q => ⟨fun e r => ?_, fun e => funext fun r => ?_⟩
  · rw [← e]; simp
  · rw [e]; simp

theorem k2_lift (H : torsionPointLeafProperties L) (x : Fin R → CC) (k : ℤ) (q0 : Fin f → CC)
    (hx : ∀ r, ∑ l, constantCoeff (L.T r l) * x l - (k : CC) * x r = ∑ j, q0 j * constantCoeff (L.ρ j r)) :
    ∃ v : Fin R → PS m CC, (∀ r, constantCoeff (v r) = x r) ∧ k2_Th L v - (k : PS m CC) • v ∈ k2_N L := by
  obtain ⟨v, q, h1, h2⟩ := H.lift x k q0 hx
  exact ⟨v, h1, (k2_N_iff _).mpr ⟨q, fun r => by rw [← h2 r, map_intCast]; rfl⟩⟩

theorem isWeightHomogeneous_d_of_eigenvector (H : torsionPointLeafProperties L) {v : Fin R → PS m CC} {k : ℤ} (hv : k2_Th L v - (k : PS m CC) • v ∈ k2_N L) :
    isWeightHomogeneous L.w (integralRowFunctional L.d v) k := by
  have := k2_d_N H hv
  rwa [map_sub, map_smul, k2_d_Th H, sub_eq_zero] at this

theorem k2_Cov.d_eq (H : torsionPointLeafProperties L) {ι : Type} [Fintype ι] [DecidableEq ι] {v ε : ι → Fin R → PS m CC} {wa : ι → ℤ}
    {c : ι → PS m CC} (Cv : k2_Cov L v wa ε c) (r : Fin R) : L.d r = ∑ a, ε a r * integralRowFunctional L.d (v a) := by
  have h1 := k2_d_N H (Cv.span (Pi.single r 1))
  rw [map_sub, sub_eq_zero, map_sum] at h1
  simpa [integralRowFunctional_apply, Pi.single_apply] using h1

theorem isGradedKernelBasis_zero_id (w : Fin (m + 1) → ℤ) {J : Type} [Fintype J] [DecidableEq J] (wj : J → ℤ) :
    isGradedKernelBasis w wj (fun _ => (0 : PS m CC)) wj (fun i j => if j = i then 1 else 0) :=
  ⟨fun i j => isWeightHomogeneous_ite wj j i (isWeightHomogeneous_of_eq isWeightHomogeneous_one (by ring)), fun _ => by simp,
    fun t ht j => by simpa using ht j, fun x _ => ⟨x, fun a => by simp⟩⟩

theorem k2_loc_unit [CharZero CC] (H : torsionPointLeafProperties L) {n : ℕ} (hR : R = n + f + 1)
    (hd : ∃ r, constantCoeff (L.d r) ≠ 0) : ∃ wt : Fin n → ℤ, L.Loc wt := by
  classical
  obtain ⟨r0, hr0⟩ := hd
  let ρ0 : Fin f → Fin R → CC := fun k r => constantCoeff (L.ρ k r)
  let T0 : (Fin R → CC) →ₗ[CC] (Fin R → CC) := Matrix.toLin' (L.T.map constantCoeff)
  have hT0 : ∀ x r, T0 x r = ∑ l, constantCoeff (L.T r l) * x l := fun x r => rfl
  have hind : LinearIndependent CC ρ0 := Fintype.linearIndependent_iff.mpr fun g hg k => by
    obtain ⟨u, hu⟩ := H.uni r0 k
    have h1 : ∀ l, ∑ i, constantCoeff (u i) * ρ0 l i = if l = k then constantCoeff (L.d r0) else 0 := fun l => by
      have := congrArg constantCoeff (hu l)
      rwa [map_sum, apply_ite constantCoeff, map_zero, Finset.sum_congr rfl fun i _ => map_mul _ _ _] at this
    have h2 : ∑ l, g l * ∑ i, constantCoeff (u i) * ρ0 l i = ∑ i, constantCoeff (u i) * (∑ l, g l • ρ0 l) i := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hg] at h2
    simpa [h1, hr0] using h2
  have hmem : ∀ x, x ∈ Submodule.span CC (Set.range ρ0) ↔ ∃ q : Fin f → CC, ∀ r, x r = ∑ j, q j * ρ0 j r := fun x => by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine exists_congr fun q => ⟨fun e r => ?_, fun e => funext fun r => ?_⟩
    · rw [← e]; simp
    · rw [e]; simp
  have hW : ∀ x ∈ Submodule.span CC (Set.range ρ0), T0 x ∈ Submodule.span CC (Set.range ρ0) := fun x hx =>
    (Submodule.span_le (p := Submodule.comap T0 (Submodule.span CC (Set.range ρ0)))).mpr (by
      rintro _ ⟨k, rfl⟩
      obtain ⟨μ, h1, h2⟩ := H.ρth k
      have : T0 (ρ0 k) = ρ0 k := funext fun r => by
        have h3 := congrArg constantCoeff (h2 r)
        rw [map_add, map_mul, h1, one_mul, ← coeff_zero_eq_constantCoeff_apply (WeightedEulerOperator _ _), coeff_euler_eq_weight_mul, k2_wt_zero,
          map_sum] at h3
        simpa [hT0, ρ0] using h3
      show T0 (ρ0 k) ∈ Submodule.span CC (Set.range ρ0)
      rw [this]
      exact Submodule.subset_span ⟨k, rfl⟩) hx
  obtain ⟨l, hl, hss⟩ := H.ss
  obtain ⟨x, wa, hx, hsp⟩ := exists_eigenvectors_spanning_mod_submodule T0 _ hW l hl (fun x => (hmem _).mpr (hss x)) (n + 1) (by
    rw [finrank_span_eq_card hind]; simp; omega)
  have hv : ∀ a, ∃ v : Fin R → PS m CC, (∀ r, constantCoeff (v r) = x a r) ∧
      k2_Th L v - (wa a : PS m CC) • v ∈ k2_N L := fun a => by
    obtain ⟨q, hq⟩ := (hmem _).mp (hx a)
    exact k2_lift H (x a) (wa a) q hq
  choose v hv0 hv using hv
  obtain ⟨ε, hε1, hε2⟩ := k2_inv (Sum.elim v L.ρ) (by simp; omega) fun s => by
    obtain ⟨t, ht⟩ := hsp (Pi.single s 1)
    obtain ⟨q, hq⟩ := (hmem _).mp ht
    refine ⟨Sum.elim t q, fun r => ?_⟩
    have := hq r
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at this
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hv0]
    linear_combination -this
  have Cv : k2_Cov L v wa (fun a => ε (Sum.inl a)) (fun _ => 0) :=
    ⟨hv, fun a b => by simpa using hε1 (Sum.inl a) (Sum.inl b),
      fun k => ⟨0, fun a => by simpa using hε1 (Sum.inl a) (Sum.inr k)⟩, fun y => by
        have := hε2 y
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at this
        rw [sub_eq_of_eq_add' this]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (k2_rho_mem L k), by simp⟩
  obtain ⟨a0, ha0⟩ : ∃ a, constantCoeff (integralRowFunctional L.d (v a)) ≠ 0 := by
    by_contra hc
    rw [not_exists] at hc
    exact hr0 (by rw [Cv.d_eq H r0, map_sum]; exact Finset.sum_eq_zero fun a _ => by simp [not_not.mp (hc a)])
  have hu : IsUnit (integralRowFunctional L.d (v a0)) := isUnit_iff_constantCoeff.mpr ha0.isUnit
  obtain ⟨B, K1, -⟩ := exists_gradedKernelBasis_of_dvd (w := L.w) wa (fun a => integralRowFunctional L.d (v a)) 0 a0
    (fun a => isWeightHomogeneous_of_eq (isWeightHomogeneous_d_of_eigenvector H (hv a)) (add_zero _).symm) hu.ne_zero fun a => hu.dvd
  exact ⟨_, k2_bridge H ⟨r0, fun e => hr0 (by rw [e, map_zero])⟩ Cv K1 (fun a => by simp) (isGradedKernelBasis_zero_id L.w _)
    (Fintype.equivFinOfCardEq (by simp)).symm⟩

end
end AbsoluteGrothendieck.OpenSubgroupModule.Kos2
