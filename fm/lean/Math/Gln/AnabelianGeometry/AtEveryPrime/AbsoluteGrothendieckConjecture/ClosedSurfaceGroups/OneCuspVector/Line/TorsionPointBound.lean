import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Line.TorsionPointBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Line.MinorJets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.TorsionPointValues

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free AbsoluteGrothendieck.ConstantClassPlane.Line Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ}

theorem gn_cusp_minor_le_atEveryPrime (D : PDcAtEveryPrime p h R) {n : ℕ} {u : Fin R → IteratedPowerSeries D.K} {b : ℝ} (hu : ∀ r, D.A n ⊤ (u r) ∧ D.gn n (u r) ≤ b)
    (k r : Fin R) : D.gn n (D.cu k * u r - u k * D.cu r) ≤ b := by
  have hc := fun r => D.levelRing_mono_subfield n le_top (D.cuspVectorBounded n r).1
  have h1 : ∀ k r, D.gn n (D.cu k * u r) ≤ b := fun k r => (D.componentNorm_mul_le (hc k) (hu r).1).trans
    ((mul_le_of_le_one_left (D.componentNorm_nonneg_and_spectralNorm_nonneg n _).1 (D.cuspVectorBounded n k).2).trans (hu r).2)
  rw [sub_eq_add_neg, mul_comm (u k)]
  refine (D.componentNorm_add_le_max (D.lp_A_mul le_top (hc k) (hu r).1) (D.lp_A_neg (D.lp_A_mul le_top (hc r) (hu k).1))).trans
    (max_le (h1 k r) ?_)
  rw [(D.componentNorm_neg_and_spectralNorm_neg n _).1]
  exact h1 r k

theorem line_bound_at_torsion_point_atEveryPrime (D : PDcAtEveryPrime p h R) {n : ℕ} {Ξ : Finset (Fin h → ℤ_[p])} (hΞ : D.IsLevelTransversal n Ξ)
    (hI : ∀ f g, Rep D.β (D.r n) f Ξ g → (∃ f', IsHolomorphicOverRadius D.β (D.r n) f' ∧ f = PowerSeries.X * f') →
      ∀ a ∈ Ξ, PowerSeries.constantCoeff (g a) = 0)
    {ψ : AddChar (Fin h → ℤ_[p]) D.K} (hT : Tors D.β ψ) (hψ : ∀ a, D.InLevelSublattice n a → ψ a = 1)
    (hval : ∀ f, D.A n ⊤ f → Hol D.β (restrictYZero f) → val D.β ψ (restrictYZero f) = co (torsionTranslateAtEveryPrime D.toPBAtEveryPrime n ψ f) 0 0 ∧
      val D.β ψ (PowerSeries.derivative (R := D.K) (restrictYZero f)) = co (torsionTranslateAtEveryPrime D.toPBAtEveryPrime n ψ f) 1 0)
    {K1 : Type} [NontriviallyNormedField K1] [IsUltrametricDist K1] {φ : D.K →+* K1} (hφ : ∀ a, ‖φ a‖ = ‖a‖) {t : K1}
    {e : Fin m → Fin R → IteratedPowerSeries D.K} (hH : ∀ i, D.IsHorizontalCycle n D.F (e i)) {V : Matrix (Fin m) (Fin m) (IteratedPowerSeries D.K)} {q : IteratedPowerSeries D.K}
    (hV : ∀ i k, D.IsConvergentOverSubfield n (V i k)) {C M N : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hVe : ∀ k r u, D.IsLevelDecomposition₂ n D.F (∑ i, V i k * e i r) Ξ u → ∀ a ∈ Ξ, D.ga n (u a) ≤ C * D.ga n q)
    {G0 G1 : Matrix (Fin m) (Fin m) K1}
    (hu : ∀ u : Fin m → IteratedPowerSeries D.K, (∀ k, T2 (D.r n) (D.ρ n) (u k)) → (∀ l, D.ga n (∑ i, V i l * u i) ≤ C * D.ga n q) →
      ∀ j, ‖∑ k, (G0 k j * (φ (co (u k) 1 0) + t * φ (co (u k) 0 1)) + G1 k j * φ (co (u k) 0 0))‖ * D.r n ≤ C)
    {μ : Fin m → K1} {la : Fin m → D.K} (hla : ∀ k, φ (la k) = ∑ j, μ j * G0 k j) (hμ : ∀ j, ‖μ j‖ ≤ M)
    (hN' : ∀ i k, ‖(1 - (D.T.map fun f => val D.β ψ (restrictYZero f)).map φ : Matrix (Fin R) (Fin R) K1) i k‖ ≤ N)
    {v : Fin R → PowerSeries D.K} {c : D.K} (hv : ∀ r, v r = ∑ k, PowerSeries.C (la k) * restrictYZero (e k r))
    (hvH : ∀ r, Hol D.β (v r))
    (hl : ∀ k r, ∃ v', IsHolomorphicOverRadius D.β (D.r n) v' ∧ restrictYZero (D.cu k) * v r - v k * restrictYZero (D.cu r) = PowerSeries.X * v')
    (hc : ∀ r, val D.β ψ (v r) = c * val D.β ψ (restrictYZero (D.cu r))) (k r : Fin R) :
    ‖val D.β ψ (restrictYZero (D.cu k)) * (val D.β ψ (PowerSeries.derivative (R := D.K) (v r)) - D.x * val D.β ψ (v r) -
      c * val D.β ψ (PowerSeries.derivative (R := D.K) (restrictYZero (D.cu r))))‖ ≤ N * (M * (C / D.r n)) := by
  classical
  have hr := D.r_pos n
  have top : ∀ {f : IteratedPowerSeries D.K}, D.A n D.F f → D.A n ⊤ f := fun hf => D.levelRing_mono_subfield n le_top hf
  have topR : ∀ {f : IteratedPowerSeries D.K} {g}, D.IsLevelDecomposition₂ n D.F f Ξ g → D.IsLevelDecomposition₂ n ⊤ f Ξ g := fun hf =>
    ⟨hf.1, fun a ha => D.lp_P_top (hf.2 a ha).1⟩
  have mA := fr_mem_atEveryPrime D.toPBAtEveryPrime n
  have hcu := fun r => top (D.cuspVectorBounded n r).1
  have he := fun j r => top ((hH j).1 r)
  choose F hF using fun j r => D.A_rep le_rfl hΞ (f := D.cu k * e j r - e j k * D.cu r) (by
    rw [sub_eq_add_neg]
    exact D.lp_A_add le_rfl (D.lp_A_mul le_rfl (D.cuspVectorBounded n k).1 ((hH j).1 r))
      (D.lp_A_neg (D.lp_A_mul le_rfl ((hH j).1 k) (D.cuspVectorBounded n r).1)))
  have hq : 0 ≤ C * D.ga n q := mul_nonneg hC (D.levelGaussNorm_nonneg n q)
  have hb : ∀ r, ∀ ξ ∈ Ξ, ∀ l, D.ga n (∑ i, V i l * F i r ξ) ≤ C * D.ga n q := fun r ξ hξ l => by
    refine ((D.componentNorm_isLUB_of_decomposition (D.Xi_sep hΞ) (topR (Rn_sum_mul_atEveryPrime D.toPBAtEveryPrime (fun i => hV i l) fun i => hF i r))).1 ξ hξ).trans ?_
    rw [show ∑ i, V i l * (D.cu k * e i r - e i k * D.cu r) =
      D.cu k * ∑ i, V i l * e i r - (∑ i, V i l * e i k) * D.cu r from by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring]
    refine gn_cusp_minor_le_atEveryPrime D (u := fun r => ∑ i, V i l * e i r) (fun r => ?_) k r
    choose f hf using fun i => D.A_rep le_rfl hΞ ((hH i).1 r)
    have h1 := Rn_sum_mul_atEveryPrime D.toPBAtEveryPrime (fun i => hV i l) hf
    exact ⟨⟨_, _, topR h1⟩, D.componentNorm_le_of_decomposition (topR h1) hq (hVe l r _ h1)⟩
  let w : Fin R → IteratedPowerSeries D.K := ∑ j, (kC (la j) : IteratedPowerSeries D.K) • e j
  have hw0 : ∀ r, w r = ∑ j, kC (la j) * e j r := fun r => by simp [w, Finset.sum_apply]
  have hkC : ∀ j, D.lpP n ⊤ (kC (la j)) := fun j => D.levelComponent_planeConst (Subfield.mem_top _)
  have hwA : ∀ r, D.A n ⊤ (w r) := fun r => hw0 r ▸
    (mA _).1 (sum_mem fun j _ => mul_mem (fr_T2_A_atEveryPrime _ (hkC j).1) ((mA _).2 (he j r)))
  have hwE : IsThetaEigenvector D.T D.x w := Finset.sum_induction _ (IsThetaEigenvector D.T D.x) (fun _ _ => fr_eig_add) fr_eig_zero
    fun j _ => fr_eig_C (hH j).2.1 _
  have hwv : ∀ r, restrictYZero (w r) = v r := fun r => by
    rw [hw0, hv, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; simp [restrictYZero, kC]
  have hL : ∀ r, D.IsLevelDecomposition₂ n ⊤ (D.cu k * w r - w k * D.cu r) Ξ fun a => ∑ j, kC (la j) * F j r a := fun r => by
    convert Rn_sum_mul_atEveryPrime D.toPBAtEveryPrime hkC fun j => topR (hF j r) using 1
    rw [hw0, hw0, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hz := fun r => co_zero_zero_eq_zero_of_res0_eq_X_mul_atEveryPrime D.toPBAtEveryPrime hI (hL r) (by simpa only [map_sub, map_mul, hwv] using hl k r)
  let τ := torsionTranslateAtEveryPrime D.toPBAtEveryPrime n ψ
  have hτ : ∀ {u : Fin R → IteratedPowerSeries D.K}, (∀ r, D.A n ⊤ (u r)) → ∀ r,
      τ (D.cu k * u r - u k * D.cu r) = τ (D.cu k) * τ (u r) - τ (u k) * τ (D.cu r) := fun hA r => by
    simp only [τ]
    rw [torsionTranslation_sub_atEveryPrime D.toPBAtEveryPrime hψ (D.lp_A_mul le_top (hcu k) (hA r)) (D.lp_A_mul le_top (hA k) (hcu r)),
      torsionTranslation_mul_atEveryPrime D.toPBAtEveryPrime hψ (hcu k) (hA r), torsionTranslation_mul_atEveryPrime D.toPBAtEveryPrime hψ (hA k) (hcu r)]
  have hTA := fun i j => top (D.T_A n i j)
  have eU := eigP_torsionTranslation_atEveryPrime D.toPBAtEveryPrime hψ hTA hcu D.cusp_eigen_or_tower
  have vT := fun i j => (hval _ (hTA i j) (hol_res0_of_A_atEveryPrime D.toPBAtEveryPrime fun n => D.T_A n i j)).1
  have vU := fun r => hval _ (hcu r) (hol_res0_of_A_atEveryPrime D.toPBAtEveryPrime fun n => (D.cuspVectorBounded n r).1)
  have vW := fun r => hval _ (hwA r) (hwv r ▸ hvH r)
  simp only [hwv] at vW
  have J := fun r => (minor_first_order_jet_eq (eigP_torsionTranslation_atEveryPrime D.toPBAtEveryPrime hψ hTA hwA hwE) eU k r).2 c fun j => by
    rw [← (vW j).1, ← (vU j).1, hc]
  have hmv : ∀ (x : Fin R → D.K) i, (((D.T.map fun f => val D.β ψ (restrictYZero f)).map φ) *ᵥ fun j => φ (x j)) i =
      φ (∑ j, co ((D.T.map τ) i j) 0 0 * x j) := fun x i => by
    simp only [map_sum, map_mul, mulVec, dotProduct, Matrix.map_apply, vT, τ]
  have cs : ∀ (f : Fin m → IteratedPowerSeries D.K) i j, co (∑ l, kC (la l) * f l) i j = ∑ l, la l * co (f l) i j := fun f i j => by
    simp [co, kC]
  have h1 := norm_one_sub_mulVec_le_of_fixed Ξ (fun ξ => φ (ψ ξ)) (G0 := G0) (G1 := G1) (a0 := fun j r ξ => φ (co (F j r ξ) 0 0))
    (a1 := fun j r ξ => φ (co (F j r ξ) 1 0)) (a2 := fun j r ξ => φ (co (F j r ξ) 0 1)) (t := t)
    (c1 := fun r => φ (co (τ (D.cu k * w r - w k * D.cu r)) 1 0))
    (c2 := fun r => φ (co (τ (D.cu k * w r - w k * D.cu r)) 0 1))
    (Y := fun j r => φ (co (τ (D.cu k * e j r - e j k * D.cu r)) 0 0)) (B := C / D.r n) hM hN (by positivity)
    (fun ξ => by
      obtain ⟨⟨s, hs⟩, -⟩ := hT
      rw [hφ]
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero s (Fact.out : p.Prime).ne_zero)).1
        (by rw [← norm_pow, hs, norm_one]))
    hla hμ hN' (fun j r ξ hξ => (le_div_iff₀ hr).2 (hu _ (fun i => ((hF i r).2 ξ hξ).1) (hb r ξ hξ) j))
    (fun r => by
      rw [(co_torsionTranslation_eq_sum_atEveryPrime D.toPBAtEveryPrime hψ (hL r)).2.1, map_sum]
      refine Finset.sum_congr rfl fun ξ hξ => ?_
      rw [hz r ξ hξ, mul_zero, add_zero, cs]
      simp only [map_sum, map_mul])
    (fun r => by
      rw [(co_torsionTranslation_eq_sum_atEveryPrime D.toPBAtEveryPrime hψ (hL r)).2.2, map_sum]
      refine Finset.sum_congr rfl fun ξ hξ => ?_
      rw [hz r ξ hξ, mul_zero, add_zero, cs]
      simp only [map_sum, map_mul])
    (fun j r => by rw [(co_torsionTranslation_eq_sum_atEveryPrime D.toPBAtEveryPrime hψ (topR (hF j r))).1]; simp only [map_sum, map_mul])
    (funext fun i => by rw [hmv]; simp only [hτ hwA]; exact congrArg φ (J i).1)
    (fun j => funext fun i => by
      rw [hmv]; simp only [hτ (he j)]
      exact congrArg φ (minor_first_order_jet_eq (eigP_torsionTranslation_atEveryPrime D.toPBAtEveryPrime hψ hTA (he j) (hH j).2.1) eU k i).1) r
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hmv, ← map_sub, hφ] at h1
  simp only [hτ hwA] at h1
  rw [(vU k).1, (vU r).2, (vW r).1, (vW r).2, ← (J r).2]
  exact h1

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
