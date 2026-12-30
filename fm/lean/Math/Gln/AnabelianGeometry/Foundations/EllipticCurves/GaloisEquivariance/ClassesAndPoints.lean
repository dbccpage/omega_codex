import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GaloisEquivariance.ConjugateLifts
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section U4EC
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {a : κ} {ε : ℤˣ}

theorem dv_mapDomain_conj_eq_sum (S : Sv P r) (σ : Au l) (s : Fin (r + 1) × ℂ_[l] →₀ ℤ) :
    S.dv (s.mapDomain fun q => (q.1, σ q.2)) = ∑ q ∈ s.support, s q • S.C.toCe.cl (S.C.pt q.1 (σ q.2)) := by
  unfold Sv.dv
  rw [Finsupp.sum_mapDomain_index (h := fun (q : Fin (r + 1) × ℂ_[l]) (m : ℤ) => m • S.C.toCe.cl (S.C.pt q.1 q.2))
    (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _)]
  rfl

theorem sum_mapDomain_conj_eq_map_sum {la : ℂ_[l]} (T : Pt la →+ Pt la) (p : Fin (r + 1) → ℂ_[l] → Pt la) (σ : Au l)
    (s : Fin (r + 1) × ℂ_[l] →₀ ℤ) :
    (s.mapDomain fun q => (q.1, σ q.2)).sum (fun q m => m • ((fun j z => T (p j (σ.symm z))) q.1 q.2 -
      (fun j z => T (p j (σ.symm z))) q.1 0)) = T (s.sum fun q m => m • (p q.1 q.2 - p q.1 0)) := by
  beta_reduce
  rw [Finsupp.sum_mapDomain_index (h := fun (q : Fin (r + 1) × ℂ_[l]) (m : ℤ) => m • (T (p q.1 (σ.symm q.2)) - T (p q.1 (σ.symm 0))))
    (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _), map_finsuppSum]
  refine Finsupp.sum_congr fun q _ => ?_
  simp only [RingEquiv.symm_apply_apply, map_zero, map_zsmul, map_sub]

theorem norm_lt_one_of_mem_support_mapDomain {σ : Au l} (hσ : ∀ z, ‖σ z‖ = ‖z‖) {s : Fin (r + 1) × ℂ_[l] →₀ ℤ}
    (hs : ∀ q ∈ s.support, ‖q.2‖ < 1) : ∀ q ∈ (s.mapDomain fun q => (q.1, σ q.2)).support, ‖q.2‖ < 1 := by
  intro q hq
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
  rw [hσ]
  exact hs q0 hq0

theorem rho_pos_and_lt_one (P : HeightTwoPeriodRing k ρ f R) : 0 < ρ ∧ ρ < 1 := by
  have hl := (Fact.out : l.Prime)
  refine ⟨lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast hl.pos)) P.ul.2.2.1, P.ul.2.2.2.1⟩

theorem galois_divisor_class_sub_mem_filtration (S : Sv P r) {σ : Au l} (hσ : IsIsometryFixingField k σ) (z : S.Z) (n : ℕ) {s : Fin (r + 1) × ℂ_[l] →₀ ℤ}
    (hs : ∀ q ∈ s.support, ‖q.2‖ < 1) (hsd : S.dv s = S.at z n) :
    S.at (S.V.g σ z) n - S.dv (s.mapDomain fun q => (q.1, σ q.2)) ∈ S.C.toCe.G ρ := by
  obtain ⟨hρ0, hρ1⟩ := rho_pos_and_lt_one P
  have hy := cover_transfer_hypotheses_of_galois S.C S.V.md.1 hσ hρ0 hρ1
  have hf := S.V.md.2.2.2.2 σ hσ
  have hr := (classRelation_sum_discPoint oneUnitNormalForm_holds hy s.support s Prod.fst Prod.snd (fun q => σ q.2) hs
    (fun q _ => by simp [hρ0.le])).1
  have e : (∑ q ∈ s.support, s q • S.C.toCe.cl (S.C.pt q.1 q.2)) = S.at z n := hsd
  rw [e] at hr
  rw [dv_mapDomain_conj_eq_sum]
  exact at_lift_sub_mem_filtration S.C hy hf z n hr

theorem gamma_at_conj_sub_conj_mem_eb (E : El P b a ε) {σ : Au l} (hσ : IsIsometryFixingField k σ) (w : E.toSv.Z) (n : ℕ) :
    E.γ (E.toSv.at (E.V.g σ w) n) - GaloisPointMap σ (galois_fixes_lift_parameter E hσ) (E.γ (E.toSv.at w n)) ∈ NearOriginSubgroup E.la.1 ρ := by
  obtain ⟨hρ0, hρ1⟩ := rho_pos_and_lt_one P
  have hGa : ReadsClassesAsPointsNearZero E.C E.la.1 E.γ := E.ok.2.2.2.2.2.2
  have hy := cover_transfer_hypotheses_of_galois E.C E.V.md.1 hσ hρ0 hρ1
  have hf := E.V.md.2.2.2.2 σ hσ
  obtain ⟨t, ht, hte⟩ := exists_eq_cl_pt_of_mem_G_one oneUnitNormalForm_holds E ((w.1 n).2)
  have hst : ‖σ t‖ < 1 := by rw [hσ.1]; exact ht
  have hr := classRelation_discPoint oneUnitNormalForm_holds hy 0 ht (W := σ t) (by simp [hρ0.le])
  have e0 : E.C.toCe.cl (E.C.pt 0 t) = E.toSv.at w n := hte.symm
  rw [e0] at hr
  have h1 := at_lift_sub_mem_filtration E.C hy hf w n hr
  have hA : E.toSv.at (E.V.g σ w) n ∈ E.C.toCe.G 1 := (((E.V.g σ) w).1 n).2
  have hB := class_discPoint_mem_filtration_one E.C 0 hst
  have h2 : E.γ (E.toSv.at (E.V.g σ w) n) - E.γ (E.C.toCe.cl (E.C.pt 0 (σ t))) ∈ NearOriginSubgroup E.la.1 ρ := by
    rw [← classToPoint_sub E.C hGa hA hB]
    exact (classToPoint_mem_nearOriginSubgroup_iff E.C hGa hρ0.le hρ1.le (sub_mem hA hB)).2 h1
  have hT : GaloisPointMap σ (galois_fixes_lift_parameter E hσ) (E.γ (E.toSv.at w n)) = E.γ (E.C.toCe.cl (E.C.pt 0 (σ t))) := by
    have hm0 : E.γ (E.toSv.at w n) ∈ (NearOriginSubgroup E.la.1 1 : Set _) := by
      rw [← hGa.2.2.1 1 zero_le_one]; exact ⟨_, (w.1 n).2, rfl⟩
    have hm2 : GaloisPointMap σ (galois_fixes_lift_parameter E hσ) (E.γ (E.toSv.at w n)) ∈ (NearOriginSubgroup E.la.1 1 : Set (Pt E.la.1)) :=
      galoisPointMap_mem_nearOriginSubgroup σ hσ.1 (galois_fixes_lift_parameter E hσ) (p := E.γ (E.toSv.at w n)) hm0
    rw [← hGa.2.2.1 1 zero_le_one] at hm2
    obtain ⟨g, hg, hgγ⟩ := hm2
    obtain ⟨w', hw', rfl⟩ := exists_eq_cl_pt_of_mem_G_one oneUnitNormalForm_holds E hg
    have e1 := tc_gamma_cl_pt pointsNearOrigin_holds E hw'
    rw [hgγ, tc_galoisPointMap, ← e0, tc_gamma_cl_pt pointsNearOrigin_holds E ht] at e1
    rw [← hgγ, e1]
  rw [hT]
  exact h2
end U4EC
end PadicSections.G.LocalCurveModels
