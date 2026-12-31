import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.Part01
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.ReadingOnPoints
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.ReadingInjective
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section U5Uh
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
  (C : PolarGapLaurentChart D ℂ_[l] K) {s : ℂ_[l] → ℂ_[l]} {ρ : ℝ}

theorem norm_iterate_lt_one (hct : IsNormContracting s) {t : ℂ_[l]} (ht : ‖t‖ < 1) (k : ℕ) : ‖s^[k] t‖ < 1 := by
  induction k with
  | zero => exact ht
  | succ k ih => rw [Function.iterate_succ_apply']; exact lt_of_le_of_lt (hct.2.1 _ ih.le) ih

theorem iterate_sub_sum_pointClass_mem (hN1 : N1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hN : IsApproximateHom s ρ) (hct : IsNormContracting s)
    (ψ : C.toCe.Z l →+ C.toCe.Z l) (hψ : C.LiftsCoefficientMap C s ρ ψ) (n : ℕ) {ι : Type} (F : Finset ι)
    (mm : ι → ℤ) (j : ι → Fin (r + 1)) (t : ι → ℂ_[l]) (ht : ∀ q ∈ F, ‖t q‖ < 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (k : ℕ) (w : C.toCe.Z l)
    (h : C.toCe.at w n - ∑ q ∈ F, mm q • C.toCe.cl (C.pt (j q) (t q)) ∈ C.toCe.G δ) :
    C.toCe.at (ψ^[k] w) n - ∑ q ∈ F, mm q • C.toCe.cl (C.pt (j q) (s^[k] (t q))) ∈ C.toCe.G (max ρ δ) := by
  induction k with
  | zero => simpa using classFiltration_mono₂ C.toCe (le_max_right ρ δ) h
  | succ k ih =>
    have hs : ∀ q ∈ F, ‖s^[k] (t q)‖ < 1 := fun q hq => norm_iterate_lt_one hct (ht q hq) k
    have := map_sub_sum_cl_pt_mem_G_max C hN1 hρ0 hρ1 hN hct ψ hψ (ψ^[k] w) n F mm j (fun q => s^[k] (t q)) (fun q => s^[k+1] (t q))
      hs (fun q hq => by rw [Function.iterate_succ_apply']; exact lt_of_le_of_lt (hct.2.1 _ (hs q hq).le) (hs q hq))
      (fun q hq => by rw [Function.iterate_succ_apply', sub_self, norm_zero]; exact hρ0.le)
      (le_max_of_le_left hρ0.le) (max_lt hρ1 hδ1) ih
    rw [max_eq_right (le_max_left ρ δ)] at this
    rwa [Function.iterate_succ_apply']

theorem iterate_zsmul_id_apply {M : Type} [AddCommGroup M] (N : ℤ) (m : ℕ) (x : M) :
    (⇑(N • AddMonoidHom.id M))^[m] x = (N ^ m) • x := by
  induction m with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]; rfl

end U5Uh
section U5Uh2
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

theorem sub_sum_pointClass_param_mem (hG1 : G1) (E : El P b a ε) (y : E.C.toCe.Z l) (n : ℕ) {ι : Type} (F : Finset ι) (mm : ι → ℤ)
    (Dq : ι → Pt E.la.1) (hD : ∀ q ∈ F, Dq q ∈ NearOriginSubgroup E.la.1 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : E.γ (E.C.toCe.at y n) - ∑ q ∈ F, mm q • Dq q ∈ NearOriginSubgroup E.la.1 δ) :
    (∀ q ∈ F, ‖tc (Dq q)‖ < 1) ∧
      E.C.toCe.at y n - ∑ q ∈ F, mm q • E.C.toCe.cl (E.C.pt 0 (tc (Dq q))) ∈ E.C.toCe.G δ := by
  have hW := E.ok.2.2.2.2.2.1
  obtain ⟨hln1, hln2, h2n⟩ := norm_la_and_sub_one_and_two_eq_one E
  have hEι : E.C.ι E.la = E.la.1 := by rw [E.V.md.1]; rfl
  have hEn1 : ‖E.C.ι E.la‖ = 1 := by rw [hEι]; exact hln1
  have hEn2 : ‖E.C.ι E.la - 1‖ = 1 := by rw [hEι]; exact hln2
  have hGaE : ReadsClassesAsPointsNearZero E.C E.la.1 E.γ := E.ok.2.2.2.2.2.2
  have hpre := fun q (hq : q ∈ F) => classToPoint_class_parameter E.C hG1 hW inferInstance h2n hEn1 hEn2 hEι hGaE (hD q hq)
  refine ⟨fun q hq => (hpre q hq).1, ?_⟩
  have hg : ∀ q ∈ F, E.C.toCe.cl (E.C.pt 0 (tc (Dq q))) ∈ E.C.toCe.G 1 := fun q hq => (hpre q hq).2.2
  have hsum : ∑ q ∈ F, mm q • E.C.toCe.cl (E.C.pt 0 (tc (Dq q))) ∈ E.C.toCe.G 1 :=
    sum_mem fun q hq => zsmul_mem (hg q hq) _
  have hA : E.C.toCe.at y n ∈ E.C.toCe.G 1 := (y.1 n).2
  have hγ := classToPoint_sum E.C hGaE F mm _ hg
  have hγ' : E.γ (∑ q ∈ F, mm q • E.C.toCe.cl (E.C.pt 0 (tc (Dq q)))) = ∑ q ∈ F, mm q • Dq q :=
    hγ.trans (Finset.sum_congr rfl fun q hq => by rw [(hpre q hq).2.1])
  rw [← classToPoint_mem_nearOriginSubgroup_iff E.C hGaE hδ0 hδ1 (sub_mem hA hsum), classToPoint_sub E.C hGaE hA hsum, hγ']
  exact h

end U5Uh2
end PadicSections.G.LocalCurveModels
