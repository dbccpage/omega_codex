import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverVanishing.LevelTransport
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime] {r : ℕ} {k : FinitePadicSubfield l} {K : Type} [NormedCommRing K] {D : PolarGapData r (IntegerSubring₃ k)}

theorem at_eq_zero_of_lift_iterate_eq_zero (hN1 : N1) (hL2 : L2) (hW2 : W2) {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R]
    {P : HeightTwoPeriodRing k ρ f R} (C : PolarGapLaurentChart D ℂ_[l] K) [Module ℚ_[l] (C.toCe.Z l)] (V : Cv P C) {K' : Type} [NormedCommRing K']
    (C' : PolarGapLaurentChart D R K') (hC'ι : ∀ c (h : c.1 ∈ k.1), C'.ι c = P.al ⟨c, h⟩) (ψ : C.toCe.Z l →+ C'.toCe.Z l)
    (hψ : C.LiftsCoefficientMap C' P.s ρ ψ) (y : C.toCe.Z l) (m n : ℕ) (hy : C'.toCe.at (ψ ((⇑V.π)^[m] y)) n = 0) :
    C.toCe.at y n = 0 := by
  have hCι := V.md.1
  obtain ⟨hρ0, hρ1, hlρ, hlC, hlR, -⟩ := heightTwoPeriodRing_norm_bounds P
  obtain ⟨Ψφ, τφ, hupφ, hΨφn, hLfφ, hτφ, -⟩ :=
    phi_acts_on_cover P C C' hCι hC'ι ψ hψ V.π.toLinearMap.toAddMonoidHom V.md.2.2.2.1
  obtain ⟨Ψθ, τθ, hupθ, -, hLfθ, hτθ, -⟩ := theta_acts_on_cover P C C' hCι hC'ι ψ hψ
  have hupφ' : ∀ x j i, C'.co (Ψφ x) j i = P.Φ (C'.co x j i) := hupφ
  have hsA : ∀ z, ‖z‖ ≤ 1 → P.s z ∈ P.A := fun z hz => (P.li z hz).2.1
  have hιA : ∀ c, C'.ι c ∈ P.A := fun c => by
    obtain ⟨hk, h1⟩ := mem_and_norm_le_one_of_Ob k c
    rw [hC'ι c hk]; exact ((P.cs ⟨c.1, hk⟩).2.2.2.2.1 h1).1
  have hsι : ∀ c, ‖c‖ ≤ 1 → ‖P.s (C.ι c) - C'.ι c‖ ≤ ρ := fun c hc => by
    obtain ⟨hk, h1⟩ := mem_and_norm_le_one_of_Ob k c
    rw [hC'ι c hk, hCι]; exact ((P.cs ⟨c.1, hk⟩).2.2.2.2.1 h1).2.1
  have hinj : ∀ a ∈ P.A, ∀ m, P.Φ^[m] a = 0 → a = 0 := by
    intro a ha m
    induction m generalizing a with
    | zero => exact id
    | succ m ih =>
      intro h
      rw [Function.iterate_succ_apply] at h
      have h6 := ih (P.Φ a) ((P.nm.1 a).2.2.1 ha) h
      exact P.ul.2.2.2.2.2.2.2.2 ha P.A.zero_mem (by rw [h6, map_zero])
  obtain ⟨w, hwh, hw1, hwA, hwx⟩ := exists_normal_form_coeff_mem_subring hN1 hL2 hW2 C C' P.A P.ul.2.2.2.2.1 P.s hsA hιA hρ0 hρ1 hlC hlR
    P.ul.2.2.2.2.2.2.1 hsι ψ hψ y n
  have hit : ∀ m, C'.toCe.at (τφ^[m] (ψ y)) n = C'.toCe.cl (1 + Ψφ^[m] w) ∧ ‖Ψφ^[m] w‖ < 1 := by
    intro m
    induction m with
    | zero => exact ⟨hwx, hw1⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨?_, lt_of_le_of_lt (hΨφn _) ih.2⟩
      rw [at_lift_eq_cl_map C' C' P.Φ Ψφ hupφ τφ (hLfφ 0 le_rfl zero_lt_one) _ n _ (by simpa [U1] using ih.2) ih.1,
        map_add, map_one]
  have hτψ : ∀ m (y : C.toCe.Z l), τφ^[m] (ψ y) = ψ ((⇑V.π)^[m] y) := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ih =>
      intro y
      rw [Function.iterate_succ_apply', ih, hτφ, Function.iterate_succ_apply']
      rfl
  have h0 : C'.toCe.cl (1 + Ψφ^[m] w) = C'.toCe.cl (1 + 0) := by
    rw [← (hit m).1, hτψ, hy, add_zero, unitClass_one₂]
  have hh : ∀ m, C'.h (Ψφ^[m] w) = Ψφ^[m] w := by
    intro m
    induction m with
    | zero => exact hwh
    | succ m ih => rw [Function.iterate_succ_apply']; exact h_map_eq_of_h_eq C' C' P.Φ (map_zero _) Ψφ hupφ _ ih
  have hd := (((hN1 K' C'.toCe).2.2 0 le_rfl).2 (Ψφ^[m] w) 0 (hh m) (map_zero _) (hit m).2
    (by rw [norm_zero]; exact zero_lt_one)).mp (by rw [h0, sub_self]; exact zero_mem _)
  have hz : Ψφ^[m] w = 0 := by rw [sub_zero] at hd; exact norm_le_zero_iff.mp hd
  have hco : ∀ m j i, C'.co (Ψφ^[m] w) j i = P.Φ^[m] (C'.co w j i) := by
    intro m
    induction m with
    | zero => intro j i; rfl
    | succ m ih => intro j i; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; exact hupφ' _ j i
  have hw0 : w = 0 := laurent_ext_coeff C'.toLr fun j i => by
    simp only [map_zero, Pi.zero_apply]
    apply hinj _ (hwA j i) m
    rw [← hco, hz]
    simp
  have hψ0 : C'.toCe.at (ψ y) n = C'.toCe.cl 1 := by rw [hwx, hw0, add_zero]
  have h7 := at_lift_eq_cl_map C' C P.θ Ψθ hupθ τθ (hLfθ 0 le_rfl zero_lt_one) _ n 1 (by simp [U1]) hψ0
  rw [hτθ, map_one, unitClass_one₂] at h7
  exact h7

end PadicSections.G.LocalCurveModels
