import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ResidueFormula.EvaluationNearCentre
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.SinglePoint
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.BasePointsAndChords
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.AgreementModuloFiltration
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section T
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem divisorClass_sum_single {N : ℕ} (y : Fin (r + 1) × Fin N → ℂ_[l]) :
    S.dv (∑ q : Fin (r + 1) × Fin N, Finsupp.single (q.1, y q) 1) =
      ∑ q : Fin (r + 1) × Fin N, S.C.toCe.cl (S.C.pt q.1 (y q)) := by
  unfold Sv.dv
  rw [← Finsupp.sum_finset_sum_index (h := fun (q : Fin (r + 1) × ℂ_[l]) (m : ℤ) => m • S.C.toCe.cl (S.C.pt q.1 q.2)) (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finsupp.sum_single_index (by rw [zero_smul]), one_smul]

theorem sum_single_finsupp_sum_smul_sub {N : ℕ} (y : Fin (r + 1) × Fin N → ℂ_[l]) (p : Fin (r + 1) → ℂ_[l] → Pt E.la.1) :
    ((∑ q : Fin (r + 1) × Fin N, Finsupp.single (q.1, y q) (1 : ℤ)).sum fun q m => m • (p q.1 q.2 - p q.1 0)) =
      ∑ q : Fin (r + 1) × Fin N, (p q.1 (y q) - p q.1 0) := by
  rw [← Finsupp.sum_finset_sum_index (h := fun (q : Fin (r + 1) × ℂ_[l]) (m : ℤ) => m • (p q.1 q.2 - p q.1 0)) (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finsupp.sum_single_index (by rw [zero_smul]), one_smul]

theorem norm_lt_one_of_mem_support_sum_single {N : ℕ} (y : Fin (r + 1) × Fin N → ℂ_[l]) (hy : ∀ q, ‖y q‖ < 1) :
    ∀ q ∈ (∑ q : Fin (r + 1) × Fin N, Finsupp.single (q.1, y q) (1 : ℤ)).support, ‖q.2‖ < 1 := by
  intro q hq
  obtain ⟨q', -, hq'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hq)
  have := Finsupp.support_single_subset hq'
  rw [Finset.mem_singleton] at this
  rw [this]; exact hy q'

theorem levelComponent_comp_add_sum_mem_filtration (hL1 : L1) (hL3 : L3) (T : Tm E S S') (J : CoverHom E S) (J' : E.toSv.Z →ₗ[ℚ_[l]] S'.Z)
    (hIs : T.ComputesComposite J J') : ∃ δ' < (1 : ℝ), ∀ (z : S.Z) (n N : ℕ) (y : Fin (r + 1) × Fin N → ℂ_[l]), (∀ q, ‖y q‖ < 1) →
      S.at z n = ∑ q : Fin (r + 1) × Fin N, S.C.toCe.cl (S.C.pt q.1 (y q)) →
      (∀ q, T.ep q.1 (y q) ∈ S'.C.toCe.G 1) ∧
        S'.at (J' (J z)) n + ∑ q : Fin (r + 1) × Fin N, T.ep q.1 (y q) ∈ S'.C.toCe.G δ' := by
  obtain ⟨hUp, p, ⟨δ, hδ, hRd⟩, hp⟩ := hIs
  obtain ⟨δ', hδ', φ, h1, h2, h3⟩ := hUp δ hδ
  refine ⟨δ', hδ', fun z n N y hy hz => ?_⟩
  have hG1 : S'.C.toCe.G δ' ≤ S'.C.toCe.G 1 := ringClassFiltration_mono S'.C.toCe hδ'.le
  have hnear := fun q : Fin (r + 1) × Fin N => norm_discEval_coordinates_near_centre hL1 hL3 T p hp q.1 (y q) (hy q)
  have hd : ∀ q ∈ (Finset.univ : Finset (Fin (r + 1) × Fin N)), p q.1 (y q) - p q.1 0 ∈ NearOriginSubgroup E.la.1 1 :=
    fun q _ => (hnear q).1
  have hep : ∀ q : Fin (r + 1) × Fin N, φ (p q.1 (y q) - p q.1 0) + T.ep q.1 (y q) ∈ S'.C.toCe.G δ' := by
    intro q
    obtain ⟨-, hOf, hy0, hx1, hy1⟩ := hnear q
    exact h3 _ _ _ _ _ _ (hp q.1 0 (by simp)) (hp q.1 (y q) (hy q)) hOf hy0 hx1 hy1
  set Sd := ∑ q : Fin (r + 1) × Fin N, (p q.1 (y q) - p q.1 0) with hSd
  set Pp := E.γ (E.toSv.at (J z) n) with hPp
  have hR := hRd z n _ (norm_lt_one_of_mem_support_sum_single y hy) (by rw [divisorClass_sum_single, ← hz, sub_self]; exact zero_mem _)
  rw [sum_single_finsupp_sum_smul_sub] at hR
  have hSd1 : Sd ∈ NearOriginSubgroup E.la.1 1 := sum_mem hd
  have hR1 : Pp - Sd ∈ NearOriginSubgroup E.la.1 1 := nearOriginSubgroup_mono₂ E.la.1 hδ.le hR
  have hsum := map_sum_sub_sum_mem_of_add_sub_mem (NearOriginSubgroup E.la.1 1) (S'.C.toCe.G δ') φ (fun a ha b hb => (h1 a ha).2.2 b hb) Finset.univ _ hd
  have hsplit := (h1 _ hR1).2.2 Sd hSd1
  rw [sub_add_cancel] at hsplit
  have hPd := (h1 _ hR1).2.1 hR
  have hJ := h2 (J z) n
  refine ⟨fun q => ?_, ?_⟩
  · have e : T.ep q.1 (y q) = (φ (p q.1 (y q) - p q.1 0) + T.ep q.1 (y q)) - φ (p q.1 (y q) - p q.1 0) := by abel
    rw [e]
    exact sub_mem (hG1 (hep q)) (h1 _ (hd q (Finset.mem_univ _))).1
  · have e : S'.at (J' (J z)) n + ∑ q : Fin (r + 1) × Fin N, T.ep q.1 (y q) =
        (S'.at (J' (J z)) n - φ Pp) + (φ Pp - φ (Pp - Sd) - φ Sd) + φ (Pp - Sd) +
          (φ Sd - ∑ q : Fin (r + 1) × Fin N, φ (p q.1 (y q) - p q.1 0)) +
          ∑ q : Fin (r + 1) × Fin N, (φ (p q.1 (y q) - p q.1 0) + T.ep q.1 (y q)) := by
      rw [Finset.sum_add_distrib]; abel
    rw [e]
    exact add_mem (add_mem (add_mem (add_mem hJ hsplit) hPd) hsum) (sum_mem fun q _ => hep q)

end T
end PadicSections.G.LocalCurveModels
