import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WhittakerProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.SimpleRootBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerGaugeEstimate
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.GodementJacquet.HeightSimpleRootBound (loc norm_adeleRealComponent_le)

theorem norm_whittaker_mul_prod_le_height_pow {n : ℕ} (c : ℝ) (W : GL (Fin n) ℝ → ℂ) (h : ArchimedeanWhittaker.IsWhittakerTypeWithGauges c W) : ∃ r : ℕ, ∀ (C : ℝ) (N : ℕ), ∃ B : ℝ,
    ∀ (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (o : GL (Fin n) ℝ), Uni y → HasEntriesBoundedBy C o →
      ‖W (y * dg t * o)‖ * ∏ i : Fin n with i.val + 1 < n, (1 + ‖(rt t i).val‖) ^ N ≤ B * hgt t ^ r := by
  obtain ⟨-, -, r, B, M, h⟩ := h
  refine ⟨r, fun C N => ⟨B N * max C 1 ^ M N, fun y t o hy ho => ?_⟩⟩
  have := h o (max C 1) (le_max_right _ _) (fun a b => ⟨(ho a b).1.trans (le_max_left _ _), (ho a b).2.trans (le_max_left _ _)⟩)
    N y t 1 hy (by unfold ArchimedeanWhittaker.IsUnitaryGL; simp)
  rw [mul_one] at this
  rw [Finset.prod_filter]
  exact this

theorem real_places_gauge_bound (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (n : ℕ) (c : ℝ) (a : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (ha : ∀ τ, ArchimedeanWhittaker.IsWhittakerTypeWithGauges c (a τ)) :
    ∃ r : ℕ, ∀ (C : ℝ) (N : ℕ), ∃ B : ℝ, ∀ (y : G k n) (t : Fin n → (Ad k)ˣ) (o : G k n), Uni y → o ∈ BoundedEntriesSet₂ C → (∃ j, t j = 1) →
      ‖∏ τ, a τ (gr τ (y * dg t * o))‖ ≤ B * ∏ i : Fin n with i.val + 1 < n,
        ∏ τ, mx ‖grA τ (rt t i).val‖ ^ r * ((1 + ‖grA τ (rt t i).val‖) ^ N)⁻¹ := by
  choose r hr using fun τ => norm_whittaker_mul_prod_le_height_pow c (a τ) (ha τ)
  refine ⟨n * ∑ τ, r τ, fun C N => ?_⟩
  choose B hB using fun τ => hr τ C N
  refine ⟨∏ τ, |B τ|, fun y t o hy ho ⟨j0, h0⟩ => ?_⟩
  rw [norm_prod, Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun τ _ => ?_
  have e : gr τ (y * dg t * o) = gr τ y * dg (fun j => Units.map (grA τ).toMonoidHom (t j)) * gr τ o := by
    rw [map_mul, map_mul]; congr 2; exact MirabolicFactorization.map_diagonalUnits₂ (grA τ) t
  rw [e]
  have hy' : Uni (gr τ y) := fun c d hcd => by
    change grA τ (y.val c d) = _
    rw [hy c d hcd]; split_ifs <;> simp
  have ho' : HasEntriesBoundedBy C (gr τ o) := fun c d =>
    ⟨(norm_adeleRealComponent_le τ (o.val c d)).trans (ho c d).1.1, (norm_adeleRealComponent_le τ (o.inv c d)).trans (ho c d).2.1⟩
  have := loc n (a τ) (r τ) _ (Nat.mul_le_mul_left n (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ τ)))
    C N (B τ) (hB τ) _ (fun j => Units.map (grA τ).toMonoidHom (t j)) _ hy' ho' j0
    (by show Units.map (grA τ).toMonoidHom (t j0) = 1; rw [h0, map_one])
  simp only [← MirabolicFactorization.unitsMap_root] at this
  exact this

end GeneralLinearForms.Proofs₂.WhittakerGaugeEstimate
