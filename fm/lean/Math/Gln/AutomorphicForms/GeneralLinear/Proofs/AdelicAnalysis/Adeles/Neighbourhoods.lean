import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.IntegralClopen

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdeleNormBasics
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem nhd_fin (U : Set (FiniteAdeleRing (𝓞 k) k)) (hU : U ∈ 𝓝 0) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ x : FiniteAdeleRing (𝓞 k) k, (∀ v, x v ∈ v.adicCompletionIntegers k) → (N : FiniteAdeleRing (𝓞 k) k) * x ∈ U := by
  have h0 : RestrictedProduct.structureMap (fun w : Pl k => w.adicCompletion k)
      (fun w : Pl k => (w.adicCompletionIntegers k : Set (w.adicCompletion k))) cofinite 0 = 0 := rfl
  have h1 := RestrictedProduct.nhds_zero_eq_map_structureMap (R := fun w : Pl k => w.adicCompletion k)
    (B := fun w : Pl k => w.adicCompletionIntegers k) (fun v => Valued.isOpen_valuationSubring _)
  rw [h0] at h1
  have hU' : RestrictedProduct.structureMap (fun w : Pl k => w.adicCompletion k)
      (fun w : Pl k => (w.adicCompletionIntegers k : Set (w.adicCompletion k))) cofinite ⁻¹' U ∈
      𝓝 (0 : ∀ w : Pl k, w.adicCompletionIntegers k) := h1.ge hU
  rw [nhds_pi, Filter.mem_pi] at hU'
  obtain ⟨I, hI, t, ht, hs⟩ := hU'
  have h2 : ∀ v : Pl k, ∃ ε : ℝ, 0 < ε ∧ ∀ y : v.adicCompletionIntegers k, ‖(y : v.adicCompletion k)‖ ≤ ε → y ∈ t v := by
    intro v
    obtain ⟨u, hu, hut⟩ := mem_nhds_subtype _ _ _ |>.1 (ht v)
    obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hu
    exact ⟨ε, hε, fun y hy => hut (hb (by simpa using hy))⟩
  choose ε hε hy using h2
  obtain ⟨N, hN, hS⟩ := small hI.toFinset ε hε
  refine ⟨N, hN, fun x hx => ?_⟩
  have h3 : ∀ v, (N : v.adicCompletion k) * x v ∈ v.adicCompletionIntegers k := fun v => mul_mem (natCast_mem _ N) (hx v)
  have h4 : (N : FiniteAdeleRing (𝓞 k) k) * x = RestrictedProduct.structureMap (fun w : Pl k => w.adicCompletion k)
      (fun w : Pl k => (w.adicCompletionIntegers k : Set (w.adicCompletion k))) cofinite fun v => ⟨_, h3 v⟩ :=
    RestrictedProduct.ext _ _ fun v => rfl
  rw [h4]
  refine hs fun v hv => hy v _ ?_
  change ‖(N : v.adicCompletion k) * x v‖ ≤ ε v
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((nrm_int v _).2 (hx v))).trans (hS v (hI.mem_toFinset.2 hv))

theorem nhd_prod (U : Set (InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k)) (hU : U ∈ 𝓝 (0, 0)) :
    ∃ U1 ∈ 𝓝 (0 : InfiniteAdeleRing k), ∃ U2 ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 k) k), U1 ×ˢ U2 ⊆ U := mem_nhds_prod_iff.1 hU

theorem nhd' (U : Set (Ad k)) (hU : U ∈ 𝓝 (0 : Ad k)) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ N ≠ 0 ∧ ∀ x ∈ box ε, (N : Ad k) * x ∈ U := by
  obtain ⟨U1, h1, U2, h2, hs⟩ := nhd_prod U hU
  obtain ⟨N, hN, hf⟩ := nhd_fin U2 h2
  have h3 : (InfiniteAdeleRing.ringEquiv_mixedSpace k).symm ⁻¹' U1 ∈ 𝓝 (0 : EE k) := by
    apply cont_mix_symm.continuousAt
    rwa [map_zero]
  obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h3
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  refine ⟨δ / N, N, div_pos hδ hN', hN, fun x hx => hs ⟨?_, hf x.2 ((integralAdele_iff_mem_adicCompletionIntegers x).1 hx.2)⟩⟩
  have h4 : ((N : Ad k) * x).1 = (InfiniteAdeleRing.ringEquiv_mixedSpace k).symm ((N : EE k) * pinf x) := by
    rw [map_mul, map_natCast]
    have : (InfiniteAdeleRing.ringEquiv_mixedSpace k).symm (pinf x) = x.1 := (InfiniteAdeleRing.ringEquiv_mixedSpace k).symm_apply_apply x.1
    rw [this]; rfl
  rw [h4]
  apply hb
  rw [mem_closedBall_zero_iff, ← nsmul_eq_mul]
  calc _ ≤ N * ‖pinf x‖ := norm_nsmul_le
    _ ≤ N * (δ / N) := by gcongr; exact hx.1
    _ = δ := by field_simp

end GeneralLinearForms.Proofs₂.AdeleNormBasics
