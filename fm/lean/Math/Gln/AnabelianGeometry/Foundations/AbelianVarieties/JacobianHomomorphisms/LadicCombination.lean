import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianHomomorphisms.IndependentCoefficients

noncomputable section

namespace PadicSections.G.ClosureVectorAssembly

open Classical Filter Topology Matrix

variable {l : ℕ} [Fact l.Prime] {n n' : Type} [Fintype n] [Fintype n']

theorem inClosure (S : Set (Matrix n' n ℚ_[l])) (Φ : Matrix n' n ℚ_[l])
    (happ : ∀ N : ℕ, ∃ a ∈ S, ∀ i j, ‖a i j - Φ i j‖ ≤ ((l : ℝ) ^ N)⁻¹) :
    Φ ∈ Submodule.span ℚ_[l] S := by
  choose a haS hb using happ
  have hcl := Submodule.closed_of_finiteDimensional (Submodule.span ℚ_[l] S)
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have h0 : Tendsto (fun N : ℕ => ((l : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hl1)
  have ht : Tendsto a atTop (𝓝 Φ) := by
    have hij : ∀ i j, Tendsto (fun N => a N i j) atTop (𝓝 (Φ i j)) := fun i j => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun N => hb N i j) h0
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hij i j
  exact hcl.mem_of_tendsto ht (Eventually.of_forall fun N => Submodule.subset_span (haS N))

omit [Fintype n'] in
theorem vecId (m r : ℕ) (M : Fin m → Matrix n' n ℚ_[l]) (b : Fin m → ℚ_[l]) (n₁ : ℤ)
    (c : Fin (r + 1) → ℚ_[l]) (N : Fin m → Fin (r + 1) → ℤ)
    (hN : ∀ j, (n₁ : ℚ_[l]) * b j = ∑ t, (N j t : ℚ_[l]) * c t) (v : n → ℚ_[l]) :
    ∑ t, ∑ j, (N j t : ℚ_[l]) • (M j *ᵥ (c t • v)) = (n₁ : ℚ_[l]) • ((∑ j, b j • M j) *ᵥ v) := by
  rw [Matrix.sum_mulVec, Finset.smul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul]
  rw [← Finset.sum_smul, hN j]

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem assemble (H : Set (G →+ G')) (hadd : ∀ u ∈ H, ∀ w ∈ H, u + w ∈ H) (hneg : ∀ u ∈ H, -u ∈ H)
    (ι : (n → ℚ_[l]) →+ G) (ι' : (n' → ℚ_[l]) →+ G') (Φ : Matrix n' n ℚ_[l])
    (happ : ∀ N : ℕ, ∃ w ∈ H, ∃ a : Matrix n' n ℚ_[l], (∀ x, w (ι x) = ι' (a *ᵥ x)) ∧
      ∀ i j, ‖a i j - Φ i j‖ ≤ ((l : ℝ) ^ N)⁻¹) :
    ∃ n₁ : ℤ, n₁ ≠ 0 ∧ ∃ (r : ℕ) (c : Fin (r + 1) → ℤ_[l]) (u : Fin (r + 1) → G →+ G'),
      (∀ t, u t ∈ H) ∧ c 0 = 1 ∧ LinearIndependent ℤ c ∧
        ∀ v, n₁ • ι' (Φ *ᵥ v) = ∑ t, u t (ι ((c t : ℚ_[l]) • v)) := by
  obtain ⟨w₀, hw₀, -⟩ := happ 0
  have h0 : (0 : G →+ G') ∈ H := by
    have := hadd _ hw₀ _ (hneg _ hw₀); rwa [add_neg_cancel] at this
  let HG : AddSubgroup (G →+ G') :=
    { carrier := H, add_mem' := fun {a b} ha hb => hadd a ha b hb, zero_mem' := h0,
      neg_mem' := fun {a} ha => hneg a ha }
  let S : Set (Matrix n' n ℚ_[l]) := {a | ∃ w ∈ H, ∀ x, w (ι x) = ι' (a *ᵥ x)}
  have hΦ : Φ ∈ Submodule.span ℚ_[l] S := inClosure S Φ (fun N => by
    obtain ⟨w, hw, a, ha, hb⟩ := happ N
    exact ⟨a, ⟨w, hw, ha⟩, hb⟩)
  obtain ⟨m, b, g, hg⟩ := Submodule.mem_span_set'.1 hΦ
  have hw : ∀ j, ∃ w ∈ H, ∀ x, w (ι x) = ι' ((g j : Matrix n' n ℚ_[l]) *ᵥ x) := fun j => (g j).2
  choose w hwH hwM using hw
  obtain ⟨n₁, hn₁, r, c, N, hc0, hci, hN⟩ := PadicSections.G.IntegralPowerRationalForm.ratForm m b
  refine ⟨n₁, hn₁, r, c, fun t => ∑ j, N j t • w j, fun t => ?_, hc0, hci, fun v => ?_⟩
  · exact HG.sum_mem (fun j _ => HG.zsmul_mem (hwH j) _)
  · have e1 : ∀ t, (∑ j, N j t • w j) (ι ((c t : ℚ_[l]) • v)) =
        ι' (∑ j, (N j t : ℚ_[l]) • ((g j : Matrix n' n ℚ_[l]) *ᵥ ((c t : ℚ_[l]) • v))) := by
      intro t
      rw [AddMonoidHom.finsetSum_apply, map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [AddMonoidHom.smul_apply, hwM j, ← map_zsmul, Int.cast_smul_eq_zsmul]
    simp only [e1]
    rw [← map_sum, vecId m r (fun j => (g j : Matrix n' n ℚ_[l])) b n₁ (fun t => (c t : ℚ_[l])) N hN v, hg,
      Int.cast_smul_eq_zsmul, map_zsmul]

end PadicSections.G.ClosureVectorAssembly
