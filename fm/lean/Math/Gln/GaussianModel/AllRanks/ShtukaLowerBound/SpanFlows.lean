import Gln.GaussianModel.AllRanks.ShtukaLowerBound.UnitPowerSpans
import Gln.GaussianModel.AllRanks.CountingFunctions.GainingSystems

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Grand.Count
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {X : Sys Ω} {c : ℝ}

theorem Spans.map {β : Type} [Fintype β] {g : β → Ω.Map Unit Unit} (s : Spans k X g) (σ : SitedFieldEmbedding Ω Ω) (c : ∀ {A : Ω.Sub (Unit ⊕ Unit)}, k A → k (σ A)) :
    Spans k (sysMap σ X) fun b => σ.toHom.onEnd Unit (g b) := by
  obtain ⟨f, p, e, e', kp, z, rfl, sum, h⟩ := s
  let φ := σ.toHom.onEnd Unit
  have gr (a) : σ a.graph = (φ a).graph := σ.toHom.map_graph
  have ker (a) : (φ a).ker = σ a.ker := by simp only [Lin.Map.preimage, gr, Hom.map_relPreimage, Lax.map_bot]
  exact ⟨φ f, φ p, fun b => φ (e b), fun b => φ (e' b), gr _ ▸ c kp, fun x => z (eq_of_le_of_rk_le le_top (by rw [← σ.rk_eq p.ker, ← ker, x])), by rw [ker, sysMap_sys, Lax.map_top],
    by simp only [sum, map_sum, map_mul, φ], fun b => ⟨by rw [← gr, ← gr]; exact (h b).1.imp fun _ => And.imp σ.on σ.on, gr _ ▸ c (h b).2.1, gr _ ▸ c (h b).2.2.1,
      by rw [← map_mul, ← map_mul, (h b).2.2.2]⟩⟩

theorem IsPair.map {v} (p : IsPair k X v) (σ : SitedFieldEmbedding Ω Ω) (c : ∀ {A : Ω.Sub (Unit ⊕ Unit)}, k A → k (σ A)) : IsPair k (sysMap σ X) (InvertibleMatrixClass.emb σ v) := by
  obtain ⟨a, rfl, s⟩ := p
  exact ⟨_, (InvertibleMatrixClass.emb_matrixClass ..).symm, by simp only [← map_pow]; exact s.map σ c⟩

theorem IsPair.flow {v} (p : IsPair k X v) (φ : Scaling k) (t) : IsPair k (φ.flow t X) (InvertibleMatrixClass.emb (φ.emb t) v) := p.map _ fun a => by rwa [φ.emb_const t a]

theorem box_eq_prod (φ : Scaling k) (X : Sys Ω) (a : ℕ) : φ.box X 0 a = ∏ l ∈ range a, φ.flow (2 ^ l) X := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.cast_succ, φ.box_succ _ a.cast_nonneg, ih, prod_range_succ, zpow_natCast]

theorem gains_of_meter [Complete Ω] (r : k.Rich) (d : ℕ) (c0 : 0 < c) : ∃ C : ℕ, ∀ (H : Count.Sizes k) (m : Sys Ω → ℝ → ℝ) (Z W : Sys Ω) (t : ℝ),
    IsMeter k (fun X => m (Z * X)) → (∀ X T Λ, X.Over k ⊤ → 1 ≤ T → 0 < Λ → m X Λ ≤ c * (T ^ d + (1 + H.tilt X T) / T * Λ)) → Z.Over k ⊤ → W.Over k ⊤ →
    0 < t → H.tilt Z t ≤ c → (∀ Λ > 0, Λ ≤ (t / c) ^ d → (1 - c / t) * Λ ≤ m (Z * W) Λ) → H.Gains d C W t := by
  obtain ⟨N, big⟩ := exists_nat_ge (c + 2 * c ^ 2)
  have le : c ≤ N := by nlinarith
  obtain ⟨C, h⟩ := IsMeter.gains (k := k) d (N + 1)
  refine ⟨C, fun H m Z W t meter tail z w t0 size read => h H (fun X Λ => m (Z * X) Λ - 2 * c ^ 2 / t * Λ) W t r ⟨fun x v u0 l s0 => ?_⟩
    (fun X T Λ x one l => ?_) w t0 fun K two small => ?_⟩
  · have := meter.ruzsa x v u0 l s0
    rw [sub_div, sub_div, mul_div_cancel_right₀ _ (by positivity), mul_div_cancel_right₀ _ (by positivity)]; linarith
  · have T0 : 0 < T := by linarith
    have u : H.tilt Z T ≤ (1 + T / t) * c := by
      grw [← size, ← H.tilt_scale _ t0.le (by simp; positivity)]; exact H.tilt_mono _ T0.le (by field_simp; linarith)
    have v := H.tilt_nonneg X T0.le
    grw [tail _ T Λ (z.mul x) one l, mul_comm Z, H.tilt_mul_le_two x z T0.le, u, ← N.le_add_right 1, ← big]
    field_simp; nlinarith [show 0 ≤ c * t * (T * T ^ d + H.tilt X T * Λ) by positivity]
  · have K0 : 0 < K := by linarith
    have u : (N : ℝ) ≤ K ^ N := by grw [← two]; exact_mod_cast N.lt_two_pow_self.le
    have v : (c + 2 * c ^ 2) / t ≤ K⁻¹ := by grw [big, u, ← small]; exact le_of_eq (by field_simp; ring)
    grw [← read _ (by positivity) (by gcongr; exact le.trans (u.trans (pow_le_pow_right₀ (by linarith) N.le_succ))), ← v]
    exact le_of_eq (by ring)

end Grand.Lower
