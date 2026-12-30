import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.LogarithmicEmbedding

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem Complex
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfiniteOrderArchimedeanCharacter

variable {K : Type} [Field K] [NumberField K]

lemma common {r : ℕ} (q : Fin r → ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ z : Fin r → ℤ, ∀ i, (N : ℚ) * q i = z i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos (fun i _ => (q i).pos),
    fun i => (q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ), fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (q j).den) (Finset.mem_univ i)]
  push_cast
  have h := Rat.mul_den_eq_num (q i)
  rw [← h]
  ring

lemma unit_ne (v : (𝓞 K)ˣ) : ((v : 𝓞 K) : K) ≠ 0 :=
  (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) v).ne_zero

lemma one_of_log {x : K} (w : InfinitePlace K) (hx : x ≠ 0) (h : (mult w : ℝ) * Real.log (w x) = 0) : w x = 1 := by
  have hm : (mult w : ℝ) ≠ 0 := by exact_mod_cast (mult_pos (w := w)).ne'
  exact Real.eq_one_of_pos_of_log_eq_zero (pos_iff.2 hx) ((mul_eq_zero.1 h).resolve_left hm)

lemma flat (β : K) (hβ : β ≠ 0) (hS : ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w β) = 0)
    (hq : ∀ i, ∃ q : ℚ, (q : ℝ) = (B : Module.Basis _ ℝ (logSpace K)).repr (G β) i) :
    ∃ (N : ℕ) (u : (𝓞 K)ˣ), 0 < N ∧ G (β ^ N * ((u : 𝓞 K) : K)⁻¹) = 0 ∧
      ∀ ι : K →+* ℂ, ‖ι (β ^ N * ((u : 𝓞 K) : K)⁻¹)‖ = 1 := by
  choose q hq using hq
  obtain ⟨N, hN, z, hz⟩ := common q
  set u : (𝓞 K)ˣ := ∏ i, fundSystem K i ^ z i with hu
  have hGu : G ((u : 𝓞 K) : K) = ∑ i, (z i : ℝ) • (B : Module.Basis _ ℝ (logSpace K)) i := by
    rw [G_unit, hu, ofMul_prod, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ofMul_zpow, map_zsmul, B_apply, G_unit, Int.cast_smul_eq_zsmul]
  have hGN : G (β ^ N) = G ((u : 𝓞 K) : K) := by
    rw [G_pow, ← (B : Module.Basis _ ℝ (logSpace K)).sum_repr (G β), Finset.smul_sum, hGu]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← hq i]
    have : (N : ℝ) * (q i : ℝ) = z i := by exact_mod_cast hz i
    rw [this]
  have hu0 := unit_ne u
  have hβ' : β ^ N * ((u : 𝓞 K) : K)⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ hβ) (inv_ne_zero hu0)
  have hG0 : G (β ^ N * ((u : 𝓞 K) : K)⁻¹) = 0 := by
    rw [G_mul (pow_ne_zero _ hβ) (inv_ne_zero hu0), G_inv, hGN, add_neg_cancel]
  refine ⟨N, u, hN, hG0, ?_⟩
  have hw : ∀ w (h : w ≠ w₀), w (β ^ N * ((u : 𝓞 K) : K)⁻¹) = 1 := fun w h =>
    one_of_log w hβ' (congrFun hG0 ⟨w, h⟩)
  have hS' : ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w (β ^ N * ((u : 𝓞 K) : K)⁻¹)) = 0 := by
    have e : ∀ w : InfinitePlace K, (mult w : ℝ) * Real.log (w (β ^ N * ((u : 𝓞 K) : K)⁻¹)) =
        (N : ℝ) * ((mult w : ℝ) * Real.log (w β)) - (mult w : ℝ) * Real.log (w ((u : 𝓞 K) : K)) := by
      intro w
      rw [map_mul, map_pow, map_inv₀, Real.log_mul (pow_ne_zero _ (pos_iff.2 hβ).ne') (inv_ne_zero (pos_iff.2 hu0).ne'),
        Real.log_pow, Real.log_inv]
      ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hS, mul_zero, zero_sub, neg_eq_zero]
    exact sum_mult_mul_log u
  have hw0 : w₀ (β ^ N * ((u : 𝓞 K) : K)⁻¹) = 1 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun w => (mult w : ℝ) * Real.log (w (β ^ N * ((u : 𝓞 K) : K)⁻¹))) w₀] at hS'
    have h0 : ∑ w : {w : InfinitePlace K // w ≠ w₀}, (mult w.val : ℝ) * Real.log (w.val (β ^ N * ((u : 𝓞 K) : K)⁻¹)) = 0 :=
      Finset.sum_eq_zero fun w _ => by rw [hw w.val w.2, Real.log_one, mul_zero]
    rw [h0, add_zero] at hS'
    exact one_of_log w₀ hβ' hS'
  intro ι
  have := if h : mk ι = w₀ then h ▸ hw0 else hw (mk ι) h
  exact this

end GeneralLinearForms.Proofs₂.InfiniteOrderArchimedeanCharacter
