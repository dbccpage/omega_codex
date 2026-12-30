import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Cocycles.RankOneMap

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {V : ℕ → Subgroup O} {s : MulAut O} {k : ℕ} (Γ : FloorPairingModule p O V s k)
variable {A : Type} [AddCommGroup A] [Module ℤ_[p] A] {α : O →* End ℤ_[p] A} {i : ℕ} [Fintype (O ⧸ V i)]
theorem exists_list_of_mem_rankOneMapSpan {W : Submodule ℤ_[p] Γ.M} {f : Γ.M →ₗ[ℤ_[p]] A} (hf : f ∈ rankOneMapSpan Γ α i W) :
    ∃ L : List (Γ.M × A), ∀ m, f m = (L.map fun w => ∑ᶠ x : O ⧸ V i, Γ.I i (Γ.ρ x.out w.1) m • α x.out w.2).sum := by
  induction hf using Submodule.span_induction with
  | mem x h =>
    obtain ⟨w, -, a, rfl⟩ := h
    exact ⟨[(w, a)], fun m => by simp [rankOneMap_apply, finsum_eq_sum_of_fintype]⟩
  | zero => exact ⟨[], fun m => by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨L, h⟩ := hx
    obtain ⟨L', h'⟩ := hz
    exact ⟨L ++ L', fun m => by rw [LinearMap.add_apply, h, h', List.map_append, List.sum_append]⟩
  | smul r x _ hx =>
    obtain ⟨L, h⟩ := hx
    refine ⟨L.map fun e => (r • e.1, e.2), fun m => ?_⟩
    rw [LinearMap.smul_apply, h, List.smul_sum, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp, finsum_eq_sum_of_fintype, Finset.smul_sum, map_smul, LinearMap.smul_apply, smul_smul, smul_eq_mul]
theorem continuous_of_mem_rankOneMapSpan [TopologicalSpace A] [IsTopologicalAddGroup A] (hc : ∀ a : A, Continuous fun r : ℤ_[p] => r • a) {W : Submodule ℤ_[p] Γ.M} {f : Γ.M →ₗ[ℤ_[p]] A} (hf : f ∈ rankOneMapSpan Γ α i W) : Continuous f := by
  obtain ⟨L, h⟩ := exists_list_of_mem_rankOneMapSpan Γ hf
  rw [show (f : Γ.M → A) = _ from funext h]
  refine continuous_list_sum _ fun e _ => ?_
  simp only [finsum_eq_sum_of_fintype]
  exact continuous_finsetSum _ fun x _ => (hc _).comp (Γ.co.2.2.1 i _)
variable (hα : ∀ v ∈ V i, α v = 1)
include hα
theorem equivariant_of_mem_rankOneMapSpan {W : Submodule ℤ_[p] Γ.M} {f : Γ.M →ₗ[ℤ_[p]] A} (hf : f ∈ rankOneMapSpan Γ α i W) (y : O) (m : Γ.M) : f (Γ.ρ y m) = α y (f m) := by
  induction hf using Submodule.span_induction with
  | mem x h =>
    obtain ⟨w, -, a, rfl⟩ := h
    exact rankOneMap_rho Γ hα w a y m
  | zero => simp
  | add x z _ _ hx hz => simp [hx, hz]
  | smul r x _ hx => simp [hx]
theorem exists_mem_rankOneMapSpan_det_pow_smul {n : ℕ} {σ : Fin n → Γ.M} {G : Matrix (Fin n) (Fin n) ℤ_[p]} (hG : ∀ a b i x, Γ.I i (Γ.ρ x ((Γ.D ^ k) (σ a))) (σ b) = if x ∈ V i then G a b else 0)
    (β : Γ.M →ₗ[ℤ_[p]] A) {W : Submodule ℤ_[p] Γ.M} (hW : ∀ j a, (Γ.D ^ j) (σ a) ∈ W) :
    ∀ d ≤ k + 1, ∃ f ∈ rankOneMapSpan Γ α i W, ∀ j b, k < j + d → G.det ^ d • β ((Γ.D ^ j) (σ b)) = f ((Γ.D ^ j) (σ b)) := by
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨0, zero_mem _, fun j b h => by rw [pow_eq_zero_of_le (show k + 1 ≤ j by omega) Γ.du.2.1]; simp⟩
  | succ d ih =>
    intro hd
    obtain ⟨f, hf, h⟩ := ih (by omega)
    obtain ⟨j₀, e₀⟩ : ∃ j₀, d + j₀ = k := ⟨k - d, by omega⟩
    obtain ⟨R, hR⟩ : ∃ R : Fin n → A, ∀ b, R b = G.det ^ d • β ((Γ.D ^ j₀) (σ b)) - f ((Γ.D ^ j₀) (σ b)) := ⟨_, fun _ => rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : Fin n → A, ∀ a, c a = ∑ b, G.adjugate b a • R b := ⟨_, fun _ => rfl⟩
    have ev : ∀ a b j, j₀ ≤ j → auxiliaryTerm₂₃ Γ α i ((-1 : ℤ_[p]) ^ j₀ • (Γ.D ^ d) (σ a)) (c a) ((Γ.D ^ j) (σ b)) = (if j = j₀ then G a b else 0) • c a := fun a b j l =>
      rankOneMap_eq_smul_of_pairing Γ hα (c a) fun x => by
        rw [map_smul, map_smul, LinearMap.smul_apply, rho_D_pow, smul_eq_mul]
        by_cases t : j = j₀
        · subst t
          rw [pairing_D_pow_of_add_eq Γ i j d _ _ e₀, ← rho_D_pow, hG, ← mul_assoc, ← mul_pow]
          simp
        · rw [pairing_D_pow_eq_zero_of_lt Γ i (k + 1) d j _ _ (by omega) (by omega), if_neg t]
          simp
    refine ⟨G.det • f + ∑ a, auxiliaryTerm₂₃ Γ α i ((-1 : ℤ_[p]) ^ j₀ • (Γ.D ^ d) (σ a)) (c a),
      add_mem (Submodule.smul_mem _ _ hf) (sum_mem fun a _ => Submodule.subset_span ⟨_, W.smul_mem _ (hW d a), _, rfl⟩), fun j b l => ?_⟩
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun a _ => ev a b j (by omega), pow_succ', mul_smul]
    by_cases t : j = j₀
    · subst t
      have key : ∀ b', ∑ a, G a b * G.adjugate b' a = if b' = b then G.det else 0 := fun b' => by
        have := congrFun (congrFun (Matrix.adjugate_mul G) b') b
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
        rw [← this]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      have e : ∑ a, G a b • c a = G.det • R b := by
        simp only [hc, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul, key]
        simp [ite_smul]
      simp only [if_true]
      rw [e, hR, smul_sub]
      abel
    · simp only [if_neg t, zero_smul, Finset.sum_const_zero, add_zero]
      rw [h j b (by omega)]
end ProPGrothendieck.SO.A.B
