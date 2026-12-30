import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Z ArtinSoluble.L.Pow
variable {p : ℕ} [hp : Fact p.Prime] {L : LimitField p} {S : Set (Place p)}

theorem exists_pow_torus {χ : LimitFieldTwist L} (h : UnrOut S χ) : ∃ N ≠ 0, ∃ ψ : Chars (Torus L.toSubgroup S) ℂ_[p],
    (∀ a, ‖(ψ a : ℂ_[p]) - 1‖ < (p : ℝ)⁻¹) ∧ ∀ g, ψ (toTorus _ S g) = χ g ^ N := by
  let B {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (χ : LimitFieldTwist L) : OpenSubgroup L.toSubgroup :=
    ⟨(nearOne ℂ_[p] h0.le h1).comap χ.toMonoidHom, by
      convert (IsUltrametricDist.isOpen_closedBall 1 h0.ne').preimage (fn χ).continuous using 1
      ext; simp [dist_eq_norm]⟩
  obtain ⟨r, r0, rp⟩ := exists_between (inv_p_pos p)
  have r1 := rp.trans (inv_p_lt p)
  have : (B r0 r1 χ).toSubgroup.Normal := Subgroup.normal_comap _
  have := Subgroup.quotient_finite_of_isOpen (B r0 r1 χ).toSubgroup (B r0 r1 χ).isOpen
  obtain ⟨N, N0, hN⟩ : ∃ N ≠ 0, ∀ g, ‖((χ ^ N) g : ℂ_[p]) - 1‖ ≤ r :=
    ⟨(B r0 r1 χ).toSubgroup.index, Subgroup.index_ne_zero_of_finite, fun g => by
      rw [ContinuousMonoidHom.pow_apply, ← map_pow]; exact (B r0 r1 χ).toSubgroup.pow_index_mem g⟩
  have ker : clKer L.toSubgroup S ≤ (χ ^ N).toMonoidHom.ker := fun g hg => by
    refine Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun e he => ?_)))
    have e0 := lt_min he r0
    refine le_trans (Subgroup.mem_sInf.1 hg (B e0 (min_lt_of_right_lt r1) (χ ^ N)) ⟨OpenSubgroup.isOpen _,
      (Abelianization.commutator_subset_ker _).trans (Subgroup.ker_le_comap _ _), ?_,
      fun w hw i hi => Subgroup.ker_le_comap _ _ (by simp [h w hw i hi])⟩) (min_le_left e r)
    exact (eventually_pow p ℂ_[p] r1 e0).exists.imp fun k hk g =>
      show ‖((χ ^ N) (g ^ p ^ k) : ℂ_[p]) - 1‖ ≤ _ by rw [map_pow]; exact hk _ (hN g)
  let α : Chars (Cl L.toSubgroup S) ℂ_[p] := ⟨QuotientGroup.lift _ _ ker, continuous_quot_lift _ (χ ^ N).continuous⟩
  have hα : ∀ a, ‖(α a : ℂ_[p]) - 1‖ < (p : ℝ)⁻¹ := (toCl_surjective _ _).forall.2 fun g => (hN g).trans_lt rp
  obtain ⟨ψ, e⟩ := Chars.exists_descend Torus.ofCl_surjective α fun a ha =>
    Subgroup.topologicalClosure_minimal (CommGroup.torsion _) (t := α.toMonoidHom.ker) (fun a ha => by
      obtain ⟨n, n0, e⟩ := IsOfFinOrder.exists_pow_eq_one ha
      exact Units.ext (eq_one_of_pow p n0.ne' (hα a) (by rw [← Units.val_pow_eq_pow_val, ← map_pow, e]; simp)))
      ((isClosed_singleton (x := 1)).preimage α.continuous) ((QuotientGroup.eq_one_iff a).1 ha)
  exact ⟨N, N0, ψ, Torus.ofCl_surjective.forall.2 fun a => by have := hα a; rwa [← e] at this,
    fun g => (DFunLike.congr_fun e (toCl _ S g)).trans (ContinuousMonoidHom.pow_apply χ N g)⟩

namespace Deep

theorem exists_lip (hS : IsLevel L.toSubgroup S) : ∃ (n : ℕ) (ψ : Fin n → L.toSubgroup →ₜ* Multiplicative ℤ_[p]),
    ∀ χ : LimitFieldTwist L, UnrOut S χ → ∃ C : ℝ, ∀ (a : ℕ) g, ‖(χ g : ℂ_[p]) - 1‖ < (2 * p : ℝ)⁻¹ →
      (∀ j, (p : ℤ_[p]) ^ a ∣ (ψ j g).toAdd) → ‖(χ g : ℂ_[p]) - 1‖ ≤ C * (p : ℝ)⁻¹ ^ a := by
  have := Fact.mk hS
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) (G := Torus L.toSubgroup S)
  refine ⟨n, fun j => ⟨.mk' (fun g => .ofAdd ((e (toTorus _ S g)).toAdd j)) (by simp),
    (continuous_apply j).comp (continuous_toAdd.comp ((map_continuous e).comp (map_continuous (toTorus _ S))))⟩, fun χ h => ?_⟩
  obtain ⟨N, N0, ψ, small, hψ⟩ := exists_pow_torus h
  have hN : 0 < ‖(N : ℚ_[p])‖ := by simpa
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  refine ⟨2 / ‖(N : ℚ_[p])‖, fun a g hg d => ?_⟩
  choose y hy using d
  have : toTorus _ S g = e.symm (.ofAdd y) ^ p ^ a := e.injective (Multiplicative.ext (funext fun j => (hy j).trans (by simp)))
  have h1 : ‖(χ g : ℂ_[p]) ^ N - 1‖ ≤ (p : ℝ)⁻¹ ^ a := by
    rw [← Units.val_pow_eq_pow_val, ← hψ, this, map_pow]
    exact (pow_p_pow_le p le_rfl (inv_p_lt p).le (small _).le a).trans
      (mul_le_of_le_one_right (by positivity) ((small _).trans (inv_p_lt p)).le)
  generalize (χ g : ℂ_[p]) = x at hg h1 ⊢
  have h2 := (pow_estimates p N (hg.le.trans (inv_anti₀ p0 (by linarith)))).2
  have h3 := norm_le_insert (x ^ N - 1) (N • (x - 1))
  rw [show ‖N • (x - 1)‖ = ‖(N : ℚ_[p])‖ * ‖x - 1‖ by rw [← norm_smul, Nat.cast_smul_eq_nsmul]] at h3
  rw [← one_div, lt_div_iff₀ (by positivity)] at hg
  rw [div_mul_eq_mul_div, le_div_iff₀ hN]
  nlinarith [mul_le_mul_of_nonneg_left hg.le (mul_nonneg hN.le (norm_nonneg (x - 1)))]

open Metric IsUltrametricDist in
theorem exists_correction {D Γ : Type} [Group D] [CommGroup Γ] (δ : D →* ℂ_[p]) (j : D →* Γ) (h1 : ∀ u, ‖δ u‖ = 1) {ε ρ : ℝ}
    (ε0 : 0 < ε) (h : ∀ u, dist (δ u) 1 < ε → j u = 1 → dist (δ u) 1 ≤ ρ) : ∃ Φ : Set ℂ_[p] → Γ → ℂ_[p],
    ∀ a γ, Φ (ball a ε) γ ∈ ball a ε ∧
      (‖Φ (ball a ε) γ‖ = 1 → ∀ u, dist (Φ (ball (δ u * a) ε) (j u * γ)) (δ u * Φ (ball a ε) γ) ≤ ρ) := by
  let R (s : Set ℂ_[p]) (γ : Γ) (r : ℂ_[p] × Γ) (u : D) := δ u * r.1 ∈ s ∧ j u * r.2 = γ
  have iso (u) (a b : ℂ_[p]) : dist (δ u * a) (δ u * b) = dist a b := by simp [dist_eq_norm, ← mul_sub, h1]
  have sh (a γ r u w) : R (ball (δ u * a) ε) (j u * γ) r (u * w) ↔ R (ball a ε) γ r w := by simp [R, mul_assoc, iso]
  obtain ⟨r, hr, e⟩ : ∃ r : Set ℂ_[p] → Γ → ℂ_[p] × Γ, (∀ a γ, ∃ u, R (ball a ε) γ (r (ball a ε) γ) u) ∧
      ∀ a γ u, r (ball (δ u * a) ε) (j u * γ) = r (ball a ε) γ :=
    ⟨fun s γ => Classical.epsilon fun r => ∃ u, R s γ r u,
      fun a γ => Classical.epsilon_spec (p := fun r => ∃ u, R (ball a ε) γ r u) ⟨(a, γ), 1, by simpa [R]⟩,
      fun a γ u => congr_arg Classical.epsilon (funext fun r => propext
        ((mul_left_surjective u).exists.trans (exists_congr (sh a γ r u))))⟩
  obtain ⟨w, hw⟩ : ∃ w : Set ℂ_[p] → Γ → D, ∀ a γ, R (ball a ε) γ (r (ball a ε) γ) (w (ball a ε) γ) :=
    ⟨fun s γ => Classical.epsilon (R s γ (r s γ)), fun a γ => Classical.epsilon_spec (hr a γ)⟩
  refine ⟨fun s γ => δ (w s γ) * (r s γ).1, fun a γ => ⟨(hw a γ).1, fun n u => ?_⟩⟩
  have A := hw (δ u * a) (j u * γ)
  have B := (sh _ _ _ u _).2 (hw a γ)
  simp only [e, ← mul_assoc, ← map_mul, norm_mul, h1, one_mul] at A n ⊢
  generalize w (ball (δ u * a) ε) (j u * γ) = x, u * w (ball a ε) γ = y, r (ball a ε) γ = z at A B n ⊢
  have k : dist (δ x * z.1) (δ y * z.1) = dist (δ (y⁻¹ * x)) 1 := by
    rw [← iso y _ 1, ← map_mul]; simp [dist_eq_norm, ← sub_mul, n]
  exact k ▸ h _ (k ▸ (ball_eq_of_mem B.1).subset A.1) (by simp [mul_right_cancel (A.2.trans B.2.symm)])

open Metric IsUltrametricDist in
theorem exists_fn {V Γ : Type} [Fintype V] [CommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] {G : Subgroup GQ} {S : Set QPlace}
    {D : V → Type} [∀ v, Group (D v)] (i : ∀ v, D v →* GQ) (hi : ∀ v u, i v u ∈ G) (δ : ∀ v, D v →* ℂ_[p]) (h1 : ∀ v u, ‖δ v u‖ = 1)
    {f : GQ → ℂ_[p]} (hf : IsFn G S f) (n : ∀ g, ‖f g‖ = 1) {F : GQ → Γ} (hF : IsChar G S F) {ε ρ : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    (hε : ∀ v u, ∀ g ∈ G, dist (f (g * i v u)) (δ v u * f g) < ε)
    (h : ∀ u : ∀ v, D v, dist (∏ v, δ v (u v)) 1 < ε → ∏ v, F (i v (u v)) = 1 → dist (∏ v, δ v (u v)) 1 ≤ ρ) :
    ∃ f' : GQ → ℂ_[p], (∀ g, dist (f' g) (f g) < ε) ∧ IsFn G S f' ∧ (∀ g, ‖f' g‖ = 1) ∧
      ∀ v u, ∀ g ∈ G, ‖f' (g * i v u) - δ v u * f' g‖ ≤ ρ := by
  classical
  let P {M : Type} [CommMonoid M] (a : ∀ v, D v →* M) : (∀ v, D v) →* M := ∏ v, (a v).comp (Pi.evalMonoidHom D v)
  have hP {M : Type} [CommMonoid M] (a : ∀ v, D v →* M) (v u) : P a (Pi.mulSingle v u) = a v u := by
    simp [P, Pi.apply_mulSingle (fun v => a v) fun v => (a v).map_one]
  obtain ⟨Φ, hΦ⟩ := exists_correction (ρ := ρ) (P δ) (P fun v => .mk' (fun u => F (i v u)) fun a b => by
    simpa using hF.mul _ (hi v a) _ (hi v b)) (by simp [P, h1]) ε0 (by simpa [P] using h)
  have n' (g) : ‖Φ (ball (f g) ε) (F g)‖ = 1 := by
    have := (mem_ball_iff_norm.1 (hΦ (f g) (F g)).1).trans_le ε1
    rw [← sub_add_cancel (Φ _ _) (f g), norm_add_eq_max_of_norm_ne_norm (by rw [n]; exact this.ne), n, max_eq_right this.le]
  refine ⟨fun g => Φ (ball (f g) ε) (F g), fun g => (hΦ _ _).1, ⟨fun g hg => tendsto_const_nhds.congr' ?_, ?_, ?_⟩, n', fun v u g hg => ?_⟩
  · filter_upwards [(hf.cont g hg).eventually_mem (ball_mem_nhds _ ε0),
      (hF.cont g hg).eventually_mem ((isOpen_discrete {F g}).mem_nhds rfl)] with x a (b : F x = F g)
    rw [ball_eq_of_mem a, b]
  · intro g hg a ha b hb
    simp only [hf.comm g hg a ha b hb, hF.mul, hg, ha, hb, mul_mem, mul_comm (F a)]
  · intro v hv g hg a ha k
    simp only [hf.unr v hv g hg a ha k, hF.mul g hg a ha, hF.unr v hv a ha k, mul_one]
  · have := (hΦ (f g) (F g)).2 (n' g) (Pi.mulSingle v u)
    rwa [hP, hP, ball_eq_of_mem (hε v u g hg), MonoidHom.mk'_apply, mul_comm (F _), ← hF.mul g hg _ (hi v u), dist_eq_norm] at this

end Deep
end ArtinSoluble.L.Multivectors
