import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Weights.GeneralElement

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Matrix ProPGrothendieck.SO.F ProPGrothendieck.VirtuallySolubleAction Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
theorem one_le_weight_of_mem_log_charpoly_roots {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2) {E : Type} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] {e : E} {C} (hC : C = (Subgroup.zpowers e).topologicalClosure) (s : C) (ι : PadicAlgCl p →+* ℂ) {Q : ℝ} (q : 1 < Q) :
    ∃ φ : ℂ_[p] →+ ℝ, ∀ n (μ : E →* Matrix (Fin n) (Fin n) ℚ_[p]), Continuous μ → Tendsto (fun k : ℕ => μ s ^ p ^ k) atTop (𝓝 1) → (∀ (l : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] PadicAlgCl p) (α : C →* PadicAlgCl p), l ≠ 0 → Continuous α →
      (∀ (g : C) x, l (μ g *ᵥ x) = α g * l x) → Q ≤ ‖ι (α s)‖ ^ 2) → ∀ z ∈ (lm p (bc (μ s))).charpoly.roots, 1 ≤ φ z := by
  let j := algebraMap (PadicAlgCl p) ℂ_[p]
  let g : (wA p).comap (Units.map j.toMonoidHom) →* Multiplicative ℝ := .mk' (fun a => ofAdd (Real.logb Q (‖ι a.1.1‖ ^ 2))) fun a b => congrArg ofAdd (by
    rw [Subgroup.coe_mul, Units.val_mul, map_mul, norm_mul, mul_pow]; exact Real.logb_mul (by simp) (by simp))
  refine (exists_addMonoidHom_factor_of_ker_le (wL.comp ((Units.map j.toMonoidHom).subgroupComap _)).toAdditiveLeft g.toAdditiveLeft fun a m => (exists_pow_eq_one_of_log_trivial p2 m).elim fun N o => (smul_eq_zero_iff_right o.1).1 (congrArg toAdd ((map_pow g a.toMul N).symm.trans
    ((congrArg g (Subtype.ext (Units.map_injective j.injective ((map_pow ..).trans ((congrArg Subtype.val o.2).trans (map_one _).symm))))).trans (map_one g))))).imp fun φ hφ n μ c t h z m => ?_
  obtain ⟨A, a⟩ := exists_tendsto_baseChange_logarithm t
  obtain ⟨v, v0, α, hv, b⟩ := exists_left_eigenvector_of_log_charpoly_root (L := A) a (hasPrimePowerDerivative.lm a ▸ Polynomial.isRoot_of_mem_roots m)
  let ν := (algebraMap ℚ_[p] (PadicAlgCl p)).mapMatrix.toMonoidHom.comp μ
  have cν : Continuous ν := c.matrix_map (continuous_algebraMap ℚ_[p] (PadicAlgCl p))
  have rt : ((ν s).charpoly.map j).IsRoot α := by
    rw [← charpoly_map]; exact (eval_charpoly ..).trans (exists_vecMul_eq_zero_iff.1 ⟨v, v0, (vecMul_sub ..).trans (sub_eq_zero.2 (Eq.trans (by ext; simp [vecMul_diagonal, mul_comm]) hv.symm))⟩)
  obtain ⟨α, rfl⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot (charpoly_monic _).ne_zero rt
  obtain ⟨w, w0, hw⟩ := exists_vecMul_eq_zero_iff.2 ((eval_charpoly ..).symm.trans (rt.of_map j.injective))
  have cl : ∀ {S : Set E}, IsClosed S → (∀ k : ℕ, e ^ k ∈ S) → ∀ g : C, g.1 ∈ S := fun k o g => closure_minimal (Set.range_subset_iff.2 o) k ((closure_range_zpow_eq_pow e).le (hC.le g.2))
  let V := Module.End.eigenspace (ν s).vecMulLinear α
  have : Nontrivial V := ⟨⟨w, Module.End.mem_eigenspace_iff.2 ((sub_eq_zero.1 ((vecMul_sub ..).symm.trans hw)).symm.trans (by ext; simp [vecMul_diagonal, mul_comm]))⟩, 0, mt (congrArg Subtype.val) w0⟩
  obtain ⟨γ, o⟩ := Module.End.exists_eigenvalue ((ν e).vecMulLinear.restrict (p := V) (q := V) fun x o => Module.End.mem_eigenspace_iff.2 (show x ᵥ* ν e ᵥ* ν s = α • x ᵥ* ν e by
    rw [vecMul_vecMul, ← map_mul, cl (isClosed_eq (continuous_const_mul e) (continuous_mul_const e)) (fun k => Commute.self_pow e k) s, map_mul, ← vecMul_vecMul, ← smul_vecMul]; exact congrArg (· ᵥ* ν e) (Module.End.mem_eigenspace_iff.1 o)))
  obtain ⟨⟨x, x1⟩, o⟩ := o.exists_hasEigenvector
  obtain ⟨i, x0⟩ := Function.ne_iff.1 (fun z => o.2 (Subtype.ext z) : x ≠ 0)
  have ci : Continuous fun g => (x ᵥ* ν g) i / x i := by fun_prop
  have y := cl (isClosed_eq (continuous_const.matrix_vecMul cν) (ci.smul (continuous_const (y := x)))) fun k => show x ᵥ* ν (e ^ k) = ((x ᵥ* ν (e ^ k)) i / x i) • x by
    have : x ᵥ* ν (e ^ k) = γ ^ k • x := by
      induction k with
      | zero => simp
      | succ k t => rw [pow_succ, map_mul, ← vecMul_vecMul, t, smul_vecMul, pow_succ, mul_smul]; exact congrArg (γ ^ k • ·.1) o.apply_eq_smul
    rw [this, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ x0]
  replace y : ∀ g : C, x ᵥ* ν g = ((x ᵥ* ν g) i / x i) • x := y
  have := h (Fintype.linearCombination ℚ_[p] x) ⟨⟨fun g => (x ᵥ* ν g) i / x i, by simpa using x0⟩, fun g g' => by dsimp only; rw [Subgroup.coe_mul, map_mul, ← vecMul_vecMul, y g, smul_vecMul, ← y g, Pi.smul_apply, smul_eq_mul, mul_div_assoc]⟩
    (fun z => x0 (by simpa using LinearMap.congr_fun z (Pi.single i 1))) (ci.comp continuous_subtype_val) fun g u => by
      have k : ∀ u, Fintype.linearCombination ℚ_[p] x u = x ⬝ᵥ (algebraMap ℚ_[p] _ ∘ u) := fun u => by simp [Fintype.linearCombination_apply, dotProduct, Algebra.smul_def, mul_comm]
      rw [k, k, show _ ∘ (μ g *ᵥ u) = ν g *ᵥ _ from funext (RingHom.map_mulVec _ _ u), dotProduct_mulVec, y, smul_dotProduct]; rfl
  rw [MonoidHom.coe_mk, OneHom.coe_mk, show x ᵥ* ν s = α • x from Module.End.mem_eigenspace_iff.1 x1, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ x0] at this
  exact ((Real.le_logb_iff_rpow_le q (by linarith)).2 ((Real.rpow_one Q).trans_le this)).trans_eq ((hφ (.ofMul ⟨.mk0 α fun z => by simp [z] at this; linarith, z, b⟩)).symm.trans (congrArg φ b.lm))
end ProPGrothendieck.SO.A.U
