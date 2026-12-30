import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.CocycleExtension.Cocycles

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y)
theorem k_con : Continuous fun z : Z.E × Y.Q => Z.κ z.1 z.2 := (Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff.2 (by
  have := Z.con.1
  simp only [Function.comp_def, fun e q => (Z.inn e q).1]; fun_prop)
theorem k_j (q) : Z.κ (Z.j q) = MulAut.conj q := MulEquiv.ext fun u => Z.con.2.1 (by rw [(Z.inn _ _).1]; simp)
variable {Z}
theorem k_lm {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} (c : Continuous ρ) (k : Z.κ.ker ≤ ρ.ker) {e} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) : ∃ A, Tendsto (fun i : ℕ => ((p : ℚ_[p]) ^ i)⁻¹ • (ρ e ^ p ^ i - 1)) atTop (𝓝 A) ∧
    lm p (bc (ρ e)) = bc A ∧ Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (bc (ρ e) ^ p ^ i - 1)) atTop (𝓝 (bc A)) := by
  let M := SenTheoryCharts.Mx (Fin n) ℚ_[p]
  have : FiniteDimensional ℚ_[p] M := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]))
  obtain ⟨A, hA⟩ : ∃ A : M, laL p (M := M) (ρ e) A := exists_log_of_tendsto_pow_one ((tendsto_iff_ultrafilter _ _ _).2 fun u l => by
    obtain ⟨x, -, a⟩ := isCompact_univ.ultrafilter_le_nhds (u.map fun i => e ^ p ^ i) (by simp)
    have t : Tendsto (fun i => e ^ p ^ i) u (𝓝 x) := a
    have := (c.tendsto x).comp t
    rw [show ρ x = 1 from k (MulEquiv.ext fun y => tendsto_nhds_unique ((((k_con Z).comp (.prodMk_left y)).tendsto x).comp t)
      (((tendsto_aut_pow_apply (fun N o _ => Y.pro ⟨N, o⟩) Y.sf s y).mono_left l).congr fun i => by simp))] at this
    exact this.congr fun i => map_pow ρ e _)
  have t : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (bc (ρ e) ^ p ^ i - 1)) atTop (𝓝 (bc A)) := (((continuous_id.matrix_map (continuous_algebraMap ℚ_[p] ℂ_[p])).tendsto _).comp hA).congr fun i => by
    show (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix (((p : ℚ_[p]) ^ i)⁻¹ • (ρ e ^ p ^ i - 1 : Matrix (Fin n) (Fin n) ℚ_[p])) = _
    rw [map_smul, map_sub, map_one, map_pow, ← algebraMap_smul ℂ_[p], map_inv₀, map_pow, map_natCast]; rfl
  exact ⟨A, hA, t.limUnder_eq, t⟩
theorem k_sub (W : Submodule ℂ_[p] (Y.Q → ℂ_[p])) {O : Subgroup Y.Q} (o : IsOpenCharacteristicSubgroup O) (c : ℕ) (h : ∀ f ∈ W, lgP O c f ∧ (∀ e, f ∘ Z.κ e ∈ W) ∧ ∀ τ : Dual ℚ_[p] ℂ_[p], lgP O c (algebraMap _ ℂ_[p] ∘ τ ∘ f) → algebraMap _ _ ∘ τ ∘ f ∈ W) :
    ∃ (n : ℕ) (ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]) (φ : Fin n → Y.Q → ℚ_[p]), Continuous ρ ∧ Z.κ.ker ≤ ρ.ker ∧ LinearIndependent ℚ_[p] φ ∧ W = LinearMap.range (lgF φ) ∧ ∀ e (x : _ → ℂ_[p]),
      lgF φ (bc (ρ e⁻¹) *ᵥ x) = lgF φ x ∘ Z.κ e ∧ (HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e⁻¹) → lgF φ (lm p (bc (ρ e⁻¹)) *ᵥ x) = lg (Z.κ e) (lgF φ x)) := by
  classical
  obtain ⟨d, -, -, ψ, -, -, li, k⟩ := exists_basis_over_subfield (SurfaceGroupOuterActions.M.mk_dense (fun N o _ => Y.pro ⟨N, o⟩) Y.sf) o.1 ℚ_[p] ℂ_[p] (1 : Z.E →* _) (fun _ => continuous_id) c fun _ _ a => a
  have k' := fun f => (k f).2
  replace k : ∀ f ∈ W, ∃ x, lgF ψ x = f := fun f m => ((k f).1 (h f m).1).imp fun x a => (funext (scalarCombination_apply ψ x)).trans a
  let i : (Y.Q → ℚ_[p]) →ₗ[ℚ_[p]] Y.Q → ℂ_[p] := (Algebra.linearMap ℚ_[p] ℂ_[p]).compLeft _
  let V := (W.restrictScalars ℚ_[p]).comap i
  obtain ⟨τ, hτ⟩ := Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero (α := ℂ_[p]))
  have := FiniteDimensional.span_of_finite ℚ_[p] (Set.finite_range ψ)
  have : Module.Finite ℚ_[p] V := .of_injective (Submodule.inclusion (p' := Submodule.span ℚ_[p] (Set.range ψ)) fun f m => by
    obtain ⟨x, a⟩ := k _ m
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => τ (x j), funext fun q => ?_⟩
    have := congrArg τ ((congrFun a q).trans (mul_one (algebraMap ℚ_[p] ℂ_[p] (f q))).symm)
    simpa [scalarCombination_apply, mul_comm (x _), dual_apply_algebraMap_mul, mul_comm (τ _), hτ, -mul_one] using this.trans ((dual_apply_algebraMap_mul ..).trans (by rw [hτ, mul_one]))) (Submodule.inclusion_injective _)
  let b := finBasis ℚ_[p] V
  have sr : ∀ (f : V) q, f.1 q = ∑ u, b.repr f u * (b u).1 q := fun f q => (congrFun (congrArg Subtype.val (b.sum_repr f)) q).symm.trans (by rw [Submodule.coe_sum, Finset.sum_apply]; rfl)
  let r : Z.E →* End ℚ_[p] V := ⟨⟨fun e => (LinearMap.funLeft _ _ (Z.κ e⁻¹)).restrict fun f m => (h _ m).2.1 e⁻¹, by ext; simp [LinearMap.funLeft_apply]⟩, fun _ _ => by ext; simp [LinearMap.funLeft_apply]⟩
  let ρ := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp r
  have cρ : Continuous ρ := continuous_matrix fun u v => (continuous_dual_apply_of_pointwise V (r · (b v)) (fun y => ((algebraMap_isometry ℚ_[p] ℂ_[p]).isEmbedding.continuous_iff.2 (h _ (b v).2).1.1).comp
    ((k_con Z).comp (continuous_inv.prodMk continuous_const))) (b.coord u)).congr fun e => (LinearMap.toMatrixAlgEquiv_apply b (r e) u v).symm
  have kρ : Z.κ.ker ≤ ρ.ker := fun e m => (congrArg (LinearMap.toMatrixAlgEquiv b) (show r e = 1 from LinearMap.ext fun f => Subtype.ext (congrArg (f.1 ∘ ·) (congrArg _ (Z.κ.ker.inv_mem m))))).trans (map_one _)
  have ac : ∀ e (x : _ → ℂ_[p]), lgF (b · |>.1) (bc (ρ e⁻¹) *ᵥ x) = lgF (b · |>.1) x ∘ Z.κ e := fun e x => funext fun q => by
    have : ∀ v, (b v).1 (Z.κ e q) = ∑ u, ρ e⁻¹ u v * (b u).1 q := fun v => by
      rw [← inv_inv e, inv_inv e⁻¹]
      exact (sr (r e⁻¹ (b v)) q).trans (Finset.sum_congr rfl fun u _ => congrArg (· * _) (LinearMap.toMatrixAlgEquiv_apply b (r e⁻¹) u v).symm)
    simp only [Function.comp, scalarCombination_apply, mulVec, dotProduct, map_apply, this, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨_, ρ, (b · |>.1), cρ, kρ, b.linearIndependent.map' V.subtype V.ker_subtype, le_antisymm (fun f m => ?_) ?_, fun e x => ⟨ac e x, fun s => funext fun y => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := k f m
    refine Set.mem_of_eq_of_mem (Fintype.linearCombination_apply ..) (sum_smul_mem_of_forall_dual (F := ℚ_[p]) _ _ x _ fun π => ?_)
    have a : ∀ q, algebraMap _ ℂ_[p] (π (lgF ψ x q)) = ∑ u, algebraMap _ _ (π (x u)) * algebraMap _ _ (ψ u q) := fun q => by simp [scalarCombination_apply, mul_comm (x _), dual_apply_algebraMap_mul, mul_comm (algebraMap _ ℂ_[p] (π _))]
    have w := (h _ m).2.2 π (k' _ ⟨_, funext fun q => (a q).symm⟩)
    refine ⟨fun u => algebraMap _ _ (b.repr ⟨π ∘ lgF ψ x, w⟩ u), funext fun q => ?_⟩
    rw [scalarCombination_apply, Finset.sum_apply]
    exact Eq.trans (by simp only [map_sum, map_mul]) ((congrArg (algebraMap ℚ_[p] ℂ_[p]) (sr ⟨_, w⟩ q)).symm.trans (a q))
  · rintro _ ⟨x, rfl⟩
    exact Set.mem_of_eq_of_mem (Fintype.linearCombination_apply ..) (W.sum_mem fun u _ => W.smul_mem _ (b u).2)
  obtain ⟨A, -, a, t⟩ := k_lm cρ kρ s
  refine (Tendsto.limUnder_eq (((LinearMap.continuous_of_finiteDimensional (LinearMap.proj y ∘ₗ lgF (b · |>.1) ∘ₗ (mulVecBilin ℂ_[p] ℂ_[p]).flip x)).tendsto _).comp (a ▸ t) |>.congr fun n => ?_)).symm
  show lgF (b · |>.1) ((((p : ℂ_[p]) ^ n)⁻¹ • (bc (ρ e⁻¹) ^ p ^ n - 1)) *ᵥ x) y = _
  rw [smul_mulVec, map_smul, sub_mulVec, one_mulVec, map_sub, show bc (ρ e⁻¹) ^ p ^ n = bc (ρ (e ^ p ^ n)⁻¹) by rw [← inv_pow, map_pow]; exact (map_pow (algebraMap ℚ_[p] ℂ_[p]).mapMatrix _ _).symm, ac, map_pow]
  rfl
theorem k_ho {O : Subgroup Y.Q} (o : IsOpenCharacteristicSubgroup O) : ∃ (n : ℕ) (ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]) (φ : Fin n → Y.Q → ℚ_[p]), IsVirtuallyOuterModule ρ ∧ LinearIndependent ℚ_[p] φ ∧ (∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l ↔ ∃ x, lgF φ x = l) ∧ ∀ e (x : _ → ℂ_[p]),
      lgF φ (bc (ρ e⁻¹) *ᵥ x) = lgF φ x ∘ Z.κ e ∧ (HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e⁻¹) → lgF φ (lm p (bc (ρ e⁻¹)) *ᵥ x) = lg (Z.κ e) (lgF φ x)) := by
  have c : ∀ e, Continuous (Z.κ e) := fun e => (k_con Z).comp (.prodMk_right e)
  obtain ⟨n, ρ, φ, a, b, l, w, d⟩ := k_sub (Z := Z) ⟨⟨⟨{l | IsZeroExtendedHom O l}, fun a b => ⟨a.1.add b.1, fun x m => by simp [a.2.1 x m, b.2.1 x m], fun x m y n => by simp [a.2.2 x m y n, b.2.2 x m y n, add_add_add_comm]⟩⟩, continuous_const, by simp, by simp⟩,
    fun t _ a => ⟨a.1.const_smul t, fun x m => by simp [a.2.1 x m], fun x m y n => by simp [a.2.2 x m y n, mul_add]⟩⟩ o 2 fun f m => ⟨matrixLog_ho m, fun e => ⟨m.1.comp (c e), fun x n => m.2.1 _ fun u => n (by simpa using o.2 _ (c e⁻¹) _ u),
      fun x u y v => (congrArg f (map_mul _ x y)).trans (m.2.2 _ (o.2 _ (c e) x u) _ (o.2 _ (c e) y v))⟩, fun τ u => ⟨u.1, fun x n => by simp [m.2.1 x n], fun x u y v => by simp [m.2.2 x u y v]⟩⟩
  have w : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l ↔ ∃ x, lgF φ x = l := fun l => SetLike.ext_iff.1 w l
  refine ⟨n, ρ, φ, ⟨a, b, (o.1.eventually_mem O.one_mem).mono fun q m => map_injective (algebraMap ℚ_[p] ℂ_[p]).injective (toLin'.injective (LinearMap.ext fun x => sub_eq_zero.1 (eq_zero_of_scalarCombination_eq_zero φ l ?_)))⟩, l, w, d⟩
  have := (d (Z.j q)⁻¹ x).1
  have h := (w _).2 ⟨x, rfl⟩
  rw [inv_inv, ← map_inv, k_j] at this
  rw [map_sub, toLin'_apply, toLin'_apply, this]
  simp only [Matrix.map_one _ (map_zero (algebraMap ℚ_[p] ℂ_[p])) (map_one _), one_mulVec]
  refine funext fun y => sub_eq_zero.2 (show lgF φ x (q⁻¹ * y * q⁻¹⁻¹) = _ from ?_)
  rw [inv_inv]
  by_cases u : y ∈ O
  · exact add_left_cancel (a := lgF φ x q) (by rw [← h.2.2 q m _ (mul_mem (mul_mem (inv_mem m) u) m), ← mul_assoc, mul_inv_cancel_left, h.2.2 y u q m, add_comm])
  · rw [h.2.1 y u, h.2.1 _ (by rwa [O.mul_mem_cancel_right m, O.mul_mem_cancel_left (inv_mem m)])]
end ProPGrothendieck.SO.F
