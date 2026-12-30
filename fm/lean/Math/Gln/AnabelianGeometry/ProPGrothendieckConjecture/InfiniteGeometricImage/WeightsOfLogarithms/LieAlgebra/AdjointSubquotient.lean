import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Module Matrix ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions (bc IsNaturalTensorDerivation Fam)
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {E ι κ : Type} [Fintype ι]
theorem dual_comp_baseChange_mulVec (A : Matrix κ ι ℚ_[p]) (x : ι → ℂ_[p]) (τ : Dual ℚ_[p] ℂ_[p]) : τ ∘ (bc A *ᵥ x) = A *ᵥ (τ ∘ x) := funext fun i => by simp [mulVec, dotProduct, dual_apply_algebraMap_mul]
omit [Fintype ι] in
theorem gm_ex {x y : ι → ℂ_[p]} (h : ∀ τ : Dual ℚ_[p] ℂ_[p], τ ∘ x = τ ∘ y) : x = y := funext fun i => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun τ => by
  rw [map_sub]; exact sub_eq_zero.2 (congrFun (h τ) i))
theorem baseChange_mul_map_dual (A : Matrix ι ι ℚ_[p]) (X : Matrix ι ι ℂ_[p]) (τ : Dual ℚ_[p] ℂ_[p]) : (bc A * X).map τ = A * X.map τ := Matrix.ext fun i j => by simp [mul_apply, dual_apply_algebraMap_mul]
theorem gm_tr (A : Matrix ι ι ℚ_[p]) (X : Matrix ι ι ℂ_[p]) (τ : Dual ℚ_[p] ℂ_[p]) : (X * bc A).map τ = X.map τ * A := Matrix.ext fun i j => by simp [mul_apply, mul_comm (X _ _), dual_apply_algebraMap_mul, mul_comm (τ _)]
omit [Fintype ι] in
theorem sub_map_dual (X Y : Matrix ι ι ℂ_[p]) (τ : Dual ℚ_[p] ℂ_[p]) : (X - Y).map τ = X.map τ - Y.map τ := Matrix.map_sub _ (map_sub τ) _ _
omit [Fintype ι] in
theorem baseChange_map_dual (A : Matrix ι ι ℚ_[p]) (τ : Dual ℚ_[p] ℂ_[p]) : (bc A).map τ = τ 1 • A := Matrix.ext fun i j => by simpa [mul_comm] using dual_apply_algebraMap_mul τ (A i j) 1
def matrixScalarExtension (U : Submodule ℚ_[p] (Matrix ι ι ℚ_[p])) : Submodule ℂ_[p] (Matrix ι ι ℂ_[p]) where
  carrier := {X | ∀ τ : Dual ℚ_[p] ℂ_[p], X.map τ ∈ U}
  add_mem' a b τ := Matrix.map_add _ (map_add τ) _ _ ▸ add_mem (a τ) (b τ)
  zero_mem' τ := (Matrix.map_zero _ (map_zero τ)).symm ▸ U.zero_mem
  smul_mem' c _ a τ := a (τ ∘ₗ LinearMap.mulLeft ℚ_[p] c)
omit [Fintype ι] in
theorem baseChange_mem_matrixScalarExtension {U : Submodule ℚ_[p] (Matrix ι ι ℚ_[p])} {A} (m : A ∈ U) : bc A ∈ matrixScalarExtension U := fun τ => baseChange_map_dual A τ ▸ U.smul_mem _ m
theorem gm_le {U : Submodule ℚ_[p] (Matrix ι ι ℚ_[p])} {T : Submodule ℂ_[p] (Matrix ι ι ℂ_[p])} (h : ∀ A ∈ U, bc A ∈ T) : matrixScalarExtension U ≤ T := fun X m => by
  classical
  have s : ∀ X : Matrix ι ι ℂ_[p], ∑ z : ι × ι, X z.1 z.2 • single z.1 z.2 (1 : ℂ_[p]) = X := fun X => by simp [Fintype.sum_prod_type, ← matrix_eq_sum_single]
  exact s X ▸ sum_smul_mem_of_forall_dual (F := ℚ_[p]) T _ (fun z : ι × ι => X z.1 z.2) _ fun τ => Set.mem_of_eq_of_mem (s (bc (X.map τ))) (h _ (m τ))
theorem commutator_mem_matrixScalarExtension {U V S : Submodule ℚ_[p] (Matrix ι ι ℚ_[p])} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ S) {X Y} (x : X ∈ matrixScalarExtension U) (y : Y ∈ matrixScalarExtension V) : X * Y - Y * X ∈ matrixScalarExtension S :=
  gm_le (T := (matrixScalarExtension S).comap (LinearMap.mulRight ℂ_[p] Y - LinearMap.mulLeft ℂ_[p] Y)) (fun A a τ => show (bc A * Y - Y * bc A).map τ ∈ S by rw [sub_map_dual, baseChange_mul_map_dual, gm_tr]; exact h _ a _ (y τ)) x
variable [DecidableEq ι] [Group E] [TopologicalSpace E] {χ : E → ℤ_[p]ˣ} {w : ℂ_[p]} {Θ : Fam p E} (nt : IsNaturalTensorDerivation χ w Θ) {r : E →* Matrix ι ι ℚ_[p]} (c : Continuous r)
include nt c
theorem gm_sq (W K : Submodule ℚ_[p] (ι → ℚ_[p])) (sW : ∀ e, ∀ v ∈ W, r e *ᵥ v ∈ W) (sK : ∀ e, ∀ v ∈ K, r e *ᵥ v ∈ K) : ∃ (m : ℕ) (μ : E →* Matrix (Fin m) (Fin m) ℚ_[p]) (Φ : Matrix (Fin m) ι ℚ_[p]), Continuous μ ∧
    (∀ v ∈ W, (∀ e, Φ *ᵥ r e *ᵥ v = μ e *ᵥ Φ *ᵥ v) ∧ (Φ *ᵥ v = 0 ↔ v ∈ K)) ∧ (∀ y, ∃ v ∈ W, Φ *ᵥ v = y) ∧
    ∀ x, (∀ τ : Dual ℚ_[p] ℂ_[p], τ ∘ x ∈ W) → (∀ τ : Dual ℚ_[p] ℂ_[p], τ ∘ (Θ _ r *ᵥ x) ∈ W) ∧ bc Φ *ᵥ Θ _ r *ᵥ x = Θ _ μ *ᵥ bc Φ *ᵥ x := by
  obtain ⟨g, hg⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  replace hg : ∀ v m, g v = ⟨v, m⟩ := fun v m => LinearMap.congr_fun hg ⟨v, m⟩
  let π := LinearMap.toMatrix' (W.subtype ∘ₗ g)
  have p1 : ∀ w, π *ᵥ w ∈ W := fun w => by rw [LinearMap.toMatrix'_mulVec]; exact (g w).2
  have p2 : ∀ w ∈ W, π *ᵥ w = w := fun w m => by rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (hg w m)
  have p3 : π * π = π := ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, p2 _ (p1 _)]
  have p4 : ∀ s, π * (r s * π) = r s * π := fun s => ext_of_mulVec_single fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact p2 _ (sW _ _ (p1 _))
  let ω : E →* Matrix ι ι ℚ_[p] := ⟨⟨fun s => r s * π + (1 - π), by simp⟩, fun s t => by
    simp only [map_mul, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, p3, p4]; abel⟩
  have cω : Continuous ω := (c.mul continuous_const).add continuous_const
  let b := (finBasis ℚ_[p] (W ⧸ K.comap W.subtype)).equivFun
  let φ := b.toLinearMap ∘ₗ (K.comap W.subtype).mkQ
  obtain ⟨σ, hσ⟩ := φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (b.surjective.comp (Submodule.mkQ_surjective _)))
  let Φ := LinearMap.toMatrix' (φ ∘ₗ g)
  let S := LinearMap.toMatrix' (W.subtype ∘ₗ σ)
  have s1 : ∀ y, S *ᵥ y ∈ W := fun w => by rw [LinearMap.toMatrix'_mulVec]; exact (σ w).2
  have s2 : ∀ y, Φ *ᵥ S *ᵥ y = y := fun y => by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]; exact (congrArg φ (hg _ (σ y).2)).trans (LinearMap.congr_fun hσ y)
  have s3 : ∀ v ∈ W, Φ *ᵥ v = 0 ↔ v ∈ K := fun v m => by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, hg v m]; exact b.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)
  have s4 : ∀ v, Φ *ᵥ π *ᵥ v = Φ *ᵥ v := fun v => by simp only [Φ, π, LinearMap.toMatrix'_mulVec]; exact congrArg φ (hg _ (g v).2)
  clear_value Φ S
  have s5 : ∀ v ∈ W, ∀ e, Φ *ᵥ r e *ᵥ v = (Φ * r e * S) *ᵥ Φ *ᵥ v := fun v m e => by
    have k := sub_mem m (s1 (Φ *ᵥ v))
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    exact (s3 _ (sW e _ k)).2 (sK e _ ((s3 _ k).1 (by rw [mulVec_sub, s2, sub_self])))
  let μ : E →* Matrix _ _ ℚ_[p] := ⟨⟨fun e => Φ * r e * S, ext_of_mulVec_single fun i => by rw [map_one, Matrix.mul_one, ← mulVec_mulVec, s2, one_mulVec]⟩, fun s t => ext_of_mulVec_single fun i => by
    have := s5 _ (sW t _ (s1 (Pi.single i 1))) s
    simpa only [map_mul, ← mulVec_mulVec] using this⟩
  have cμ : Continuous μ := (continuous_const.matrix_mul c).matrix_mul continuous_const
  have a1 := (nt.2 ι ι ω r cω c).1 π (.of_forall fun s => by
    show π * (_ + _) = r s * π
    rw [mul_add, p4, mul_sub, p3, mul_one, sub_self, add_zero])
  have a2 := (nt.2 ι _ ω μ cω cμ).1 Φ (.of_forall fun s => ext_of_mulVec_single fun i => by
    show (Φ * (r s * π + (1 - π))) *ᵥ _ = (Φ * r s * S * Φ) *ᵥ _
    rw [← mulVec_mulVec, add_mulVec, sub_mulVec, one_mulVec, mulVec_add, mulVec_sub, s4, sub_self, add_zero, ← mulVec_mulVec, s5 _ (p1 _), s4, mulVec_mulVec])
  refine ⟨_, μ, Φ, cμ, fun v m => ⟨s5 v m, s3 v m⟩, fun y => ⟨_, s1 y, s2 y⟩, fun x m => ?_⟩
  have : Θ _ r *ᵥ x = bc π *ᵥ Θ _ ω *ᵥ x := by rw [mulVec_mulVec, a1, ← mulVec_mulVec, gm_ex fun τ => (dual_comp_baseChange_mulVec π x τ).trans (p2 _ (m τ))]
  rw [this]
  exact ⟨fun τ => dual_comp_baseChange_mulVec π _ τ ▸ p1 _, by rw [mulVec_mulVec x (Θ _ μ), ← a2, ← mulVec_mulVec]; exact gm_ex fun τ => by rw [dual_comp_baseChange_mulVec, dual_comp_baseChange_mulVec, dual_comp_baseChange_mulVec, s4]⟩
theorem gm_ad [ContinuousInv E] (U K : Submodule ℚ_[p] (Matrix ι ι ℚ_[p])) (sU : ∀ e, ∀ Y ∈ U, r e * Y * r e⁻¹ ∈ U) (sK : ∀ e, ∀ Y ∈ K, r e * Y * r e⁻¹ ∈ K) :
    ∃ (m : ℕ) (μ : E →* Matrix (Fin m) (Fin m) ℚ_[p]) (φ : Matrix ι ι ℚ_[p] →ₗ[ℚ_[p]] Fin m → ℚ_[p]) (ψ : Matrix ι ι ℂ_[p] →ₗ[ℂ_[p]] Fin m → ℂ_[p]), Continuous μ ∧
    (∀ Y ∈ U, (∀ e, φ (r e * Y * r e⁻¹) = μ e *ᵥ φ Y) ∧ (φ Y = 0 ↔ Y ∈ K)) ∧ (∀ y, ∃ Y ∈ U, φ Y = y) ∧ (∀ e, (∀ Y ∈ U, r e * Y * r e⁻¹ - Y ∈ K) → μ e = 1) ∧ (∀ y, ∃ X ∈ matrixScalarExtension U, ψ X = y) ∧
    ∀ X ∈ matrixScalarExtension U, Θ _ r * X - X * Θ _ r ∈ matrixScalarExtension U ∧ ψ (Θ _ r * X - X * Θ _ r) = Θ _ μ *ᵥ ψ X ∧ (∀ e, ψ (bc (r e) * X * bc (r e⁻¹)) = bc (μ e) *ᵥ ψ X) ∧ (ψ X = 0 ↔ X ∈ matrixScalarExtension K) := by
  let δ : E →* Matrix ι ι ℚ_[p] := ⟨⟨fun s => (r s⁻¹)ᵀ, by simp⟩, fun s t => by simp⟩
  have cδ : Continuous δ := (c.comp continuous_inv).matrix_transpose
  let R : E →* Matrix (ι × ι) (ι × ι) ℚ_[p] := ⟨⟨fun t => δ t ⊗ₖ r t, by simp⟩, fun s t => by simp only [map_mul, mul_kronecker_mul]⟩
  have cR : Continuous R := continuous_matrix fun i j => (cδ.matrix_elem _ _).mul (c.matrix_elem _ _)
  have rv : ∀ t Y, R t *ᵥ vec Y = vec (r t * Y * r t⁻¹) := fun t Y => kronecker_mulVec_vec _ _ _
  have t0 : Θ Unit 1 = 0 := by
    have := congrFun (congrFun ((nt.2 Unit (Unit × Unit) 1 1 continuous_const continuous_const).1 (of fun _ _ => 1) (.of_forall fun _ => by simp)) ((), ())) ()
    rw [(nt.2 Unit Unit 1 1 continuous_const continuous_const).2 1 fun _ => by simp] at this
    ext ⟨⟩ ⟨⟩; simpa [mul_apply, Fintype.sum_prod_type] using this
  have t1 : ∀ X, Θ _ R *ᵥ vec X = vec (X * (Θ _ δ)ᵀ + Θ _ r * X) := fun X => by
    rw [(nt.2 ι ι δ r cδ c).2 R fun _ => rfl, add_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec]; simp [vec_add]
  have t2 : (Θ _ δ)ᵀ = -Θ _ r := by
    have := (nt.2 Unit _ 1 R continuous_const cR).1 (of fun z _ => vec (1 : Matrix ι ι ℚ_[p]) z) (.of_forall fun e => by
      rw [MonoidHom.one_apply, Matrix.mul_one]
      exact Matrix.ext fun z _ => congrFun (((rv e 1).trans (by rw [mul_one, ← map_mul, mul_inv_cancel, map_one])).symm) z)
    rw [t0, Matrix.mul_zero] at this
    have k := t1 (bc 1)
    rw [show Θ _ R *ᵥ vec (bc 1) = 0 from funext fun z => (congrFun (congrFun this z) ()).symm, eq_comm, vec_eq_zero_iff] at k
    simpa [add_eq_zero_iff_eq_neg] using k
  let u : (ι × ι → ℚ_[p]) →ₗ[ℚ_[p]] Matrix ι ι ℚ_[p] := ⟨⟨fun v => of fun i j => v (j, i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨m, μ, Φ, a, b, d, f⟩ := gm_sq nt cR (U.comap u) (K.comap u) (fun e v m => Set.mem_of_eq_of_mem (rv e (u v)) (sU e _ m)) fun e v m => Set.mem_of_eq_of_mem (rv e (u v)) (sK e _ m)
  let φ : Matrix ι ι ℚ_[p] →ₗ[ℚ_[p]] Fin m → ℚ_[p] := Φ.mulVecLin ∘ₗ ⟨⟨vec, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let ψ : Matrix ι ι ℂ_[p] →ₗ[ℂ_[p]] Fin m → ℂ_[p] := (bc Φ).mulVecLin ∘ₗ ⟨⟨vec, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have k : ∀ X (τ : Dual ℚ_[p] ℂ_[p]), τ ∘ ψ X = φ (X.map τ) := fun X τ => dual_comp_baseChange_mulVec Φ _ τ
  replace b : ∀ Y ∈ U, (∀ e, φ (r e * Y * r e⁻¹) = μ e *ᵥ φ Y) ∧ (φ Y = 0 ↔ Y ∈ K) := fun Y o => ⟨fun e => (congrArg (Φ *ᵥ ·) (rv e Y)).symm.trans ((b (vec Y) o).1 e), (b (vec Y) o).2⟩
  replace d : ∀ y, ∃ Y ∈ U, φ Y = y := fun y => (d y).elim fun v o => ⟨u v, o⟩
  refine ⟨m, μ, φ, ψ, a, b, d, fun e h => ext_of_mulVec_single fun i => ?_, fun y => ?_, fun X o => ?_⟩
  · obtain ⟨Y, o, q⟩ := d (Pi.single i 1)
    rw [one_mulVec, ← q, ← (b Y o).1, ← sub_eq_zero, ← map_sub]
    exact (b _ (sub_mem (sU e Y o) o)).2.2 (h Y o)
  · choose Y o q using fun i => d (Pi.single i 1)
    refine ⟨∑ i, y i • bc (Y i), sum_mem fun i _ => Submodule.smul_mem _ _ (baseChange_mem_matrixScalarExtension (o i)), ?_⟩
    have : ∀ i, ψ (bc (Y i)) = Pi.single i 1 := fun i => gm_ex fun τ => by
      rw [k, baseChange_map_dual, map_smul, q]; ext j; simp [Pi.single_apply, apply_ite τ]
    simp only [map_sum, map_smul, this]
    exact (pi_eq_sum_univ' y).symm
  have := f (vec X) o
  rw [t1, t2, mul_neg, neg_add_eq_sub] at this
  exact ⟨this.1, this.2, fun e => gm_ex fun τ => by rw [k, gm_tr, baseChange_mul_map_dual, dual_comp_baseChange_mulVec, k, (b _ (o τ)).1], fun z τ => (b _ (o τ)).2.1 (by rw [← k, z]; exact funext fun _ => map_zero τ),
    fun z => gm_ex fun τ => by rw [k, (b _ (o τ)).2.2 (z τ)]; exact funext fun _ => (map_zero τ).symm⟩
end ProPGrothendieck.SO.F
