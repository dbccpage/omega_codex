import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.Part03
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K}

theorem exists_inverse_of_bijective_mulVec {F : Type} [Field F] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (Q : Matrix ι κ F)
    (h : Function.Bijective Q.mulVec) : ∃ Q' : Matrix κ ι F, Q * Q' = 1 ∧ Q' * Q = 1 := by
  let e := LinearEquiv.ofBijective (Matrix.toLin' Q) h
  refine ⟨LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩ <;> apply Matrix.toLin'.injective <;>
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one] <;> refine LinearMap.ext fun x => ?_
  · exact e.apply_symm_apply x
  · exact e.symm_apply_apply x

variable [IsUltrametricDist K]

theorem ultrametric_norm_sum_le₇ {ι : Type} (s : Finset ι) (f : ι → K) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i

theorem ultrametric_norm_matrix_mul_apply_le {ι κ μ : Type} [Fintype κ] (X : Matrix ι κ K) (Y : Matrix κ μ K) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (i : ι) (j : μ) (hX : ∀ k, ‖X i k‖ ≤ a) (hY : ∀ k, ‖Y k j‖ ≤ b) : ‖(X * Y) i j‖ ≤ a * b := by
  rw [Matrix.mul_apply]
  exact ultrametric_norm_sum_le₇ _ _ (by positivity) fun k => by
    rw [norm_mul]; exact mul_le_mul (hX k) (hY k) (norm_nonneg _) ha

theorem norm_det_le_one₂ {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι K) (h : ∀ i j, ‖U i j‖ ≤ 1) : ‖U.det‖ ≤ 1 := by
  rw [Matrix.det_apply']
  refine ultrametric_norm_sum_le₇ _ _ zero_le_one fun s => ?_
  rw [norm_mul, norm_prod]
  refine mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one K _) (by positivity)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => h _ _)

theorem norm_inv_apply_le_one_of_norm_det_eq_one₂ {ι : Type} [Fintype ι] [DecidableEq ι] (U V : Matrix ι ι K) (e : U * V = 1) (h : ∀ i j, ‖U i j‖ ≤ 1)
    (hd : ‖U.det‖ = 1) (i j : ι) : ‖V i j‖ ≤ 1 := by
  have : U.det • V = U.adjugate := by
    rw [← Matrix.mul_one U.adjugate, ← e, ← Matrix.mul_assoc, Matrix.adjugate_mul]; simp
  have := congrArg norm (congrFun (congrFun this i) j)
  rw [Matrix.smul_apply, norm_smul, hd, one_mul] at this
  rw [this, Matrix.adjugate_apply]
  refine norm_det_le_one₂ _ fun a b => ?_
  rw [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs <;> simp [h]

private def OO (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  (NormedField.valuation (K := K)).valuationSubring

private theorem mem_integers_iff_norm_le_one₃₀ {x : K} : x ∈ OO K ↔ ‖x‖ ≤ 1 := Iff.rfl

private theorem pid {π : K} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n) :
    IsPrincipalIdealRing (OO K) := by
  have hp := norm_pos_iff.2 h0
  have nat : ∀ x : OO K, x ≠ 0 → ∃ n : ℕ, ‖(x : K)‖ = ‖π‖ ^ n := fun x hx => by
    obtain ⟨n, hn⟩ := hd x (by simpa using hx)
    have : 0 ≤ n := (zpow_le_one_iff_right_of_lt_one₀ hp h1).1 (hn ▸ mem_integers_iff_norm_le_one₃₀.1 x.2)
    lift n to ℕ using this
    exact ⟨n, by simpa using hn⟩
  refine ⟨fun I => ?_⟩
  by_cases hI : ∃ n : ℕ, ∃ x ∈ I, ‖(x : K)‖ = ‖π‖ ^ n
  · obtain ⟨x, xI, hx⟩ := Nat.find_spec hI
    refine ⟨x, le_antisymm (fun y hy => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 xI)⟩
    have xp : 0 < ‖(x : K)‖ := by rw [hx]; positivity
    have : ‖(y : K)‖ ≤ ‖(x : K)‖ := by
      by_cases y0 : y = 0
      · simp [y0]
      obtain ⟨n, hn⟩ := nat y y0
      rw [hn, hx]
      exact pow_le_pow_of_le_one hp.le h1.le (Nat.find_min' hI ⟨y, hy, hn⟩)
    refine Submodule.mem_span_singleton.2 ⟨⟨(y : K) / x, mem_integers_iff_norm_le_one₃₀.2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div]; exact div_le_one_of_le₀ this xp.le
    · exact div_mul_cancel₀ _ (norm_pos_iff.1 xp)
  · refine ⟨0, le_antisymm (fun y hy => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 I.zero_mem)⟩
    by_contra h
    obtain ⟨n, hn⟩ := nat y (by rintro rfl; exact h (Submodule.zero_mem _))
    exact hI ⟨n, y, hy, hn⟩

theorem exists_lattice_basis_matrix₂ {π : K} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n)
    {ι : Type} [Fintype ι] (L : (ι → K) → Prop) (z : L 0) (ad : ∀ x y, L x → L y → L (x + y))
    (sm : ∀ (c : K) x, ‖c‖ ≤ 1 → L x → L (c • x)) (bd : ∀ x, L x → ∀ i, ‖x i‖ ≤ 1) :
    ∃ (n : ℕ) (B : Matrix ι (Fin n) K), Function.Injective B.mulVec ∧
      ∀ v, L v ↔ ∃ x : Fin n → K, (∀ i, ‖x i‖ ≤ 1) ∧ B *ᵥ x = v := by
  have := pid h0 h1 hd
  let N : Submodule (OO K) (ι → OO K) :=
    { carrier := {v | L fun i => v i}
      add_mem' := fun {a b} ha hb => ad _ _ ha hb
      zero_mem' := z
      smul_mem' := fun c x hx => sm c _ c.2 hx }
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun (OO K) ι) N
  let f : N →ₗ[OO K] (ι → K) := ((Algebra.linearMap (OO K) K).compLeft ι) ∘ₗ N.subtype
  have hf : Function.Injective f := fun x y h => Subtype.ext (funext fun i => Subtype.ext (congrFun h i))
  have li := (LinearIndependent.iff_fractionRing (OO K) K).1
    (b.linearIndependent.map' f (LinearMap.ker_eq_bot.2 hf))
  let B : Matrix ι (Fin n) K := Matrix.of fun i j => f (b j) i
  have e : ∀ x : Fin n → OO K, B *ᵥ (fun j => x j) = f (∑ j, x j • b j) := fun x => by
    funext i
    rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul]; exact mul_comm (f (b j) i) (x j : K)
  refine ⟨n, B, Matrix.mulVec_injective_iff.2 li, fun v => ⟨fun h => ?_, ?_⟩⟩
  · let w : N := ⟨fun i => ⟨v i, bd v h i⟩, h⟩
    exact ⟨fun j => b.repr w j, fun j => (b.repr w j).2, by rw [e, b.sum_repr]; rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [show B *ᵥ x = _ from e fun j => ⟨x j, hx j⟩]
    exact (∑ j, (⟨x j, hx j⟩ : OO K) • b j).2

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
