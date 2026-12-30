import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.HodgeTateExistence

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent
open Filter Topology Submodule Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism Forms.Rigidity.MochizukiProPIsomorphism.Cover

variable {p : ℕ} [hp : Fact p.Prime] {k C F E Ω A B : Type} {P : ProfiniteGrp.{0}} [NormedField k]
  [NontriviallyNormedField C] [NormedAlgebra k C] [NormedAlgebra ℚ_[p] C]

structure IsExtension (σ : k ≃+* k) (τ : C →ₐ[ℚ_[p]] C) (a : ℤ_[p]) : Prop where
  isometry : Isometry τ
  map_algebraMap (c : k) : τ (algebraMap k C c) = algebraMap k C (σ c)
  map_root (n : ℕ) (ζ : k) : ζ ^ p ^ n = 1 → σ ζ = ζ ^ (a.toZModPow n).val

variable [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [IsFunctionField k F] [Field E] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [MulSemiringAction P E] [NormedCommRing B] [NormedAlgebra C B]
  [Algebra k B] [MulSemiringAction P B] (X : Cover p k F E P)

variable (C B) in
structure EquivariantTheory extends X.Theory C B where
  mem_forms {M : OpenNormalSubgroup P} {β} {w : B} : HasRatio α₀ M.toSubgroup β w → w ∈ span C (j '' X.forms M)
  isUnit_sub (c : C) : IsUnit ((t : B) - c • 1)
  equivariant {M : OpenNormalSubgroup P} {β β' : P → C} {w' : B} {ι : Type} {I : Finset ι} {c : ι → C} {y : ι → E}
    {σ : k ≃+* k} {α : P ≃ₜ* P} {s : Finset E} {τ : C →ₐ[ℚ_[p]] C} {a : ℤ_[p]} :
    HasRatio α₀ M.toSubgroup β (∑ i ∈ I, c i • j (y i)) → HasRatio α₀ M.toSubgroup β' w' → Lifts σ α s →
    algebraMap F E X.t ∈ s ∧ algebraMap F E (X.t / X.r) ∈ s → (∀ i ∈ I, y i ∈ s) → IsExtension σ τ a →
    (∀ γ ∈ M, α γ ∈ M → β' (α γ) = τ (β γ)) → ∑ i ∈ I, τ (c i) • j (y i) = padic C a • w'

variable [IsGalois F E] [Field Ω] [Algebra E Ω] [Algebra F Ω] [IsScalarTower F E Ω] [NormedCommRing A]
  [NormedAlgebra C A] [Algebra Ω A] [MulSemiringAction Gal(Ω/F) A] [IsGalois F Ω] [SMulDistribClass Gal(Ω/F) Ω A]
  [IsUltrametricDist k] [CompleteSpace C] [Algebra k Ω] [IsScalarTower k F Ω] [IsAlgClosed Ω] [CompleteSpace A]
  [IsUltrametricDist A] [NormOneClass A] [Algebra k A] [IsScalarTower k C A] [IsScalarTower k Ω A]
  [IsIsometricSMul Gal(Ω/F) A] [SMulCommClass Gal(Ω/F) C A]

section
variable {X} (D : X.InvariantPart C Ω A B) (h : IsCompletion k (algebraMap F Ω X.t) A)
include h

theorem exists_map_image (hC : DenseRange (algebraMap k C)) {M : OpenNormalSubgroup P} {β β' : P → C} {w w' : A}
    (image : X.HasImage Ω M β w) (image' : X.HasImage Ω M β' w') (fixed : ∀ γ, X.proj Ω γ ∈ M → γ • w = w)
    (fixed' : ∀ γ, X.proj Ω γ ∈ M → γ • w' = w') {σ : k ≃+* k} {α : P ≃ₜ* P} {s : Finset E} {τ : C →ₐ[ℚ_[p]] C}
    {a : ℤ_[p]} (lifts : Lifts σ α s) (hs : algebraMap F E X.t ∈ s) (ext : IsExtension σ τ a)
    (hβ : ∀ γ ∈ M, α γ ∈ M → β' (α γ) = τ (β γ)) : ∃ f : A →+* A, (∀ y ∈ s, f (embed Ω A y) = embed Ω A y) ∧
      (∀ (c : C) x, f (c • x) = τ c • f x) ∧ f w = padic C a • w' := by
  obtain ⟨ε, f, -, const, ht, -, fix, smul, conj⟩ := X.exists_extension hC h lifts hs ext.1 ext.2
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (M.isOpen.inter (M.isOpen.preimage (map_continuous α.symm))) ⟨M.one_mem, by simp⟩
  obtain ⟨_, _, _, _, -, basis⟩ := X.exists_isHodgeTateBasis hC h N
  obtain ⟨K, -, bound⟩ := basis.tate
  obtain ⟨x, -, hx⟩ := image
  obtain ⟨x', -, hx'⟩ := image'
  refine ⟨f, fix, smul, sub_eq_zero.1 <| eq_zero_of_norm_le_mul K fun δ hδ =>
    bound _ (padic C a • (x' - f x)) δ hδ ?_ ?_⟩
  all_goals
    intro γ' hγ'
    obtain ⟨γ, hγ, εconj, fconj⟩ := conj γ'
    have mem : X.proj Ω γ ∈ M := hγ ▸ (hN hγ').2
  · rw [smul_sub, smul_comm, ← fconj, fixed γ mem, fixed' γ' (hN hγ').1]
  have h₁ := congrArg f (hx γ mem)
  have h₂ := hx' γ' (hN hγ').1
  have h₃ := hβ _ (hN hγ').2 (by rw [α.apply_symm_apply]; exact (hN hγ').1)
  have h₄ (b : ℤ_[p]) : τ (padic C b) = padic C b := τ.commutes b
  have h₅ := X.roots.kummer_conj (a := a) ε εconj (IsParameter.ne_zero k _) (γ.commutes _) ht
    fun n ζ hζ => by rw [const, ext.3 n ζ hζ]
  refine (norm_le_zero_iff.2 ?_).trans hδ.le
  simp only [map_sub, fconj, smul, hγ, ← h₃, h₄, h₅, α.apply_symm_apply, map_one, smul_sub, smul_comm γ' (_ : C)] at h₁ h₂ ⊢
  simp only [Algebra.smul_def, map_mul] at h₁ h₂ ⊢
  linear_combination algebraMap C A (padic C a) * (h₂ - h₁)

variable [CompleteSpace B] [IsScalarTower k C B]

theorem isUnit_sub (hC : DenseRange (algebraMap k C)) (c : C) : IsUnit (D.j (algebraMap F E X.t) - c • 1) := by
  have := IsScalarTower.to₁₃₄ k F E Ω
  obtain ⟨a, ha⟩ := hC.exists_dist_lt c one_pos
  have norm : ‖D.j (algebraMap F E X.t - algebraMap k E a)⁻¹‖ ≤ 1 := by
    rw [← D.norm_i, D.i_j, embed, RingHom.comp_apply, h.1]
    refine Real.iSup_le (fun v => ?_) zero_le_one
    rw [map_inv₀, map_sub, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, map_inv₀, v.2.map_sub]
    exact inv_le_one_of_one_le₀ (le_max_left ..)
  have mul := congrArg D.j (mul_inv_cancel₀ (IsParameter.sub_algebraMap_ne_zero (algebraMap F E X.t) a))
  generalize (algebraMap F E X.t - algebraMap k E a)⁻¹ = u at norm mul
  rw [map_mul, map_sub, map_one, D.j.commutes, IsScalarTower.algebraMap_apply k C B] at mul
  refine isUnit_of_mul_isUnit_left (y := D.j u) ?_
  convert isUnit_one_sub_of_norm_lt_one (x := (c - algebraMap k C a) • D.j u)
    (by grw [norm_smul, norm, mul_one, ← dist_eq_norm]; exact ha) using 1
  simp only [Algebra.smul_def, map_sub]
  linear_combination mul

include D in
theorem nonempty_equivariantTheory [SMulCommClass P C B] [IsUltrametricDist C] [IsUltrametricDist B] [IsIsometricSMul P B]
    (field : IsTateField p (algebraMap k C)) : Nonempty (EquivariantTheory C B X) := by
  have := IsScalarTower.to₁₃₄ k F E Ω
  have hC := field.1
  choose n e b w dual basis span_eq using D.exists_basis hC h
  let unit (x : F) (hx : x ≠ 0) : Bˣ := .map ((D.j : E →+* B).comp (algebraMap F E)).toMonoidHom (.mk0 x hx)
  let u := unit _ (div_ne_zero (IsParameter.ne_zero k X.t) X.pencil.ne_zero)
  have hu (γ : P) : γ • u.1 = u := (D.j_smul γ _).symm.trans (congrArg D.j (X.smul_algebraMap γ _))
  have image (M) (c : _ → C) : X.HasImage Ω M (∑ i, c i • b M i) (D.i u * D.i (∑ i, c i • w M i)) := by
    simpa only [map_sum, map_smul, show D.i u = embed Ω A (algebraMap F E (X.t / X.r)) from D.i_j _] using (basis M).hasImage c
  have mem (M) (c : _ → C) := (span_eq M).le ((mem_span_range_iff_exists_fun C).2 ⟨c, rfl⟩)
  have onto {M y} (hy : y ∈ X.forms M) := (mem_span_range_iff_exists_fun C).1 ((span_eq M).ge (subset_span ⟨y, hy, rfl⟩))
  obtain ⟨α, hα, imageα⟩ : ∃ α : P → C, IsCharacter ⊤ α ∧ X.HasImage Ω (whole P) α (D.i u) := by
    obtain ⟨c, hc⟩ := onto (X.one_mem_forms (whole P))
    exact ⟨_, .sum (dual (whole P)).2 c, by simpa only [hc, map_one, mul_one] using image (whole P) c⟩
  have ratio (M) (c : _ → C) := D.hasRatio hα (.sum (dual M).2 c) (D.holomorphic hC (mem M c)).1 imageα (image M c)
  have value {M : OpenNormalSubgroup P} {β : P → C} (hβ : IsCharacter M.toSubgroup β) := (ratio M _).congr ((dual M).eq_sum hβ)
  have tate := D.tate hC h hu imageα
  have unique {M : OpenNormalSubgroup P} {β} {v : B} (hv : HasRatio α M.toSubgroup β v) : ∑ i, β (e M i) • w M i = v :=
    (value hv.1).unique (tate M) hv
  have surjective (M y) (hy : y ∈ X.forms M) : ∃ β, HasRatio α M.toSubgroup β (D.j y) :=
    (onto hy).elim fun c hc => ⟨_, hc ▸ ratio M c⟩
  have kernel {M : OpenNormalSubgroup P} {β} (hβ : HasRatio α M.toSubgroup β (0 : B)) : ∃ β' ∈ span C
      {β | IsCharacter M.toSubgroup β ∧ ∃ φ ∈ X.level M, X.Splits Ω A hC M φ β}, ∀ γ ∈ M, β' γ = β γ :=
    ⟨_, span_mono (by rintro _ ⟨c, hc, rfl⟩; exact ⟨.sum (dual M).2 c, hc⟩) (apply_mem_span_image_of_mem_span
      (Fintype.linearCombination C (b M)) ((basis M).kernel (fun i => β (e M i)) (by simpa using congrArg D.i (unique hβ)))),
      (dual M).eq_sum hβ.1⟩
  obtain ⟨α₁, hα₁⟩ := surjective _ _ (X.t_mem_forms (whole P))
  refine ⟨{
    t := unit _ (IsParameter.ne_zero k X.t), U := D.U hC, V := D.V hC, α₀ := α, α₁, tate, surjective, j := D.j
    continuous_smul := D.continuous_smul h
    smul_mem_U := D.smul_mem_side hC (by simp)
    smul_mem_V := D.smul_mem_side hC (by simp)
    isCharacter := hα
    hasRatio := hα₁
    connected := (D.isConnectedPair hC h).3
    split := D.split hC h
    ax := (D.ax h).imp fun K hK => ⟨hK.1, fun M x δ hδ hx => (hK.2 M x δ hδ hx).imp' D.j fun _ => id⟩
    exists_ratio M β hβ := ⟨_, (D.holomorphic hC (mem M _)).2.1, (D.holomorphic hC (mem M _)).2.2, value hβ⟩
    j_smul := D.j_smul
    mem_span hv := unique hv ▸ span_mono (Set.image_subset_range ..) (mem _ _)
    linearIndependent hx := .of_comp D.i.toLinearMap <| by
      convert h.linearIndependent hC
        (hx.map_injOn (IsScalarTower.toAlgHom k E Ω).toLinearMap (algebraMap E Ω).injective.injOn) using 2
      exact D.i_j _
    kernel_le hβ := (kernel hβ).imp fun _ => .imp_left fun hb =>
      span_mono (by exact fun _ ⟨a, _, _, b⟩ => ⟨a, X.isInvariant_of_splits hC h b⟩) hb
    kernel M β hβ := ?_, growth a a' ha ha' := ?_, le_kernel {M β} hβ inv := ?_
    mem_forms hv := unique hv ▸ mem _ _
    isUnit_sub := isUnit_sub D h hC
    equivariant {M β β' v' ι I c y σ α' s τ a} hv hv' lifts hs hy ext hβ := ?_ }⟩
  · obtain ⟨β', mem, eq⟩ := kernel hβ
    constructor
    all_goals
      refine (IsCoboundary.of_mem_span mem fun β ⟨hβ, φ, hφ, split⟩ => ?_).congr fun γ hγ => by rw [eq γ hγ]
      obtain ⟨u, hu, hv, e⟩ := D.exists_of_splits hC hβ split
    · exact ⟨u, hu, e⟩
    · exact ⟨_, hv, fun γ hγ => by rw [smul_sub, ← D.j_smul, X.mem_level.1 hφ γ hγ, sub_sub_sub_cancel_right, e γ hγ]⟩
  · obtain ⟨e₀, b₀, dual₀⟩ := X.dualBasis (whole P)
    obtain ⟨K, hK, growth⟩ := X.exists_growth Ω (norm_prime_lt_one p k C) dual₀.2
    obtain ⟨S, hS, bound⟩ := ha.exists_bound
    obtain ⟨S', hS', bound'⟩ := ha'.exists_bound
    have pos := hp.out.pos
    refine ⟨(S + S') * (‖embed Ω A (algebraMap F E X.r)‖ + 1) * K, by positivity, fun N => ?_⟩
    obtain ⟨M, hM, m, small, growth⟩ := growth N
    have shrink {a : P → C} (ha : IsCharacter ⊤ a) (bound : ∀ γ, ‖a γ‖ ≤ S + S') {γ} (hγ : γ ∈ M) :
        ‖a γ‖ ≤ (S + S') * (p : ℝ)⁻¹ ^ m := by
      rw [← (dual₀.padic C).eq_sum ha γ trivial, Finset.sum_apply]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ =>
        norm_mul_le_of_le (bound _) ((norm_padic _).trans_le (small γ hγ i))
    refine ⟨M, hM, (S + S') * (p : ℝ)⁻¹ ^ m, by positivity, fun γ hγ => ⟨shrink ha (fun γ => by linarith [bound γ]) hγ,
      shrink ha' (fun γ => by linarith [bound' γ]) hγ⟩, fun β v δ hv hδ => ?_⟩
    have : 0 ≤ δ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hδ 1 M.one_mem)) (by positivity)
    rw [← unique hv]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    grw [norm_smul, hδ _ ((dual M).mem i), ← D.norm_i, (basis M).norm_le growth, norm_prime p k C,
      ← le_add_of_nonneg_right zero_le_one]
    exact le_of_eq (by field_simp)
  · have hv := value hβ
    have zero := X.eq_zero_of_isInvariant h field (β := β) (w := D.i u * D.i (∑ i, β (e M i) • w M i))
      ((image M fun i => β (e M i)).congr fun γ hγ => by
      rw [(dual M).eq_sum hβ _ hγ]) (span_mono (by
        rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
        exact ⟨algebraMap F E (X.t / X.r) * y, by rw [map_mul, ← D.i_j, ← D.i_j]; rfl⟩)
      (apply_mem_span_image_of_mem_span (.mulLeft C (D.i u) ∘ₗ D.i.toLinearMap) (mem M fun i => β (e M i))))
      (fun γ hγ => by rw [smul_mul', ← D.i_smul, ← D.i_smul, hu, hv.2 _ hγ]) inv
    rw [← map_mul, map_eq_zero_iff _ D.isometry.injective, u.mul_right_eq_zero] at zero
    rwa [zero] at hv
  · have im {β} {v : B} (hv : HasRatio α M.toSubgroup β v) : X.HasImage Ω M β (D.i u * D.i v) :=
      unique hv ▸ (image M fun i => β (e M i)).congr fun γ hγ => by rw [(dual M).eq_sum hv.1 _ hγ]
    have fixed {β} {v : B} (hv : HasRatio α M.toSubgroup β v) (γ) (hγ : X.proj Ω γ ∈ M) :
        γ • (D.i u * D.i v) = D.i u * D.i v := by rw [smul_mul', ← D.i_smul, ← D.i_smul, hu, hv.2 _ hγ]
    obtain ⟨f, fix, smul, eq⟩ := exists_map_image h hC (im hv) (im hv') (fixed hv) (fixed hv') lifts hs.1 ext hβ
    simp only [← D.i_j] at fix
    refine u.isUnit.mul_left_cancel (D.isometry.injective ?_)
    rw [map_mul, map_mul, map_smul, mul_smul_comm, ← eq, map_mul, show f (D.i u) = D.i u from fix _ hs.2]
    simp only [map_sum, map_smul, smul]
    exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [fix _ (hy i hi)])

end

theorem exists_equivariantTheory [IsUltrametricDist C] (field : IsTateField p (algebraMap k C)) :
    ∃ (B : Type) (_ : NormedCommRing B) (_ : NormedAlgebra C B) (_ : Algebra k B) (_ : MulSemiringAction P B),
      IsReduced B ∧ IsUltrametricDist B ∧ NormOneClass B ∧ IsScalarTower k C B ∧ IsIsometricSMul P B ∧
        SMulCommClass P C B ∧ Nonempty (EquivariantTheory C B X) := by
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsAlgClosure F (AlgebraicClosure E) := .ofAlgebraic F E _
  obtain ⟨A, _, _, _, _, _, _, _, _, _, h⟩ := exists_completion (algebraMap F (AlgebraicClosure E) X.t) field.1
  obtain ⟨_, _, _, _⟩ := h.exists_action field.1 Gal(AlgebraicClosure E/F) (·.commutes _)
  obtain ⟨B, _, _, _, _, _, h₁, h₂, h₃, h₄, h₅, ⟨D⟩⟩ := X.exists_invariantPart C (AlgebraicClosure E) A
  have := h.isReduced
  exact ⟨B, _, _, _, _, isReduced_of_injective D.i D.isometry.injective, h₁, h₂, h₃, h₄, h₅,
    nonempty_equivariantTheory D h field⟩

end MainClauses.AnabelianReciprocity.ProP.Descent
