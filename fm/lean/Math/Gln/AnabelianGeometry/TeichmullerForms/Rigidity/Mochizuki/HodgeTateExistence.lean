import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.CompletedAlgebraicClosure
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Towers

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Filter Topology Submodule

namespace Cover
variable {p : ℕ} [hp : Fact p.Prime] {k C F E Ω A B : Type} {P : ProfiniteGrp.{0}} [NormedField k] [IsAlgClosed k]
  [CharZero k] [NontriviallyNormedField C] [NormedAlgebra k C] [NormedAlgebra ℚ_[p] C] [Field F] [Algebra k F]
  [IsFunctionField k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [MulSemiringAction P E]
  [NormedCommRing B] [NormedAlgebra C B] [Algebra k B] [MulSemiringAction P B] (X : Cover p k F E P)

variable (C B) in
structure Theory extends Tower C P B where
  j : E →ₐ[k] B
  j_smul (γ : P) (y : E) : j (γ • y) = γ • j y
  linearIndependent {ι : Type} {x : ι → E} : LinearIndependent k x → LinearIndependent C (j ∘ x)
  mem_span {M : OpenNormalSubgroup P} {β} {w : B} : HasRatio α₀ M.toSubgroup β w → w ∈ span C (Set.range j)
  surjective (M : OpenNormalSubgroup P) : ∀ y ∈ X.forms M, ∃ β, HasRatio α₀ M.toSubgroup β (j y)
  kernel_le {M : OpenNormalSubgroup P} {β} : HasRatio α₀ M.toSubgroup β (0 : B) → ∃ b ∈ span C
    {b | IsCharacter M.toSubgroup b ∧ ∃ s : Finset E, ∀ (σ : k ≃+* k) α, Lifts σ α s → IsInvariant p M σ α b},
      ∀ γ ∈ M, b γ = β γ
  le_kernel {M : OpenNormalSubgroup P} {β} : IsCharacter M.toSubgroup β → (∀ s : Finset E, ∃ s' : Finset k,
    ∀ σ : k ≃+* k, (∀ c ∈ s', σ c = c) → ∃ α, Lifts σ α s ∧ IsInvariant p M σ α β) → HasRatio α₀ M.toSubgroup β (0 : B)

variable [IsGalois F E] [Field Ω] [Algebra E Ω] [Algebra F Ω] [IsScalarTower F E Ω] [NormedCommRing A]
  [NormedAlgebra C A] [Algebra Ω A] [MulSemiringAction Gal(Ω/F) A]

variable (C Ω A B) in
structure InvariantPart where
  i : B →ₐ[C] A
  j : E →ₐ[k] B
  norm_i (x : B) : ‖i x‖ = ‖x‖
  i_smul (γ : Gal(Ω/F)) (x : B) : i (X.proj Ω γ • x) = γ • i x
  i_j (y : E) : i (j y) = embed Ω A y
  exists_eq (x : A) : (∀ γ, X.proj Ω γ = 1 → γ • x = x) → ∃ y, i y = x

variable [IsGalois F Ω] [SMulDistribClass Gal(Ω/F) Ω A] [IsUltrametricDist k] [CompleteSpace C] [Algebra k Ω]
  [IsScalarTower k F Ω] [IsAlgClosed Ω] [CompleteSpace A] [IsUltrametricDist A] [NormOneClass A] [Algebra k A]
  [IsScalarTower k C A] [IsScalarTower k Ω A] [IsIsometricSMul Gal(Ω/F) A] [SMulCommClass Gal(Ω/F) C A]

variable (C Ω A) in
theorem exists_invariantPart : ∃ (B : Type) (_ : NormedCommRing B) (_ : NormedAlgebra C B) (_ : Algebra k B)
    (_ : MulSemiringAction P B), CompleteSpace B ∧ IsUltrametricDist B ∧ NormOneClass B ∧ IsScalarTower k C B ∧
      IsIsometricSMul P B ∧ SMulCommClass P C B ∧ Nonempty (X.InvariantPart C Ω A B) := by
  have := IsScalarTower.to₁₃₄ k F E Ω
  obtain ⟨B, mem⟩ : ∃ B : Subalgebra C A, ∀ x, x ∈ B ↔ ∀ γ, X.proj Ω γ = 1 → γ • x = x :=
    ⟨FixedPoints.subalgebra C A (X.proj Ω).ker, fun _ => Subtype.forall⟩
  choose s hs using X.proj_surjective Ω
  have key {γ δ} (h : X.proj Ω γ = X.proj Ω δ) (x : B) : γ • x.1 = δ • x.1 := by
    rw [← inv_smul_eq_iff, ← mul_smul, (mem x).1 x.2 _ (by simp [h])]
  have closed : IsClosed (B : Set A) := by
    convert isClosed_biInter (s := {γ | X.proj Ω γ = 1}) fun γ _ => isClosed_eq (continuous_const_smul (T := A) γ) continuous_id
    ext
    simp [mem]
  let act : MulSemiringAction P B :=
    { smul g x := ⟨s g • x.1, (mem _).2 fun γ hγ => (smul_smul ..).trans (key (by simp [hγ]) x)⟩
      one_smul x := Subtype.ext ((mem x).1 x.2 _ (hs 1))
      mul_smul a b x := Subtype.ext ((key (by simp [hs]) x).trans (mul_smul (s a) (s b) x.1))
      smul_zero g := Subtype.ext (smul_zero (s g))
      smul_one g := Subtype.ext (smul_one (s g))
      smul_add g x y := Subtype.ext (smul_add (s g) x.1 y.1)
      smul_mul g x y := Subtype.ext (smul_mul' (s g) x.1 y.1) }
  exact ⟨B, inferInstance, inferInstance, inferInstance, act, closed.completeSpace_coe, inferInstance,
    ⟨norm_one (α := A)⟩,
    inferInstance, ⟨fun g x y => isometry_smul A (s g) x.1 y.1⟩, ⟨fun g c x => Subtype.ext (smul_comm (s g) c x.1)⟩,
    ⟨B.val, ((IsScalarTower.toAlgHom k Ω A).comp (IsScalarTower.toAlgHom k E Ω)).codRestrict (B.restrictScalars k)
      fun y => (mem _).2 fun γ hγ => (conj_algebraMap γ (algebraMap E Ω y)).trans (by rw [← X.proj_smul, hγ, one_smul]; rfl),
      fun _ => rfl, fun γ x => key (hs _) x, fun _ => rfl, fun x hx => ⟨⟨x, (mem x).2 hx⟩, rfl⟩⟩⟩

namespace InvariantPart
variable {X} (D : X.InvariantPart C Ω A B) {M : OpenNormalSubgroup P} {α β : P → C}

theorem isometry : Isometry D.i := AddMonoidHomClass.isometry_of_norm _ D.norm_i

theorem j_smul (g : P) (y : E) : D.j (g • y) = g • D.j y := by
  obtain ⟨γ, rfl⟩ := X.proj_surjective Ω g
  exact D.isometry.injective (by simp only [D.i_smul, D.i_j, embed, RingHom.comp_apply, proj_smul, conj_algebraMap])

theorem exists_coboundary {c : P → B} (hc : c 1 = 0) {x : A} (hx : ∀ γ, X.proj Ω γ ∈ M → γ • x - x = D.i (c (X.proj Ω γ))) :
    ∃ y, D.i y = x ∧ ∀ γ ∈ M, γ • y - y = c γ := by
  obtain ⟨y, rfl⟩ := D.exists_eq x fun γ hγ => sub_eq_zero.1 (by rw [hx γ (hγ ▸ M.one_mem), hγ, hc, map_zero])
  exact ⟨y, rfl, (X.proj_surjective Ω).forall.2 fun γ hγ => D.isometry.injective (by rw [map_sub, D.i_smul, hx γ hγ])⟩

theorem hasRatio (hα : IsCharacter ⊤ α) (hβ : IsCharacter M.toSubgroup β) {u : A} {w : B} (hw : ∀ γ ∈ M, γ • w = w)
    (h₁ : X.HasImage Ω (whole P) α u) (h₂ : X.HasImage Ω M β (u * D.i w)) : HasRatio α M.toSubgroup β w := by
  obtain ⟨x, -, hx⟩ := h₁
  obtain ⟨y, -, hy⟩ := h₂
  obtain ⟨z, -, hz⟩ := D.exists_coboundary (M := M) (c := fun γ => β γ • 1 - α γ • w) (x := y - D.i w * x)
    (by simp [hα.map_one, hβ.map_one]) fun γ hγ => by
      simp only [smul_sub, smul_mul', ← D.i_smul, hw _ hγ, map_sub, map_smul, map_one]
      simp only [Algebra.smul_def] at hx hy ⊢
      linear_combination hy γ hγ - D.i w * hx γ trivial
  exact ⟨hβ, hw, z, trivial, hz⟩

variable (hC : DenseRange (algebraMap k C))

def side (t : Ω) (S : Set k) : Subalgebra C B := (completed A hC (regular k t S)).comap D.i

theorem smul_mem_side {t : Ω} [IsParameter k t] (ht : ∀ γ : Gal(Ω/F), γ • t = t) {S : Set k} (g : P) (x : B)
    (hx : x ∈ D.side hC t S) : g • x ∈ D.side hC t S := by
  obtain ⟨γ, rfl⟩ := X.proj_surjective Ω g
  rw [side, Subalgebra.mem_comap, D.i_smul]
  exact smul_mem_completed (ht γ) hx

abbrev U := D.side hC (algebraMap F Ω X.t) (Metric.closedBall 0 1)

abbrev V := D.side hC (algebraMap F Ω X.t)⁻¹ (Metric.ball 0 1)

theorem exists_of_splits {φ : E} (hβ : IsCharacter M.toSubgroup β) (h : X.Splits Ω A hC M φ β) :
    ∃ u ∈ D.U hC, u - D.j φ ∈ D.V hC ∧ ∀ γ ∈ M, γ • u - u = β γ • 1 := by
  obtain ⟨u, hu, hv, h⟩ := h
  obtain ⟨u, rfl, e⟩ := D.exists_coboundary (M := M) (c := (β · • 1)) (x := u) (by simp [hβ.map_one]) (by simpa using h)
  exact ⟨u, hu, by rwa [← D.i_j, ← map_sub] at hv, e⟩

variable [SMulCommClass P C B]

theorem holomorphic {w : B} (hw : w ∈ span C (D.j '' X.forms M)) :
    (∀ γ ∈ M, γ • w = w) ∧ w ∈ D.U hC ∧ D.j (algebraMap F E X.t⁻¹) * w ∈ D.V hC := by
  have := IsScalarTower.to₁₃₄ k F E Ω
  induction hw using span_induction with
  | zero => simp
  | add _ _ _ _ a b => exact ⟨by simp +contextual [a.1, b.1], add_mem a.2.1 b.2.1, mul_add (_ : B) _ _ ▸ add_mem a.2.2 b.2.2⟩
  | smul c _ _ a => exact ⟨by simp +contextual [smul_comm _ c, a.1], Subalgebra.smul_mem _ a.2.1 c,
      by rw [mul_smul_comm]; exact Subalgebra.smul_mem _ a.2.2 c⟩
  | mem _ hw =>
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hw
    replace hy : algebraMap E Ω y ∈ polar k (algebraMap F Ω X.t) := by
      have := (map_mem_polar_iff (IsScalarTower.toAlgHom k E Ω)).2 (X.forms_subset M ⟨y, hy, rfl⟩)
      rwa [IsScalarTower.algebraMap_apply F E Ω]
    simp only [← map_mul, side, Subalgebra.mem_comap, D.i_j]
    refine ⟨fun γ hγ => by rw [← D.j_smul, X.mem_level.1 y.2 γ hγ], ?_, ?_⟩
    all_goals refine algebraMap_mem_completed (regular_antitone (Set.subset_univ _) ?_)
    exacts [hy.1, by simpa [← IsScalarTower.algebraMap_apply] using hy.2]

variable (h : IsCompletion k (algebraMap F Ω X.t) A)
include h

theorem ax : ∃ K > 0, ∀ (M : Subgroup P) (x : B), ∀ δ > 0, (∀ γ ∈ M, ‖γ • x - x‖ ≤ δ) →
    ∃ y, (∀ γ ∈ M, γ • D.j y = D.j y) ∧ ‖x - D.j y‖ ≤ K * δ := by
  obtain ⟨K, hK, ax⟩ := h.ax (G := Gal(Ω/F)) (norm_prime_lt_one p k C) (·.commutes _)
  refine ⟨K, hK, fun M x δ hδ hx => ?_⟩
  obtain ⟨y, hy, near⟩ := ax {γ | X.proj Ω γ ∈ M} (D.i x) δ hδ fun γ hγ => by
    simpa only [← D.i_smul, ← map_sub, D.norm_i] using hx _ hγ
  obtain ⟨y, rfl⟩ := X.exists_eq_of_fixed fun γ hγ => hy γ (by simp [hγ])
  refine ⟨y, (X.proj_surjective Ω).forall.2 fun γ hγ => ?_, by rwa [← D.norm_i, map_sub, D.i_j]⟩
  rw [← D.j_smul, (algebraMap E Ω).injective ((X.proj_smul γ y).trans (hy γ hγ))]

theorem denseRange : DenseRange D.j := by
  obtain ⟨K, -, ax⟩ := D.ax h
  refine Metric.denseRange_iff.2 fun x ε hε => ?_
  obtain ⟨δ, hδ, hlt⟩ := exists_pos_mul_lt hε K
  obtain ⟨y, -, hy⟩ := ax ⊥ x δ hδ (by simpa using hδ.le)
  exact ⟨y, (dist_eq_norm ..).trans_lt (hy.trans_lt hlt)⟩

include D in
theorem continuous_smul [IsIsometricSMul P B] (x : B) : Continuous fun γ : P => γ • x := by
  refine Metric.continuous_iff'.2 fun g ε hε => ?_
  obtain ⟨y, hy⟩ := (D.denseRange h).exists_dist_lt x (half_pos hε)
  obtain ⟨M, hM⟩ := X.exists_mem_level y
  filter_upwards [(M.isOpen.preimage (continuous_const_mul g⁻¹)).mem_nhds (x := g) (by simp)] with γ hγ
  have : γ • D.j y = g • D.j y := by rw [← inv_smul_eq_iff, ← mul_smul, ← D.j_smul, X.mem_level.1 hM _ hγ]
  refine (dist_triangle_right _ _ (γ • D.j y)).trans_lt ?_
  rw [dist_smul, this, dist_smul]
  linarith

theorem isConnectedPair : IsConnectedPair (D.U hC) (D.V hC) := by
  obtain ⟨hU, hV, K, hK, conn⟩ := h.isConnectedPair hC (norm_prime_lt_one p k C)
  exact ⟨hU.preimage D.isometry.continuous, hV.preimage D.isometry.continuous, K, hK, fun u hu v hv => by
    simpa [← D.norm_i] using conn _ hu _ hv⟩

theorem split [CompleteSpace B] (x : B) : ∃ u ∈ D.U hC, u - x ∈ D.V hC := by
  refine mem_sup_iff_sub.1 ((D.denseRange h).induction_on x (D.isConnectedPair hC h).isClosed_sup fun y => ?_)
  obtain ⟨M, hM⟩ := X.exists_mem_level y
  obtain ⟨_, _, _, _, dual, basis⟩ := X.exists_isHodgeTateBasis hC h M
  obtain ⟨c, hc⟩ := basis.splits y hM
  obtain ⟨u, hu, hv, -⟩ := D.exists_of_splits hC (.sum dual.2 c) hc
  exact mem_sup_iff_sub.2 ⟨u, hu, hv⟩

include hC in
theorem tate {u : Bˣ} (hu : ∀ γ : P, γ • u.1 = u) (hα : X.HasImage Ω (whole P) α (D.i u)) (M : OpenNormalSubgroup P) :
    ∃ K > 0, ∀ w x : B, ∀ δ > 0, (∀ γ ∈ M, γ • w = w) → (∀ γ ∈ M, ‖γ • x - x - α γ • w‖ ≤ δ) → ‖w‖ ≤ K * δ := by
  obtain ⟨_, _, _, _, -, basis⟩ := X.exists_isHodgeTateBasis hC h M
  obtain ⟨K, hK, tate⟩ := basis.tate
  obtain ⟨z, -, hz⟩ := hα
  refine ⟨(‖u⁻¹.1‖ + 1) * K, by positivity, fun w x δ hδ hw hx => ?_⟩
  rw [← u.inv_mul_cancel_left w, mul_assoc]
  refine norm_mul_le_of_le (by simp) (D.norm_i _ ▸ tate _ (D.i x - D.i w * z) δ hδ
    (fun γ hγ => by rw [← D.i_smul, smul_mul', hu, hw _ hγ]) fun γ hγ => ?_)
  convert (D.norm_i _).trans_le (hx _ hγ) using 2
  simp only [smul_sub, smul_mul', ← D.i_smul, hw _ hγ, map_sub, map_smul, map_mul]
  simp only [Algebra.smul_def] at hz ⊢
  linear_combination -D.i w * hz γ trivial

theorem exists_basis (M : OpenNormalSubgroup P) : ∃ (n : ℕ) (e : Fin n → P) (β : Fin n → P → C) (w : Fin n → B),
    IsDualBasis M.toSubgroup e β ∧ X.IsHodgeTateBasis Ω hC M β (fun i => D.i (w i)) ∧
      span C (Set.range w) = span C (D.j '' X.forms M) := by
  obtain ⟨n, e, β, w, dual, basis⟩ := X.exists_isHodgeTateBasis hC h M
  have : span C (Set.range w) = (span C (D.j '' X.forms M)).map D.i.toLinearMap := by
    simp [basis.span_eq, map_span, Set.image_image, D.i_j]
  choose v _ hv using fun i => this.le (subset_span ⟨i, rfl⟩)
  obtain rfl := funext hv
  refine ⟨n, e, β, v, dual, basis, map_injective_of_injective (f := D.i.toLinearMap) D.isometry.injective ?_⟩
  rw [← this, map_span, ← Set.range_comp']

include D in
theorem nonempty_theory [IsUltrametricDist C] [CompleteSpace B] [IsUltrametricDist B] [IsIsometricSMul P B]
    (field : IsTateField p (algebraMap k C)) : Nonempty (X.Theory C B) := by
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
    kernel M β hβ := ?_, growth a a' ha ha' := ?_, le_kernel {M β} hβ inv := ?_ }⟩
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

end InvariantPart

theorem exists_theory [IsUltrametricDist C] (field : IsTateField p (algebraMap k C)) :
    ∃ (B : Type) (_ : NormedCommRing B) (_ : NormedAlgebra C B) (_ : Algebra k B) (_ : MulSemiringAction P B),
      IsReduced B ∧ IsUltrametricDist B ∧ NormOneClass B ∧ IsScalarTower k C B ∧ IsIsometricSMul P B ∧
        SMulCommClass P C B ∧ Nonempty (X.Theory C B) := by
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsAlgClosure F (AlgebraicClosure E) := .ofAlgebraic F E _
  obtain ⟨A, _, _, _, _, _, _, _, _, _, h⟩ := exists_completion (algebraMap F (AlgebraicClosure E) X.t) field.1
  obtain ⟨_, _, _, _⟩ := h.exists_action field.1 Gal(AlgebraicClosure E/F) (·.commutes _)
  obtain ⟨B, _, _, _, _, _, h₁, h₂, h₃, h₄, h₅, ⟨D⟩⟩ := X.exists_invariantPart C (AlgebraicClosure E) A
  have := h.isReduced
  exact ⟨B, _, _, _, _, isReduced_of_injective D.i D.isometry.injective, h₁, h₂, h₃, h₄, h₅, D.nonempty_theory h field⟩

end Cover

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
