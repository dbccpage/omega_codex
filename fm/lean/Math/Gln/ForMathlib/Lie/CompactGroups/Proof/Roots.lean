import Gln.ForMathlib.Lie.CompactGroups.Proof.Basic

open NormedSpace
open scoped Matrix

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "⟪" X ", " Y "⟫" => traceInner X Y

theorem exp_mul_mul_exp_neg_eq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {X : A} {f : ℝ → A}
    (h : ∀ s, HasDerivAt f ⁅X, f s⁆ s) (s : ℝ) : exp (s • X) * f 0 * exp (s • -X) = f s := by
  have d (s : ℝ) : HasDerivAt (fun s : ℝ => exp (s • -X) * f s * exp (s • X)) 0 s :=
    (((hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) s).fun_mul (h s)).fun_mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X s)).congr_deriv (by rw [Ring.lie_def]; noncomm_ring)
  have c := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) s 0
  simp only [zero_smul, exp_zero, one_mul, mul_one] at c
  rw [← c, smul_neg, ← mul_assoc, ← mul_assoc, CharacterRegularity.exp_mul_exp_neg_eq_one, one_mul, mul_assoc,
    CharacterRegularity.exp_mul_exp_neg_eq_one, mul_one]

private theorem half_turn {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {X Y H : A} {ω a : ℝ}
    (hω : ω ≠ 0) (hZ : ⁅X, ⁅X, Y⁆⁆ = -ω ^ 2 • Y) (hH : ⁅X, H⁆ = -a • Y) :
    exp ((Real.pi / ω) • X) * H * exp ((Real.pi / ω) • -X) = H - (2 * a / ω ^ 2) • ⁅X, Y⁆ := by
  have := exp_mul_mul_exp_neg_eq (X := X)
    (f := fun s => H - (a / ω * Real.sin (ω * s)) • Y - (a / ω ^ 2 * (1 - Real.cos (ω * s))) • ⁅X, Y⁆) (fun s => by
      have d := (hasDerivAt_id s).const_mul ω
      refine ((((d.sin.const_mul (a / ω)).smul_const Y).const_sub H).fun_sub
        (((d.cos.const_sub 1).const_mul (a / ω ^ 2)).smul_const ⁅X, Y⁆)).congr_deriv ?_
      simp only [lie_sub, lie_smul, hZ, hH, id]
      match_scalars
      all_goals field_simp
      all_goals ring) (Real.pi / ω)
  simpa [mul_div_cancel₀ _ hω, one_add_one_eq_two, mul_comm _ (2 : ℝ), mul_div_assoc] using this

private theorem iSup_iInf_eigenspace_eq_top {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (symm : ∀ x y, B x y = B y x) (nonneg : ∀ x, 0 ≤ B x x)
    (definite : ∀ x, B x x = 0 → x = 0) {T : ι → Module.End ℝ V} (hT : ∀ i x y, B (T i x) y = B x (T i y))
    (comm : ∀ i j, Commute (T i) (T j)) : ⨆ χ : ι → ℝ, ⨅ i, (T i).eigenspace (χ i) = ⊤ := by
  let c : InnerProductSpace.Core ℝ V :=
    { inner x y := B x y
      conj_inner_symm x y := symm y x
      re_inner_nonneg := nonneg
      add_left := by simp
      smul_left := by simp
      definite := definite }
  let _ := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := .ofCore c.toCore
  exact LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT fun i j _ => comm i j

variable {n : Type*} [Fintype n] [DecidableEq n] {𝔨 : LieSubalgebra ℝ (Matrix n n ℝ)} {𝔱 : Submodule ℝ (Matrix n n ℝ)}
  (skew : ∀ X ∈ 𝔨, Xᵀ = -X) (center : ∀ Z ∈ 𝔨, (∀ X ∈ 𝔨, ⁅X, Z⁆ = 0) → Z = 0)
  (le : ∀ H ∈ 𝔱, H ∈ 𝔨) (abelian : ∀ H ∈ 𝔱, ∀ H' ∈ 𝔱, ⁅H, H'⁆ = 0)

include skew center le abelian

theorem exists_root {H₀ : Matrix n n ℝ} (h₀ : H₀ ∈ 𝔱) (ne : H₀ ≠ 0) : ∃ X ∈ 𝔨, ∃ Y ∈ 𝔨, ⁅H₀, X⁆ ≠ 0 ∧
    ∀ H ∈ 𝔱, ∃ a : ℝ, ⁅H, X⁆ = a • Y ∧ ⁅H, Y⁆ = -a • X := by
  have swap {H H'} (h : H ∈ 𝔱) (h' : H' ∈ 𝔱) (W : Matrix n n ℝ) : ⁅H, ⁅H', W⁆⁆ = ⁅H', ⁅H, W⁆⁆ := by
    rw [leibniz_lie, abelian H h H' h', zero_lie, zero_add]
  obtain ⟨X, hX, hne, eig⟩ : ∃ X ∈ 𝔨, ⁅H₀, X⁆ ≠ 0 ∧ ∀ H ∈ 𝔱, ∃ b : ℝ, ⁅H₀, ⁅H, X⁆⁆ = b • X := by
    by_contra! h
    let ad (H : 𝔱) : Module.End ℝ 𝔨 := LieAlgebra.ad ℝ 𝔨 ⟨H, le H H.2⟩
    have top := iSup_iInf_eigenspace_eq_top (traceInner.compl₁₂ 𝔨.toSubmodule.subtype 𝔨.toSubmodule.subtype)
      (fun _ _ => traceInner_comm ..) (fun _ => traceInner_self_nonneg _)
      (fun _ h => Subtype.ext (traceInner_self_eq_zero.1 h)) (T := fun H : 𝔱 => ad ⟨H₀, h₀⟩ * ad H)
      (fun H x y => show ⟪⁅H₀, ⁅H.1, x.1⁆⁆, y.1⟫ = ⟪x.1, ⁅H₀, ⁅H.1, y.1⁆⁆⟫ by
        rw [traceInner_lie (skew _ (le _ h₀)), traceInner_lie (skew _ (le _ H.2)), neg_neg, swap H.2 h₀])
      fun H H' => LinearMap.ext fun x => Subtype.ext (show ⁅H₀, ⁅H.1, ⁅H₀, ⁅H'.1, x.1⁆⁆⁆⁆ = ⁅H₀, ⁅H'.1, ⁅H₀, ⁅H.1, x.1⁆⁆⁆⁆ by
        rw [swap H.2 h₀, swap H'.2 h₀, swap H.2 H'.2])
    have ker : (⊤ : Submodule ℝ 𝔨) ≤ LinearMap.ker (ad ⟨H₀, h₀⟩) := top ▸ iSup_le fun χ x hx => by
      by_contra k
      obtain ⟨H, hH, k⟩ := h x x.2 fun e => k (Subtype.ext e)
      exact k _ (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hx ⟨H, hH⟩)))
    exact ne (center _ (le _ h₀) fun Y hY => by
      rw [← lie_skew, show ⁅H₀, Y⁆ = 0 from congrArg Subtype.val (ker (x := ⟨Y, hY⟩) trivial), neg_zero])
  obtain ⟨b₀, hb₀⟩ := eig H₀ h₀
  have neg : 0 < -b₀ := by
    have := traceInner_self_pos hne
    rw [traceInner_lie (skew _ (le _ h₀)), hb₀, map_smul, smul_eq_mul, ← neg_mul] at this
    exact pos_of_mul_pos_left this (traceInner_self_nonneg X)
  obtain ⟨c, hc, rfl⟩ : ∃ c : ℝ, c ≠ 0 ∧ b₀ = -c ^ 2 :=
    ⟨√(-b₀), (Real.sqrt_pos.2 neg).ne', by rw [Real.sq_sqrt neg.le, neg_neg]⟩
  refine ⟨X, hX, c⁻¹ • ⁅H₀, X⁆, 𝔨.smul_mem _ (𝔨.lie_mem (le _ h₀) hX), hne, fun H hH => ?_⟩
  obtain ⟨b, hb⟩ := eig H hH
  refine ⟨-b / c, ?_, ?_⟩
  · have := congrArg (⁅H₀, ·⁆) hb
    simp only [lie_smul] at this
    rw [← swap hH h₀, ← swap hH h₀, hb₀, lie_smul] at this
    refine smul_right_injective _ (neg_ne_zero.2 (pow_ne_zero 2 hc)) (this.trans ?_)
    match_scalars
    field_simp
  · rw [lie_smul, swap hH h₀, hb]
    match_scalars
    field_simp

variable (maximal : ∀ Z ∈ 𝔨, (∀ H ∈ 𝔱, ⁅H, Z⁆ = 0) → Z ∈ 𝔱)

include maximal

theorem exists_reflection {H₀ : Matrix n n ℝ} (h₀ : H₀ ∈ 𝔱) (ne : H₀ ≠ 0) : ∃ Z ∈ 𝔱, ⟪H₀, Z⟫ ≠ 0 ∧
    ∃ w ∈ reachable (𝔨 : Set (Matrix n n ℝ)), ∀ H ∈ 𝔱, w * H * wᵀ = H - (2 * ⟪H, Z⟫ / ⟪Z, Z⟫) • Z := by
  obtain ⟨X, hX, Y, hY, hne, root⟩ := exists_root skew center le abelian h₀ ne
  have mem : ⁅X, Y⁆ ∈ 𝔱 := maximal _ (𝔨.lie_mem hX hY) fun H hH => by
    obtain ⟨a, h₁, h₂⟩ := root H hH
    rw [leibniz_lie, h₁, h₂]; simp
  have val {H : Matrix n n ℝ} {a : ℝ} (h : ⁅H, X⁆ = a • Y) : ⟪H, ⁅X, Y⁆⟫ = a * ⟪Y, Y⟫ := by
    rw [← neg_neg ⟪H, _⟫, ← traceInner_lie (skew X hX), ← lie_skew, h]; simp
  obtain ⟨a₀, h₁, -⟩ := root H₀ h₀
  obtain ⟨ha₀, hY0⟩ := smul_ne_zero_iff.1 (h₁ ▸ hne)
  have posY := traceInner_self_pos hY0
  have nz : ⟪H₀, ⁅X, Y⁆⟫ ≠ 0 := val h₁ ▸ mul_ne_zero ha₀ posY.ne'
  have posZ : 0 < ⟪⁅X, Y⁆, ⁅X, Y⁆⟫ := traceInner_self_pos fun e => nz (by simp [e])
  obtain ⟨b, h₂, -⟩ := root _ mem
  have posb : 0 < b := pos_of_mul_pos_left (val h₂ ▸ posZ) posY.le
  refine ⟨_, mem, nz, exp ((Real.pi / √b) • X), exp_mem (𝔨.smul_mem _ hX), fun H hH => ?_⟩
  obtain ⟨a, h₃, -⟩ := root H hH
  open scoped Matrix.Norms.Operator in
  have := half_turn (X := X) (Y := Y) (H := H) (a := a) (Real.sqrt_pos.2 posb).ne'
    (by rw [← lie_skew, h₂, Real.sq_sqrt posb.le, neg_smul]) (by rw [← lie_skew, h₃, neg_smul])
  rw [transpose_exp (skew _ (𝔨.smul_mem _ hX)), ← smul_neg]
  refine this.trans ?_
  rw [Real.sq_sqrt posb.le, val h₃, val h₂]
  congr 2
  field_simp

theorem exists_conj_ne : ∃ w ∈ reachable (𝔨 : Set (Matrix n n ℝ)), (∀ H ∈ 𝔱, w * H * wᵀ ∈ 𝔱) ∧
    ∀ H ∈ 𝔱, w * H * wᵀ = H → H = 0 := by
  let F (w : Matrix n n ℝ) := 𝔱 ⊓ LinearMap.eqLocus (LinearMap.mulLeftRight ℝ (w, wᵀ)) LinearMap.id
  obtain ⟨_, ⟨w, ⟨hw, keep⟩, rfl⟩, min⟩ := (wellFounded_lt (α := Submodule ℝ (Matrix n n ℝ))).has_min
    (F '' {w | w ∈ reachable (𝔨 : Set (Matrix n n ℝ)) ∧ ∀ H ∈ 𝔱, w * H * wᵀ ∈ 𝔱}) ⟨_, 1, ⟨one_mem _, by simp⟩, rfl⟩
  refine ⟨w, hw, keep, fun H₀ h₀ fix => by_contra fun ne => ?_⟩
  obtain ⟨Z, hZ, nz, s, hs, refl⟩ := exists_reflection skew center le abelian maximal h₀ ne
  have Z0 : Z ≠ 0 := fun e => nz (by simp [e])
  have e (H) (hH : H ∈ 𝔱) : s * w * H * (s * w)ᵀ = w * H * wᵀ - (2 * ⟪w * H * wᵀ, Z⟫ / ⟪Z, Z⟫) • Z := by
    rw [← refl _ (keep H hH), Matrix.transpose_mul]; simp only [mul_assoc]
  refine min _ ⟨s * w, ⟨mul_mem hs hw, fun H hH => e H hH ▸ sub_mem (keep H hH) (𝔱.smul_mem _ hZ)⟩, rfl⟩
    (lt_of_le_of_ne (fun H ⟨hH, h⟩ => ⟨hH, ?_⟩) fun h => ?_)
  · have h : w * H * wᵀ - _ = H := (e H hH).symm.trans h
    have k := congrArg (traceInner H₀) h
    rw [map_sub, map_smul, ← traceInner_conj (reachable_le_orthogonalGroup skew hw) H₀ H, fix, sub_eq_self] at k
    rwa [(mul_eq_zero.1 k).resolve_right nz, zero_smul, sub_zero] at h
  · have : w * H₀ * wᵀ - _ = H₀ := (e H₀ h₀).symm.trans (h.ge ⟨h₀, fix⟩).2
    simp [fix, nz, Z0, traceInner_self_eq_zero] at this

omit le abelian maximal in
theorem exists_exp_eq_commutator {T : Matrix n n ℝ} (hT : T ∈ 𝔨) : ∃ a ∈ reachable (𝔨 : Set (Matrix n n ℝ)),
    ∃ b ∈ reachable (𝔨 : Set (Matrix n n ℝ)), a * b * aᵀ * bᵀ = exp T := by
  obtain ⟨𝔱, ⟨le, mem, abelian⟩, max⟩ := set_has_maximal_iff_noetherian.2 inferInstance
    {𝔱 : Submodule ℝ (Matrix n n ℝ) | (∀ H ∈ 𝔱, H ∈ 𝔨) ∧ T ∈ 𝔱 ∧ ∀ H ∈ 𝔱, ∀ H' ∈ 𝔱, ⁅H, H'⁆ = 0}
    ⟨ℝ ∙ T, by simp +contextual [Submodule.mem_span_singleton, 𝔨.smul_mem _ hT]⟩
  obtain ⟨w, hw, keep, fix⟩ := exists_conj_ne skew center le abelian fun Z hZ h => by
    by_contra k
    have split {H} (hH : H ∈ 𝔱 ⊔ ℝ ∙ Z) : ∃ A ∈ 𝔱, ∃ c : ℝ, A + c • Z = H := by
      simpa [Submodule.mem_sup, Submodule.mem_span_singleton] using hH
    refine max (𝔱 ⊔ ℝ ∙ Z) ⟨fun H hH => ?_, Submodule.mem_sup_left mem, fun H hH H' hH' => ?_⟩
      (left_lt_sup.2 (mt (Submodule.span_singleton_le_iff_mem ..).1 k))
    · obtain ⟨A, hA, c, rfl⟩ := split hH
      exact add_mem (le A hA) (𝔨.smul_mem c hZ)
    · obtain ⟨A, hA, c, rfl⟩ := split hH
      obtain ⟨A', hA', c', rfl⟩ := split hH'
      simp [abelian A hA A' hA', h A hA, ← lie_skew Z A', h A' hA']
  let L := (LinearMap.mulLeftRight ℝ (w, wᵀ) - LinearMap.id).restrict fun H hH => sub_mem (keep H hH) hH
  obtain ⟨⟨S, hS⟩, e⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L).2
    fun H h => Subtype.ext (fix H H.2 (sub_eq_zero.1 (congrArg Subtype.val h)))) ⟨T, mem⟩
  refine ⟨w, hw, exp S, exp_mem (le S hS), ?_⟩
  rw [transpose_exp (skew S (le S hS)), ← exp_conj (reachable_le_orthogonalGroup skew hw),
    ← Matrix.exp_add_of_commute _ _ (Commute.neg_right (sub_eq_zero.1 (abelian _ (keep S hS) S hS))), ← sub_eq_add_neg]
  exact congrArg (fun H : 𝔱 => exp H.1) e

end Science.CompactGroups
