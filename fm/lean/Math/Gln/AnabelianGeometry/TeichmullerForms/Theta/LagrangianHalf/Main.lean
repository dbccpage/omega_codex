import Gln.AnabelianGeometry.TeichmullerForms.Theta.LagrangianHalf.Distribution
import Gln.AnabelianGeometry.TeichmullerForms.Theta.LagrangianHalf.Period
import Gln.AnabelianGeometry.TeichmullerForms.Theta.LagrangianHalf.Span
import Gln.AnabelianGeometry.TeichmullerForms.Theta.States.Main
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Half
open Filter Siegel Matrix Metric States
open scoped Kronecker Pointwise

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] {ψ : ℚ_[p] → ℂ}
  {ϑ : (n ⊕ n → ℚ_[p]) → ℂ} {τ : Matrix n n ℂ} {u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]}

theorem exists_isometry_eq_act (hu : IsUnit u) :
    ∃ g : (n ⊕ n → ℚ_[p]) ≃ₗᵢ[ℚ_[p]] n ⊕ n → ℚ_[p], act u = g := by
  obtain ⟨u, rfl⟩ := hu
  let f := (PadicInt.Coe.ringHom (p := p)).mapMatrix (m := n ⊕ n)
  have h (w) (y : n ⊕ n → ℚ_[p]) : ‖f w *ᵥ y‖ ≤ ‖y‖ := norm_mulVec_le (fun i j => (w i j).2) y
  exact ⟨.ofBounds (toLin'OfInv (map_mul_eq_one f u.inv_mul) (map_mul_eq_one f u.mul_inv)) (h _) (h _), rfl⟩

theorem exists_half_theta_act (hτ : τ ∈ upperHalfSpace n) (hu : IsUnit u) :
    ∃ g : (Index n → ℚ_[p]) ≃ₗᵢ[ℚ_[p]] Index n → ℚ_[p], ∀ κ y, half (fun z => κ * theta τ (act u z)) y =
      κ ^ 8 * onGraph (1 ⊗ₖ quaternion p) (theta (τ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ))) (g y) := by
  obtain ⟨g, hg⟩ := exists_isometry_eq_act (isUnit_powerMatrix (Fin 4) hu)
  refine ⟨g, fun κ y => ?_⟩
  rw [half_const_mul, half, power_theta_act _ hτ, hg,
    (isTwist_quaternion p n).onGraph_comp g (hg ▸ twist_act_powerMatrix _ _ u)]

theorem commute_kronecker (τ : Matrix n n ℂ) (Q : Matrix (Fin 4) (Fin 4) ℤ) :
    Commute (τ ⊗ₖ 1) (((1 : Matrix n n ℤ) ⊗ₖ Q).map (↑)) := by
  ext i j
  simp [mul_apply, Fintype.sum_prod_type, one_apply, mul_comm]

theorem exists_eq_theta_act (h : IsThetaNull ψ ϑ) :
    ∃ τ ∈ upperHalfSpace n, ∃ u κ, IsUnit u ∧ ϑ = fun y => κ * theta τ (act u y) :=
  let ⟨τ, u, hτ, ⟨_, hu, _⟩, κ, h⟩ := h
  ⟨τ, hτ, u, κ, hu.isUnit, funext h⟩

theorem isHalfFamily_half {C : Set (Matrix n n ℂ)} (hC : IsCompact C) (hH : C ⊆ upperHalfSpace n) (B : ℝ) :
    IsHalfFamily (weilUnit p) {Θ | ∃ τ ∈ C, ∃ (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (κ : ℂ),
      IsUnit u ∧ ‖κ‖ ≤ B ∧ Θ = half fun y => κ * theta τ (act u y)} := by
  have hQ := isTwist_quaternion p n
  have hc := norm_modulus two_ne_zero (norm_two_le p)
  have hcont : Continuous fun τ : Matrix n n ℂ => τ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    continuous_matrix fun i j => (continuous_id.matrix_elem i.1 j.1).mul continuous_const
  have hC' := (hC.image hcont).image
    (continuous_period (modulus (2 : ℚ_[p])) ((1 : Matrix n n ℤ) ⊗ₖ quaternion p))
  refine ⟨_, ?_, hC', B ^ 8 * ‖(modulus (2 : ℚ_[p]) : ℂ) ^ Fintype.card (n × Fin 4)‖, ?_⟩
  · rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    exact period_mem (kronecker_one_mem _ (hH hτ))
  rintro _ ⟨τ, hτ, u, κ, hu, hκ, rfl⟩
  obtain ⟨g, hg⟩ := exists_half_theta_act (hH hτ) hu
  refine ⟨_, ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩, _, κ ^ 8 * _, isHalf_comp (hQ.isHalf_embedding hc) g,
    norm_mul_le_of_le (by rw [norm_pow]; gcongr) le_rfl, fun y => ?_⟩
  rw [hg, hQ.onGraph_theta hc (Series.inv_mem_awayInt rfl) (kronecker_one_mem _ (hH hτ)), mul_assoc]
  rfl

theorem isHalfTheta_half (h : IsThetaNull ψ ϑ) : IsHalfTheta (weilUnit p) (half ϑ) := by
  obtain ⟨τ, hτ, u, κ, hu, rfl⟩ := exists_eq_theta_act h
  obtain ⟨C, hC, -, B, h⟩ := isHalfFamily_half (p := p) isCompact_singleton (Set.singleton_subset_iff.2 hτ) ‖κ‖
  obtain ⟨τ', hτ', ι, κ', hι, -, h⟩ := h _ ⟨τ, rfl, u, κ, hu, le_rfl, rfl⟩
  exact ⟨τ', hC hτ', ι, κ', hι, h⟩

theorem exists_isProductMass_half (h : IsThetaNull ψ ϑ) (ι : Type) [Fintype ι] :
    ∃ μ, IsProductMass (ι := ι) (weilUnit p) (factor p n) (half ϑ) μ := by
  obtain ⟨τ, hτ, u, κ, hu, rfl⟩ := exists_eq_theta_act h
  obtain ⟨g, hg⟩ := exists_half_theta_act hτ hu
  have hQ := isTwist_quaternion p n
  have h4 := kronecker_one_mem (Fin 4) hτ
  obtain ⟨μ, hμ⟩ := (hQ.hasSymmetries h4.1 (commute_kronecker τ _)).exists_isProductMass ι
    (weilUnit_ne_zero p) (norm_weilUnit_lt_one p) (hQ.hasSum_onGraph h4)
  have h0 : (modulus (2 : ℚ_[p]) : ℂ) ^ Fintype.card (n × Fin 4) ≠ 0 := NeZero.ne _
  obtain ⟨μ', h⟩ := hμ.comp (κ ^ 8 * (modulus (2 : ℚ_[p]) : ℂ) ^ Fintype.card (n × Fin 4)) g
  refine ⟨μ', (congrArg (IsProductMass _ _ · μ') (funext fun y => ?_)).mp h⟩
  rw [hg, mul_assoc, mul_inv_cancel_left₀ h0]

theorem isHomogeneous_half (h : IsThetaNull ψ ϑ) : IsHomogeneous (weilUnit p) (factor p n) (half ϑ) :=
  (exists_isProductMass_half h Unit).choose_spec.isHomogeneous (weilUnit_ne_zero p)
    (norm_weilUnit_lt_one p).le (pow_pos (modulus_pos _) _)

theorem power_mul_power_mem (h : IsThetaNull ψ ϑ) {K : Subfield ℂ} (hK : ∀ t, stdChar p t ∈ K)
    {S : Submodule K ℂ} (hS : ∀ y, half ϑ y ∈ S) (y z) : power (Fin 4) ϑ y * power (Fin 4) ϑ z ∈ S := by
  obtain ⟨τ, hτ, u, κ, hu, rfl⟩ := exists_eq_theta_act h
  obtain ⟨g, hg⟩ := exists_half_theta_act hτ hu
  have := (isTwist_quaternion p n).theta_mul_theta_mem (kronecker_one_mem (Fin 4) hτ)
    (commute_kronecker τ _) hK (S := S.comap (.mulLeft K (κ ^ 8)))
    (g.surjective.forall.2 fun y => by rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← hg]; exact hS y)
    (act (powerMatrix _ u) y) (act (powerMatrix _ u) z)
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← congrFun (power_theta_act _ hτ u),
    ← congrFun (power_theta_act _ hτ u)] at this
  convert this using 1
  simp only [power, Fin.prod_univ_four]
  ring

variable {k R M : Type*} [Field k] [CommRing R] [Algebra k R] {θ : (n ⊕ n → ℚ_[p]) → R}

omit [Fintype n] [DecidableEq n] in
theorem range_power (θ : (n ⊕ n → ℚ_[p]) → R) (r : ℕ) : Set.range (power (Fin r) θ) = Set.range θ ^ r := by
  ext a
  rw [Set.mem_pow_iff_prod]
  refine ⟨fun ⟨y, h⟩ => ⟨_, fun l => ⟨_, rfl⟩, h⟩, ?_⟩
  rintro ⟨f, hf, rfl⟩
  choose y hy using hf
  refine ⟨Sum.elim (fun i => y i.2 (.inl i.1)) fun i => y i.2 (.inr i.1),
    Fintype.prod_congr _ _ fun l => (congrArg θ ?_).trans (hy l)⟩
  ext (i | i) <;> rfl

theorem span_half [IsAlgClosed k] (x : R →+* ℂ) (hx : Function.Injective x) (h : IsThetaNull ψ (x ∘ θ)) :
    Submodule.span k (Set.range (half θ)) = Submodule.span k (Set.range θ) ^ 8 := by
  rw [Submodule.span_pow, pow_add _ 4 4, ← range_power]
  refine Submodule.span_eq_span (Set.range_subset_iff.2 fun y =>
    sum_mem fun a _ => Submodule.subset_span (Set.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩)) ?_
  rintro _ ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, rfl⟩
  let : Algebra k ℂ := (x.comp (algebraMap k R)).toAlgebra
  have hK (t) : stdChar p t ∈ (algebraMap k ℂ).fieldRange := by
    obtain ⟨m, hm, h⟩ := (stdChar_isUnramified.isOfFinOrder t).exists_pow_eq_one
    have : IsIntegral k (stdChar p t) := .of_pow hm (h ▸ isIntegral_one)
    exact minpoly.mem_range_of_degree_eq_one k _
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible this))
  let S : Submodule (algebraMap k ℂ).fieldRange ℂ :=
    { (Submodule.span k (Set.range (half θ))).toAddSubmonoid.map x with
      smul_mem' := by
        rintro ⟨_, c, rfl⟩ _ ⟨a, ha, rfl⟩
        exact ⟨c • a, Submodule.smul_mem _ c ha, by rw [Algebra.smul_def, map_mul]; rfl⟩ }
  obtain ⟨a, ha, e⟩ := power_mul_power_mem h hK (S := S)
    (fun y => ⟨_, Submodule.subset_span ⟨y, rfl⟩, map_half x θ y⟩) y z
  obtain rfl : a = power (Fin 4) θ y * power (Fin 4) θ z := hx (by simpa [power] using e)
  exact ha

theorem half_ne_zero (h : IsThetaNull ψ ϑ) (h0 : ϑ ≠ 0) : half ϑ ≠ 0 := by
  refine mt (fun hz => funext fun y => ?_) h0
  have := Submodule.pow_mem_pow _ (Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := ϑ) y)) 8
  rw [← span_half (θ := ϑ) (.id ℂ) (fun _ _ => id) h, hz] at this
  simpa using this

section stretches
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem isDoubleProjection_vecMulVec {l : ι → ℤ} {c : ℤ} (h : c * (l ⬝ᵥ l) = 2) :
    IsDoubleProjection (vecMulVec (c • l) l) :=
  ⟨by rw [transpose_vecMulVec, vecMulVec_smul, smul_vecMulVec],
    by rw [vecMulVec_mul_vecMulVec, dotProduct_smul, smul_eq_mul, h, vecMulVec_smul]⟩

omit [DecidableEq n]

theorem exists_scaleCopy_eq (δ : ℚ_[p]) (i : ι) :
    ∃ E, IsDoubleProjection E ∧ scaleCopy (V := n → ℚ_[p]) δ i = stretch δ E := by
  refine ⟨_, isDoubleProjection_vecMulVec (l := Pi.single i 1) (c := 2) (by simp),
    LinearMap.ext fun x => funext₂ fun l a => ?_⟩
  by_cases h : l = i <;> simp [scaleCopy_apply, stretch_apply, mix_apply, vecMulVec_apply, Pi.single_apply, h]
  ring

theorem exists_mixCopies_eq (δ : ℚ_[p]) {o i : ι} (hi : i ≠ o) :
    ∃ E, IsDoubleProjection E ∧ mixCopies (V := n → ℚ_[p]) δ o i = stretch δ E := by
  refine ⟨_, isDoubleProjection_vecMulVec (l := Pi.single o 1 + Pi.single i 1) (c := 1) (by simp [hi, hi.symm]),
    LinearMap.ext fun x => funext fun l => ?_⟩
  simp only [mixCopies_apply, stretch_apply, Pi.add_apply, Pi.smul_apply, mix_apply, vecMulVec_apply, one_smul,
    mul_smul, ← Finset.smul_sum]
  simp only [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> simp_all

end stretches

theorem IsProductMass.exists_slices [AddCommGroup M] [Module k M] [Algebra k ℂ] {N c : ℕ} {δ : ℚ_[p]}
    {Θ : (n → ℚ_[p]) → ℂ} {μ} (hμ : IsProductMass (ι := Fin N) δ c Θ μ) (hδ : δ ≠ 0) (h1 : ‖δ‖ < 1)
    (hc : c ≠ 0) (o : Fin N) (L : M →ₗ[k] ℂ →ₗ[k] k)
    (hZ : ∀ m (s : Finset _), Nil.IsMixtureSupport p {y | ∑ a ∈ s, L m (tensorPower N Θ (y + a)) ≠ 0})
    (hN : ∀ m Z, IsLimitOfTranslates Z {y | L m (tensorPower N Θ y) ≠ 0} → ∃ v, Pi.single o v ∉ Z)
    (h0 : ∃ m y, L m (tensorPower N Θ y) ≠ 0) :
    ∃ (u : n → ℚ_[p]) (M₀ : Submodule k M), ‖u‖ = 1 ∧ M₀ ≠ ⊤ ∧ ∀ m ∉ M₀, ∀ j : ℕ, ∃ y,
      L m (tensorPower N Θ y) ≠ 0 ∧
        L m (tensorPower N (slice u (δ ^ j) Θ) y) = c ^ (j * N) * L m (tensorPower N Θ y) := by
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨D, hD⟩ : ∃ D : M →ₗ[k] Set _ → k, ∀ m B, D m B = L m (μ B) :=
    ⟨.pi fun B => L.flip (μ B), fun _ _ => rfl⟩
  have hrat (m) (r : ℚ) (z : ℂ) : L m (r * z) = r * L m z := map_ratCast_smul (L m) ℂ k r z
  have hprod (m) (j : ℕ) (z : Fin N → ℂ) :
      L m (∏ i, ((c : ℂ) ^ j)⁻¹ * z i) = ((c : k) ^ (j * N))⁻¹ * L m (∏ i, z i) := by
    simpa [Finset.prod_mul_distrib, pow_mul] using hrat m (c ^ (j * N))⁻¹ (∏ i, z i)
  have hball (m y) : D m (closedBall y 1) = L m (tensorPower N Θ y) := by rw [hD, hμ.unit_ball]; rfl
  have hsym {f : (Fin N → n → ℚ_[p]) →ₗ[ℚ_[p]] _} (hf : ∃ E, IsDoubleProjection E ∧ f = stretch δ E) (m B)
      (_ : IsCompactOpen B) : D m (f ⁻¹' B) = 0 ↔ D m B = 0 := by
    obtain ⟨E, hE, rfl⟩ := hf
    obtain ⟨r, hr, h⟩ := hμ.eigen E hE
    simp [hD, h, hrat, hr]
  have hmix (m B) (hB : IsCompactOpen B) :
      Nil.IsMixtureSupport p {y : Fin N → n → ℚ_[p] | D m (y +ᵥ B) ≠ 0} := by
    obtain ⟨j, s, h⟩ := ((tendsto_norm_pow hδ h1).eventually (eventually_exists_isTiling hB)).exists
    convert (hZ m (s.map ⟨_, smul_right_injective _ (inv_ne_zero (pow_ne_zero j hδ))⟩)).preimage
      ((δ ^ j)⁻¹ • LinearMap.id) 0 using 1
    ext y
    rw [Set.mem_ofPred_eq, hD, (h.vadd y).mass_eq hμ.additive,
      s.sum_coe_sort fun a => μ (closedBall (y + a) ‖δ ^ j‖)]
    simp only [map_sum, hμ.ball, hprod, ← Finset.mul_sum]
    simp [tensorPower, hc]
  obtain ⟨m₀, y₀, h0⟩ := h0
  obtain ⟨u, M₀, hu, hM, h⟩ := exists_degeneration D
    (fun m B C hB hC hd => by simp only [hD, hμ.additive B C hB hC hd, map_add]) hδ h1.ne o
    (fun i => hsym (exists_scaleCopy_eq δ i)) (fun i hi => hsym (exists_mixCopies_eq δ hi)) hmix
    (by simpa only [hball] using hN) ⟨m₀, _, isCompactOpen_closedBall y₀ one_pos, by rwa [hball]⟩
  refine ⟨u, M₀, hu, hM, fun m hm j => ?_⟩
  have ht := (isTiling_digits (pow_ne_zero j hδ) (norm_pow δ j ▸ pow_le_one₀ (norm_nonneg _) h1.le)).subtype
    (P := fun t => ‖u ⬝ᵥ t‖ ≤ ‖δ ^ j‖) fun a b hab ha => by
      have := (norm_dotProduct_le u (a - b)).trans (by rwa [hu, one_mul] : _ ≤ ‖δ ^ j‖)
      rw [dotProduct_sub] at this
      simpa only [sub_zero] using norm_sub_le_of_both this (z := 0) (by rwa [sub_zero])
  simp only [mem_closedBall_zero_iff] at ht
  obtain ⟨y, hy, e⟩ := h m hm _ ht.pos
  rw [hball, hD, hμ.box ht, hprod, eq_inv_mul_iff_mul_eq₀ (by simp [hc])] at e
  exact ⟨y, by rwa [← hball], e.symm⟩

theorem exists_slices [AddCommGroup M] [Module k M] (x : R →+* ℂ) (hx : Function.Injective x)
    (h : IsThetaNull ψ (x ∘ θ)) {N : ℕ} (o : Fin N) (β : M →ₗ[k] R →ₗ[k] k)
    (hZ : ∀ m (s : Finset (Fin N → Index n → ℚ_[p])),
      Nil.IsMixtureSupport p {y | ∑ a ∈ s, β m (tensorPower N (half θ) (y + a)) ≠ 0})
    (hN : ∀ m Z, IsLimitOfTranslates Z {y | β m (tensorPower N (half θ) y) ≠ 0} → ∃ v, Pi.single o v ∉ Z)
    (h0 : ∃ m y, β m (tensorPower N (half θ) y) ≠ 0) :
    ∃ (u : Index n → ℚ_[p]) (M₀ : Submodule k M), ‖u‖ = 1 ∧ M₀ ≠ ⊤ ∧ ∀ m ∉ M₀, ∀ j : ℕ, ∃ y,
      β m (tensorPower N (half θ) y) ≠ 0 ∧ β m (tensorPower N (slice u (weilUnit p ^ j) (half θ)) y) =
        factor p n ^ (j * N) * β m (tensorPower N (half θ) y) := by
  let : Algebra k ℂ := (x.comp (algebraMap k R)).toAlgebra
  obtain ⟨π, hπ⟩ := (AlgHom.mk (R := k) x fun _ => rfl).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hx)
  obtain ⟨L, hL⟩ : ∃ L : M →ₗ[k] ℂ →ₗ[k] k, ∀ m (Θ : (Index n → ℚ_[p]) → R) y,
      β m (tensorPower N Θ y) = L m (tensorPower N (fun z => x (Θ z)) y) :=
    ⟨β.compl₂ π, fun m Θ y => congrArg (β m)
      ((LinearMap.congr_fun hπ (tensorPower N Θ y)).symm.trans
        (congrArg π (map_prod x (fun i => Θ (y i)) .univ)))⟩
  obtain ⟨μ, hμ⟩ := exists_isProductMass_half h (Fin N)
  simp only [hL, map_slice x, map_half x] at hZ hN h0 ⊢
  exact hμ.exists_slices (weilUnit_ne_zero p) (norm_weilUnit_lt_one p) (pow_pos (modulus_pos _) _).ne'
    o L hZ hN h0

end MainClauses.AnabelianReciprocity.Forms.Theta.Half
