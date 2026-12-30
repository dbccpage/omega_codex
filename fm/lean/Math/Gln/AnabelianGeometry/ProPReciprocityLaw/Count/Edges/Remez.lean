import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Reduction
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Edges.Polynomials
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Edges.Tensors

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Edges
open Filter Matrix Family

variable {l g n r δ : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} {M : Monodromy l Ω n} {κ : ℂ ≃+* ℂ_[l]}

lemma exists_norm_le_coeff {S σ : Type} [Fintype S] {Q : S → MvPolynomial σ ℂ_[l]}
    (hQ : LinearIndependent ℂ_[l] Q) : ∃ C : ℝ, ∀ (a : S → ℂ_[l]) (ε : ℝ),
      (∀ μ, ‖(∑ t, a t • Q t).coeff μ‖ ≤ ε) → ∀ s, ‖a s‖ ≤ C * ε := by
  classical
  let T := Finset.univ.biUnion fun s => (Q s).support
  let F : (S → ℂ_[l]) →ₗ[ℂ_[l]] T → ℂ_[l] :=
    .pi fun μ => MvPolynomial.lcoeff ℂ_[l] μ.val ∘ₗ Fintype.linearCombination ℂ_[l] Q
  obtain ⟨C, -, hC⟩ := F.exists_antilipschitzWith <| LinearMap.ker_eq_bot'.2 fun a ha =>
    funext <| Fintype.linearIndependent_iff.1 hQ a <| MvPolynomial.ext _ _ fun μ => by
      by_cases h : μ ∈ T
      · exact congrFun ha ⟨μ, h⟩
      · have : ∀ s, (Q s).coeff μ = 0 := by simpa [T] using h
        simp [this]
  exact ⟨C, fun a ε h s => (norm_le_pi_norm a s).trans <| (hC.le_mul_norm F.map_zero a).trans <|
    mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h 0))).2 fun μ => h μ) C.2⟩

lemma remez_of_linearIndependent {V : Type} [Finite V] {R : V → Summand Ω r} {i : V → Fin (n + 1)}
    (h : M.IsDenseOn κ R i) : ∃ Θ : ℕ, ∀ (N m : ℕ) (S : Type) [Fintype S]
      (Q : S → MvPolynomial (V × Fin r × Fin r) ℂ_[l]), 0 < m → LinearIndependent ℂ_[l] Q →
      (∀ w : V → ℕ, (∀ v, w v ≤ 1) → ∃ D ≤ N, ∀ s, (Q s).IsWeightedHomogeneous (fun u => w u.1) D) →
      ∃ C : ℝ, ∀ᶠ j in M.filter, ∀ (a : S → ℂ_[l]) (ε : ℝ), (∀ γ ∈ M.powers m j, ‖∑ t, a t *
        MvPolynomial.aeval (fun w => (R w.1).block κ (γ (i w.1)).val w.2.1 w.2.2) (Q t)‖ ≤ ε) →
        ∀ s, ‖a s‖ ≤ C * ((M.scale j : ℝ) ^ (Θ * (N + 1)) * ε) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨Θ, h⟩ := h
  refine ⟨Θ, fun N m S _ Q hm hQ hw => ?_⟩
  choose D hN hD using fun v => hw (fun u => if u = v then 1 else 0) fun u => by split_ifs <;> simp
  obtain ⟨C, hC⟩ := exists_norm_le_coeff hQ
  refine ⟨C, (h N m D hm hN).mono fun j hj a ε ha => hC a _ fun μ => ?_⟩
  obtain ⟨γ, hγ, hle⟩ := hj (∑ t, a t • Q t) (fun μ hμ v => by
    obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hμ)
    rw [← hD v t (MvPolynomial.mem_support_iff.1 (MvPolynomial.support_smul ht)), Finsupp.weight_eq_sum,
      Fintype.sum_prod_type (α₁ := V)]
    simp) μ
  exact hle.trans (mul_le_mul_of_nonneg_left (by simpa using ha γ hγ) (by positivity))

section part
variable (M κ) (R : Summand Ω r)

lemma block_eq (γ : Mat (g + g) ℤ_[l]) :
    R.block κ γ = R.proj.map κ * γ.map (inclusion l) * R.incl.map κ := rfl

lemma eventually_commute : ∀ᶠ j in M.filter, ∀ γ ∈ M.group j, ∀ i,
    Commute (frame γ i) ((R.incl * R.proj).map κ) := by
  obtain ⟨U, hU, z, hz⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).1 R.mem_span
  have : (R.incl * R.proj).map κ = ∑ φ, κ (z φ) • φ.val.map (Int.cast : ℤ → ℂ_[l]) := by
    rw [← hz]
    ext; simp [Matrix.sum_apply]
  filter_upwards [eventually_all.2 fun φ : U => M.commute φ.val (hU φ.2)] with j hj γ hγ i
  rw [this]
  refine .sum_right _ _ _ fun φ _ => .smul_right ?_ _
  rw [← map_inclusion_intCast]
  exact (hj φ γ hγ i).map (inclusion l).mapMatrix

lemma block_mul_block_inv (γ : Tuple l g n) (i i' : Fin (n + 1)) :
    R.block κ (γ i).val * R.block κ (γ i').val⁻¹ =
      R.proj.map κ * (frame γ i * (R.incl * R.proj).map κ * (frame γ i')⁻¹) * R.incl.map κ := by
  rw [inv_frame]
  simp only [block_eq, frame, Matrix.map_mul, Matrix.mul_assoc]

lemma eventually_adjugate_block : ∀ᶠ j in M.filter, ∀ γ ∈ M.group j, ∀ i,
    (R.block κ (γ i).val).adjugate = (R.block κ (γ i).val).det • R.block κ (γ i).val⁻¹ := by
  filter_upwards [eventually_commute M κ R] with j hj γ hγ i
  have hu : IsUnit (frame γ i) := (γ i).isUnit.map (inclusion l).mapMatrix
  have : R.block κ (γ i).val * R.block κ (γ i).val⁻¹ = 1 := by
    rw [block_mul_block_inv, (hj γ hγ i).eq, mul_nonsing_inv_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 hu), ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.mul_assoc,
      R.proj_mul_incl, Matrix.one_mul, R.proj_mul_incl]
    simp
  rw [← Matrix.mul_one (adjugate _), ← this, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul,
    Matrix.one_mul]

lemma exists_norm_det_block_le : ∃ C : ℝ, ∀ γ, ‖(R.block κ γ).det‖ ≤ C := by
  have : CompactSpace (Mat (g + g) ℤ_[l]) :=
    inferInstanceAs (CompactSpace (Fin (g + g) → Fin (g + g) → ℤ_[l]))
  have h : Continuous (R.block κ) := (continuous_const.matrix_mul (continuous_id.matrix_map
    (AddMonoidHomClass.isometry_of_norm (inclusion l) norm_inclusion).continuous)).matrix_mul
    continuous_const
  simpa using isCompact_univ.exists_bound_of_continuousOn h.matrix_det.continuousOn

end part

lemma prod_mem_span {Γ k : Type} [Field k] (P : Fin δ → Matrix (Fin r) (Fin g) k)
    (Q : Fin δ → Matrix (Fin g) (Fin r) k) (X : Γ → Fin δ → Mat g k) (s : Fin δ → Fin r × Fin r) :
    (fun γ => ∏ a, (P a * X γ a * Q a) (s a).1 (s a).2) ∈ Submodule.span k
      (Set.range fun (t : Fin δ → Fin g × Fin g) γ => ∏ a, X γ a (t a).1 (t a).2) := by
  refine (Submodule.mem_span_range_iff_exists_fun k).2
    ⟨fun t => ∏ a, P a (s a).1 (t a).1 * Q a (t a).2 (s a).2, funext fun γ => ?_⟩
  have (a : Fin δ) (x y : Fin r) :
      (P a * X γ a * Q a) x y = ∑ t : Fin g × Fin g, P a x t.1 * Q a t.2 y * X γ a t.1 t.2 := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_right_comm]
  simp only [this, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem card_le_of_hasRank {V : Type} [Finite V] {R : V → Summand Ω r} {i : V → Fin (n + 1)}
    {centre : V → V} (hr : 0 < r) (hR : ∀ v, R (centre v) = R v) (h : M.IsDenseOn κ R i) :
    ∃ Θ : ℕ, ∀ (δ ρ : ℕ) (e : Fin δ → Edge centre) (S : Type) [Fintype S] (s : S → Fin δ → Fin r × Fin r),
      (LinearIndependent ℂ_[l] fun μ => edgePolynomial ℂ_[l] e (s μ)) →
      (HasRank M (Θ * (δ + 1)) ρ fun s γ => pureTensor (fun a => i (centre (e a))) (fun a => i (e a))
        (fun a => ((R (e a)).incl * (R (e a)).proj).map κ) (frame γ) s) → Fintype.card S ≤ ρ := by
  obtain ⟨Θ, h⟩ := remez_of_linearIndependent h
  refine ⟨Θ * r + 1, fun δ ρ e S _ s hs hρ => ?_⟩
  replace hρ : HasRank M ((Θ * r + 1) * (δ + 1)) ρ fun μ γ => ∏ a, ((R (e a)).block κ (γ (i (e a))).val *
      (R (e a)).block κ (γ (i (centre (e a)))).val⁻¹) (s μ a).1 (s μ a).2 :=
    hρ.of_mem_span fun μ => by
      simp only [block_mul_block_inv]
      exact prod_mem_span _ _ _ _
  refine hρ.card_le (A' := Θ * (δ * r + 1)) (by nlinarith) fun m hm μ => ?_
  obtain ⟨C, hC⟩ := h (δ * r) m S _ hm hs fun w hw =>
    (exists_isWeightedHomogeneous hr e w hw).imp fun D hD => ⟨hD.1, fun μ => hD.2 _⟩
  choose D hD using fun v => exists_norm_det_block_le κ (R v)
  refine ⟨C * ∏ a, D (e a), ?_⟩
  filter_upwards [hC, eventually_all.2 fun v => eventually_adjugate_block M κ (R v)] with j hj hadj z ε hz
  refine (hj z ((∏ a, D (e a)) * ε) (fun γ hγ => ?_) μ).trans_eq (by ring)
  simp only [aeval_edgePolynomial fun v => (R v).block κ (γ (i v)).val, hR,
    hadj _ γ (powers_le_group M m j hγ), Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, mul_left_comm (z _), ← Finset.mul_sum]
  refine norm_mul_le_of_le ?_ (hz γ hγ)
  rw [norm_prod]
  gcongr
  exact hD ..

end MainClauses.AnabelianReciprocity.ProP.Count.Edges
