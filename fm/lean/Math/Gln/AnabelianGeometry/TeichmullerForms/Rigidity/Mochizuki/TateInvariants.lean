import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.TateCyclotomicTower.AlmostEtale

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Polynomial Filter Topology AnabelianReciprocityLaw.DeRham

variable (p : ℕ) [Fact p.Prime]

structure IsTateField {k C : Type} [Field k] [NormedField C] [Algebra ℚ_[p] C] (ι : k →+* C) : Prop where
  denseRange : DenseRange ι
  eq_zero (s : Finset k) (c : C) : (∀ (σ : k ≃+* k) (τ : C →ₐ[ℚ_[p]] C) (a : ℤ_[p]), Isometry τ →
    (∀ x, τ (ι x) = ι (σ x)) → (∀ x ∈ s, σ x = x) →
    (∀ (n : ℕ) (ζ : k), ζ ^ p ^ n = 1 → σ ζ = ζ ^ (a.toZModPow n).val) → τ c = (a : ℚ_[p]) • c) → c = 0

theorem denseRange_padicAlgCl {k : Type} [Field k] [IsAlgClosed k] (ι : k →+* PadicAlgCl p) : DenseRange ι := by
  refine Metric.denseRange_iff.2 fun x ε hε => ?_
  by_contra! far
  have prod (s : Multiset k) : ε ^ s.card ≤ ‖(s.map (X - C ·)).prod.eval₂ ι x‖ := by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simpa [pow_succ', dist_eq_norm] using mul_le_mul (far a) ih (by positivity) dist_nonneg
  have bound (n : ℕ) (c : Fin n → ℚ_[p]) : ε ^ n ≤ ‖x ^ n + ∑ i, algebraMap ℚ_[p] _ (c i) * x ^ i.1‖ := by
    refine (DenseRange.piMap fun _ => Padic.denseRange_ratCast p).induction_on c
      (isClosed_le continuous_const (by fun_prop)) fun c => ?_
    have lt := degree_sum_fin_lt fun i => (c i : k)
    have splits := IsAlgClosed.splits (X ^ n + ∑ i, C (c i : k) * X ^ i.1)
    have := prod (X ^ n + ∑ i, C (c i : k) * X ^ i.1).roots
    rw [← splits.eq_prod_roots_of_monic (monic_X_pow_add lt), ← splits.natDegree_eq_card_roots,
      natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow])] at this
    simpa [eval₂_finsetSum] using this
  obtain ⟨f, monic, root⟩ := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x
  rw [monic.as_sum] at root
  exact (pow_pos hε _).not_ge <| (bound f.natDegree (f.coeff ·)).trans <| by
    simpa [eval₂_finsetSum, Finset.sum_range] using root

section
open Tate
variable {p}

theorem exists_algebraic_invariant_mem {H : Subgroup (LocalGroup p)} (hH : H ≤ towerGroup p) {z : ℂ_[p]}
    (hz : ∀ g ∈ H, act g z = z) {U : Set ℂ_[p]} (hU : IsOpen U) (mem : z ∈ U) :
    ∃ y : PadicAlgCl p, (∀ g ∈ H, g y = y) ∧ ↑y ∈ U := by
  obtain ⟨ε, hε, ball⟩ := Metric.isOpen_iff.1 hU z mem
  obtain ⟨δ, hδ, lt⟩ := exists_pos_mul_lt hε p
  obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt z hδ
  obtain ⟨x, fix, bound⟩ := exists_norm_euler_le hH (openStabilizer a)
  choose! r hr hrx using fun s => (mem_conjugates (H := H) (x := x) (y := s)).1
  refine ⟨∑ s ∈ conjugates H x, euler H x s * r s a, fun g hg => ?_, ball (mem_ball_iff_norm.2 (lt.trans_le' ?_))⟩
  · rw [map_sum, ← sum_conjugates hg fun s => euler H x s * r s a]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [map_mul, conj_euler hg]
    exact congrArg _ <| (AlgEquiv.symm_apply_eq _).1 <| fix ((r (g s))⁻¹ * (g * r s)) <|
      (AlgEquiv.symm_apply_eq _).2 ((congrArg g (hrx s hs)).trans (hrx _ (conj_mem_conjugates hg hs)).symm)
  calc _ = ‖∑ s ∈ conjugates H x, (euler H x s : ℂ_[p]) * (r s a - z)‖ := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PadicComplex.coe_eq, ← map_mul, ← map_sum,
          sum_euler, map_one, one_mul]
    _ ≤ _ := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun s hs => by
        rw [norm_mul, ← act_coe, ← hz _ (hr s hs), ← map_sub, norm_act, ← dist_eq_norm']
        gcongr
        rwa [PadicComplex.norm_extends, ← hrx s hs, ← conj_euler (hr s hs), Tate.norm_conj]

theorem eq_zero_of_act_eq_cyclotomic_smul (G : OpenSubgroup (LocalGroup p)) {c : ℂ_[p]}
    (h : ∀ g ∈ G, act g c = AnabelianReciprocityLaw.DeRham.cyclotomic g • c) : c = 0 := by
  by_contra hc
  let A : ℝ := G.1.index * p
  have fix (g) (hg : g ∈ G.1 ⊓ towerGroup p) : act g c = c := by
    rw [h g hg.1, show AnabelianReciprocityLaw.DeRham.cyclotomic g = 1 from hg.2, one_smul]
  obtain ⟨y, hy, near⟩ := exists_algebraic_invariant_mem (inf_le_right (a := G.1)) (z := c⁻¹)
    (fun g hg => by rw [map_inv₀, fix g hg]) (U := {y | A * ‖c * y - 1‖ < 1})
    (isOpen_lt (by fun_prop) continuous_const) (by simp [hc])
  obtain ⟨γ, ⟨hγ, γy : γ y = y⟩, ne⟩ := exists_cyclotomic_zpow_ne_one (G ⊓ openStabilizer y)
  have twist : Continuous fun x : ℂ_[p] => AnabelianReciprocityLaw.DeRham.cyclotomic γ • x - act γ x :=
    (continuous_const_smul _).sub (continuous_act γ)
  obtain ⟨x, hx, h₁, h₂⟩ := exists_algebraic_invariant_mem (inf_le_right (a := G.1)) (z := c * y)
    (fun g hg => by rw [map_mul, fix g hg, act_coe, hy g hg])
    (U := {x | A * ‖x - 1‖ < 1 ∧ A * ‖AnabelianReciprocityLaw.DeRham.cyclotomic γ • x - act γ x‖ < ‖AnabelianReciprocityLaw.DeRham.cyclotomic γ - 1‖})
    ((isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (twist.norm.const_mul A) continuous_const))
    ⟨near, by simpa [h γ hγ, γy, sub_eq_zero] using ne 1⟩
  have unit : ‖meanTrace p x‖ = ‖(1 : ℚ_[p])‖ := Padic.norm_eq_of_norm_sub_lt_right <| by
    rw [norm_one, ← meanTrace_one, ← map_sub]
    refine (norm_meanTrace_le (G := G) fun g hg => by simp [hx g hg]).trans_lt ?_
    rwa [← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub]
  have key := norm_meanTrace_le (G := G) (x := AnabelianReciprocityLaw.DeRham.cyclotomic γ • x - γ x) fun g hg => by
    have : g (γ x) = γ x := γ.symm_apply_eq.1 <| hx (γ⁻¹ * g * γ)
      ⟨G.1.mul_mem (mul_mem (G.1.inv_mem hγ) hg.1) hγ, (MonoidHom.normal_ker _).conj_mem' g hg.2 γ⟩
    rw [map_sub, Algebra.smul_def, map_mul, g.commutes, hx g hg, this]
  rw [map_sub, map_smul, meanTrace_conj, smul_eq_mul, ← sub_one_mul, norm_mul, unit, norm_one, mul_one,
    ← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_smul, ← act_coe] at key
  exact key.not_gt h₂

end

theorem isTateField_padicComplex {k : Type} [Field k] [Algebra ℚ k] [IsAlgClosure ℚ k]
    (ι : k →+* PadicAlgCl p) : IsTateField p ((algebraMap _ ℂ_[p]).comp ι) := by
  have := IsAlgClosure.isAlgClosed ℚ (K := k)
  refine ⟨UniformSpace.Completion.denseRange_coe.comp (denseRange_padicAlgCl p ι)
    (UniformSpace.Completion.continuous_coe _), fun s c h => ?_⟩
  obtain ⟨G, hG⟩ := eventually_nhds_one_iff.1 <| (eventually_all_finset s (p := fun x (g : LocalGroup p) =>
    g (ι x) = ι x)).2 fun x _ => (Tate.openStabilizer (ι x)).mem_nhds_one
  refine eq_zero_of_act_eq_cyclotomic_smul G fun g hg => ?_
  obtain ⟨σ, hσ⟩ : ∃ σ : k ≃+* k, ∀ x, ι (σ x) = g (ι x) := by
    let _ := ι.toAlgebra
    exact ⟨(g.toRingHom.toRatAlgHom.restrictNormal' k).toRingEquiv, AlgHom.restrictNormal_commutes _ k⟩
  refine h σ ⟨act g, act_algebraMap g⟩ _ (AddMonoidHomClass.isometry_of_norm (act g) (norm_act g))
    (fun x => (act_coe g _).trans (congrArg _ (hσ x).symm))
    (fun x hx => ι.injective ((hσ x).trans (hG g hg x hx))) fun n ζ hζ => ι.injective ?_
  rw [hσ, map_pow]
  exact cyclotomicCharacter.spec p g.toRingEquiv (ι ζ) (by rw [← map_pow, hζ, map_one])

theorem exists_isTateField : ∃ ι : AlgebraicClosure ℚ →+* ℂ_[p], IsTateField p ι :=
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, this⟩
  ⟨_, isTateField_padicComplex p (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ)).toRingHom⟩

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
