import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.MultilinearLimit
noncomputable section
namespace ArtinSoluble.L.Multivectors.Germ
open Filter Topology Ultra BoundedContinuousFunction Polynomial
variable {p : ℕ} [Fact p.Prime] {I Λ A : Type} [CommRing Λ] [NormedCommRing A] [NormedAlgebra ℂ_[p] A]

theorem exists_limit [Nonempty I] [CompleteSpace A] [NormedAlgebra (Ultra ℂ_[p]) A] [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) A]
    (x : I → Λ →+* Ultra ℂ_[p]) (ι : Λ →+* A) (le : ∀ i a, ‖x i a‖ ≤ 1) {K : ℝ}
    (h : ∀ (g : Λ →₀ Ultra ℂ_[p]) (M : ℝ), (∀ i, ‖g.sum fun a c => c * x i a‖ ≤ M) → ‖g.sum fun a c => c • ι a‖ ≤ K * M) :
    ∃ P : Limit p I A, ∀ a s, (∀ i, HasLim (s i) (x i a)) → P.Has s (ι a) := by
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Λ →* (I →ᵇ Ultra ℂ_[p]), ∀ a i, φ a i = x i a :=
    ⟨⟨⟨fun a => ofNormedAddCommGroupDiscrete (x · a) 1 (le · a), by ext; simp⟩, fun _ _ => by ext; simp⟩, fun _ _ => rfl⟩
  obtain ⟨S, cl, mem, bd⟩ : ∃ S : Subalgebra (Ultra ℂ_[p]) ((I →ᵇ Ultra ℂ_[p]) × A), IsClosed (S : Set ((I →ᵇ Ultra ℂ_[p]) × A)) ∧
      (∀ a, (φ a, ι a) ∈ S) ∧ ∀ z ∈ S, ‖z.2‖ ≤ max K 1 * ‖z.1‖ := by
    let S := Algebra.adjoin (Ultra ℂ_[p]) (MonoidHom.mrange (φ.prod ι.toMonoidHom) : Set ((I →ᵇ Ultra ℂ_[p]) × A))
    have cl : IsClosed {z : (I →ᵇ Ultra ℂ_[p]) × A | ‖z.2‖ ≤ max K 1 * ‖z.1‖} := isClosed_le (by fun_prop) (by fun_prop)
    refine ⟨S.topologicalClosure, S.isClosed_topologicalClosure, fun a => S.le_topologicalClosure (Algebra.subset_adjoin ⟨a, rfl⟩),
      fun _ k => closure_minimal (fun z (m : z ∈ S) => ?_) cl k⟩
    have m := (Algebra.adjoin_eq_span _ _).le m
    rw [Submonoid.closure_eq] at m
    obtain ⟨g, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 m
    refine le_trans (le_of_eq_of_le ?_ (h g _ fun i => le_of_eq_of_le ?_ (norm_coe_le_norm _ i))) (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)) <;>
      simp [Finsupp.sum, Prod.fst_sum, Prod.snd_sum, hφ]
  refine ⟨{
    Has := fun s a => ∃ f, (f, a) ∈ S ∧ ∀ i, HasLim (s i) (f i)
    const := fun c => ⟨algebraMap _ _ (algebraMap _ (Ultra ℂ_[p]) c), by
      rw [IsScalarTower.algebraMap_apply _ (Ultra ℂ_[p]) A]; exact S.algebraMap_mem _, fun _ => .const c⟩
    add := fun ⟨f, a, b⟩ ⟨g, c, d⟩ => ⟨f + g, S.add_mem a c, fun i => (b i).add (d i)⟩
    mul := fun ⟨f, a, b⟩ ⟨g, c, d⟩ => ⟨f * g, S.mul_mem a c, fun i => (b i).mul (d i)⟩
    bdd := fun ⟨f, _, b⟩ i => ⟨_, ((b i).eventually_lt (lt_add_one _)).mono fun _ => le_of_lt⟩
    bound := ⟨max K 1, fun ⟨f, a, b⟩ k => (bd _ a).trans (mul_le_mul_of_nonneg_left (norm_le_of_nonempty.2 fun i => (b i).norm_le (k i)) (by positivity))⟩
    closed := fun {s} k => ?_ }, fun a s l => ⟨_, mem a, by simpa only [hφ]⟩⟩
  choose f (hf : ∀ i, HasLim (s i) (f i)) using fun i => (Limit.one p).closed (s := fun _ => s i) fun ε ε0 =>
    let ⟨t, _, ⟨g, _, l⟩, c⟩ := k ε ε0; ⟨fun _ => t i, _, l i, fun _ => c i⟩
  have near (ε) (ε0 : (0 : ℝ) < ε) : ∃ z : S, ∀ i, ‖f i - z.1.1 i‖ ≤ ε :=
    let ⟨t, _, ⟨g, m, l⟩, c⟩ := k ε ε0; ⟨⟨_, m⟩, fun i => ((hf i).sub (l i)).norm_le (c i)⟩
  obtain ⟨F, rfl⟩ : ∃ F : I →ᵇ Ultra ℂ_[p], F = f := (near 1 one_pos).elim fun z h =>
    ⟨ofNormedAddCommGroupDiscrete f _ fun i => (norm_le_insert' _ _).trans (add_le_add (norm_coe_le_norm z.1.1 i) (h i)), rfl⟩
  have : CompleteSpace S := cl.completeSpace_coe
  have anti : AntilipschitzWith ⟨max K 1, by positivity⟩ fun z : S => z.1.1 := .of_le_mul_dist fun a b => by
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_right K 1)) (bd _ (S.sub_mem a.2 b.2))
  obtain ⟨z, rfl⟩ := (Metric.mem_of_closed' (a := F) (anti.isClosed_range (uniformContinuous_fst.comp uniformContinuous_subtype_val))).2 fun ε ε0 =>
    (near _ (half_pos ε0)).elim fun z h => ⟨_, ⟨z, rfl⟩, ((dist_eq_norm ..).trans_le (norm_le_of_nonempty.2 h)).trans_lt (half_lt_self ε0)⟩
  exact ⟨_, _, z.2, hf⟩

variable {N : ℕ} {R : Type} [CommRing R]

theorem coeff_prod (a : Fin N → R) (k) : (∏ i, (1 - Polynomial.C (a i) * X)).coeff k = (-1) ^ k * MvPolynomial.aeval a (MvPolynomial.esymm _ ℤ k) := by
  simp only [sub_eq_add_neg, ← neg_mul, ← C_neg, Finset.prod_one_add, Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [MvPolynomial.esymm, map_sum, Finset.mul_sum, Finset.powersetCard_eq_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun t _ => if_ctx_congr eq_comm (fun h => by simp [Finset.prod_neg, h]) fun _ => rfl

variable {S : Subring R} {a : Fin N → Rˣ} (h : ∀ k, (∏ i, (1 - Polynomial.C (a i).1 * X)).coeff k ∈ S)
include h

theorem symm_mem {P : MvPolynomial (Fin N) ℤ} (s : P.IsSymmetric) : MvPolynomial.aeval (fun i => (a i).1) P ∈ S := by
  obtain ⟨Q, e⟩ := MvPolynomial.esymmAlgHom_surjective ℤ (σ := Fin N) le_rfl ⟨P, s⟩
  rw [← show _ = P from congrArg Subtype.val e, MvPolynomial.esymmAlgHom_apply, MvPolynomial.comp_aeval_apply]
  refine MvPolynomial.eval₂_mem (fun _ _ => intCast_mem _ _) fun i => ?_
  simpa [coeff_prod, ← mul_assoc, ← mul_pow] using S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) (i + 1)) (h (i + 1))

theorem prod_mem' : ∏ i, (a i).1 ∈ S := by
  simpa using symm_mem h (P := ∏ i, .X i) fun e => by simp [Equiv.prod_comp e MvPolynomial.X]

theorem trace_mem (inv : ((∏ i, a i)⁻¹).1 ∈ S) (n : ℤ) : ∑ i, (a i ^ n).1 ∈ S := by
  obtain ⟨k, l, rfl⟩ : ∃ k l : ℕ, (k - l : ℤ) = n := ⟨_, _, n.toNat_sub_toNat_neg⟩
  convert S.mul_mem (symm_mem h (P := ∑ i, ∏ j, .X j ^ if j = i then k else l) fun e => ?_) (S.pow_mem inv l) using 1
  · rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_prod, map_pow, MvPolynomial.aeval_X]
    norm_cast
    rw [← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib, Fintype.prod_eq_single i (by simp +contextual)]
    simp [Int.subNatNat_eq_coe, zpow_sub]
  simp only [map_sum, map_prod, map_pow, MvPolynomial.rename_X]
  exact Fintype.sum_equiv e _ _ fun i => Fintype.prod_equiv e _ _ (by simp)

end ArtinSoluble.L.Multivectors.Germ
