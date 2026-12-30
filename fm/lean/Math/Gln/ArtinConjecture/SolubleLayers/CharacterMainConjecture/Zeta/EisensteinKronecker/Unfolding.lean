import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ConeIntegrals

open Matrix Filter Topology
namespace ArtinSoluble.C.Zeta.EisensteinKronecker
open Z.K

open Cones in
theorem sum_gauss_eq {J : Type} [Fintype J] [DecidableEq J] {r : ℕ} (o : Fin (r + 1) ≃ J) (v : Module.Basis (Fin (r + 1)) ℂ (J → ℂ))
    {u : Fin r → Fin (r + 1) → ℝ} {H : (Fin r → ℤ) → Matrix J J ℂ}
    (hH : ∀ m z z', herm (H m) z z' = ∑ σ, Cones.unit u m σ * v.repr z σ * star (v.repr z' σ)) (α : (J → ℂ) → (Fin (r + 1) → ℂ) → ℂ) :
    basisDeterminant o v * ∑ π : Equiv.Perm (Fin r), (π.sign : ℤ) * gauss (fun a => H (kuhn 0 π (o.symm a))) (fun l t => α l fun σ => t ⬝ᵥ v σ) =
      kuhnInt u fun h => ∑' l, α l (fun σ => h σ * star (v.repr l σ)) *
        ∏ σ, Real.exp (-(‖v.repr l σ‖ ^ 2 * h σ)) * star (v.repr l σ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have mp := MeasureTheory.volume_preserving_arrowCongr' o (.refl ℝ) (.id _)
  rw [mul_left_comm, gauss, ← mp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _),
    show MeasurableEquiv.arrowCongr' o (.refl ℝ) ⁻¹' {t | ∀ i, 0 < t i} = orth _ from
      Set.ext fun t => o.symm.forall_congr_right (q := fun i => 0 < t i)]
  congr 1
  simp only [← MeasureTheory.integral_const_mul, gaussAt, ← tsum_mul_left]
  refine congrArg _ (funext fun t => tsum_congr fun l => ?_)
  have dot (i σ) : (H (kuhn 0 π i) *ᵥ star l) ⬝ᵥ v σ = vertices u (0, π) i σ * star (v.repr l σ) := by
    rw [dotProduct_comm, ← herm, hH, Finset.sum_eq_single σ (fun τ _ h => by simp [h]) (by simp), v.repr_self, Finsupp.single_eq_same, mul_one]; rfl
  have det : (Matrix.of fun i => H (kuhn 0 π (o.symm i)) *ᵥ star l).det * basisDeterminant o v = (vertices u (0, π)).det * ∏ σ, star (v.repr l σ) := by
    rw [← det_submatrix_equiv_self o, basisDeterminant, ← det_transpose (.of _), ← det_mul, ← det_diagonal, ← Complex.ofRealHom_eq_coe, RingHom.map_det, ← det_mul]
    refine congrArg _ (Matrix.ext fun i σ => ?_)
    rw [mul_diagonal]
    exact Eq.trans (by simp [mul_apply, dotProduct, ← o.sum_comp]) (dot i σ)
  rw [show ∑ i, (MeasurableEquiv.arrowCongr' o (.refl ℝ) t i : ℂ) • H (kuhn 0 π (o.symm i)) = _ from
    o.symm.sum_comp fun i => (t i : ℂ) • H (kuhn 0 π i), herm]
  have key (σ) : ((∑ i, (t i : ℂ) • H (kuhn 0 π i)) *ᵥ star l) ⬝ᵥ v σ = (t ᵥ* vertices u (0, π)) σ * star (v.repr l σ) := by
    simp only [sum_mulVec, smul_mulVec, sum_dotProduct, smul_dotProduct, dot]
    simp [vecMul, dotProduct, Finset.sum_mul, mul_assoc]
  generalize (∑ i, (t i : ℂ) • H (kuhn 0 π i)) *ᵥ star l = ξ at key
  generalize t ᵥ* vertices u (0, π) = h at key
  have ex : Complex.exp (-(l ⬝ᵥ ξ)) = ∏ σ, (Real.exp (-(‖v.repr l σ‖ ^ 2 * h σ)) : ℂ) := by
    conv_lhs => rw [dotProduct_comm, ← v.sum_repr l, dotProduct_sum, ← Finset.sum_neg_distrib, Complex.exp_sum]
    refine Finset.prod_congr rfl fun σ _ => ?_
    push_cast; rw [dotProduct_smul, key, ← Complex.mul_conj', Complex.star_def, smul_eq_mul]; congr 1; ring
  simp only [key, Finset.prod_mul_distrib, ← ex]
  linear_combination α l (fun σ => h σ * star (v.repr l σ)) * Complex.exp (-(l ⬝ᵥ ξ)) * det

theorem Unfold.exists_word {G : Type} [Group G] {r : ℕ} (u : Fin r → G) (P : Subgroup (G × Multiplicative (Fin r → ℤ)))
    (gen : ∀ i, (u i, .ofAdd (Pi.single i 1)) ∈ P) (m : Fin r → ℤ) : ∃ g ∈ Subgroup.closure (Set.range u), (g, .ofAdd m) ∈ P := by
  suffices Multiplicative.ofAdd m ∈ (P ⊓ (Subgroup.closure (Set.range u)).comap (.fst _ _)).map (.snd _ _) by
    obtain ⟨⟨g, x⟩, h, rfl : x = _⟩ := this
    exact ⟨g, h.2, h.1⟩
  rw [pi_eq_sum_univ' m, ofAdd_sum]
  refine prod_mem fun i _ => ?_
  rw [ofAdd_zsmul]
  refine zpow_mem ?_ _
  exact ⟨_, ⟨gen i, Subgroup.subset_closure (Set.mem_range_self i)⟩, rfl⟩

theorem Unfold.diag {J : Type} [Fintype J] [DecidableEq J] {d : ℕ} {v : Module.Basis (Fin d) ℂ (J → ℂ)} {g} (h : IsDiag v g) :
    g.val.det = ∏ σ, eig v g σ ∧ ∀ z σ, v.repr (g.val *ᵥ z) σ = eig v g σ * v.repr z σ := by
  have e : LinearMap.toMatrix v v (toLin' g.val) = diagonal (eig v g) := by
    ext i j; by_cases k : i = j <;> simp [LinearMap.toMatrix_apply, h j, k]
  exact ⟨by rw [← det_diagonal, ← e, LinearMap.det_toMatrix, LinearMap.det_toLin'], fun z σ => by
    rw [← mulVec_diagonal (eig v g), ← e, LinearMap.toMatrix_mulVec_repr]; rfl⟩

variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {r : ℕ} (o : Fin (r + 1) ≃ n × X.Φ) (v : Module.Basis (Fin (r + 1)) ℂ (n × X.Φ → ℂ)) {u : Fin r → GL n k}

variable {v} in
theorem IsTorus.exists_logs (hu : IsTorus X v u) : ∃ l : Fin r → Fin (r + 1) → ℝ, LinearIndependent ℝ (vecCons 1 l) ∧
    (∀ m, ∏ σ, Cones.unit l m σ = 1) ∧ ∀ m σ, ‖∏ i, eig v (X.gl (u i)) σ ^ m i‖ ^ 2 = Cones.unit l m σ := by
  have one (i) := (norm_prod _ _).symm.trans (hu.norm i)
  have ne (i) := Finset.prod_ne_zero_iff.1 ((one i).trans_ne one_ne_zero)
  have z (c : Fin r → ℝ) : ∑ σ, ∑ i, c i * (2 * Real.log ‖eig v (X.gl (u i)) σ‖) = 0 := by
    rw [Finset.sum_comm]; simp [← Finset.mul_sum, ← Real.log_prod (ne _), one]
  refine ⟨fun i σ => 2 * Real.log ‖eig v (X.gl (u i)) σ‖,
    linearIndependent_finCons.2 ⟨hu.indep.units_smul fun _ => .mk0 2 two_ne_zero, fun h => ?_⟩, fun m => ?_, fun m σ => ?_⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
    simpa [z, Nat.cast_add_one_ne_zero] using congrArg (∑ σ, · σ) hc.symm
  · simp only [Cones.unit, ← Real.exp_sum, z, Real.exp_zero]
  · rw [Cones.unit, Real.exp_sum, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_zpow, ← Real.rpow_intCast, Real.rpow_def_of_pos ((norm_nonneg _).lt_of_ne' (ne i σ (Finset.mem_univ _))), sq, ← Real.exp_add]
    congr 1; ring

theorem sum_gauss (hu : IsTorus X v u) (hd : ∀ i, IsDiag v (X.gl (u i))) (H : (Fin r → ℤ) → Matrix (n × X.Φ) (n × X.Φ) ℂ)
    (hH : ∀ m z z', herm (H m) z z' = ∑ σ, (‖∏ i, eig v (X.gl (u i)) σ ^ m i‖ ^ 2 : ℝ) * v.repr z σ * star (v.repr z' σ)) :
    ∃ s : ℤˣ, ∀ w ≥ 3, (∀ i, (X.gl (u i)).val.det ^ w = 1) → ∀ (φ : (n → k) → ℂ) (D : ℕ), D ≠ 0 →
      (∀ x, ‖φ x‖ ≤ D ∧ (φ x ≠ 0 → ∀ i, IsIntegral ℤ (D * x i))) → (∀ i x, φ ((u i).val *ᵥ x) = φ x) →
      basisDeterminant o v * ∑ π : Equiv.Perm (Fin r), (π.sign : ℤ) * gauss (fun a => H (kuhn 0 π (o.symm a)))
        (fun l t => Function.extend (Z.K.emb X.Φ) φ 0 l * (∏ σ, t ⬝ᵥ v σ) ^ (w - 1)) = (s : ℤ) * series X v u φ w := by
  obtain ⟨l, ind, one, hl⟩ := hu.exists_logs
  obtain ⟨s, hs⟩ := Cones.exists_unfolds ind one
  refine ⟨s, ?_⟩
  rintro (_ | w) hw det φ D D0 hφ inv
  · omega
  simp only [hl] at hH
  have inj : Function.Injective (Z.K.emb X.Φ (n := n)) := fun x y e => funext fun i => (o 0).2.1.injective (congrFun e (i, (o 0).2))
  let c (x : n → k) (σ) := v.repr (Z.K.emb X.Φ x) σ
  have cinj : Function.Injective c := v.equivFun.injective.comp inj
  let E (m : Fin r → ℤ) (σ) := ∏ i, eig v (X.gl (u i)) σ ^ m i
  have ne (i σ) : eig v (X.gl (u i)) σ ≠ 0 :=
    Finset.prod_ne_zero_iff.1 (norm_ne_zero_iff.1 ((hu.norm i).trans_ne one_ne_zero)) σ (Finset.mem_univ _)
  have Eadd (a b σ) : E (a + b) σ = E a σ * E b σ := by simp only [E, Pi.add_apply, zpow_add₀ (ne _ _), Finset.prod_mul_distrib]
  let P : Subgroup (GL n k × Multiplicative (Fin r → ℤ)) :=
    { carrier := {g | ∀ x, φ (g.1.val *ᵥ x) = φ x ∧ ∀ σ, c (g.1.val *ᵥ x) σ = E g.2.toAdd σ * c x σ}
      one_mem' := by simp [E]
      mul_mem' := fun a b x => by simp [← mulVec_mulVec, a _, b _, Eadd, mul_assoc]
      inv_mem' := fun {g} a x => by
        have := a (g.1⁻¹.val *ᵥ x)
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
        exact ⟨this.1.symm, fun σ => by rw [this.2, ← mul_assoc, ← Eadd]; simp [E]⟩ }
  have gen (i) : (u i, .ofAdd (Pi.single i 1)) ∈ P := fun x => ⟨inv i x, fun σ => by
    have : Z.K.emb X.Φ ((u i).val *ᵥ x) = (X.gl (u i)).val *ᵥ Z.K.emb X.Φ x := by
      ext a; simp [Z.K.emb, CMTypeData.gl, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]
    simp [c, this, (Unfold.diag (hd i)).2, E, Pi.single_apply]⟩
  choose g g1 g2 using Unfold.exists_word u P gen
  have g3 (m x σ) : c ((g m).val *ᵥ x) σ = E m σ * c x σ := (g2 m x).2 σ
  obtain ⟨L, hL⟩ : ∃ L : Submodule ℤ (Fin (r + 1) → ℂ), ∀ z, z ∈ L ↔ D • v.equivFun.symm z ∈ stdLat X.Φ n :=
    ⟨(stdLat X.Φ n).comap (D • v.equivFun.symm.toLinearMap.restrictScalars ℤ), fun _ => Iff.rfl⟩
  have : DiscreteTopology L := by
    obtain ⟨e, e0, he⟩ := hu.aniso
    refine discreteTopology_of_isOpen_singleton_zero ?_
    convert isOpen_lt (f := fun z : L => ‖∏ σ, D • z.1 σ‖) (g := fun _ => e)
      ((show Continuous fun z : Fin (r + 1) → ℂ => ‖∏ σ, D • z σ‖ by fun_prop).comp continuous_subtype_val) continuous_const
    refine Set.Subset.antisymm (by simpa) fun z hz => by_contra fun z0 => (he _ ((hL _).1 z.2)
      (smul_ne_zero D0 (v.equivFun.symm.map_ne_zero_iff.2 (by simpa using z0)))).not_gt ?_
    rwa [← v.equivFun_apply, map_nsmul, LinearEquiv.apply_symm_apply]
  have : Countable k := Finsupp.Countable.of_moduleFinite (R := ℚ)
  refine (sum_gauss_eq o v hH fun l t => Function.extend (Z.K.emb X.Φ) φ 0 l * (∏ σ, t σ) ^ w).trans (Eq.trans (congrArg _ (funext fun h => ?_))
    (Cones.Unfolds.hecke ind hs one cinj (act := fun m x => (g m).val *ᵥ x)
      (R := fun x x' => ∃ g ∈ Subgroup.closure (Set.range u), g.val *ᵥ x = x') ?_ (fun x y => ?_) (fun m x σ => ?_) (w := w) (by omega)
      (fun m x => ?_) (fun m x => (g2 m x).1) (fun x => (hφ x).1) L fun x hx => ?_).2)
  · rw [← inj.tsum_eq (Function.support_subset_iff'.2 fun l hl => by simp [Function.extend_apply' _ _ _ hl])]
    refine tsum_congr fun x => ?_
    simp only [inj.extend_apply, Cones.term, c, Finset.prod_mul_distrib, Finset.prod_pow, star_prod]
    push_cast; ring
  · exact ⟨fun x => ⟨1, one_mem _, one_mulVec x⟩, fun ⟨g, a, e⟩ => ⟨_, inv_mem a, by rw [← e, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩,
      fun ⟨g, a, e⟩ ⟨g', a', e'⟩ => ⟨_, mul_mem a' a, by rw [← e', ← e, mulVec_mulVec]; rfl⟩⟩
  · refine ⟨?_, fun ⟨m, e⟩ => ⟨_, g1 m, e⟩⟩
    rintro ⟨_, a, rfl⟩
    have le : Subgroup.closure (Set.range u) ≤ P.map (.fst _ _) := by
      rw [Subgroup.closure_le, Set.range_subset_iff]; exact fun i => ⟨_, gen i, rfl⟩
    obtain ⟨y, hy, rfl⟩ := le a
    exact ⟨y.2.toAdd, cinj (funext fun σ => (g3 _ _ _).trans ((hy x).2 σ).symm)⟩
  · rw [g3, norm_mul, mul_pow, hl]
  · have : (∏ σ, E m σ) ^ (w + 1) = 1 := by
      rw [Finset.prod_comm, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => by
        rw [Finset.prod_zpow, ← (Unfold.diag (hd i)).1, ← zpow_natCast, zpow_comm, zpow_natCast, det, _root_.one_zpow]
    simp only [g3, Finset.prod_mul_distrib, mul_pow, this, one_mul]
  · rw [hL, show v.equivFun.symm (c x) = _ from v.equivFun.symm_apply_apply (Z.K.emb X.Φ x), ← map_nsmul]
    exact ⟨fun i => ⟨_, (hφ x).2 hx i⟩, congrArg (Z.K.emb X.Φ) (funext fun i => (nsmul_eq_mul D (x i)).symm)⟩

end ArtinSoluble.C.Zeta.EisensteinKronecker
