import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.IntegralApproximation
import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.CompanionMatrix
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {N : ℤ}

theorem exists_lattice_basis_matrix (hF : B.IsFunField ka K) {V : P ka K} (M : Submodule V.1 (Fin k → K)) (s s' : K) (h0 : s' ≠ 0)
    (h : ∀ v ∈ M, ∀ a, V.1.valuation (v a) ≤ V.1.valuation s) (h' : ∀ b, Pi.single b s' ∈ M) :
    ∃ g : GL (Fin k) K, (∀ j, (fun i => g.val i j) ∈ M) ∧ ∀ y : Matrix (Fin k) (Fin k) K,
      (∀ j, (fun i => y i j) ∈ M) → (g⁻¹).val * y ∈ BoundedValuationMatrices k V 1 := by
  have := PadicSections.H.place_isDiscreteValuationRing₂ hF V
  have : Submodule.IsLattice K M := by
    refine ⟨Submodule.FG.of_le (T := Submodule.span V.1 (Set.range fun a => Pi.single a s))
      (Submodule.fg_span (Set.finite_range _)) fun v hv => ?_, eq_top_iff.2 ?_⟩
    · rw [← Finset.univ_sum_single v]
      refine sum_mem fun a _ => ?_
      obtain ⟨o, ho⟩ := (V.1.valuation_le_iff (v a) s).1 (h v hv a)
      have : (Pi.single a (v a) : Fin k → K) = o • Pi.single a s := by rw [← Pi.single_smul, ← ho]; rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · intro v _
      rw [← Finset.univ_sum_single v]
      refine sum_mem fun a _ => ?_
      have : (Pi.single a (v a) : Fin k → K) = (v a * s'⁻¹) • Pi.single a s' := by
        rw [← Pi.single_smul, smul_eq_mul, inv_mul_cancel_right₀ h0]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (h' a))
  let b := Module.finBasisOfFinrankEq V.1 M ((Submodule.IsLattice.finrank_of_pi K M).trans (Fintype.card_fin k))
  obtain ⟨g, hg⟩ : IsUnit (Matrix.of fun i j => (b j).1 i) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    have : (Matrix.of fun i j => (b j).1 i).col = b.extendOfIsLattice K := by
      ext j i; simp [Matrix.col]
    rw [this]; exact (b.extendOfIsLattice K).linearIndependent
  refine ⟨g, fun j => by rw [hg]; exact (b j).2, fun y hy => ?_⟩
  have : y = g.val * Matrix.of fun i l => (b.repr ⟨_, hy l⟩ i).1 := by
    ext i l
    have := congrArg (fun v : M => v.1 i) (b.sum_repr ⟨_, hy l⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at this
    rw [hg]
    exact this.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  rw [(Units.inv_mul_eq_iff_eq_mul g).2 this]
  exact fun i l => V.1.valuation_le_one _

theorem exists_bound_places_over (H : LocalExtensionProperties X x t) (y : P X.kb X.L → Matrix (Fin k) (Fin k) X.L) :
    ∃ r : ℕ, ∀ V, liesOverPlace₄ X x V → y V ∈ BoundedValuationMatrices k V (V.1.valuation (algebraMap K X.L t) ^ (-(r : ℤ))) := by
  choose! r hr using fun V hV => exists_mem_boundedValuationMatrices H.ok.2.2.1 (H.up V hV) (y V)
  refine ⟨(finite_placesAbove H.ok x).toFinset.sup r, fun V hV a b => (hr V hV a b).trans
    (zpow_le_zpow_right_of_le_one₀ (valuation_unif_pos₃ (H.up V hV)) (H.up V hV).1.le ?_)⟩
  have := Finset.le_sup (f := r) ((finite_placesAbove H.ok x).mem_toFinset.2 hV)
  omega

theorem tg_mem_kb_zero_of_ok (hX : X.IsValidConstantExtension) {g : G X k} (h : g ∈ Kb X x 0) : tg X g ∈ Kb X x 0 := by
  have : ∀ g ∈ Kb X x 0, ∀ V, liesOverPlace₄ X x V → (tg X g).val ∈ BoundedValuationMatrices k V 1 := fun g h V hV a b => by
    have := (ValuationSubring.valuation_le_one_iff _ _).1 (mem_boundedValuationMatrices_one_of_mem_Kx (mem_level_zero_iff_forall_over.1 h _ (ov_pl_iterate_of_ok hX hV 1)) a b)
    rw [← comap_theta_pow_eq_pl_iterate hX, pow_one] at this
    exact (V.1.valuation_le_one_iff _).2 this
  exact mem_level_zero_iff_forall_over.2 fun V hV => mem_kx_of_mem_boundedValuationMatrices (this g h V hV) (by rw [← map_inv]; exact this _ (inv_mem h) V hV)

theorem exists_rational_inv_mul_mem_of_twist (H : LocalExtensionProperties X x t) {g : G X k} (h : g⁻¹ * tg X g ∈ Kb X x 0) :
    ∃ γ : GL (Fin k) K, (io X γ)⁻¹ * g ∈ Kb X x 0 := by
  have hX := H.ok
  have h1 : ∀ j, g⁻¹ * (tg X)^[j] g ∈ Kb X x 0 := fun j => by
    induction j with
    | zero => simpa using one_mem _
    | succ j ih =>
      have := mul_mem h (tg_mem_kb_zero_of_ok hX ih)
      rwa [map_mul, map_inv, mul_assoc, mul_inv_cancel_left, ← Function.iterate_succ_apply' (tg X)] at this
  let M : Submodule x.1 (Fin k → K) :=
    { carrier := {v | ∀ V, liesOverPlace₄ X x V → ∀ a, ∑ i, (g⁻¹).val a i * algebraMap K X.L (v i) ∈ V.1}
      add_mem' := fun hy hz V hV a => by
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]; exact add_mem (hy V hV a) (hz V hV a)
      zero_mem' := fun V _ a => by simp
      smul_mem' := fun o v hv V hV a => by
        have e : ∀ i, (o • v) i = o.1 * v i := fun _ => rfl
        simp only [e, map_mul, mul_left_comm _ (algebraMap K X.L o.1), ← Finset.mul_sum]
        exact mul_mem ((algebraMap_mem_iff_of_over hV _).2 o.2) (hv V hV a) }
  have hM : ∀ y : Matrix (Fin k) (Fin k) K, (∀ j, (fun i => y i j) ∈ M) ↔
      ∀ V, liesOverPlace₄ X x V → (g⁻¹).val * MatrixBaseChangeHom X y ∈ BoundedValuationMatrices k V 1 := fun y =>
    ⟨fun h V hV a j => (V.1.valuation_le_one_iff _).2 (h j V hV a), fun h j V hV a => (V.1.valuation_le_one_iff _).1 (h V hV a j)⟩
  obtain ⟨r, hr⟩ := exists_bound_places_over H fun _ => g.val
  obtain ⟨r', hr'⟩ := exists_bound_places_over H fun _ => (g⁻¹).val
  obtain ⟨γ, hγ, hγ'⟩ := exists_lattice_basis_matrix hX.2.1 M (t ^ (-(r : ℤ))) (t ^ (r' : ℤ)) (zpow_ne_zero _ (ne_zero_of_isUnif₁₂ H.un))
    (fun v hv a => by
      obtain ⟨V, hV⟩ := H.ex
      have := mul_mem_boundedValuationMatrices (hr V hV) ((hM (Matrix.of fun i _ => v i)).1 (fun _ => hv) V hV)
      rw [Units.mul_inv_cancel_left, mul_one, baseChange_mem_boundedValuationMatrices_iff H hV, ← map_zpow₀] at this
      exact this a a)
    (fun b V hV a => by
      rw [Finset.sum_eq_single b (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same, ← V.1.valuation_le_one_iff,
        map_mul, map_zpow₀, map_zpow₀]
      refine (mul_le_mul_left (hr' V hV a b) _).trans_eq ?_
      rw [← zpow_add₀ (valuation_unif_pos₃ (H.up V hV)).ne', neg_add_cancel, zpow_zero])
  refine ⟨γ, mem_level_zero_iff_forall_over.2 fun V hV => mem_kx_of_mem_boundedValuationMatrices ?_ (by rw [_root_.mul_inv_rev, inv_inv]; exact (hM _).1 hγ V hV)⟩
  refine mem_of_sum_iterate_smul_mem (MatrixTwistHom X (k := k)).toAddMonoidHom hX (matrixTwistHom_smul hX)
    ((BoundedValuationMatrices k V 1).comap (LinearMap.mulLeft X.kb ((io X γ)⁻¹).val)) g.val fun d => ?_
  obtain ⟨y, hy⟩ := exists_matrixBaseChangeHom_eq_of_fixed hX (map_sum_iterate_of_periodic (MatrixTwistHom X (k := k)).toAddMonoidHom X.n (d • g.val) (matrixTwistHom_iterate_degree hX _))
  have h2 := hγ' y ((hM y).2 fun U hU => by
    rw [hy, Finset.mul_sum]
    refine sum_mem fun j _ => ?_
    rw [iterate_smul_of_frobenius_semilinear _ (matrixTwistHom_smul hX), mul_smul_comm]
    have := mem_boundedValuationMatrices_one_of_mem_Kx (mem_level_zero_iff_forall_over.1 (h1 j) U hU)
    rw [Units.val_mul, val_iterate_twist] at this
    exact Submodule.smul_mem _ _ this)
  have h3 := (baseChange_mem_boundedValuationMatrices_iff (N := 0) H hV).2 (by rw [zpow_zero]; exact h2)
  rw [zpow_zero, map_mul, hy] at h3
  exact h3
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
