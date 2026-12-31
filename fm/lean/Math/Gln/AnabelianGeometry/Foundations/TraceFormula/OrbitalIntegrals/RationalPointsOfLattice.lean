import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part06
noncomputable section
open Classical Matrix Polynomial Pointwise MulAction
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {V : P X.kb X.L}
  {γ : GL (Fin k) K} {ι : Type}

def IntegralMatricesOverPlace (X : Ce ka K) (x : P ka K) (k : ℕ) : Subring (Matrix (Fin k) (Fin k) X.L) where
  carrier := {y | ∀ V, liesOverPlace₄ X x V → ∀ a b, y a b ∈ V.1}
  mul_mem' := fun h h' V hV a b => by rw [Matrix.mul_apply]; exact sum_mem fun c _ => mul_mem (h V hV a c) (h' V hV c b)
  add_mem' := fun h h' V hV a b => add_mem (h V hV a b) (h' V hV a b)
  neg_mem' := fun h V hV a b => neg_mem (h V hV a b)
  one_mem' := fun V _ a b => by rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  zero_mem' := fun V _ _ _ => zero_mem _

theorem conj_eq_sum_smul_pow_of_commute (hk : 1 ≤ k) (hγ : Irreducible γ.val.charpoly) : ∃ Q : Matrix (Fin k) (Fin k) K, ∀ (X : Ce ka K) y (c : G X k),
    Commute (io X γ).val y → c⁻¹.val * y * c.val = ∑ j : Fin k, (MatrixBaseChangeHom X Q * y) j ⟨0, hk⟩ • (c⁻¹ * io X γ * c).val ^ j.1 := by
  obtain ⟨Q, hQ⟩ := (isUnit_cyclic_matrix_of_irreducible_charpoly _ hγ ⟨0, hk⟩).exists_right_inv
  refine ⟨Q, fun X y c hc => ?_⟩
  have h2 := eq_sum_smul_pow_of_commute_cyclic (io X γ).val (MatrixBaseChangeHom X Q) y ⟨0, hk⟩ (by
    rw [← map_one (MatrixBaseChangeHom X), ← hQ, map_mul]
    congr 1
    ext i j
    show (MatrixBaseChangeHom X γ.val ^ j.1) i _ = _
    rw [← map_pow]; rfl) hc
  conv_lhs => rw [h2, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e := conj_pow (i := j.1) (a := c⁻¹) (b := io X γ)
  rw [inv_inv] at e
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, e, mul_smul_comm, smul_mul_assoc]; rfl

theorem commute_of_commute_baseChange_irreducible (hk : 1 ≤ k) (hγ : Irreducible γ.val.charpoly) {a b : G X k} (ha : Commute (io X γ) a) (hb : Commute (io X γ) b) :
    Commute a b := by
  obtain ⟨Q, hQ⟩ := conj_eq_sum_smul_pow_of_commute (ka := ka) hk hγ
  have := hQ X _ 1 ha.units_val
  simp only [inv_one, Units.val_one, one_mul, mul_one] at this
  refine Commute.units_of_val ?_
  rw [this]
  exact Commute.sum_left _ _ _ fun j _ => (hb.units_val.pow_left _).smul_left _

theorem commute_io_tg {a : G X k} (ha : Commute (io X γ) a) : Commute (io X γ) (tg X a) := twist_baseChange_generalLinear (X := X) γ ▸ ha.map (tg X)

theorem conj_mem_boundedMatrixFamilies (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hγ : Irreducible γ.val.charpoly) {c : ι → G X k} {y} (h : ∀ i, Commute (io X γ).val (y i))
    (h1 : y ∈ BoundedMatrixFamilies X x ι k) (h2 : (fun i => ((c i)⁻¹ * io X γ * c i).val) ∈ BoundedMatrixFamilies X x ι k) :
    (fun i => (c i)⁻¹.val * y i * (c i).val) ∈ BoundedMatrixFamilies X x ι k := fun a b => by
  obtain ⟨Q, hQ⟩ := conj_eq_sum_smul_pow_of_commute (ka := ka) hk hγ
  convert sum_mem (t := Finset.univ) fun (j : Fin k) _ =>
    mul_mem (mul_mem (const_mem_boundedMatrixFamilies hX (MatrixBaseChangeHom X Q)) h1 j ⟨0, hk⟩) (pow_mem h2 j.1 a b) using 1
  ext i
  beta_reduce
  rw [hQ X _ _ (h i), Matrix.sum_apply, Finset.sum_apply]; rfl

theorem matrixTwistHom_mem_integralMatricesOverPlace (H : IsPlaceCycleAbove X x t V) {y} (h : y ∈ IntegralMatricesOverPlace X x k) : MatrixTwistHom X y ∈ IntegralMatricesOverPlace X x k := fun W hW a b => by
  have := h _ (ov_pl_iterate_of_comap H.pc hW 1) a b
  rw [iterate_one, H.pc] at this; exact this

theorem twist_mem_boundedMatrixFamilies (H : IsPlaceCycleAbove X x t V) {y} (h : y ∈ BoundedMatrixFamilies X x ι k) : (fun i => MatrixTwistHom X (y i)) ∈ BoundedMatrixFamilies X x ι k := by
  obtain ⟨s, a, b, c⟩ := mem_boundedMatrixFamilies_iff.1 h
  refine mem_boundedMatrixFamilies_iff.2 ⟨s, a, b, fun i W hW p q => ?_⟩
  simpa [-algebraMap_smul] using matrixTwistHom_mem_integralMatricesOverPlace H (y := algebraMap K X.L s • y i) (c i) W hW p q

theorem nm_tg_mem_boundedMatrixFamilies (H : IsPlaceCycleAbove X x t V) {g : ι → G X k} (h : (fun i => (g i).val) ∈ BoundedMatrixFamilies X x ι k) (n : ℕ) :
    (fun i => (nm (tg X) n (g i)).val) ∈ BoundedMatrixFamilies X x ι k ∧ (fun i => ((tg X)^[n] (g i)).val) ∈ BoundedMatrixFamilies X x ι k := by
  induction n with
  | zero => exact ⟨one_mem _, h⟩
  | succ n ih =>
    simp only [twistedNorm_succ, iterate_succ_apply']
    exact ⟨mul_mem ih.1 ih.2, twist_mem_boundedMatrixFamilies H ih.2⟩

theorem exists_common_denominator_boundedMatrixFamilies {J : Type} [Finite J] {y : J → ι → Matrix (Fin k) (Fin k) X.L} (h : ∀ j, y j ∈ BoundedMatrixFamilies X x ι k) :
    ∃ s ∈ x.1, s ≠ 0 ∧ ∀ j i, algebraMap K X.L s • y j i ∈ IntegralMatricesOverPlace X x k := by
  have := Fintype.ofFinite J
  choose s a b c using fun j => mem_boundedMatrixFamilies_iff.1 (h j)
  refine ⟨∏ p, s p, prod_mem fun _ _ => a _, Finset.prod_ne_zero_iff.2 fun _ _ => b _, fun j i V h p q => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), map_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  exact mul_mem ((algebraMap_mem_place_over_iff h).2 (prod_mem fun _ _ => a _)) (c j i V h p q)

theorem smul_mem_integralMatricesOverPlace (c : X.kb) {y} (h : y ∈ IntegralMatricesOverPlace X x k) : c • y ∈ IntegralMatricesOverPlace X x k := fun V hV a b => by
  rw [Matrix.smul_apply, Algebra.smul_def]; exact mul_mem (V.2.1 c) (h V hV a b)

theorem mem_constantExtensionSpan_top (H : LocalExtensionProperties X x t) (y : Matrix (Fin k) (Fin k) X.L) : y ∈ ConstantExtensionSpan X (⊤ : Submodule ka (Matrix (Fin k) (Fin k) K)) := by
  obtain ⟨s, -, b, c⟩ := mem_boundedMatrixFamilies_iff.1 (const_mem_boundedMatrixFamilies (x := x) (ι := Unit) H.ok y)
  refine constantExtensionSpan_mono (fun _ _ => trivial) (mem_constantExtensionSpan_boundedValuationMatrices H.sp (inv_ne_zero b) fun V hV p q => ?_)
  have := (V.1.valuation_le_one_iff _).2 (c () V hV p q)
  rwa [map_inv₀, map_inv₀, ← mul_one (_⁻¹), le_inv_mul_iff₀ (by simpa [zero_lt_iff] using b), ← map_mul]

theorem exists_sum_smul_matrixGaloisTrace_eq (H : LocalExtensionProperties X x t) : ∃ (n : ℕ) (b b' : Fin n → X.kb), ∀ y : Matrix (Fin k) (Fin k) X.L,
    ∑ j, b j • MatrixGaloisTrace X (b' j • y) = y := by
  have := H.ok.1
  refine ⟨_, (Module.finBasis ka X.kb).traceDual, Module.finBasis ka X.kb, fun y => ?_⟩
  have : ∀ c : X.kb, ∑ j, (Module.finBasis ka X.kb).traceDual j • MatrixGaloisTrace X (Module.finBasis ka X.kb j • c • y) = c • y := by
    induction mem_constantExtensionSpan_top H y using Submodule.span_induction with
    | mem y h =>
      obtain ⟨y, -, rfl⟩ := h
      intro c
      conv_rhs => rw [← (Module.finBasis ka X.kb).traceDual.sum_repr c]
      simp only [smul_smul, matrixGaloisTrace_smul_baseChange H.ok, matrixBaseChangeHom_smul H.ok, Finset.sum_smul, Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply,
        Algebra.smul_def (A := X.kb), mul_comm]
    | zero => simp [MatrixGaloisTrace]
    | add a b _ _ h h' => simp only [smul_add, matrixGaloisTrace_add, Finset.sum_add_distrib, h, h', implies_true]
    | smul a y _ h => intro c; simpa only [mul_smul] using h (c * a)
  simpa using this 1

theorem exists_rational_points_of_lattice (H : LocalExtensionProperties X x t) (c : G X k) : ∃ g : GL (Fin k) K, IsIntegralAbove₂ X x (c⁻¹ * io X g) ∧
    ∀ y, (∀ a < X.n, c⁻¹.val * (MatrixTwistHom X)^[a] y ∈ IntegralMatricesOverPlace X x k) → (io X g)⁻¹.val * y ∈ IntegralMatricesOverPlace X x k := by
  have := PadicSections.H.place_isDiscreteValuationRing₂ H.ok.2.1 x
  obtain ⟨s, -, b, d⟩ := mem_boundedMatrixFamilies_iff.1 (const_mem_boundedMatrixFamilies (x := x) (ι := Unit) H.ok c.val)
  obtain ⟨s', -, b', d'⟩ := mem_boundedMatrixFamilies_iff.1 (const_mem_boundedMatrixFamilies (x := x) (ι := Unit) H.ok c⁻¹.val)
  let M : Submodule x.1 (Fin k → K) :=
    { carrier := {v | ∀ V, liesOverPlace₄ X x V → algebraMap K X.L ∘ v ∈ ColumnLattice V c}
      add_mem' := fun h h' V hV => by convert add_mem (h V hV) (h' V hV) using 1; ext; simp
      zero_mem' := fun V hV => by convert zero_mem (ColumnLattice V c) using 1; ext; simp
      smul_mem' := fun o v h V hV => by
        convert (ColumnLattice V c).smul_mem ⟨_, (algebraMap_mem_place_over_iff hV).2 o.2⟩ (h V hV) using 1; ext; exact map_mul _ _ _ }
  obtain ⟨V, hV⟩ := H.ex
  obtain ⟨g, hg⟩ := exists_eq_columnLattice_of_fg_of_span_eq_top H.ok.2.1 M (Submodule.FG.of_le (T := ColumnLattice x (sc k (.mk0 s b))⁻¹) columnLattice_fg fun v hv => mem_columnLattice_iff.2 fun i => by
      have e : c.val *ᵥ (c⁻¹.val *ᵥ (algebraMap K X.L ∘ v)) = algebraMap K X.L ∘ v := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
      rw [show ((sc k (.mk0 s b))⁻¹⁻¹.val *ᵥ v) i = s * v i from mulVec_diagonal _ _ _, ← algebraMap_mem_place_over_iff hV, map_mul,
        ← show _ = algebraMap K X.L (v i) from congrFun e i, mulVec, dotProduct, Finset.mul_sum]
      exact sum_mem fun j _ => by rw [← mul_assoc]; exact mul_mem (d () V hV i j) (hv V hV j))
    (eq_top_iff.2 fun v _ => by
      rw [← Finset.univ_sum_single v]
      refine sum_mem fun j _ => ?_
      rw [← div_mul_cancel₀ (v j) b', ← smul_eq_mul, Pi.single_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span fun W hW i => ?_)
      convert d' () W hW i j using 1
      simp [mulVec, dotProduct, Pi.single_apply, apply_ite, mul_comm])
  have key : ∀ y, c⁻¹.val * MatrixBaseChangeHom X y ∈ IntegralMatricesOverPlace X x k ↔ ∀ p q, (g⁻¹.val * y) p q ∈ x.1 := fun y =>
    ⟨fun h p q => (hg.le (fun W hW i => h W hW i q : (fun i => y i q) ∈ M) :) p,
      fun h W hW p q => (hg.ge (fun i => h i q : (fun i => y i q) ∈ ColumnLattice x g) :) W hW p⟩
  refine ⟨g, (key _).2 fun p q => ?_, fun y hy => ?_⟩
  · rw [Units.inv_mul]; exact one_mem (IntegralMatricesOverPlace (one ka K) x k) x rfl p q
  obtain ⟨n, e, e', he⟩ := exists_sum_smul_matrixGaloisTrace_eq (k := k) H
  rw [← he y, Finset.mul_sum]
  refine sum_mem fun j _ => ?_
  obtain ⟨z, -, hz⟩ := exists_matrixGaloisTrace_smul_eq H.ok (mem_constantExtensionSpan_top H y) (e' j)
  rw [mul_smul_comm, hz, ← map_inv, show (io X g⁻¹).val = MatrixBaseChangeHom X g⁻¹.val from rfl, ← map_mul]
  refine smul_mem_integralMatricesOverPlace _ fun W hW p q => (algebraMap_mem_place_over_iff hW).2 ((key z).1 ?_ p q)
  rw [← hz, MatrixGaloisTrace, Finset.mul_sum]
  refine sum_mem fun a ha => ?_
  have : ∀ a : ℕ, ∃ o : X.kb, (MatrixTwistHom X)^[a] (e' j • y) = o • (MatrixTwistHom X)^[a] y := fun a => by
    induction a with
    | zero => exact ⟨_, rfl⟩
    | succ a ih => obtain ⟨o, h⟩ := ih; exact ⟨_, by rw [iterate_succ_apply', iterate_succ_apply', h, matrixTwistHom_smul H.ok]⟩
  obtain ⟨o, h⟩ := this a
  rw [h, mul_smul_comm]
  exact smul_mem_integralMatricesOverPlace _ (hy a (Finset.mem_range.1 ha))
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
