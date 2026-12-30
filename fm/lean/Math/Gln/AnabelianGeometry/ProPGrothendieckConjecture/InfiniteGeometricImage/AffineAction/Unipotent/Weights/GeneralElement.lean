import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Triangularization.TriangularForm
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.PowersInSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.ClosedSubalgebra.Main

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Matrix ProPGrothendieck.SO.F ProPGrothendieck.VirtuallySolubleAction Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [hp : Fact p.Prime]
open ProPGrothendieck.MarkedExtensions₂.B in
theorem exists_tendsto_baseChange_logarithm {n : ℕ} {x : Matrix (Fin n) (Fin n) ℚ_[p]} (h : Tendsto (fun k : ℕ => x ^ p ^ k) atTop (𝓝 1)) :
    ∃ A, Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (bc x ^ p ^ k - 1)) atTop (𝓝 A) := by
  let M := SenTheoryCharts.Mx (Fin n) ℚ_[p]
  have : FiniteDimensional ℚ_[p] M := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]))
  obtain ⟨A, hA⟩ : ∃ A : M, laL p (M := M) x A := exists_log_of_tendsto_pow_one h
  exact ⟨bc A, (((continuous_id.matrix_map (continuous_algebraMap ℚ_[p] ℂ_[p])).tendsto _).comp hA).congr fun i => by
    show (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix (((p : ℚ_[p]) ^ i)⁻¹ • (x ^ p ^ i - 1 : Matrix (Fin n) (Fin n) ℚ_[p])) = _
    rw [map_smul, map_sub, map_one, map_pow, ← algebraMap_smul ℂ_[p], map_inv₀, map_pow, map_natCast]; rfl⟩
variable (p) in
def wA : Subgroup ℂ_[p]ˣ := ⟨⟨⟨{a | ∃ z, hasPrimePowerDerivative p (a.1 ^ p ^ ·) 1 z}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by simpa [mul_pow] using a.mul b⟩⟩, 0, by simpa using hasPrimePowerDerivative.cst 1⟩, fun {a} ⟨z, h⟩ => ⟨_,
  (Tendsto.mul h (h.tend.inv₀ one_ne_zero)).neg.congr fun j => by have := pow_ne_zero (p ^ j) a.ne_zero; simp only [Units.val_inv_eq_inv_val, inv_pow, smul_eq_mul]; field_simp; ring⟩⟩
def wL : wA p →* Multiplicative ℂ_[p] := .mk' (fun a => ofAdd (lm p a.1.1)) fun ⟨a, _, x⟩ ⟨b, _, y⟩ => congrArg ofAdd ((hasPrimePowerDerivative.lm (by simpa [mul_pow] using x.mul y)).trans (congrArg₂ (· + ·) x.lm.symm y.lm.symm))
theorem exists_pow_eq_one_of_log_trivial (p2 : p ≠ 2) {a : wA p} (h : wL a = 1) : ∃ n ≠ 0, a ^ (n : ℕ) = 1 := by
  obtain ⟨z, x⟩ := a.2
  obtain rfl : z = 0 := x.lm.symm.trans h
  obtain ⟨k, b⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 x.tend).eventually_le_const (inv_pos.2 (Nat.cast_pos.2 hp.out.pos))).exists
  obtain ⟨y, c, d⟩ := (SenTheoryCharts.ex_holds₂ p ℂ_[p] p2 norm_one.le).2 _ b
  obtain rfl : y = 0 := (tendsto_nhds_unique (CurvesOverTowers.tendsto_exp_difference_quotient p2 y) ((x.pw (p ^ k)).congr fun j => by simp only [← d, CurvesOverTowers.padicComplex_exp_pow_eq_exp_nsmul p2 c]; simp)).trans (smul_zero _)
  exact ⟨_, NeZero.ne (p ^ k), Subtype.ext (Units.ext (by simpa using d.symm))⟩
omit hp in
theorem exists_addMonoidHom_factor_of_ker_le {A B : Type} [AddCommGroup A] [AddCommGroup B] (l : A →+ B) (g : A →+ ℝ) (h : l.ker ≤ g.ker) : ∃ φ : B →+ ℝ, ∀ a, φ (l a) = g a :=
  ((Module.Baer.of_divisible ℝ).extension_property_addMonoidHom _ (QuotientAddGroup.kerLift_injective l) (QuotientAddGroup.lift _ g h)).imp fun _ e a => DFunLike.congr_fun e (a : A ⧸ l.ker)
variable {E : Type} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (P : OpenSubgroup E)
omit hp in
theorem exists_pow_mem_ne_zero (e : E) : ∃ N ≠ 0, e ^ (N : ℕ) ∈ P := have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
  (P.toSubgroup.exists_pow_mem_of_index_ne_zero P.toSubgroup.index_ne_zero_of_finite e).imp fun _ h => ⟨h.1.ne', h.2.2⟩
theorem exists_triangular_characters_log_roots_det {n} {μ : E →* Matrix (Fin n) (Fin n) ℚ_[p]} (c : Continuous μ) (t : ∀ e, Tendsto (fun k : ℕ => μ e ^ p ^ k) atTop (𝓝 1)) (u : ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (μ e - 1)) :
    ∃ (ξ : Fin n → P.toSubgroup →* wA p) (L : Fin n → E → ℂ_[p]), (∀ j, (Continuous fun e => (ξ j e).1.1) ∧ ∀ e (N : ℕ) h, wL (ξ j ⟨e ^ N, h⟩) = ofAdd (L j e) ^ N) ∧ (∀ e z, z ∈ (lm p (bc (μ e))).charpoly.roots ↔ ∃ j, L j e = z) ∧
      ∀ e, (∏ j, ξ j e).1.1 = algebraMap _ _ (μ e).det := by
  let β := (algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp μ
  obtain ⟨g, tr⟩ := exists_conj_blockTriangular_of_commutator (β.comp P.toSubgroup.subtype) fun e m => by
    have := (u _ ((Subgroup.map_subtype_commutator _).le ⟨e, m, rfl⟩)).map (algebraMap ℚ_[p] ℂ_[p]).mapMatrix
    rwa [map_sub, map_one] at this
  obtain ⟨Φ, rt, tr⟩ : ∃ Φ : Matrix (Fin n) (Fin n) ℂ_[p] →ₐ[ℂ_[p]] Matrix (Fin n) (Fin n) ℂ_[p], (∀ A, (Φ A).BlockTriangular id → A.charpoly.roots = Finset.univ.val.map fun j => Φ A j j) ∧ ∀ e ∈ P, (Φ (β e)).BlockTriangular id :=
    ⟨.ofLinearMap (LinearMap.mulRight _ g.1 ∘ₗ LinearMap.mulLeft _ g⁻¹.1) (by simp) fun a b => show g⁻¹.1 * (a * b) * g.1 = g⁻¹.1 * a * g.1 * (g⁻¹.1 * b * g.1) by simp only [mul_assoc, Units.mul_inv_cancel_left],
      fun A a => Eq.trans (congrArg _ ((Eq.trans (by rw [← charpoly_units_conj g⁻¹ A, ← coe_units_inv, inv_inv]; rfl) (charpoly_of_upperTriangular _ a)).trans (by rw [Multiset.map_map]; rfl))) (Polynomial.roots_multiset_prod_X_sub_C _), fun e u => tr ⟨e, u⟩⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin n → P.toSubgroup →* ℂ_[p], ∀ j t, l j t = Φ (β t) j j := ⟨fun j => ⟨⟨fun t => Φ (β t) j j, by simp⟩, fun x y => by
    simp only [Subgroup.coe_mul, map_mul, mul_apply]
    exact Finset.sum_eq_single j (fun k _ e => e.lt_or_gt.elim (fun e => mul_eq_zero_of_left (tr x x.2 e) _) fun e => mul_eq_zero_of_right _ (tr y y.2 e)) (by simp)⟩, fun _ _ => rfl⟩
  have x : ∀ s (N : ℕ) j k, hasPrimePowerDerivative p (fun t => Φ (β ((s ^ N) ^ p ^ t)) j k) ((1 : Matrix _ _ ℂ_[p]) j k) (N • Φ (lm p (β s)) j k) := fun s N j k => (exists_tendsto_baseChange_logarithm (t s)).elim fun A (a : hasPrimePowerDerivative p (β s ^ p ^ ·) 1 A) => by
    simpa [a.lm] using (a.pw N).lin (entryLinearMap ℂ_[p] _ j k ∘ₗ Φ.toLinearMap) (LinearMap.continuous_of_finiteDimensional _)
  have y : ∀ s N h j, hasPrimePowerDerivative p (l j ⟨s ^ N, h⟩ ^ p ^ ·) 1 _ := fun s N h j => (x s N j j).congr fun t => by beta_reduce; rw [← map_pow (l j), hl, one_apply_eq]; rfl
  refine ⟨fun j => (l j).toHomUnits.codRestrict _ fun e => ⟨_, by simpa using y e 1 (pow_mem e.2 1) j⟩, fun j e => Φ (lm p (β e)) j j, fun j => ⟨((Φ.toLinearMap.continuous_of_finiteDimensional.comp
    ((c.matrix_map (continuous_algebraMap ℚ_[p] ℂ_[p])).comp continuous_subtype_val)).matrix_elem j j).congr fun t => (hl j t).symm, fun e N h => congrArg ofAdd (y e N h j).lm⟩, fun e z => (exists_pow_mem_ne_zero P e).elim fun N h => ?_, fun e => ?_⟩
  · rw [show bc (μ e) = β e from rfl, rt _ fun j k o => (smul_eq_zero_iff_right h.1).1 ((x e N j k).mem ⊥ isClosed_singleton fun t => sub_eq_zero.2 ((tr _ (pow_mem h.2 _) o).trans (one_apply_ne' o.ne).symm))]; simp
  rw [RingHom.map_det, det_eq_prod_roots_charpoly, show (algebraMap _ _).mapMatrix (μ e) = β e from rfl, rt _ (tr e e.2), Subgroup.val_finset_prod, Units.coe_prod]
  exact Finset.prod_congr rfl fun j _ => hl j e
theorem exists_general_element_weight_zero_or_one (p2 : p ≠ 2) (n : ℕ → ℕ) (μ : ∀ i, E →* Matrix (Fin (n i)) (Fin (n i)) ℚ_[p]) (h : ∀ i, Continuous (μ i) ∧ (∀ e, Tendsto (fun k : ℕ => μ i e ^ p ^ k) atTop (𝓝 1)) ∧ ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (μ i e - 1))
    {R : ℕ → E → Multiset ℂ_[p]} (hR : R = fun i s => (lm p (bc (μ i s))).charpoly.roots) {s₁} {ψ : ℂ_[p] →+ ℝ} (a : ∀ i, ∀ z ∈ R i s₁, 1 ≤ ψ z) (n0 : n 0 ≠ 0) {u : E →* ℤ_[p]ˣ} (cu : Continuous u) {e} (ue : ¬ IsOfFinOrder (u e))
    (b : ∀ e, ¬ IsOfFinOrder (μ 0 e).det → ∃ (s : E) (φ : ℂ_[p] →+ ℂ_[p]), (∀ i, ∀ z ∈ R i s, φ z = 0 ∨ φ z = 1) ∧ ∃ z ∈ R 0 s, φ z = 1) :
    ∃ (s : E) (φ : ℂ_[p] →+ ℝ), ¬ IsOfFinOrder (u s) ∧ (∀ i, ∀ z ∈ R i s, z ≠ 0 ∧ (φ z = 0 ∨ φ z = 1)) ∧ ∃ z ∈ R 0 s, φ z = 1 := by
  choose ξ L x r d using fun i => exists_triangular_characters_log_roots_det P (h i).1 (h i).2.1 (h i).2.2
  simp only [hR, r, forall_exists_index, forall_apply_eq_imp_iff, exists_exists_eq_and] at a b ⊢
  obtain ⟨N, N0, m⟩ := exists_pow_mem_ne_zero P s₁
  obtain ⟨s₀, φ, b, j, c⟩ := b (s₁ ^ N) fun o => (isOfFinOrder_iff_pow_eq_one.1 o).elim fun M o => by
    have := congrArg (fun z => ψ (wL z).toAdd) (show (∏ j, ξ 0 j ⟨_, m⟩) ^ M = 1 from Subtype.ext (Units.ext (by rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, d, ← map_pow, o.2, map_one]; rfl)))
    simp only [map_pow, map_prod, (x _ _).2, toAdd_pow, toAdd_prod, toAdd_ofAdd, map_nsmul, map_sum, map_one, toAdd_one, map_zero] at this
    exact (nsmul_pos (Finset.sum_pos (fun j _ => nsmul_pos (one_pos.trans_le (a 0 j)) N0) ⟨⟨0, n0.pos⟩, Finset.mem_univ _⟩) o.1.ne').ne' this
  have : CompactSpace P.toSubgroup := isCompact_iff_compactSpace.1 P.isClosed.isCompact
  have : MeasureValuedCocycles.Pf P.toSubgroup := {}
  let H : ((Σ i, Fin (n i)) →₀ ℤ) × ℕ ⊕ ℕ → Subgroup P.toSubgroup := Sum.elim (fun k => ((k.1.prod fun j z => ξ j.1 j.2 ^ z) ^ k.2).ker) fun k => (u.comp P.toSubgroup.subtype ^ k).ker
  obtain ⟨s, g⟩ : ∃ s, ∀ k, s ∈ H k → IsOpen (H k : Set P.toSubgroup) := by_contra fun o => by
    push Not at o
    obtain ⟨k, t, v⟩ := nonempty_interior_of_iUnion_of_closed (f := fun k : {k // ¬ IsOpen (H k : Set P.toSubgroup)} => (H k : Set P.toSubgroup)) (by
      rintro ⟨k | k, _⟩
      · convert isClosed_eq ((continuous_finsetProd k.1.support fun j _ => (x j.1 j.2).1.zpow₀ (k.1 j) fun e => .inl (Units.ne_zero _)).pow k.2) (continuous_const (y := 1)) using 1
        exact Set.ext fun e => Subtype.ext_iff.trans (Units.ext_iff.trans (by simp [Finsupp.prod]))
      exact isClosed_eq ((cu.comp continuous_subtype_val).pow k) continuous_const) (Set.eq_univ_of_forall fun s => (o s).elim fun k v => Set.mem_iUnion.2 ⟨⟨k, v.2⟩, v.1⟩)
    exact k.2 ((H k).isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.1 v))
  replace g : ∀ k, s ∈ H k → ∀ e, ∃ N ≠ 0, ∃ h, ⟨e ^ (N : ℕ), h⟩ ∈ H k := fun k o e => (exists_pow_mem_ne_zero P e).elim fun N v => (exists_pow_mem_ne_zero ⟨_, g k o⟩ ⟨_, v.2⟩).elim fun M w =>
    ⟨N * M, mul_ne_zero v.1 w.1, pow_mul e N M ▸ pow_mem v.2 M, Set.mem_of_eq_of_mem (Subtype.ext (pow_mul e N M)) w.2⟩
  let l := fun e => (Finsupp.linearCombination ℤ fun j : Σ i, Fin (n i) => L j.1 j.2 e).toAddMonoidHom
  have y : ∀ (k : _ →₀ ℤ) e N h, (wL ((k.prod fun j z => ξ j.1 j.2 ^ z) ⟨e ^ N, h⟩)).toAdd = N • l e k := fun k e N h => by
    simp [l, Finsupp.prod, Finsupp.linearCombination_apply, Finsupp.sum, (x _ _).2, toAdd_prod, Finset.mul_sum, mul_left_comm]
  have z : ∀ e, (l s).ker ≤ (l e).ker := fun e k o => by
    obtain ⟨M, M0, v⟩ := exists_pow_eq_one_of_log_trivial p2 ((y k s 1 (pow_mem s.2 1)).trans ((one_smul ..).trans o))
    obtain ⟨N, N0, w, t⟩ := g (.inl (k, M)) (by simpa [H] using v) e
    (first | simpa using ((smul_eq_zero_iff_right N0).1 ((smul_eq_zero_iff_right M0).1 ((congrArg (M • ·) (y k e N w)).symm.trans (congrArg toAdd ((map_pow wL _ M).symm.trans ((congrArg wL t).trans (map_one wL))))))) | exact_mod_cast ((smul_eq_zero_iff_right N0).1 ((smul_eq_zero_iff_right M0).1 ((congrArg (M • ·) (y k e N w)).symm.trans (congrArg toAdd ((map_pow wL _ M).symm.trans ((congrArg wL t).trans (map_one wL))))))) | (convert ((smul_eq_zero_iff_right N0).1 ((smul_eq_zero_iff_right M0).1 ((congrArg (M • ·) (y k e N w)).symm.trans (congrArg toAdd ((map_pow wL _ M).symm.trans ((congrArg wL t).trans (map_one wL))))))) using 1 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (apply ((smul_eq_zero_iff_right N0).1 ((smul_eq_zero_iff_right M0).1 ((congrArg (M • ·) (y k e N w)).symm.trans (congrArg toAdd ((map_pow wL _ M).symm.trans ((congrArg wL t).trans (map_one wL))))))) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | exact fun _ => ((smul_eq_zero_iff_right N0).1 ((smul_eq_zero_iff_right M0).1 ((congrArg (M • ·) (y k e N w)).symm.trans (congrArg toAdd ((map_pow wL _ M).symm.trans ((congrArg wL t).trans (map_one wL))))))) | exact (((smul_eq_zero_iff_right N0).1 ((smul_eq_zero_iff_right M0).1 ((congrArg (M • ·) (y k e N w)).symm.trans (congrArg toAdd ((map_pow wL _ M).symm.trans ((congrArg wL t).trans (map_one wL))))))) :) | exact ((smul_eq_zero_iff_right N0).1 ((smul_eq_zero_iff_right M0).1 ((congrArg (M • ·) (y k e N w)).symm.trans (congrArg toAdd ((map_pow wL _ M).symm.trans ((congrArg wL t).trans (map_one wL))))))).symm)
  obtain ⟨τ, t⟩ := exists_addMonoidHom_factor_of_ker_le (Int.castAddHom ℂ_[p]) (Int.castAddHom ℝ) fun _ => by simp
  obtain ⟨θ, v⟩ := exists_addMonoidHom_factor_of_ker_le (l s) (τ.comp (φ.comp (l s₀))) fun k o => by simp [show l s₀ k = 0 from z s₀ o]
  replace v : ∀ i j, θ (L i j s) = τ (φ (L i j s₀)) := fun i j => by simpa [l] using v (.single ⟨i, j⟩ 1)
  replace t : τ 1 = 1 := by simpa using t 1
  refine ⟨s, θ, fun o => ?_, fun i j => ⟨fun o => ?_, (b i j).imp (fun o => by rw [v, o, map_zero]) fun o => by rw [v, o, t]⟩, j, by rw [v, c, t]⟩
  · obtain ⟨M, M0, o⟩ := isOfFinOrder_iff_pow_eq_one.1 o
    obtain ⟨N, N0, _, w⟩ := g (.inr M) o e
    exact ue (isOfFinOrder_iff_pow_eq_one.2 ⟨N * M, mul_pos N0.pos M0, by rw [pow_mul, ← map_pow]; exact w⟩)
  exact (one_pos.trans_le (a i j)).ne' (by rw [show L i j s₁ = 0 by simpa [l] using z s₁ (show Finsupp.single ⟨i, j⟩ 1 ∈ _ by simpa [l] using o), map_zero])
end ProPGrothendieck.SO.A.U
