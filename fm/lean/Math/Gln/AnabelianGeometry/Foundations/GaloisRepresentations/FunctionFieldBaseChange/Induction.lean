import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.CommonElement
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Induction.InducedMatrices
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.PolynomialLemmas
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.PurityGeneralLinear.Induction₄
open HE FunctionFieldLanglands CommonElement InducedMatrices ProductFormulaTraceTheory.InductionInGroup
theorem ind {R G : Type} [CommRing R] [Group G] {H : Subgroup G} {d : ℕ} {f : ProductFormulaTraceTheory.MatrixValuedFunction G R d} [H.FiniteIndex] (hf : ProductFormulaTraceTheory.IsMultiplicativeOn₄ H f) :
    ∃ U : G →* GL (Fin (H.index * d)) R, (∀ g, (∀ x, x⁻¹ * g * x ∈ H ∧ f (x⁻¹ * g * x) = 1) → U g = 1) ∧
    (∀ g (ι : Type) [Fintype ι] (y : ι → G) (m : ι → ℕ), IsCosetOrbitRepresentatives H g y m → (∀ i, m i ≠ 0) → (U g).val.charpolyRev = ∏ i, expand R (m i) (f ((y i)⁻¹ * g ^ m i * y i)).charpolyRev) ∧
    ∀ i j, ∃ x y a b, ∀ g, (U g).val i j = ex H f (x * g * y) a b := by
  have := Fintype.ofFinite (G ⧸ H)
  obtain ⟨q, h⟩ : ∃ q : G ⧸ H → G, IsLeftTransversal H q := ⟨Quotient.out, fun x => by
    simp only [← QuotientGroup.eq, QuotientGroup.out_eq']; exact existsUnique_eq⟩
  have h1 : ∀ x : G, x⁻¹ * 1 * x ∈ H ∧ f (x⁻¹ * 1 * x) = 1 := by simp [hf.1]
  let e : (G ⧸ H) × Fin d ≃ Fin (H.index * d) := Fintype.equivFinOfCardEq (by simp [Subgroup.index])
  let U : G →* Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) R := ⟨⟨bm H f q q, inducedBlockMatrix_eq_one h 1 h1⟩, fun a b => (inducedBlockMatrix_mul₃ hf _ h _ a b).symm⟩
  have hU : ∀ g (ι : Type) [Fintype ι] (r : ι → G), IsLeftTransversal H r → U g = bm H f q r g * bm H f r q 1 ∧
      bm H f r r g = bm H f r q 1 * bm H f q r g := fun g ι _ r hr => by
    rw [inducedBlockMatrix_mul₃ hf _ h, inducedBlockMatrix_mul₃ hf _ hr, mul_one, one_mul]; exact ⟨rfl, rfl⟩
  refine ⟨((reindexAlgEquiv R R e).toRingEquiv.toMonoidHom.comp U).toHomUnits, fun g hg => Units.ext ?_, fun g ι _ y m hr hm => ?_,
    fun i j => ⟨(q (e.symm i).1)⁻¹, q (e.symm j).1, (e.symm i).2, (e.symm j).2, fun g => rfl⟩⟩
  · change reindexAlgEquiv R R e (bm H f _ _ g) = 1
    rw [inducedBlockMatrix_eq_one h g hg, map_one]
  · obtain ⟨m, rfl⟩ : ∃ m' : ι → ℕ, m = fun i => m' i + 1 := ⟨fun i => m i - 1, funext fun i => by have := hm i; dsimp only; omega⟩
    change (reindex e e (U g)).charpolyRev = _
    rw [← reverse_charpoly, charpoly_reindex, reverse_charpoly, ← charpolyRev_induced_eq_prod_expand hf hr, (hU g _ _ (tv_pow_mul_of_rp hr)).1, (hU g _ _ (tv_pow_mul_of_rp hr)).2, charpolyRev, charpolyRev,
      Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul]
variable {K : Type} [Field K] {l : ℕ} [Fact l.Prime] {r : ℕ}
theorem rev (M : Matrix (Fin r) (Fin r) (LadicAlgebraicClosure₂ l)) : M.charpolyRev = eu M.charpoly.roots 1 := by
  rw [CharpolyRootsOfUnityProduct.charpolyRev_of M _ ((IsAlgClosed.splits _).eq_prod_roots_of_monic M.charpoly_monic), eu, pow_one]
theorem expand_eulerFactor (a : Multiset (LadicAlgebraicClosure₂ l)) (n m : ℕ) : expand (LadicAlgebraicClosure₂ l) n (eu a m) = eu a (n * m) := by
  simp [eu, map_multiset_prod, pow_mul]
theorem eval_inv_eu_eq_zero_iff (a : Multiset (LadicAlgebraicClosure₂ l)) {x : LadicAlgebraicClosure₂ l} (h : x ≠ 0) : (eu a 1).eval x⁻¹ = 0 ↔ x ∈ a := by
  simp [eu, eval_multiset_prod, sub_eq_zero, eq_mul_inv_iff_mul_eq₀ h]
def ez {H : Subgroup (GK K)} (ρ : H →* GL (Fin r) (LadicAlgebraicClosure₂ l)) : ProductFormulaTraceTheory.MatrixValuedFunction (GK K) (LadicAlgebraicClosure₂ l) r := fun g => if h : g ∈ H then (ρ ⟨g, h⟩).val else 0
theorem ez_apply_of_mem {H : Subgroup (GK K)} (ρ : H →* GL (Fin r) (LadicAlgebraicClosure₂ l)) {g} (h : g ∈ H) : ez ρ g = (ρ ⟨g, h⟩).val := dif_pos h
theorem gal (H : Subgroup (GK K)) [H.FiniteIndex] (hH : ProductFormulaTraceTheory.IsOpenGaloisSubgroup₂ H) (ρ : H →* GL (Fin r) (LadicAlgebraicClosure₂ l)) (c : Continuous fun g => (ρ g).val)
    (hE : ∃ E : IntermediateField ℚ_[l] (LadicAlgebraicClosure₂ l), FiniteDimensional ℚ_[l] E ∧ ∀ g i j, (ρ g).val i j ∈ E) :
    ∃ (n : ℕ) (U : Gal K l n), (∀ g, (∀ x, ∃ h, ρ ⟨x⁻¹ * g * x, h⟩ = 1) → U.ρ g = 1) ∧ (∀ g, (∀ x, ∃ h, HasFiniteOrderEigenvalues (ρ ⟨x⁻¹ * g * x, h⟩)) → HasFiniteOrderEigenvalues (U.ρ g)) ∧
      ∀ g : (⊤ : Subgroup (GK K)), (U.ρ g).val.charpolyRev = ProductFormulaTraceTheory.ik H ⊤ (ProductFormulaTraceTheory.k1 (ez ρ)) g := by
  have hm : ProductFormulaTraceTheory.IsMultiplicativeOn₄ H (ez ρ) := ⟨by rw [ez_apply_of_mem ρ H.one_mem]; exact congrArg Units.val ρ.map_one, fun g a h b => by
    rw [ez_apply_of_mem ρ a, ez_apply_of_mem ρ b, ez_apply_of_mem ρ (H.mul_mem a b)]; exact congrArg Units.val (ρ.map_mul ⟨g, a⟩ ⟨h, b⟩)⟩
  have ee : ex H (ez ρ) = ez ρ := funext fun g => by
    unfold ex ez; split_ifs <;> rfl
  have ce : Continuous (ez ρ) := continuous_iff_continuousAt.2 fun g => by
    by_cases h : g ∈ H
    · exact ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 (c.congr fun x => (ez_apply_of_mem ρ x.2).symm)) (IsOpen.mem_nhds hH h)
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [(H.isClosed_of_isOpen hH).isOpen_compl.mem_nhds h] with x hx using by rw [ez, dif_neg (show x ∉ H from hx)]
  obtain ⟨U, a, b, d⟩ := ind hm
  obtain ⟨E, fE, hE⟩ := hE
  refine ⟨_, ⟨U, continuous_matrix fun i j => ?_, E, fE, fun g i j => ?_⟩, fun g h => a g fun x => ?_, fun g h x hx => ?_, fun g => ?_⟩
  · obtain ⟨x, y, s, t, e⟩ := d i j
    simp only [e, ee]
    exact (ce.matrix_elem s t).comp (by fun_prop)
  · obtain ⟨x, y, s, t, e⟩ := d i j
    rw [e, ee, ez]
    split_ifs
    exacts [hE _ _ _, zero_mem _]
  · obtain ⟨m, e⟩ := h x
    exact ⟨m, by rw [ez_apply_of_mem ρ m, e]; rfl⟩
  · obtain ⟨ι, _, y, m, c, d, -⟩ := exists_ik_eq_prod_expand H ⟨g, trivial⟩
    have x0 : x ≠ 0 := fun e => LocalSystemEquidistribution.RealPushforwardRoots.nz _ (e ▸ hx)
    rw [← eval_inv_eu_eq_zero_iff _ x0, ← rev] at hx
    erw [b g ι y m c d] at hx
    rw [eval_prod, Finset.prod_eq_zero_iff] at hx
    obtain ⟨i, -, hx⟩ := hx
    obtain ⟨k, o⟩ := h (y i)
    rw [Nat.dvd_one.1 ((c.2.2 i 1).2 (by simpa using k)), expand_one, pow_one, rev, eval_inv_eu_eq_zero_iff _ x0, ez_apply_of_mem ρ k] at hx
    exact o x hx
  · obtain ⟨ι, _, y, m, c, d, e⟩ := exists_ik_eq_prod_expand H g
    rw [e]; exact b g ι y m c d
end PadicSections.G.PurityGeneralLinear.Induction₄
