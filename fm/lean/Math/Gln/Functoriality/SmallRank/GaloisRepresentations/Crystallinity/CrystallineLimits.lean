import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ArbitraryWeightStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZeroStatement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.Interpolation
section
open scoped Classical Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix Crystallinity.InterpolationAveraging Polynomial IsLocalRing
noncomputable section
namespace Crystallinity.LimitNormalForm
variable {l : ℕ} [Fact l.Prime] {N : ℕ} {H : Subgroup G}
theorem isUnit_sub_iff_residue_injective {a : Fin N → Ol l} : (∀ i j, i ≠ j → IsUnit (a i - a j)) ↔ Function.Injective fun i => residue (Ol l) (a i) := by
  simp only [← residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero]
  exact ⟨fun h i j e => by_contra fun c => h i j c e, fun h i j c e => c (h e)⟩
theorem sep_iff {y : Matrix (Fin N) (Fin N) (Ol l)} {a : Fin N → Ol l}
    (h : (y.map (algebraMap _ (Ql l))).charpoly = ∏ i, (X - C (a i : Ql l))) :
    (y.map (residue (Ol l))).charpoly.Separable ↔ ∀ i j, i ≠ j → IsUnit (a i - a j) := by
  have : y.charpoly = ∏ i, (X - C (a i)) := Polynomial.map_injective (algebraMap _ (Ql l)) Subtype.val_injective (by
    rw [← charpoly_map, h, Polynomial.map_prod]; simp)
  rw [charpoly_map, this, Polynomial.map_prod, isUnit_sub_iff_residue_injective, ← separable_prod_X_sub_C_iff]
  simp
theorem exists_conj_diagonal_distinct_residue {y : Matrix (Fin N) (Fin N) (Ol l)} (hs : (y.map (residue (Ol l))).charpoly.Separable) :
    ∃ (a : Fin N → Ol l) (Y : GL (Fin N) (Ql l)), (∀ i j, i ≠ j → IsUnit (a i - a j)) ∧
      Y.val * y.map (algebraMap _ (Ql l)) * Y⁻¹.val = diagonal fun i => (a i : Ql l) := by
  set z := y.map (algebraMap _ (Ql l)) with hz
  let e : z.charpoly.roots.ToType ≃ Fin N := Fintype.equivFinOfCardEq (by
    rw [Multiset.card_coe, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin])
  have h2 : ∀ i, z.charpoly.eval ((e.symm i : z.charpoly.roots.ToType) : Ql l) = 0 := fun i =>
    (mem_roots'.1 (Multiset.coe_mem (x := e.symm i))).2
  have : ∀ i, ∃ a : Ol l, algebraMap _ (Ql l) a = (e.symm i : z.charpoly.roots.ToType) := fun i =>
    IsIntegrallyClosed.algebraMap_eq_of_integral ⟨y.charpoly, charpoly_monic _, by
      rw [← eval_map, ← charpoly_map]; exact h2 i⟩
  choose α h1 using this
  change ∀ i, (α i : Ql l) = _ at h1
  have ha := (sep_iff (y := y) (a := α) (by
    simp only [h1]
    rw [e.symm.prod_comp fun x => X - C (x : Ql l), Finset.prod_eq_multiset_prod, Multiset.map_univ _ fun x => X - C x]
    exact (IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _))).1 hs
  simp only [← h1] at h2
  have : ∀ i, ∃ v ≠ 0, z *ᵥ v = (α i : Ql l) • v := fun i => by
    obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ _).symm.trans (h2 i))
    refine ⟨v, v0, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at hv
    rw [← hv]; ext j; simp [mulVec_diagonal]
  choose v v0 hv using this
  have inj : Function.Injective fun i => (α i : Ql l) := fun i j e => by_contra fun c =>
    (ha i j c).ne_zero (sub_eq_zero.2 (Subtype.ext e))
  have li := Module.End.eigenvectors_linearIndependent' (toLin' z) _ inj v fun i =>
    ⟨Module.End.mem_eigenspace_iff.2 (hv i), v0 i⟩
  obtain ⟨V, hV⟩ : IsUnit (Matrix.of v)ᵀ := linearIndependent_cols_iff_isUnit.1 li
  refine ⟨α, V⁻¹, ha, ?_⟩
  have : z * V.val = V.val * diagonal fun i => (α i : Ql l) := by
    ext i j
    rw [mul_diagonal, hV, mul_comm]
    exact congrFun (hv j) i
  rw [inv_inv, Matrix.mul_assoc, this, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
theorem y_res (s : Finset G) (c : G → Ol l) (ρ : Rep N (Ol l)) :
    (∑ g ∈ s, c g • (ρ g).val).map (residue (Ol l)) = ∑ g ∈ s, residue _ (c g) • (red ρ g).val := by
  ext i j
  simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]; rfl
theorem y_gen (s : Finset G) (c : G → Ol l) (ρ : Rep N (Ol l)) :
    (∑ g ∈ s, c g • (ρ g).val).map (algebraMap _ (Ql l)) = ∑ g ∈ s, c g • (gen ρ g).val := by
  ext i j
  simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]; rfl
theorem residuallyMultFree_of_diagonal {s : Finset G} (hs : ∀ g ∈ s, g ∈ H) {c : G → Ol l} {ρ : Rep N (Ol l)} {a : Fin N → Ol l}
    {Y : GL (Fin N) (Ql l)} (ha : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (h : Y.val * (∑ g ∈ s, c g • (gen ρ g).val) * Y⁻¹.val = diagonal fun i => (a i : Ql l)) : IsResiduallyMultiplicityFree H ρ := by
  refine ⟨Finsupp.onFinset s (fun g => if g ∈ s then residue _ (c g) else 0) fun g hg => by_contra fun c => hg (if_neg c),
    fun g hg => hs g (Finsupp.support_onFinset_subset hg), ?_⟩
  rw [Finsupp.onFinset_sum _ (by simp), Finset.sum_congr rfl fun g hg => by rw [if_pos hg], ← y_res]
  refine (sep_iff ?_).2 ha
  rw [y_gen, ← charpoly_diagonal, ← h, coe_units_inv, charpoly_units_conj]
theorem y_mem {Pt : Type} {τ : Pt → Rep N (Ql l)} (h : ∀ p, IsHom H (τ p)) {s : Finset G} (hs : ∀ g ∈ s, g ∈ H) (c : G → Ol l) :
    (fun p => ∑ g ∈ s, c g • (τ p g).val) ∈ ImageSpanAlgebra τ h := by
  convert sum_mem fun g hg => (ImageSpanAlgebra τ h).smul_mem (As_gen τ h (hs g hg)) (c g) using 1
  funext p
  simp
theorem trace_conj₂ (Y : GL (Fin N) (Ql l)) (τ : Rep N (Ql l)) (g) : (LocalLiftingRing.cj Y τ g).val.trace = (τ g).val.trace := by
  simp only [LocalLiftingRing.cj, Units.val_mul, trace_units_conj]
theorem nrm (hH : IsCompact (H : Set G)) {r : Rep N (Ol l)} (hr : IsRep H r) (hs : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen r)) (hm : IsResiduallyMultiplicityFree H r) :
    ∃ (r₀ : Rep N (Ol l)) (s : Finset G) (c : G → Ol l) (a : Fin N → Ol l) (κ : ℝ), IsRep H r₀ ∧ Iso H (gen r₀) (gen r) ∧
      (∀ g ∈ H, (r₀ g).val.trace = (r g).val.trace) ∧ (∀ g ∈ s, g ∈ H) ∧ (∀ i j, i ≠ j → IsUnit (a i - a j)) ∧
      (∑ g ∈ s, c g • (gen r₀ g).val = diagonal fun i => (a i : Ql l)) ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen r₀) ∧ 0 ≤ κ ∧ κ < 1 ∧
      ∀ g ∈ H, ∀ i j, (∀ g ∈ H, ∀ g' ∈ H, ‖(gen r₀ g).val i j * (gen r₀ g').val j i‖ < 1) → ‖(gen r₀ g).val i j‖ ≤ κ := by
  obtain ⟨y, y1, y2⟩ := hm
  choose c hc using fun g => residue_surjective (R := Ol l) (y g)
  obtain ⟨a, Y, ha, hY⟩ := exists_conj_diagonal_distinct_residue (y := ∑ g ∈ y.support, c g • (r g).val) (by
    rw [y_res]; simp only [hc]; exact y2)
  rw [y_gen] at hY
  have h0 := gen_hom hr.1
  have h3 := isHom_conjugate h0 Y
  have h4 := conj_mem_imageSpanAlgebra (fun _ => Y) _ (y_mem (τ := fun _ : Unit => gen r) (fun _ => h0) y1 c)
  simp only [hY] at h4
  obtain ⟨t, κ, t0, k0, k1, ht⟩ := scale₃ hH (idem ha (α := fun _ => a) (by simp) h4) () (continuousOn_conjugate hr.2 Y) fun g _ => by
    rw [trace_conj₂, TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr]; exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.prop _)
  obtain ⟨r₀, r1, r2⟩ := mkRep (isHom_conjugate h3 (dG t t0)) (continuousOn_conjugate (continuousOn_conjugate hr.2 Y) _) fun g hg i j => by
    rw [cj_dG_val_apply]; exact (ht g hg i j).1
  refine ⟨r₀, y.support, c, a, κ, r1, ⟨(dG t t0 * Y)⁻¹, fun g hg => ?_⟩, fun g hg => Subtype.ext ?_, y1, ha, ?_,
    fun V hV => ?_, k0, k1, fun g hg i j h => ?_⟩
  · rw [r2 g hg]; simp only [LocalLiftingRing.cj]; group
  · rw [← TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr, ← TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr, r2 g hg, trace_conj₂, trace_conj₂]
  · rw [Finset.sum_congr rfl fun g hg => by rw [r2 g (y1 g hg)]]
    have : ∑ g ∈ y.support, c g • (LocalLiftingRing.cj (dG t t0) (LocalLiftingRing.cj Y (gen r)) g).val =
        (dG t t0).val * (Y.val * (∑ g ∈ y.support, c g • (gen r g).val) * Y⁻¹.val) * (dG t t0)⁻¹.val := by
      simp only [LocalLiftingRing.cj, Units.val_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [this, hY]
    change diagonal t * _ * diagonal (fun i => (t i)⁻¹) = _
    simp only [diagonal_mul_diagonal]
    congr 1; funext i; field_simp [t0 i]
  · obtain ⟨V', a, b⟩ := semiS_cj₂ (semiS_cj₂ hs Y) (dG t t0) V fun g hg => r2 g hg ▸ hV g hg
    exact ⟨V', fun g hg => (r2 g hg).symm ▸ a g hg, b⟩
  · rw [r2 g hg, cj_dG_val_apply]
    refine (ht g hg i j).2 fun g hg g' hg' => ?_
    convert h g hg g' hg' using 2
    rw [r2 g hg, r2 g' hg', cj_dG_val_apply, cj_dG_val_apply]
    field_simp [t0 i, t0 j]
end Crystallinity.LimitNormalForm
end
end
section
open scoped Classical Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix Crystallinity.InterpolationAveraging Polynomial IsLocalRing
noncomputable section
namespace Crystallinity.LimitNormalForm
variable {l : ℕ} [Fact l.Prime] {N : ℕ} {H : Subgroup G}
theorem gen_le (r : Rep N (Ol l)) (g i j) : ‖(gen r g).val i j‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 ((r g).val i j).2
theorem blks {r : Rep N (Ol l)} {s : Finset G} {c : G → Ol l} {a : Fin N → Ol l} {κ : ℝ} (hr : IsHom H r)
    (hs : ∀ g ∈ s, g ∈ H) (ha : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (hy : ∑ g ∈ s, c g • (gen r g).val = diagonal fun i => (a i : Ql l)) (hS : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen r)) (k1 : κ < 1)
    (hκ : ∀ g ∈ H, ∀ i j, (∀ g ∈ H, ∀ g' ∈ H, ‖(gen r g).val i j * (gen r g').val j i‖ < 1) → ‖(gen r g).val i j‖ ≤ κ) :
    ∃ (Q : Type) (_ : Fintype Q) (β : Fin N → Q) (o : Q → Fin N) (η : ℝ), (∀ a, β (o a) = a) ∧
      (∀ i j, β i = β j → ∃ g ∈ H, ‖(gen r g).val i j‖ = 1) ∧
      (∀ i j, β i ≠ β j → ∀ g ∈ H, ∀ g' ∈ H, ‖(gen r g).val i j * (gen r g').val j i‖ < 1) ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ i j, ∀ g ∈ H, (gen r g).val i j ≠ 0 → ∃ g' ∈ H, η ≤ ‖(gen r g').val j i‖ := by
  have h4 := y_mem (τ := fun _ : Unit => gen r) (fun _ => gen_hom hr) hs c
  simp only [hy] at h4
  have he := idem ha (α := fun _ => a) (by simp) h4
  let R : Fin N → Fin N → Prop := fun i j => ∃ g ∈ H, ‖(gen r g).val i j‖ = 1
  have nR : ∀ i j, ¬ (R i j ∧ R j i) → ∀ g ∈ H, ∀ g' ∈ H, ‖(gen r g).val i j * (gen r g').val j i‖ < 1 :=
    fun i j h g hg g' hg' => by
      by_contra c
      rw [norm_mul, not_lt] at c
      exact h ⟨⟨g, hg, le_antisymm (gen_le _ _ _ _) (c.trans (mul_le_of_le_one_right (norm_nonneg _) (gen_le _ _ _ _)))⟩,
        ⟨g', hg', le_antisymm (gen_le _ _ _ _) (c.trans (mul_le_of_le_one_left (norm_nonneg _) (gen_le _ _ _ _)))⟩⟩
  have tr : ∀ i j k, R i j → R j k → R i k := by
    rintro i j k ⟨g, hg, e⟩ ⟨g', hg', e'⟩
    by_contra c
    have := As_tri (p := ()) he (fun g hg => hκ g hg i k (nR i k fun h => c h.1)) hg hg' j
    rw [e, e', one_mul] at this
    exact this.not_gt k1
  have rf : ∀ i, R i i := fun i => ⟨1, one_mem _, by simp [hom_one (gen_hom hr)]⟩
  let T : Setoid (Fin N) := ⟨fun i j => R i j ∧ R j i, fun i => ⟨rf i, rf i⟩, And.symm,
    fun x y => ⟨tr _ _ _ x.1 y.1, tr _ _ _ y.2 x.2⟩⟩
  have : ∀ x : {x : Fin N × Fin N // ∃ g ∈ H, (gen r g).val x.1 x.2 ≠ 0}, ∃ g ∈ H, 0 < ‖(gen r g).val x.1.2 x.1.1‖ :=
    fun ⟨x, g, hg, h⟩ => by simpa only [norm_pos_iff] using ss (p := ()) he hS hg h
  choose γ g1 g2 using this
  obtain ⟨η, e0, e1, e2⟩ := exists_pos_le_forall _ g2
  exact ⟨Quotient T, Fintype.ofFinite _, Quotient.mk T, Quotient.out, η, Quotient.out_eq, fun i j h => (Quotient.exact h).1,
    fun i j h => nR i j fun x => h (Quotient.sound x), e0, e1, fun i j g hg h => ⟨_, g1 ⟨(i, j), g, hg, h⟩, e2 _⟩⟩
theorem adp {Pt Q : Type} [Fintype Pt] {ρ : Pt → Rep N (Ol l)} {p₀ : Pt} {S : Subalgebra (Ol l) (Pt → Ql l)}
    {s : Finset G} {c : G → Ol l} {a : Fin N → Ol l} {β : Fin N → Q} {o : Q → Fin N} (hH : IsCompact (H : Set G))
    (hρ : ∀ p, IsRep H (ρ p)) (hS : ∀ f ∈ S, ∀ p, ‖f p - f p₀‖ < 1) (h1S : ∀ f ∈ S, ∀ p, ‖f p‖ ≤ 1)
    (ht : ∀ g ∈ H, (fun p => (gen (ρ p) g).val.trace) ∈ S) (hs : ∀ g ∈ s, g ∈ H) (ha : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (hy : ∑ g ∈ s, c g • (gen (ρ p₀) g).val = diagonal fun i => (a i : Ql l)) (ho : ∀ a, β (o a) = a)
    (b1 : ∀ i j, β i = β j → ∃ g ∈ H, ‖(gen (ρ p₀) g).val i j‖ = 1)
    (b2 : ∀ i j, β i ≠ β j → ∀ g ∈ H, ∀ g' ∈ H, ‖(gen (ρ p₀) g).val i j * (gen (ρ p₀) g').val j i‖ < 1) :
    (∀ p, IsResiduallyMultiplicityFree H (ρ p)) ∧ ∃ (Y : Pt → GL (Fin N) (Ql l)) (E : Q → Q → Set (Pt → Ql l)), Y p₀ = 1 ∧ (∀ a, E a a ⊆ S) ∧
      (∀ a b c, ∀ f ∈ E a b, ∀ g ∈ E b c, f * g ∈ E a c) ∧
      (∀ g ∈ H, ∀ i j, (fun p => (LocalLiftingRing.cj (Y p) (gen (ρ p)) g).val i j) ∈ E (β i) (β j)) ∧
      ∀ p ≠ p₀, ∃ κ < 1, ∀ g ∈ H, ∀ i j, β i ≠ β j → ‖(LocalLiftingRing.cj (Y p) (gen (ρ p)) g).val i j‖ ≤ κ := by
  have h0 := fun p => gen_hom (hρ p).1
  have y1 := y_mem h0 hs c
  have yi := As_int (τ := fun p => gen (ρ p)) (fun g _ p i j => gen_le _ _ _ _) _ y1
  choose α Y Y1 h1 h2 using diag (A := ImageSpanAlgebra _ h0) hS (As_tr (τ := fun p => gen (ρ p)) ht) y1 yi ha hy
  refine ⟨fun p => residuallyMultFree_of_diagonal hs (fun i j c => cong_unit (ha i j c) (h1 p i) (h1 p j)) (h2 p), ?_⟩
  have h3 := fun p => isHom_conjugate (h0 p) (Y p)
  have h4 := conj_mem_imageSpanAlgebra Y _ y1
  simp only [h2] at h4
  have he := idem ha h1 h4
  have hz : ∀ i j, β i = β j → ∃ F ∈ ImageSpanAlgebra _ h3, F p₀ i j = 1 := fun i j e => by
    obtain ⟨g, hg, e⟩ := b1 i j e
    obtain ⟨u, hu⟩ := (unit_of (x := (ρ p₀ g).val i j) e).exists_left_inv
    exact ⟨_, Subalgebra.smul_mem _ (As_gen _ h3 hg) u, by
      simp only [Pi.smul_apply, LocalLiftingRing.cj, Y1 p₀ rfl, one_mul, inv_one, mul_one]; exact congrArg Subtype.val hu⟩
  obtain ⟨δ, E, d0, d1, d2, d3, d4⟩ := exists_generalizedMatrixAlgebra (A := ImageSpanAlgebra _ h3) hS (As_tr fun g hg => by simpa only [trace_conj₂] using ht g hg) he β o
    (fun i => hz _ _ (ho _)) fun i => hz _ _ (ho _).symm
  let τ : Pt → Rep N (Ql l) := fun p => LocalLiftingRing.cj (dG (δ p) (d0 p)) (LocalLiftingRing.cj (Y p) (gen (ρ p)))
  have d5 : ∀ g ∈ H, ∀ i j, (fun p => (τ p g).val i j) ∈ E (β i) (β j) := fun g hg i j => by
    simpa only [τ, cj_dG_val_apply] using d4 _ (As_gen _ h3 hg) i j
  have τ0 : ∀ g i j, (τ p₀ g).val i j = (gen (ρ p₀) g).val i j := fun g i j => by
    simp only [τ, cj_dG_val_apply, d1]; simp [LocalLiftingRing.cj, Y1 p₀ rfl]
  have he' : ∀ i, (fun _ => single i i 1) ∈ ImageSpanAlgebra τ fun p => isHom_conjugate (h3 p) _ := fun i => by
    convert conj_mem_imageSpanAlgebra (fun p => dG (δ p) (d0 p)) _ (he i) using 2 with p
    change _ = diagonal (δ p) * _ * diagonal fun i => (δ p i)⁻¹
    rw [← diagonal_single, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext j; field_simp [d0 p j]
  choose t κ t0 k0 k1 hk using fun p => scale₃ hH he' p (continuousOn_conjugate (continuousOn_conjugate (hρ p).2 _) _) fun g hg => by
    rw [trace_conj₂, trace_conj₂]; exact h1S _ (ht g hg) p
  have n1 : ∀ p i j, β i = β j → ‖t p i‖ ≤ ‖t p j‖ := fun p i j e => by
    obtain ⟨g, hg, e'⟩ := b1 i j e
    have := (hk p g hg i j).1
    have m := d5 g hg i j
    rw [e] at m
    rwa [norm_mul, norm_mul, near (e' ▸ congrArg norm (τ0 g i j)) (hS _ (d2 _ m) p), mul_one, norm_inv, ← div_eq_mul_inv,
      div_le_one (norm_pos_iff.2 (t0 p j))] at this
  have n2 : ∀ p i, ‖t p (o (β i))‖ = ‖t p i‖ := fun p i => le_antisymm (n1 _ _ _ (ho _)) (n1 _ _ _ (ho _).symm)
  let T : Pt → Q → Ql l := fun p a => if p = p₀ then 1 else t p (o a)
  have T0 : ∀ p a, T p a ≠ 0 := fun p a => by simp only [T]; split_ifs; exacts [one_ne_zero, t0 _ _]
  have en : ∀ p g i j, (LocalLiftingRing.cj (dG (fun i => T p (β i)) (fun i => T0 p _) * (dG (δ p) (d0 p) * Y p)) (gen (ρ p)) g).val i j =
      T p (β i) * (τ p g).val i j * (T p (β j))⁻¹ := fun p g i j => by
    rw [← cj_dG_val_apply (fun i => T p (β i)) (fun i => T0 p _)]; simp only [τ, LocalLiftingRing.cj]; group
  refine ⟨fun p => dG (fun i => T p (β i)) (fun i => T0 p _) * (dG (δ p) (d0 p) * Y p),
    fun a b => {f | (fun p => (T p a)⁻¹ * f p * T p b) ∈ E a b}, ?_, fun a f hf => ?_, fun a b c f hf g hg => ?_,
    fun g hg i j => ?_, fun p hp => ⟨κ p, k1 p, fun g hg i j e => ?_⟩⟩
  · simp only [Y1 p₀ rfl, mul_one]
    exact Units.ext (by simp [dG, T, show δ p₀ = fun _ => 1 from funext d1])
  · convert d2 a hf using 2 with p
    field_simp [T0 p a]
  · change _ ∈ E a c
    convert d3 _ _ _ _ hf _ hg using 2 with p
    simp only [Pi.mul_apply]
    field_simp [T0 p b]
  · change _ ∈ E _ _
    convert d5 g hg i j using 2 with p
    beta_reduce
    rw [en]
    field_simp [T0 p (β i), T0 p (β j)]
  · refine le_trans (le_of_eq ?_) ((hk p g hg i j).2 fun g hg g' hg' => ?_)
    · beta_reduce
      rw [en]
      simp only [T, if_neg hp, norm_mul, norm_inv, n2]
    · have := hS _ (d2 _ (d3 _ _ _ _ (d5 g hg i j) _ (d5 g' hg' j i))) p
      simp only [Pi.mul_apply, τ0] at this
      rw [← sub_add_cancel (_ * _) ((gen (ρ p₀) g).val i j * (gen (ρ p₀) g').val j i)]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt this (b2 i j e g hg g' hg'))
end Crystallinity.LimitNormalForm
end
end
section
open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPolynomial Filter Topology TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra HilbertGaloisRepresentation.A.PolynomialEvaluation
noncomputable section
namespace Crystallinity.InterpolationAveraging
variable {l : ℕ} [Fact l.Prime] {N b : ℕ} {k : Fld} {P : Ideal Zb}
theorem lim (t : At l k P) {r : Rep N (Ol l)} (hr : IsRep (loc k P) r)
    (h : ∀ m : ℕ, ∃ (X : Type) (_ : Finite X) (σ : X → Rep N (Ol l)) (x₀ : X) (Gd : X → Prop)
      (U : Subring (X → Ql l)) (ε : ℝ), 0 < ε ∧ (∀ x, σ x ∈ Lifts (loc k P) (red r)) ∧
      (∀ g ∈ loc k P, σ x₀ g = r g) ∧ (∀ x, Gd x → TameTaylorWilesSystems.Box N b k P (σ x)) ∧ (∀ c : Ol l, (fun _ => (c : Ql l)) ∈ U) ∧
      (∀ g ∈ loc k P, ∀ i j, (fun x => (gen (σ x) g).val i j) ∈ U) ∧
      ∀ F ∈ U, (∀ x, Gd x → ‖F x‖ < ε) → ‖F x₀‖ ≤ ‖(l : Ql l)‖ ^ m) : TameTaylorWilesSystems.Box N b k P r := by
  have gl := goodLoc l k P Fact.out t.1 t.2.1
  have rl : r ∈ Lifts (loc k P) (red r) := ⟨hr, fun _ _ => rfl⟩
  obtain ⟨E₁, f₁, -, o⟩ := alg.over_lift gl rl
  obtain ⟨E₂, f₂, lg⟩ := largeEx l k P t.1
  have fd := fd_sup' f₁ f₂
  obtain ⟨R, u, U⟩ := univ_exists l N _ k P _ fd t.1 t.2.1 (o.mono le_sup_left)
  obtain ⟨I, hq, -⟩ := PerfectRingCohomology.boxCrystallineQuotientExists_holds N l k P _ _ R u b ⟨t, fd, lg.mono le_sup_right, U⟩
  obtain ⟨x₀, hx₀⟩ := alg.pt_ex fd gl U rl
  refine (hq.pts x₀ r hx₀).1 fun y hy => ?_
  suffices a : ∀ m : ℕ, ‖x₀ y‖ ≤ ‖(l : Ql l)‖ ^ m from norm_le_zero_iff.1
    (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) UnitarySimilitudeShimura.IdempotentLifting₂.l_lt) a)
  intro m
  obtain ⟨X, _, σ, p₀, Gd, V, ε, e0, h1, h2, h3, h4, h5, he⟩ := h m
  choose x hx using fun p => alg.pt_ex fd gl U (h1 p)
  obtain rfl : x₀ = x p₀ := alg.pt_uniq fd gl.1 U hx₀ (hx p₀) fun g hg => (h2 g hg).symm
  obtain ⟨n, hn⟩ := (eventually_all.2 fun p => small fd (x p) (lt_min e0 (UnitarySimilitudeShimura.IdempotentLifting₂.l_pos (l := l) m))).exists
  obtain ⟨a, ha, hya⟩ := (alg.extendedUniversalProperty₂ l N _ _ _ R u fd gl.1 U).1 y n
  have : (fun p => x p a) ∈ V := by
    clear hya
    induction ha using Algebra.adjoin_induction with
    | mem z h =>
      obtain ⟨g, hg, i, j, rfl⟩ := h
      convert h5 g hg i j using 2
      exact congrArg (fun M => M.val i j) (hx _ g hg)
    | algebraMap o => simp only [AlgHom.commutes]; exact h4 ⟨o, o.2.2⟩
    | add y z _ _ a b => simp only [map_add]; exact add_mem a b
    | mul y z _ _ a b => simp only [map_mul]; exact mul_mem a b
  have := he _ this fun j hj => by
    have z : x j y = 0 := (hq.pts _ _ (hx j)).2 (h3 j hj) hy
    have := (hn j _ hya).trans_le (min_le_left _ _)
    rwa [map_sub, z, zero_sub, norm_neg] at this
  rw [← sub_add_cancel y a, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((hn p₀ _ hya).trans_le (min_le_right _ _)).le this)
theorem box_of_generic_iso (t : At l k P) {σ σ' : Rep N (Ol l)} (r : IsRep (loc k P) σ)
    (r' : IsRep (loc k P) σ') (e : Iso (loc k P) (gen σ) (gen σ')) (h : TameTaylorWilesSystems.Box N b k P σ) : TameTaylorWilesSystems.Box N b k P σ' :=
  have a := PadicHodge.laws'.res N l k k P σ σ' t t le_rfl r r' e
  ⟨a.1 h.1, h.2.imp fun M m => ⟨a.2 M m.1, m.2⟩⟩
open PadicHodge PH PadicHodge.W PadicHodge.G BreuilKisin PerfectRingCohomology PerfectRingCohomology.PhiModuleAlgebra UnitaryTraceFormula.HeckePolynomialLimits in
theorem box_sub {r : Rep N (Ol l)} {c : Rep 1 (Ol l)} (hr : IsRep (loc k P) r)
    (h : TameTaylorWilesSystems.Box (N + 1) b k P (directSumWithCharacter r c)) : TameTaylorWilesSystems.Box N b k P r := by
  obtain ⟨⟨L, h1⟩, M, ⟨-, h2⟩, h3⟩ := h
  have hl : Loc l k P r := ⟨L.1, L.2.1, L.2.2.1, hr⟩
  let ι := LinearMap.toMatrix' (e₀ (Ql l) N)
  let q := LinearMap.toMatrix' (pj (Ql l) N)
  have e1 : q * ι = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext pj_comp_inclusion_eq_self)
  have e2 : ∀ j g, (localPullbackRep j (directSumWithCharacter r c) g).val * ι = ι * (localPullbackRep j r g).val := fun j g => by
    refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ι, LinearMap.toMatrix'_mulVec, localPullbackRep, generic_directSumWithCharacter_val, blk_e0]
  have c1 : ∀ j, Ind j P → Crys (localGaloisComap j k P) (localPullbackRep j r) := fun j hj =>
    (isCrystallineWithWeights_subrep (S := Set.univ) e1 (fun g _ => e2 j g) ⟨h1 j hj, fun _ _ _ => trivial⟩).1
  have : ∀ j, ∃ M, Ind j P → HasHT (localGaloisComap j k P) (localPullbackRep j r) 1 M ∧ ∀ a ∈ M, 0 ≤ a ∧ a ≤ (b : ℤ) := fun j => by
    by_cases hj : Ind j P
    · obtain ⟨M', -, hM⟩ := ((local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws l).cris_dR _ _ _ (c1 j hj))).2 1
      refine ⟨M', fun _ => ⟨hM, fun i hi => h3 j hj i ?_⟩⟩
      rw [← Multiset.count_ne_zero, hM] at hi
      obtain ⟨a, ha⟩ := exists_hb_of_crys (h1 j hj) 1
      obtain ⟨a', ha'⟩ := exists_hb_of_crys (c1 j hj) 1
      obtain ⟨s, rfl⟩ := (GaloisInvariantsOfPeriods.wt_ne (ha'.has (c1 j hj).1) i).1 hi
      rw [← Multiset.count_ne_zero, (h2 j hj).2]
      exact (GaloisInvariantsOfPeriods.wt_ne (ha.has (h1 j hj).1) _).2 (hb_sub (c1 j hj).1.1 ha ha' e1 (fun g _ => e2 j g) s)
    · exact ⟨0, fun a => (hj a).elim⟩
  choose M' h4 using this
  exact ⟨⟨hl, c1⟩, M', ⟨hl, fun j hj => ⟨(local_admissibility_laws l).cris_dR _ _ _ (c1 j hj), (h4 j hj).1⟩⟩, fun j hj => (h4 j hj).2⟩
theorem lim1 : CrystallineLimitOfResiduallyIrreducible := by
  intro l _ N b k _ P r hP hl hN hr hI h
  have t : At l k P := ⟨inferInstance, hP, hl⟩
  have lo : loc k P ≤ Gal k := inf_le_right
  refine lim t (hr.mono lo) fun m => ?_
  obtain ⟨J, _, ρ, D, hD, hc, h1, h2⟩ := h m
  obtain ⟨ε, e0, he⟩ := (rel_of hD hc (fun j => (h1 j).1) hr h2).loc
  let J' := {j // ∀ g ∈ (Gal k : Set G), (red (ρ j) g).val.trace = (red r g).val.trace}
  let ρ' : Option J' → Rep N (Ol l) := fun p => p.elim r fun j => ρ j
  have hρ' : ∀ p, IsRep (Gal k) (ρ' p) := by rintro (_ | j); exacts [hr, (h1 j).1]
  obtain ⟨Y, Y1, hY⟩ := core ρ' none hN hρ' hI (by rintro (_ | j); exacts [fun _ _ => rfl, j.2])
  have rp : ∀ p, IsRep (loc k P) (cj (Y p) (ρ' p)) := fun p => isRep_conjRep₂ ((hρ' p).mono lo) _
  refine ⟨Option J', inferInstance, fun p => cj (Y p) (ρ' p), none, (· ≠ none), S (Gal k) ρ', ε, e0,
    fun p => ⟨rp p, fun g hg => (hY g (lo hg)).1 p⟩, fun g _ => by simp [cj, Y1, ρ'], ?_, S_const _ _,
    fun g hg => (hY g (lo hg)).2, ?_⟩
  · rintro (_ | j) hj
    · exact (hj rfl).elim
    refine box_iso t ((h1 j).1.mono lo) (rp (some j)) ⟨Y (some j), fun _ _ => rfl⟩ ((h1 j).2 (hI.iso
      ⟨(Matrix.GeneralLinearGroup.map (residue (Ol l)) (Y (some j)))⁻¹, fun g hg => ?_⟩))
    have : red (cj (Y (some j)) (ρ j)) g = red r g := (hY g hg).1 (some j)
    rw [← this]; simp only [red, cj, map_mul, map_inv]; group
  · rintro _ ⟨Q, rfl⟩ hQ
    exact he Q fun j => hQ (some j) (by simp)
end Crystallinity.InterpolationAveraging
end
end
section
open scoped Classical Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Filter Topology TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra HilbertGaloisRepresentation.A.PolynomialEvaluation UnitaryTraceFormula.HeckePolynomialLimits
noncomputable section
namespace Crystallinity.InterpolationAveraging
variable {l : ℕ} [Fact l.Prime] {N b : ℕ} {k : Fld} {P : Ideal Zb}
theorem S_cong {H : Set G} {Pt : Type} {ρ : Pt → Rep N (Ol l)} {p₀ : Pt}
    (h : ∀ p, ∀ g ∈ H, (red (ρ p) g).val.trace = (red (ρ p₀) g).val.trace) : ∀ f ∈ S H ρ, ∀ p, ‖f p - f p₀‖ < 1 := by
  rintro _ ⟨Q, rfl⟩ p
  have : (residue (Ol l)).comp (MvPolynomial.eval fun g : H => (ρ p g).val.trace) =
      (residue (Ol l)).comp (MvPolynomial.eval fun g : H => (ρ p₀ g).val.trace) :=
    MvPolynomial.ringHom_ext (by simp) fun g => by simpa [res_tr] using h p g g.2
  exact (res_iff (x := _ - _)).1 ((map_sub _ _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun this Q)))
theorem mon {Pt : Type} {S : Subring (Pt → Ql l)} {B C : Set (Pt → Ql l)} {M : ℕ} {ω : Ql l} :
    (∀ f ∈ S, (fun x => f x.1) ∈ Mon S B C M ω) ∧ (∀ f ∈ B, (fun x => ω⁻¹ ^ x.2.val * f x.1) ∈ Mon S B C M ω) ∧
    ∀ f ∈ C, (fun x => ω ^ x.2.val * f x.1) ∈ Mon S B C M ω :=
  ⟨fun f h => ⟨0, 0, f, by simpa using h, by simp⟩,
    fun f h => ⟨1, 0, f, ⟨1, one_mem S, f, by simpa using h, one_mul f⟩, by simp⟩,
    fun f h => ⟨0, 1, f, ⟨1, one_mem S, f, by simpa using h, one_mul f⟩, by simp⟩⟩
theorem trace_directSum (r : Rep N (Ol l)) (c : Rep 1 (Ol l)) (g) :
    (directSumWithCharacter r c g).val.trace = (r g).val.trace + (c g).val.trace := by
  change (blk _ _).trace = _
  simp [Matrix.trace, Fin.sum_univ_castSucc]
theorem lim2 : CrystallineLimitWithCharacter := by
  intro l _ N b k _ P r c hP hl hN hr hc hI h
  have t : At l k P := ⟨inferInstance, hP, hl⟩
  have lo : loc k P ≤ Gal k := inf_le_right
  have hR := isRep_directSumWithCharacter hr hc
  refine box_sub (c := c) (hr.mono lo) (lim t (hR.mono lo) fun m => ?_)
  obtain ⟨J, _, ρ, D, hD, hcl, h1, h2⟩ := h m
  simp only [← trace_directSum] at h2
  obtain ⟨ε, e0, he⟩ := (rel_of hD hcl (fun j => (h1 j).1) hR h2).loc
  let J' := {j // ∀ g ∈ (Gal k : Set G), (red (ρ j) g).val.trace = (red (directSumWithCharacter r c) g).val.trace}
  let ρ' : Option J' → Rep (N + 1) (Ol l) := fun p => p.elim (directSumWithCharacter r c) fun j => ρ j
  have hρ' : ∀ p, IsRep (Gal k) (ρ' p) := by rintro (_ | j); exacts [hR, (h1 j).1]
  have hS := S_cong (H := Gal k) (ρ := ρ') (p₀ := none) (by rintro (_ | j); exacts [fun _ _ => rfl, j.2])
  obtain ⟨Y, τ, Y1, hτ, s1, s2, s3⟩ := adapt (H := Gal k) (ρ := ρ') (p₀ := none) (c := c)
    (S := { (S (Gal k) ρ').toSubsemiring with algebraMap_mem' := S_const _ _ }) hN (fun p => (hρ' p).1) hr.1 hI rfl hS
    fun g hg => ⟨MvPolynomial.X ⟨g, hg⟩, funext fun p => (ev_X _ _ _).trans (gen_tr _ _).symm⟩
  change ∀ g ∈ Gal k, _ ∈ S (Gal k) ρ' at s1
  change ∀ g ∈ Gal k, ∀ i ≠ _, ∀ j ≠ _, _ ∈ S (Gal k) ρ' at s2
  change ∀ g ∈ Gal k, ∀ g' ∈ Gal k, ∀ i ≠ _, ∀ j ≠ _, _ ∈ S (Gal k) ρ' at s3
  set w := Fin.last N
  have t0 : τ none = gen (directSumWithCharacter r c) := by rw [hτ, Y1]; funext g; simp [cj, ρ']
  have z : ∀ g, ∀ i ≠ w, (τ none g).val i w = 0 ∧ (τ none g).val w i = 0 := fun g i hi => by
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    simp [t0, generic_directSumWithCharacter_val, w]
  have tc : ∀ p, ContinuousOn (fun g => (τ p g).val) (Gal k) := fun p => hτ p ▸ continuousOn_conjugate (hρ' p).2 _
  have th : ∀ p, IsHom (Gal k) (τ p) := fun p => hτ p ▸ isHom_conjugate (gen_hom (hρ' p).1) _
  obtain ⟨u, κ, u0, k0, k1, hu⟩ := scal (w := w) (o := (⟨0, by omega⟩ : Fin N).castSucc) (isClosed_Gal k).isCompact
    (Fin.castSucc_lt_last _).ne tc fun g hg g' hg' i hi j hj p => by
      simpa [(z g i hi).1] using hS _ (s3 g hg g' hg' i hi j hj) p
  obtain ⟨M, ω, hω, M1, kM⟩ := root (l := l) κ ε k0 k1 e0
  have w0 : ω ≠ 0 := hω.ne_zero M.succ_ne_zero
  have w1 : ‖ω‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) M.succ_ne_zero).1 (by
    rw [← norm_pow, hω.pow_eq_one, norm_one])
  let δ : Option J' × Fin (M + 1) → Fin (N + 1) → Ql l := fun x i => if i = w then u x.1 * ω ^ x.2.val else 1
  have d0 : ∀ x i, δ x i ≠ 0 := fun x i => by
    simp only [δ]; split_ifs; exacts [mul_ne_zero (u0 _) (pow_ne_zero _ w0), one_ne_zero]
  let τ' := fun x => cj (dG (δ x) (d0 x)) (τ x.1)
  have a1 : ∀ x g, (τ' x g).val w w = (τ x.1 g).val w w := fun x g => by
    rw [cj_dG_val_apply, mul_right_comm, mul_inv_cancel₀ (d0 _ _), one_mul]
  have a2 : ∀ x g, ∀ i ≠ w, ∀ j ≠ w, (τ' x g).val i j = (τ x.1 g).val i j := fun x g i hi j hj => by
    rw [cj_dG_val_apply]; simp [δ, hi, hj]
  have a3 : ∀ x g, ∀ i ≠ w, (τ' x g).val i w = ω⁻¹ ^ x.2.val * ((τ x.1 g).val i w * (u x.1)⁻¹) := fun x g i hi => by
    rw [cj_dG_val_apply]; simp only [δ, if_neg hi, if_true]; ring
  have a4 : ∀ x g, ∀ i ≠ w, (τ' x g).val w i = ω ^ x.2.val * (u x.1 * (τ x.1 g).val w i) := fun x g i hi => by
    rw [cj_dG_val_apply]; simp only [δ, if_neg hi, if_true]; ring
  choose σ σ1 σ2 σ3 using fun x => lift_of (R := directSumWithCharacter r c) (τ := τ' x) (isHom_conjugate (th _) _) (continuousOn_conjugate (tc _) _)
    fun g hg i j => by
      rw [← t0]
      by_cases hi : i = w <;> by_cases hj : j = w
      · rw [hi, hj, a1]; exact hS _ (s1 g hg) _
      · rw [hi, a4 _ _ _ hj, (z g j hj).2, sub_zero, norm_mul, norm_pow, w1, one_pow, one_mul]
        exact (hu g hg j hj _).2.trans_lt k1
      · rw [hj, a3 _ _ _ hi, (z g i hi).1, sub_zero, norm_mul, norm_pow, norm_inv, w1, inv_one, one_pow, one_mul]
        exact (hu g hg i hi _).1.trans_lt k1
      · rw [a2 _ _ _ hi _ hj]; exact hS _ (s2 g hg i hi j hj) _
  let B : Set (Option J' → Ql l) := {f | ∃ g ∈ Gal k, ∃ i ≠ w, f = fun p => (τ p g).val i w * (u p)⁻¹}
  let C : Set (Option J' → Ql l) := {f | ∃ g ∈ Gal k, ∃ i ≠ w, f = fun p => u p * (τ p g).val w i}
  obtain ⟨m1, m2, m3⟩ := mon (S := S (Gal k) ρ') (B := B) (C := C) (M := M + 1) (ω := ω)
  refine ⟨Option J' × Fin (M + 1), inferInstance, σ, (none, 0), (·.1 ≠ none),
    Subring.closure (Mon (S (Gal k) ρ') B C (M + 1) ω : Set _), (κ ^ (M + 1) + ε) / 2, by positivity,
    fun x => ⟨(σ1 x).mono lo, fun g hg => σ2 x g (lo hg)⟩, fun g hg => gen_inj ((σ3 _ g (lo hg)).trans ?_), ?_,
    fun a => Subring.subset_closure (m1 _ (S_const _ _ a)), fun g hg i j => Subring.subset_closure ?_, fun F hF hs => ?_⟩
  · change _ = gen (directSumWithCharacter r c) g
    rw [← t0]
    refine Units.ext (Matrix.ext fun i j => ?_)
    by_cases hi : i = w <;> by_cases hj : j = w
    · rw [hi, hj, a1]
    · rw [hi, a4 _ _ _ hj, (z g j hj).2]; simp
    · rw [hj, a3 _ _ _ hi, (z g i hi).1]; simp
    · rw [a2 _ _ _ hi _ hj]
  · rintro ⟨_ | j, s⟩ hj
    · exact (hj rfl).elim
    refine box_of_generic_iso t ((h1 j).1.mono lo) ((σ1 _).mono lo) ⟨dG _ (d0 (some j, s)) * Y (some j), fun g hg => ?_⟩ (h1 j).2
    rw [σ3 _ g (lo hg)]
    simp only [τ', hτ, cj, ρ', Option.elim]; group
  · have hg := lo hg
    simp only [σ3 _ g hg]
    by_cases hi : i = w <;> by_cases hj : j = w
    · simp only [hi, hj, a1]; exact m1 _ (s1 g hg)
    · simp only [hi, a4 _ _ _ hj]; exact m3 _ ⟨g, hg, j, hj, rfl⟩
    · simp only [hj, a3 _ _ _ hi]; exact m2 _ ⟨g, hg, i, hi, rfl⟩
    · simp only [a2 _ _ _ hi _ hj]; exact m1 _ (s2 g hg i hi j hj)
  · obtain ⟨_, ⟨Q, rfl⟩, q1, q2⟩ := avg (p₀ := none) 0 hω k0 k1.le (by rintro _ ⟨Q, rfl⟩ p; exact ev_le _ _ _)
      (by
        rintro _ ⟨_, ⟨g, hg, i, hi, rfl⟩, _, ⟨g', hg', j, hj, rfl⟩, rfl⟩
        convert s3 g hg g' hg' i hi j hj using 1
        refine Iff.of_eq (congrArg (· ∈ S (Gal k) ρ') (funext fun p => ?_))
        simp only [Pi.mul_apply]
        field_simp [u0 p])
      (by rintro _ ⟨g, hg, i, hi, rfl⟩; exact ⟨by simp [(z g i hi).1], fun p => (hu g hg i hi p).1⟩)
      (by rintro _ ⟨g, hg, i, hi, rfl⟩; exact ⟨by simp [(z g i hi).2], fun p => (hu g hg i hi p).2⟩) hF
    rw [← q1]
    refine he Q fun j => ?_
    have a := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.univ) (f := fun s => F (some j, s))
      (by positivity) fun s _ => (hs (some j, s) (by simp)).le
    have b := IsUltrametricDist.norm_add_le_max (∑ s, F (some j, s))
      (-(∑ s, F (some j, s) - ((M + 1 : ℕ) : Ql l) * ev (Gal k) (ρ j) Q))
    rw [norm_neg, neg_sub, add_sub_cancel, norm_mul, M1, one_mul] at b
    exact b.trans_lt (max_lt (a.trans_lt (by linarith)) ((q2 (some j)).trans_lt kM))
end Crystallinity.InterpolationAveraging
namespace Crystallinity
theorem crystallineLimitIrreducible_holds : CrystallineLimitOfResiduallyIrreducible := InterpolationAveraging.lim1
theorem crystallineLimitWithCharacter_holds : CrystallineLimitWithCharacter := InterpolationAveraging.lim2
end Crystallinity
end
end
section
open scoped Classical Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Filter Topology TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra HilbertGaloisRepresentation.A.PolynomialEvaluation UnitaryTraceFormula.HeckePolynomialLimits Crystallinity.InterpolationAveraging
noncomputable section
namespace Crystallinity.LimitNormalForm
theorem crystallineLimitMultFree₂ : CrystallineLimitMultFree := by
  intro l _ N b k _ P r' hP hl hN hr' hss hm h
  have t : At l k P := ⟨inferInstance, hP, hl⟩
  have lo : loc k P ≤ Gal k := inf_le_right
  have hH := (isClosed_Gal k).isCompact
  obtain ⟨r, s, c, a, κ₀, hr, ⟨Y₀, hY₀⟩, htr, hs, ha, hy, hss, q0, q1, hq⟩ := nrm hH hr' hss hm
  refine box_of_generic_iso t (hr.mono lo) (hr'.mono lo) ⟨Y₀, fun g hg => hY₀ g (lo hg)⟩ (lim t (hr.mono lo) fun m => ?_)
  obtain ⟨Q, _, β, o, η, ho, b1, b2, η0, η1, hη⟩ := blks hr.1 hs ha hy hss q1 hq
  obtain ⟨ν, hν⟩ := exists_pow_lt_of_lt_one (UnitarySimilitudeShimura.IdempotentLifting₂.l_pos (l := l) m) q1
  obtain ⟨m', hm'⟩ := exists_pow_lt_of_lt_one (mul_pos (UnitarySimilitudeShimura.IdempotentLifting₂.l_pos (l := l) m) (pow_pos η0 ν)) (ll (l := l))
  obtain ⟨J, _, ρ, D, hD, hcl, h1, h2⟩ := h m'
  rw [← show (fun g : D => (r g).val.trace) = fun g : D => (r' g).val.trace from funext fun g => htr g (hD g.2)] at h2
  obtain ⟨ε, e0, he⟩ := (rel_of hD hcl (fun j => (h1 j).1) hr h2).loc
  let J' := {j // ∀ g ∈ (Gal k : Set G), (red (ρ j) g).val.trace = (red r g).val.trace}
  let ρ' : Option J' → Rep N (Ol l) := fun p => p.elim r fun j => ρ j
  have hρ' : ∀ p, IsRep (Gal k) (ρ' p) := by rintro (_ | j); exacts [hr, (h1 j).1]
  have hS := S_cong (H := Gal k) (ρ := ρ') (p₀ := none) (by rintro (_ | j); exacts [fun _ _ => rfl, j.2])
  have hS1 : ∀ f ∈ S (Gal k) ρ', ∀ p, ‖f p‖ ≤ 1 := by rintro _ ⟨Q, rfl⟩ p; exact ev_le _ _ _
  obtain ⟨rm, Y, E, Y1, s1, s2, s3, s4⟩ := adp (ρ := ρ') (p₀ := none)
    (S := { (S (Gal k) ρ').toSubsemiring with algebraMap_mem' := S_const _ _ }) hH hρ' hS hS1
    (fun g hg => ⟨MvPolynomial.X ⟨g, hg⟩, funext fun p => (ev_X _ _ _).trans (gen_tr _ _).symm⟩) hs ha hy ho b1 b2
  change ∀ a, E a a ⊆ S (Gal k) ρ' at s1
  obtain ⟨τ, hτ⟩ : ∃ τ : Option J' → Rep N (Ql l), ∀ p, τ p = cj (Y p) (gen (ρ' p)) := ⟨_, fun _ => rfl⟩
  simp only [← hτ] at s3 s4
  have t0 : τ none = gen r := by rw [hτ, Y1]; funext g; simp [cj, ρ']
  have tc : ∀ p, ContinuousOn (fun g => (τ p g).val) (Gal k) := fun p => hτ p ▸ continuousOn_conjugate (hρ' p).2 _
  have th : ∀ p, IsHom (Gal k) (τ p) := fun p => hτ p ▸ isHom_conjugate (gen_hom (hρ' p).1) _
  have z : ∀ g ∈ Gal k, ∀ i j, β i ≠ β j → ‖(τ none g).val i j‖ ≤ κ₀ := fun g hg i j e => t0 ▸ hq g hg i j (b2 i j e)
  have : ∀ p, ∃ κ < 1, ∀ g ∈ Gal k, ∀ i j, β i ≠ β j → ‖(τ p g).val i j‖ ≤ κ := fun p => by
    by_cases c : p = none
    exacts [⟨κ₀, q1, c ▸ z⟩, s4 p c]
  choose κ' k1' k2' using this
  obtain ⟨κ, k0, k1, k2⟩ := exists_bound_lt_one_of_finite₂ κ' k1'
  let B : Q → Q → Set (Option J' → Ql l) := fun a b =>
    {f | ∃ g ∈ Gal k, ∃ i j, β i ≠ β j ∧ β i = a ∧ β j = b ∧ f = fun p => (τ p g).val i j}
  obtain ⟨T, _, o, v, U, v1, v2, u1, u2, u3⟩ := est (B := B) (p₀ := none) (c := ‖(l : Ql l)‖ ^ m) hS1 s1 s2
    (by rintro _ _ _ ⟨g, hg, i, j, -, rfl, rfl, rfl⟩; exact s3 g hg i j) k0 k1
    (by rintro p _ _ _ ⟨g, hg, i, j, e, rfl, rfl, rfl⟩; exact (k2' p g hg i j e).trans (k2 p)) q0 q1.le
    (by rintro _ _ _ ⟨g, hg, i, j, e, rfl, rfl, rfl⟩; exact z g hg i j e) η0 η1
    (by
      rintro _ _ _ ⟨g, hg, i, j, e, rfl, rfl, rfl⟩ h
      obtain ⟨g', x, y⟩ := hη i j g hg (t0 ▸ h)
      exact ⟨_, ⟨g', x, j, i, e.symm, rfl, rfl, rfl⟩, t0 ▸ y⟩) e0 hν.le
    (by rintro _ ⟨Q, rfl⟩ hQ; exact (he Q fun j => hQ (some j) (by simp)).trans hm'.le)
  have v0 : ∀ s a, v s a ≠ 0 := fun s a e => by simpa [e] using v1 s a
  let τ' : Option J' × T → Rep N (Ql l) := fun x => cj (dG (fun i => v x.2 (β i)) fun _ => v0 _ _) (τ x.1)
  have a1 : ∀ x g i j, (τ' x g).val i j = v x.2 (β i) * (τ x.1 g).val i j * (v x.2 (β j))⁻¹ := fun x g i j => cj_dG_val_apply _ _ _ _ _ _
  have a2 : ∀ x g i j, β i = β j → (τ' x g).val i j = (τ x.1 g).val i j := fun x g i j e => by
    rw [a1, e, mul_right_comm, mul_inv_cancel₀ (v0 _ _), one_mul]
  have a3 : ∀ g ∈ Gal k, ∀ i j, β i = β j → (fun p => (τ p g).val i j) ∈ S (Gal k) ρ' := fun g hg i j e =>
    s1 (β j) (by have := s3 g hg i j; rwa [e] at this)
  choose σ σ1 σ2 σ3 using fun x => lift_of (R := r) (τ := τ' x) (isHom_conjugate (th _) _) (continuousOn_conjugate (tc _) _)
    fun g hg i j => by
      rw [← t0]
      by_cases e : β i = β j
      · rw [a2 _ _ _ _ e]; exact hS _ (a3 g hg i j e) _
      · rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
        · rw [a1, norm_mul, norm_mul, norm_inv, v1, v1, inv_one, one_mul, mul_one]
          exact (k2' _ g hg i j e).trans_lt (k1' _)
        · rw [norm_neg]; exact (z g hg i j e).trans_lt q1
  refine ⟨Option J' × T, inferInstance, σ, (none, o), (·.1 ≠ none), U, ε / 2, half_pos e0,
    fun x => ⟨(σ1 x).mono lo, fun g hg => σ2 x g (lo hg)⟩, fun g hg => gen_inj ((σ3 _ g (lo hg)).trans ?_), ?_,
    fun a => u1 _ (S_const _ _ a), fun g hg i j => ?_, u3⟩
  · change _ = gen r g
    rw [← t0]
    exact Units.ext (Matrix.ext fun i j => by rw [a1, v2, v2, inv_one, one_mul, mul_one])
  · rintro ⟨_ | j, s⟩ hj
    · exact (hj rfl).elim
    refine box_of_generic_iso t ((h1 j).1.mono lo) ((σ1 _).mono lo)
      ⟨dG (fun i => v s (β i)) (fun _ => v0 _ _) * Y (some j), fun g hg => ?_⟩ ((h1 j).2 (rm (some j)))
    rw [σ3 _ g (lo hg)]
    simp only [τ', hτ, cj, ρ', Option.elim]; group
  · have hg := lo hg
    simp only [σ3 _ g hg]
    by_cases e : β i = β j
    · simp only [a2 _ _ _ _ e]; exact u1 _ (a3 g hg i j e)
    · simp only [a1]; exact u2 _ _ _ ⟨g, hg, i, j, e, rfl, rfl, rfl⟩
end Crystallinity.LimitNormalForm
namespace Crystallinity
theorem crLimG : CrystallineLimitMultFree := LimitNormalForm.crystallineLimitMultFree₂
end Crystallinity
end
end
