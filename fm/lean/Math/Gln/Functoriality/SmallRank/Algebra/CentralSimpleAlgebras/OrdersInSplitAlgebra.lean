import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.HermitianMatricesLocalRing
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
section

open Matrix
open scoped TensorProduct

set_option linter.unusedSectionVars false

namespace DefiniteUnitaryGroup
section
variable {k : Type} [Field k] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation k Γ)
  {A : Type} [Ring A] [Algebra k A] {κ : Type} [Fintype κ] {ι : Type} [Fintype ι] [DecidableEq ι]

def lat (e : Module.Basis κ k A) : AddSubgroup A where
  carrier := {x | ∀ i, v (e.repr x i) ≤ 1}
  zero_mem' i := by simp
  add_mem' hx hy i := by rw [map_add]; exact v.map_add_le (hx i) (hy i)
  neg_mem' hx i := by simpa using hx i

variable {v}
theorem lat_smul {e : Module.Basis κ k A} {a : k} {x : A} (ha : v a ≤ 1) (hx : x ∈ lat v e) :
    a • x ∈ lat v e := fun i => by simpa using mul_le_one' ha (hx i)

theorem lat_basis (e : Module.Basis κ k A) (i) : e i ∈ lat v e := fun j => by
  classical
  rw [e.repr_self, Finsupp.single_apply]; split_ifs <;> simp

theorem lat_mul {e : Module.Basis κ k A} (h : ∀ i j, e i * e j ∈ lat v e) {x y : A}
    (hx : x ∈ lat v e) (hy : y ∈ lat v e) : x * y ∈ lat v e := by
  rw [← e.sum_repr x, ← e.sum_repr y, Finset.sum_mul_sum]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  rw [smul_mul_smul_comm]
  exact lat_smul (by rw [map_mul]; exact mul_le_one' (hx i) (hy j)) (h i j)

theorem lat_le [IsPrincipalIdealRing v.valuationSubring] [Nonempty ι] (e : Module.Basis κ k A)
    (h : ∀ i j, e i * e j ∈ lat v e) (ψ : A ≃ₐ[k] Matrix ι ι k) :
    ∃ ψ' : A ≃ₐ[k] Matrix ι ι k, ∀ x ∈ lat v e, IsIntegralMatrix₆ v (ψ' x) := by
  let O := v.valuationSubring
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let M : Submodule O (ι → k) := Submodule.span O (Set.range fun i => ψ (e i) *ᵥ Pi.single i₀ 1)
  have hx : ∀ x, ψ x *ᵥ Pi.single i₀ 1 = ∑ i, e.repr x i • ψ (e i) *ᵥ Pi.single i₀ 1 := fun x => by
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, map_smul, sum_mulVec, smul_mulVec]
  have h1 : ∀ x ∈ lat v e, ψ x *ᵥ Pi.single i₀ 1 ∈ M := fun x h => by
    rw [hx]
    exact sum_mem fun i _ => M.smul_mem ⟨_, h i⟩ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 : ∀ x ∈ lat v e, ∀ m ∈ M, ψ x *ᵥ m ∈ M := fun x h' m hm => by
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨i, rfl⟩ := hm
      rw [mulVec_mulVec, ← map_mul]
      exact h1 _ (lat_mul h h' (lat_basis e i))
    | zero => simp
    | add a b _ _ ha hb => rw [mulVec_add]; exact add_mem ha hb
    | smul a b _ hb => rw [mulVec_smul]; exact M.smul_mem a hb
  have : Submodule.IsLattice k M := ⟨Submodule.fg_span (Set.finite_range _), by
    refine eq_top_iff.2 fun z _ => ?_
    have : z = ψ (ψ.symm (of fun i _ => z i)) *ᵥ Pi.single i₀ 1 := by ext i; simp
    rw [this, hx]
    exact sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Submodule.subset_span ⟨i, rfl⟩))⟩
  let b : Module.Basis ι O M := (Module.finBasisOfFinrankEq O M
    (Submodule.IsLattice.finrank_of_pi k M)).reindex (Fintype.equivFin ι).symm
  let c := b.extendOfIsLattice k
  have hc : ∀ i, c i = b i := b.extendOfIsLattice_apply k
  refine ⟨ψ.trans (toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv c)), fun x h' i j => ?_⟩
  simp only [AlgEquiv.trans_apply, LinearMap.toMatrixAlgEquiv_apply, toLinAlgEquiv'_apply]
  have h3 := h2 x h' (c j) (hc j ▸ (b j).2)
  have h4 := congrArg Subtype.val (b.sum_repr ⟨_, h3⟩)
  have h5 : ψ x *ᵥ c j = ∑ i, (b.repr ⟨_, h3⟩ i : k) • c i := by
    refine h4.symm.trans ?_
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hc i]; rfl
  rw [h5, c.repr_sum_self]
  exact (b.repr ⟨_, h3⟩ i).2

noncomputable def trL (k A : Type) [Field k] [Ring A] [Algebra k A] : A →ₗ[k] k :=
  (LinearMap.trace k A).comp (LinearMap.mul k A)

theorem valuation_leftMulTrace_le_one (ψ : A ≃ₐ[k] Matrix ι ι k) {x : A} (hx : IsIntegralMatrix₆ v (ψ x)) : v (trL k A x) ≤ 1 := by
  let b := (stdBasis k ι ι).map ψ.symm.toLinearEquiv
  rw [trL, LinearMap.comp_apply, LinearMap.trace_eq_matrix_trace k b, trace]
  refine v.map_sum_le fun ⟨i, j⟩ _ => ?_
  have : IsIntegralMatrix₆ v (ψ x * single i j 1) := hx.mul fun r s => by rw [single_apply]; split_ifs <;> simp
  convert this i j
  simp [LinearMap.toMatrix_apply, b, stdBasis, single_eq_of_single_single]

theorem lat_ge (e : Module.Basis κ k A) (ψ : A ≃ₐ[k] Matrix ι ι k) (e' : κ → A)
    (h : ∀ x i, trL k A (x * e' i) = e.repr x i) (h' : ∀ i, IsIntegralMatrix₆ v (ψ (e' i))) {x : A}
    (hx : IsIntegralMatrix₆ v (ψ x)) : x ∈ lat v e := fun i => by
  rw [← h]; exact valuation_leftMulTrace_le_one ψ (by rw [map_mul]; exact hx.mul (h' i))
end

section
variable {E B : Type} [Field E] [CharZero E] [DivisionRing B] [Algebra E B] [FiniteDimensional E B]

theorem exists_dual {κ : Type} (e : Module.Basis κ E B) :
    ∃ e' : κ → B, ∀ x i, trL E B (x * e' i) = e.repr x i := by
  let φ : B →ₗ[E] Module.Dual E B := (LinearMap.mul E B).flip.compr₂ (trL E B)
  have hi : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun y hy => by
    by_contra h0
    have : trL E B (y⁻¹ * y) = 0 := congr($hy y⁻¹)
    rw [inv_mul_cancel₀ h0, trL, LinearMap.comp_apply,
      show LinearMap.mul E B 1 = 1 from LinearMap.ext one_mul, LinearMap.trace_one] at this
    exact Module.finrank_pos.ne' (Nat.cast_eq_zero.1 this)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hi
  choose e' he using fun i => hs (e.coord i)
  exact ⟨e', fun x i => congr($(he i) x)⟩

theorem leftMulTrace_tmul {k : Type} [Field k] [Algebra E k] (a : k) (b : B) :
    trL k (k ⊗[E] B) (a ⊗ₜ b) = trL E B b • a := by
  have : LinearMap.mul k (k ⊗[E] B) (a ⊗ₜ b) = a • (LinearMap.mul E B b).baseChange k := by
    ext y; simp [TensorProduct.smul_tmul']
  rw [trL, LinearMap.comp_apply, this, map_smul, LinearMap.trace_baseChange, Algebra.smul_def,
    Algebra.smul_def, mul_comm]
  rfl

theorem dual_loc {κ : Type} {e : Module.Basis κ E B} {e' : κ → B}
    (h : ∀ x i, trL E B (x * e' i) = e.repr x i) {k : Type} [Field k] [Algebra E k] (x : k ⊗[E] B) (i) :
    trL k _ (x * (1 ⊗ₜ e' i)) = (e.baseChange k).repr x i := by
  induction x with
  | add x y h h' => simp [add_mul, h, h']
  | tmul a b => simp [leftMulTrace_tmul, h]
end
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix Filter

set_option linter.unusedSectionVars false

namespace DefiniteUnitaryGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) {w u : Pl E} {n : ℕ} {κ : Type} [Fintype κ]

noncomputable def matrixOrderSubring (ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)) : Subring (LocalAlgebraAt B w) where
  carrier := ordOf B ψ
  zero_mem' i j := by simp
  one_mem' i j := by rw [map_one, one_apply]; split_ifs <;> simp
  add_mem' hx hy i j := by rw [map_add]; exact Valuation.map_add_le _ (hx i j) (hy i j)
  neg_mem' hx i j := by simpa using hx i j
  mul_mem' {x y} hx hy := by
    change IsIntegralMatrix₆ Valued.v (ψ (x * y))
    rw [map_mul]; exact IsIntegralMatrix₆.mul hx hy

theorem ord_top (ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)) :
    IsOpen (ordOf B ψ) ∧ IsCompact (ordOf B ψ) := by
  let φ := (ψ.toLinearEquiv.trans (ofLinearEquiv (Ew E w)).symm).trans
    (LinearEquiv.curry (Ew E w) (Ew E w) (Fin n) (Fin n)).symm
  have : ordOf B ψ = {x | ∀ i, φ x i ∈ {a : Ew E w | Valued.v a ≤ 1}} :=
    Set.ext fun x => ⟨fun h i => h i.1 i.2, fun h i j => h (i, j)⟩
  rw [this]
  exact ⟨box_open φ (int_open w), box_cpt φ (int_cpt w)⟩

noncomputable abbrev localBasisLattice (e : Module.Basis κ E B) (w : Pl E) : AddSubgroup (LocalAlgebraAt B w) :=
  lat Valued.v (e.baseChange (Ew E w))

theorem lat_top (e : Module.Basis κ E B) (w : Pl E) :
    IsOpen (localBasisLattice e w : Set (LocalAlgebraAt B w)) ∧ IsCompact (localBasisLattice e w : Set (LocalAlgebraAt B w)) :=
  ⟨box_open (e.baseChange _).equivFun (int_open w), box_cpt (e.baseChange _).equivFun (int_cpt w)⟩

theorem exists_N {K : Set (LocalAlgebraAt B w)} (hK : IsCompact K) (V : AddSubgroup (LocalAlgebraAt B w))
    (hV : IsOpen (V : Set (LocalAlgebraAt B w))) : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ K, N • x ∈ V := by
  let l := Ideal.absNorm w.asIdeal
  have hl : Valued.v (l : Ew E w) < 1 := by
    rw [← map_natCast (algebraMap E _), v_alg, ← map_natCast (algebraMap (𝓞 E) E),
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.absNorm_mem _
  obtain ⟨r, hr⟩ := hK.elim_directed_cover (fun r : ℕ => {x | l ^ r • x ∈ V})
    (fun r => hV.preimage (continuous_nsmul _)) (fun x _ => by
      have := (Valued.tendsto_zero_pow_of_v_lt_one hl).smul_const x
      rw [zero_smul] at this
      obtain ⟨r, hr⟩ := (this.eventually (hV.mem_nhds V.zero_mem)).exists
      exact Set.mem_iUnion.2 ⟨r, by rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hr⟩)
    (directed_of_isDirected_le fun r s h x hx => by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      change l ^ (r + t) • x ∈ V
      rw [pow_add, mul_comm, mul_smul]; exact V.nsmul_mem hx _)
  exact ⟨l ^ r, pow_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)) _, hr⟩

theorem lat_ae (e : Module.Basis κ E B) (b : B) : {w | (1 : Ew E w) ⊗ₜ[E] b ∉ localBasisLattice e w}.Finite :=
  ae_repr e (1 ⊗ₜ b)

theorem localDagger_mem_latW (e : Module.Basis κ E B) (h : conjPlace E w = u)
    (he : ∀ i, (1 : Ew E u) ⊗ₜ[E] star (e i) ∈ localBasisLattice e u) {x} (hx : x ∈ localBasisLattice e w) :
    localDagger C h x ∈ localBasisLattice e u := by
  rw [← (e.baseChange (Ew E w)).sum_repr x, map_sum]
  refine sum_mem fun i _ => ?_
  rw [localDagger_smul, Module.Basis.baseChange_apply, localDagger_tmul, map_one]
  exact lat_smul ((valuation_localConj C h _).le.trans (hx i)) (he i)

theorem good_ae (hn : 0 < n) (e : Module.Basis κ E B) : ∃ T : Set (Pl E), T.Finite ∧ ∀ w ∉ T,
    (∀ i, (1 : Ew E w) ⊗ₜ[E] star (e i) ∈ localBasisLattice e w) ∧
    ∀ _ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w),
      ∃ ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w), ordOf B ψ = localBasisLattice e w := by
  obtain ⟨e', he'⟩ := exists_dual e
  refine ⟨_, ((Set.finite_iUnion fun i => lat_ae e (star (e i))).union
    (Set.finite_iUnion fun i => lat_ae e (e' i))).union
    (Set.finite_iUnion fun q : κ × κ => lat_ae e (e q.1 * e q.2)), fun w hw => ?_⟩
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hw
  refine ⟨hw.1.1, fun ψ₀ => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : IsPrincipalIdealRing (Valued.v : Valuation (Ew E w) _).valuationSubring :=
    inferInstanceAs (IsPrincipalIdealRing (w.adicCompletionIntegers E))
  obtain ⟨ψ, hψ⟩ := lat_le (v := Valued.v) (e.baseChange (Ew E w)) (fun i j => by
    simpa using hw.2 (i, j)) ψ₀
  exact ⟨ψ, Set.ext fun x => ⟨lat_ge _ ψ _ (dual_loc he') fun i => hψ _ (hw.1.2 i), hψ x⟩⟩

theorem transport (h : conjPlace E w = u) (ψ : LocalAlgebraAt B u ≃ₐ[Ew E u] Matrix (Fin n) (Fin n) (Ew E u)) :
    ∃ ψ' : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w),
      ∀ x, x ∈ ordOf B ψ' ↔ localDagger C h x ∈ ordOf B ψ := by
  have h' := cPl_symm h
  refine ⟨{ toFun := fun x => ((ψ (localDagger C h x)).map (cw C h'))ᵀ
            invFun := fun M => localDagger C h' (ψ.symm (M.map (cw C h))ᵀ)
            left_inv := fun x => ?_
            right_inv := fun M => ?_
            map_mul' := fun x y => by rw [localDagger_mul, map_mul, Matrix.map_mul, transpose_mul]
            map_add' := fun x y => by ext; simp
            commutes' := fun a => ?_ }, fun x => ?_⟩
  · have : (((ψ (localDagger C h x)).map (cw C h'))ᵀ.map (cw C h))ᵀ = ψ (localDagger C h x) := by
      ext; simp [localConj_localConj₂]
    simp only [this, ψ.symm_apply_apply, localDagger_localDagger]
  · ext; simp [localDagger_localDagger, localConj_localConj₂]
  · rw [Algebra.algebraMap_eq_smul_one, localDagger_smul, localDagger_one, map_smul, map_one,
      Algebra.algebraMap_eq_smul_one]
    ext i j
    simp only [transpose_apply, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul, eq_comm (a := j)]
    split_ifs <;> simp [localConj_localConj₂]
  · change (∀ i j, Valued.v (cw C h' (ψ (localDagger C h x) j i)) ≤ 1) ↔ _
    simp only [valuation_localConj]; exact forall_comm

theorem valuation_reducedNorm_pr_dagger (hN : ReducedNormProperties n E B) (x : Ad E ⊗[E] B) :
    Valued.v (reducedNorm₂ n (Ew E (conjPlace E w)) (pr B (conjPlace E w) (dag B (adc C) x))) =
      Valued.v (reducedNorm₂ n (Ew E w) (pr B w x)) := by
  rw [pr, pr, hN.map, hN.map, hN.dag]
  exact C.val _ w

end DefiniteUnitaryGroup
end
