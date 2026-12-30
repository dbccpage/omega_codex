import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Steinberg.Cusp
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl)

section
variable {R : Type} [CommRing R] {n : ℕ}
theorem lastRow_eq_val_last (g : GL (Fin (n + 1)) R) : lastRow₄ g = g.val (Fin.last n) := GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBlocks.lastRow_eq_val_last₂ g
theorem up_val (a : GL (Fin n) R) (i j : Fin (n + 1)) : (up n.le_succ a).val i j =
    if e : i.val < n ∧ j.val < n then a.val ⟨i, e.1⟩ ⟨j, e.2⟩ else if i = j then 1 else 0 :=
  ((reductionTheory_matrix_holds R (n + 1)).up n n.le_succ a).2.2.2.2 i j
theorem up_col (a : GL (Fin n) R) (i : Fin (n + 1)) : (up n.le_succ a).val i (Fin.last n) = if i = Fin.last n then 1 else 0 := by
  simp [up_val]
theorem up_row (a : GL (Fin n) R) (i : Fin (n + 1)) : (up n.le_succ a).val (Fin.last n) i = if Fin.last n = i then 1 else 0 := by
  simp [up_val]
theorem longestWeyl_conj_apply (A : GL (Fin n) R) (i j : Fin n) : (wl n * A * (wl n)⁻¹).val i j = A.val i.rev j.rev := by
  simp [wl, mul_apply, one_apply, Units.inv_mk]
theorem partialScalar_mul₂ (i : ℕ) (s t : Rˣ) : (blockScalarDiagonal i (s * t) : GL (Fin n) R) = blockScalarDiagonal i s * blockScalarDiagonal i t := by
  ext a b; simp only [blockScalarDiagonal, Units.val_mul, diagonal_mul_diagonal]; congr; ext a; split_ifs <;> simp
theorem partialScalar_one₂ (i : ℕ) : (blockScalarDiagonal i 1 : GL (Fin n) R) = 1 := by
  ext a b; simp [blockScalarDiagonal]
theorem mul_scalarMatrix_comm₄ (t : Rˣ) (x : GL (Fin n) R) : x * blockScalarDiagonal n t = blockScalarDiagonal n t * x := by
  ext a b; simp [blockScalarDiagonal, mul_comm]
theorem det_partialScalar₂ {i : ℕ} (hi : i ≤ n) (t : Rˣ) : (blockScalarDiagonal i t : GL (Fin n) R).val.det = t.val ^ i := by
  simp only [blockScalarDiagonal, det_diagonal]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Fin.card_filter_val_lt, min_eq_right hi]
def FirstColumnOnLastAxis (x : GL (Fin (n + 1)) R) : Prop := ∀ i ≠ Fin.last n, x.val i 0 = 0
theorem FirstColumnOnLastAxis.up {x : GL (Fin (n + 1)) R} (h : FirstColumnOnLastAxis x) (a : GL (Fin n) R) : FirstColumnOnLastAxis (up n.le_succ a * x) := fun i hi => by
  rw [Units.val_mul, mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases e : j = Fin.last n
  · rw [e, up_col, ite_eq_right hi, zero_mul]
  · rw [h j e, mul_zero]
theorem FirstColumnOnLastAxis.vec {x : GL (Fin (n + 1)) R} (h : FirstColumnOnLastAxis x) {ξ : Fin (n + 1) → R} (e : ξ (Fin.last n) = 0) : (ξ ᵥ* x.val) 0 = 0 := by
  simp only [vecMul, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases e' : j = Fin.last n
  · rw [e', e, zero_mul]
  · rw [h j e', mul_zero]
theorem FirstColumnOnLastAxis.inv {x : GL (Fin (n + 1)) R} (h : FirstColumnOnLastAxis x) {i} (hi : i ≠ 0) : (x⁻¹).val i (Fin.last n) = 0 := by
  have e (i) : (x⁻¹).val i (Fin.last n) * x.val (Fin.last n) 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i 0 := by
    rw [← x.inv_mul, mul_apply, Finset.sum_eq_single (Fin.last n)]
    · intro j _ hj; rw [h j hj, mul_zero]
    · simp
  have e0 := e 0
  have e1 := e i
  rw [one_apply_eq] at e0
  rw [one_apply_ne hi] at e1
  linear_combination (x⁻¹).val 0 (Fin.last n) * e1 - (x⁻¹).val i (Fin.last n) * e0
theorem firstColumnOnLastAxis_longestWeyl_inv : FirstColumnOnLastAxis (wl (n + 1) : GL _ R)⁻¹ := fun i hi => by
  simp [wl, one_apply, Units.inv_mk, hi]
theorem lastRow_blockEmbedding_mul (a : GL (Fin n) R) (x : GL (Fin (n + 1)) R) : lastRow₄ (up n.le_succ a * x) = lastRow₄ x := by
  ext b; simp [lastRow_eq_val_last, mul_apply, up_row]
def pm (σ : Equiv.Perm (Fin n)) : GL (Fin n) R := ⟨(1 : Matrix _ _ R).submatrix (Equiv.refl _) σ, (1 : Matrix _ _ R).submatrix σ (Equiv.refl _),
  by rw [submatrix_mul_equiv]; simp, by rw [submatrix_mul_equiv]; simp⟩
end

theorem lin {K : Type} [Field K] {n : ℕ} (s : Set (Fin (n + 2) → K)) :
    (∃ γ : GL (Fin (n + 2)) K, ∀ i : Fin (n + 1), γ.val i.castSucc ∈ s) ∨
    ∃ γ : GL (Fin (n + 2)) K, ∀ ξ ∈ s, ∃ c : Fin (n + 2) → K, ξ = c ᵥ* γ.val ∧ ∀ j, j.val < 2 → c j = 0 := by
  obtain ⟨b, hb, hs, hl⟩ := exists_linearIndependent K s
  have hl' : LinearIndepOn K id b := hl
  let B0 := Module.Basis.extend hl'
  let B : Module.Basis (Fin (n + 2)) K (Fin (n + 2) → K) := B0.reindex (B0.indexEquiv (Pi.basisFun K _))
  have hbB : b ⊆ Set.range B := by
    rw [Module.Basis.range_reindex, Module.Basis.range_extend]; exact hl'.subset_extend _
  have mk (σ : Equiv.Perm (Fin (n + 2))) : ∃ γ : GL (Fin (n + 2)) K, ∀ i, γ.val i = B (σ i) := by
    have : IsUnit (of fun i => B (σ i) : Matrix _ _ K) := linearIndependent_rows_iff_isUnit.1 (B.linearIndependent.comp σ σ.injective)
    exact ⟨this.unit, fun i => rfl⟩
  let f : Fin (n + 2) → ℕ := fun i => if B i ∈ b then 1 else 0
  have hm := Tuple.monotone_sort f
  by_cases h1 : B (Tuple.sort f 1) ∈ b
  · obtain ⟨γ, hγ⟩ := mk (Fin.revPerm.trans (Tuple.sort f))
    refine .inl ⟨γ, fun i => hb ?_⟩
    have := hm (show (1 : Fin (n + 2)) ≤ i.castSucc.rev by rw [Fin.le_def]; simp; omega)
    rw [hγ]
    by_contra h
    simp [f, h1] at this h
    simp [h] at this
  · obtain ⟨γ, hγ⟩ := mk (Tuple.sort f)
    refine .inr ⟨γ, fun ξ hξ => ⟨fun j => B.repr ξ (Tuple.sort f j), ?_, fun j hj => ?_⟩⟩
    · rw [vecMul_eq_sum]
      simp_rw [hγ]
      rw [Equiv.sum_comp (Tuple.sort f) fun j => B.repr ξ j • B j, B.sum_repr]
    · have hj' : B (Tuple.sort f j) ∉ b := fun h => by
        have := hm (show j ≤ (1 : Fin (n + 2)) by rw [Fin.le_def]; simp; omega)
        simp [f, h1, h] at this
      have : ξ ∈ Submodule.span K (B '' {i | B i ∈ b}) := by
        rw [show B '' {i | B i ∈ b} = b from Set.image_preimage_eq_of_subset hbB, hs]; exact Submodule.subset_span hξ
      by_contra h
      exact hj' (B.mem_span_image.1 this (Finsupp.mem_support_iff.2 h))

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}
theorem q2 (v : Pl k) : 2 ≤ q v := (numberFieldPlaces_residueCard_holds k).1 v
theorem nrm_unif {ϖ} (h : Unif v ϖ) : ‖ϖ.val‖ = (q v)⁻¹ := by simpa using (((adelic_analysis_basis_statement k).nrm v ϖ.val).2.1 1).1 h
theorem low_eq (t : AdicGeneralLinear v n) : low v t = wl (n + 1) * up n.le_succ (wl n * t * (wl n)⁻¹) * (wl (n + 1))⁻¹ := rfl
theorem longestWeyl_mem_maximalCompact : (wl n : AdicGeneralLinear v n) ∈ KO v n := GeneralLinearForms.Proofs₂.TriangularSubgroupsLongWeyl.wl_mem_KO v
theorem blockEmbedding_succ_mem_maximalCompact {κ : AdicGeneralLinear v n} (h : κ ∈ KO v n) : up n.le_succ κ ∈ KO v (n + 1) := GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact v κ h
theorem lowerBlock_mem_maximalCompact {κ : AdicGeneralLinear v n} (h : κ ∈ KO v n) : low v κ ∈ KO v (n + 1) :=
  mul_mem (mul_mem longestWeyl_mem_maximalCompact (blockEmbedding_succ_mem_maximalCompact (mul_mem (mul_mem longestWeyl_mem_maximalCompact h) (inv_mem longestWeyl_mem_maximalCompact)))) (inv_mem longestWeyl_mem_maximalCompact)
variable (n) in
def D (t : (v.adicCompletion k)ˣ) : AdicGeneralLinear v (n + 1) := low v (blockScalarDiagonal n t)
theorem D_mul (s t : (v.adicCompletion k)ˣ) : D n (s * t) = D n s * D n t := by rw [D, partialScalar_mul₂, map_mul]; rfl
theorem D_one : D n (1 : (v.adicCompletion k)ˣ) = 1 := by rw [D, partialScalar_one₂, map_one]
theorem D_inv (t : (v.adicCompletion k)ˣ) : (D n t)⁻¹ = D n t⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← D_mul, mul_inv_cancel, D_one]
theorem D_val (t : (v.adicCompletion k)ˣ) : (D n t).val = diagonal fun a => if a = 0 then 1 else t.val := by
  ext a b
  rw [D, low_eq, longestWeyl_conj_apply, mul_scalarMatrix_comm₄, mul_inv_cancel_right, up_val]
  have := a.2
  have := b.2
  simp only [blockScalarDiagonal, diagonal_apply, Fin.ext_iff, Fin.val_rev, Fin.val_zero]
  split_ifs <;> first | rfl | omega
theorem D_det (t : (v.adicCompletion k)ˣ) : (D n t).val.det = t.val ^ n := by
  simp [D_val, Fin.prod_univ_succ]
theorem FirstColumnOnLastAxis.D {x : AdicGeneralLinear v (n + 1)} (h : FirstColumnOnLastAxis x) (t) : FirstColumnOnLastAxis (x * D n t) := fun i hi => by
  simp [D_val, h i hi]
def Bd (c : ℝ) (x : AdicGeneralLinear v n) : Prop := ∀ a b, ‖x.val a b‖ ≤ c
theorem Bd.bounded_entries_of_mem_integral {x : AdicGeneralLinear v n} (h : x ∈ KO v n) : Bd 1 x := fun a b => ((((adelicAnalysis_aux_three_holds k n).ko v x).1 h) a b).1
theorem Bd.D {t : (v.adicCompletion k)ˣ} {c : ℝ} (h1 : 1 ≤ c) (h : ‖t.val‖ ≤ c) : Bd c (D n t) := fun a b => by
  rw [D_val, diagonal_apply]; split_ifs <;> simp [h1, h, zero_le_one.trans h1]
theorem Bd.norm_lastRow_mul_le_one {g x : AdicGeneralLinear v n} (hx : Bd 1 x) (h : ‖lastRow₄ g‖ ≤ 1) : ‖lastRow₄ (g * x)‖ ≤ 1 := by
  rw [(reductionTheory_matrix_holds _ n).lrow, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [vecMul, dotProduct]
  refine fun b => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ ((norm_le_pi_norm _ a).trans h) (norm_nonneg _) (hx a b)
theorem Bd.lrow' {x : AdicGeneralLinear v (n + 1)} (hx : Bd 1 x) : ‖RankinSelbergDefinitions.lastRow₄ x‖ ≤ 1 := by
  rw [lastRow_eq_val_last, pi_norm_le_iff_of_nonneg zero_le_one]; exact hx _
theorem permMatrix_mem_maximalCompact (σ : Equiv.Perm (Fin n)) : (pm σ : AdicGeneralLinear v n) ∈ KO v n := ((adelicAnalysis_aux_three_holds k n).ko v _).2 fun a b => by
  simp only [pm, submatrix_apply, one_apply]; constructor <;> split_ifs <;> simp
theorem flag (g : AdicGeneralLinear v n) : ∃ κ ∈ KO v n, ∀ i j, j < i → (g * κ).val i j = 0 := by
  obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility k n v).1
  obtain ⟨l, ⟨y, x, hy, hx, e⟩, -⟩ := everyPlace_iwa_holds k v n ϖ hϖ g
  refine ⟨x⁻¹, inv_mem hx, fun i j h => ?_⟩
  rw [e, mul_inv_cancel_right]
  simp [dg, hy i j h.le, h.ne']
theorem ex_ax (g : AdicGeneralLinear v (n + 1)) : ∃ κ ∈ KO v (n + 1), FirstColumnOnLastAxis (g * κ) := by
  obtain ⟨κ, hκ, h⟩ := flag (wl (n + 1) * g)
  refine ⟨κ, hκ, fun i hi => ?_⟩
  have := h i.rev 0 (by rw [Fin.pos_iff_ne_zero, Ne, Fin.rev_eq_iff]; simpa using hi)
  rw [mul_assoc, Units.val_mul, mul_apply] at this
  simpa [wl, one_apply] using this
theorem out_orb {t : AdicGeneralLinear v n} {x : _ ⧸ KO v n} (h : x ∈ MulAction.orbit (KO v n) (t : _ ⧸ KO v n)) :
    ∃ a ∈ KO v n, ∃ b ∈ KO v n, x.out = a * t * b := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, e⟩ := QuotientGroup.mk_out_eq_mul (KO v n) (a.1 * t)
  exact ⟨a, a.2, b, b.2, e⟩
theorem hecke_scalar_apply {H : Type} [Group H] (j : AdicGeneralLinear v n →* H) (t) {φ : H → ℂ} (h : Fix v j (KO v n) φ) (g : H) :
    hk v j (blockScalarDiagonal n t) φ g = φ (g * j (blockScalarDiagonal n t)) := by
  have : MulAction.orbit (KO v n) ((blockScalarDiagonal n t : AdicGeneralLinear v n) : _ ⧸ KO v n) = {((blockScalarDiagonal n t : AdicGeneralLinear v n) : _ ⧸ KO v n)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨a, rfl⟩
    show ((a.1 * blockScalarDiagonal n t : AdicGeneralLinear v n) : _ ⧸ KO v n) = _
    rw [mul_scalarMatrix_comm₄, QuotientGroup.mk_mul_of_mem _ a.2]
  rw [hk, this, finsum_mem_singleton]
  obtain ⟨b, e⟩ := QuotientGroup.mk_out_eq_mul (KO v n) (blockScalarDiagonal n t)
  rw [e, map_mul, ← mul_assoc, h _ b.2]

end GeneralLinearForms.Steinberg.Cusp
