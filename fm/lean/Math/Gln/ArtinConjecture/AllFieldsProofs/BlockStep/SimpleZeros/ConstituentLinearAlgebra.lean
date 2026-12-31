import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.FieldTheory.Separable
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CharacterZeros.ConstAux
open Matrix Polynomial Module

section Diag
variable {K G ι : Type} [Field K] [Group G] [Fintype ι] [DecidableEq ι]

theorem aeval_diagonal (d : ι → K) (q : K[X]) : aeval (diagonal d) q = diagonal fun k => q.eval (d k) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, ha, hb, diagonal_add]; congr 1; ext k; simp
  | monomial n c =>
    rw [aeval_monomial, algebraMap_eq_diagonal, diagonal_pow, diagonal_mul_diagonal]
    congr 1; ext k; simp [eval_monomial]

theorem span_eq_adjoin (σ : G →* Matrix ι ι K) :
    Submodule.span K (Set.range σ) = Subalgebra.toSubmodule (Algebra.adjoin K (Set.range σ)) := by
  rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]

theorem span_eq_top_or_exists_invariant_submodule_of_diagonal (σ : G →* Matrix ι ι K) {g : G} {d : ι → K} (hd : Function.Injective d) (hg : σ g = diagonal d) :
    Submodule.span K (Set.range σ) = ⊤ ∨ ∃ W : Submodule K (ι → K), W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ h, ∀ w ∈ W, σ h *ᵥ w ∈ W := by
  set A : Subalgebra K (Matrix ι ι K) := Algebra.adjoin K (Set.range σ) with hA
  have hmem : ∀ h, σ h ∈ A := fun h => Algebra.subset_adjoin (Set.mem_range_self h)
  have hE : ∀ i, single i i (1 : K) ∈ A := by
    intro i
    have h1 : aeval (σ g) (Lagrange.basis Finset.univ d i) ∈ A :=
      Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_range_self g)) (aeval_mem_adjoin_singleton K (σ g))
    convert h1 using 1
    rw [hg, aeval_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases hai : a = i
      · subst hai; simp [Lagrange.eval_basis_self hd.injOn (Finset.mem_univ _)]
      · rw [diagonal_apply_eq, Lagrange.eval_basis_of_ne (Ne.symm hai) (Finset.mem_univ a), single_apply,
          if_neg (fun h => hai h.1.symm)]
    · rw [diagonal_apply_ne _ hab, single_apply, if_neg (fun h => hab (h.1.symm.trans h.2))]
  by_cases hall : ∀ i j, single i j (1 : K) ∈ A
  · left
    rw [span_eq_adjoin, eq_top_iff]
    rintro X -
    show X ∈ A
    rw [matrix_eq_sum_single X]
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => ?_
    have := A.smul_mem (hall i j) (X i j)
    rwa [smul_single, smul_eq_mul, mul_one] at this
  · right
    push Not at hall
    obtain ⟨i, j, hij⟩ := hall
    have h0 : ∀ h, σ h i j = 0 := by
      intro h; by_contra hne; apply hij
      have hm := A.mul_mem (A.mul_mem (hE i) (hmem h)) (hE j)
      rw [single_mul_mul_single, one_mul, mul_one] at hm
      have := A.smul_mem hm (σ h i j)⁻¹
      rwa [smul_single, smul_eq_mul, inv_mul_cancel₀ hne] at this
    refine ⟨Submodule.span K (Set.range fun h => σ h *ᵥ Pi.single j 1), ?_, ?_, ?_⟩
    · rw [Ne, Submodule.eq_bot_iff]
      intro hb
      have := congrFun (hb _ (Submodule.subset_span ⟨1, rfl⟩)) j
      simp at this
    · intro ht
      have hle : Submodule.span K (Set.range fun h => σ h *ᵥ Pi.single j 1) ≤
          LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K) := by
        rw [Submodule.span_le]
        rintro _ ⟨h, rfl⟩
        simp [h0]
      have hm : Pi.single i (1 : K) ∈ Submodule.span K (Set.range fun h => σ h *ᵥ Pi.single j 1) := by
        rw [ht]; exact Submodule.mem_top
      have := hle hm
      simp at this
    · intro h w hw
      have hle : Submodule.span K (Set.range fun h => σ h *ᵥ Pi.single j 1) ≤
          (Submodule.span K (Set.range fun h => σ h *ᵥ Pi.single j 1)).comap (Matrix.toLin' (σ h)) := by
        rw [Submodule.span_le]
        rintro _ ⟨h', rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.toLin'_apply, mulVec_mulVec, ← map_mul]
        exact Submodule.subset_span ⟨h * h', rfl⟩
      exact hle hw

theorem dichotomy (σ : G →* Matrix ι ι K) (g : G) (sep : (σ g).charpoly.Separable) (spl : (σ g).charpoly.Splits) :
    Submodule.span K (Set.range σ) = ⊤ ∨ ∃ W : Submodule K (ι → K), W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ h, ∀ w ∈ W, σ h *ᵥ w ∈ W := by
  classical
  set M := σ g with hM
  have hne : M.charpoly ≠ 0 := (charpoly_monic M).ne_zero
  have hcard : M.charpoly.roots.toFinset.card = Fintype.card ι := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots sep), ← spl.natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
  have hc2 : Fintype.card ι = Fintype.card M.charpoly.roots.toFinset := by rw [Fintype.card_coe, hcard]
  let e : ι ≃ M.charpoly.roots.toFinset := Fintype.equivOfCardEq hc2
  let d : ι → K := fun i => (e i : K)
  have hd : Function.Injective d := fun a b h => e.injective (Subtype.val_injective h)
  have hroot : ∀ i, M.charpoly.eval (d i) = 0 := fun i => by
    have := (e i).2
    rw [Multiset.mem_toFinset, mem_roots hne] at this
    exact this
  have hv : ∀ i, ∃ v : ι → K, v ≠ 0 ∧ M *ᵥ v = d i • v := by
    intro i
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2
      (show (scalar ι (d i) - M).det = 0 by rw [← eval_charpoly]; exact hroot i)
    refine ⟨v, hv0, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at hv
    rw [← hv]; ext k; simp [Matrix.mulVec_diagonal]
  choose v hv0 hv using hv
  have li : LinearIndependent K v := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' M) d hd v fun i =>
    Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply]; exact hv i), hv0 i⟩
  let P : Matrix ι ι K := Matrix.of fun a i => v i a
  have hcol : P.col = v := by ext i a; rfl
  have hPu : IsUnit P := Matrix.linearIndependent_cols_iff_isUnit.1 (by rw [hcol]; exact li)
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hPu
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  have hPinv' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  have hMP : M * P = P * diagonal d := by
    ext a i
    have := congrFun (hv i) a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply, mul_diagonal]
    simp only [P, of_apply]
    rw [this, mul_comm]
  let σ' : G →* Matrix ι ι K :=
    { toFun := fun h => P⁻¹ * σ h * P
      map_one' := by simp [hPinv]
      map_mul' := fun h h' => by
        rw [map_mul, show P⁻¹ * (σ h * σ h') * P = P⁻¹ * σ h * (P * P⁻¹) * σ h' * P by
          rw [hPinv', mul_one]; simp only [mul_assoc]]
        simp only [mul_assoc] }
  have hσ' : σ' g = diagonal d := by
    show P⁻¹ * M * P = diagonal d
    rw [mul_assoc, hMP, ← mul_assoc, hPinv, one_mul]
  have hinj : Function.Injective (Matrix.toLin' P) := fun x y hxy => by
    have := congrArg (Matrix.toLin' P⁻¹) hxy
    simpa [Matrix.toLin'_apply, mulVec_mulVec, hPinv] using this
  have hsurj : Function.Surjective (Matrix.toLin' P) := fun y =>
    ⟨P⁻¹ *ᵥ y, by simp [Matrix.toLin'_apply, mulVec_mulVec, hPinv']⟩
  rcases span_eq_top_or_exists_invariant_submodule_of_diagonal σ' hd hσ' with htop | ⟨W, hb, ht, hinv⟩
  · left
    rw [eq_top_iff]
    intro X _
    have hle : Submodule.span K (Set.range σ') ≤ (Submodule.span K (Set.range σ)).comap
        ((LinearMap.mulLeft K P).comp (LinearMap.mulRight K P⁻¹)) := by
      rw [Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply]
      have : P * ((P⁻¹ * σ h * P) * P⁻¹) = σ h := by
        simp only [mul_assoc, hPinv', mul_one]; rw [← mul_assoc, hPinv', one_mul]
      change P * ((P⁻¹ * σ h * P) * P⁻¹) ∈ _
      rw [this]; exact Submodule.subset_span ⟨h, rfl⟩
    have hX : P⁻¹ * X * P ∈ Submodule.span K (Set.range σ') := by rw [htop]; exact Submodule.mem_top
    have := hle hX
    simp only [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply] at this
    convert this using 1
    simp only [mul_assoc, hPinv', mul_one]; rw [← mul_assoc, hPinv', one_mul]
  · right
    refine ⟨W.map (Matrix.toLin' P), ?_, ?_, ?_⟩
    · intro h0; apply hb
      rw [← Submodule.map_bot (Matrix.toLin' P)] at h0
      exact Submodule.map_injective_of_injective hinj h0
    · intro h0; apply ht
      have htop : Submodule.map (Matrix.toLin' P) ⊤ = ⊤ := by rw [Submodule.map_top, LinearMap.range_eq_top.2 hsurj]
      rw [← htop] at h0
      exact Submodule.map_injective_of_injective hinj h0
    · rintro h _ ⟨w, hw, rfl⟩
      refine ⟨σ' h *ᵥ w, hinv h w hw, ?_⟩
      simp only [Matrix.toLin'_apply, mulVec_mulVec]
      change (P * (P⁻¹ * σ h * P)) *ᵥ w = (σ h * P) *ᵥ w
      rw [← mul_assoc, ← mul_assoc, hPinv', one_mul]

end Diag

section Blocks
variable {R m n : Type} [CommRing R]

theorem toBlocks₁₁_mul' [Fintype m] [Fintype n] (X Y : Matrix (m ⊕ n) (m ⊕ n) R) (hY : Y.toBlocks₂₁ = 0) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ := by
  ext i j
  have h0 : ∀ k, Y (Sum.inr k) (Sum.inl j) = 0 := fun k => by simpa [toBlocks₂₁] using congrFun (congrFun hY k) j
  simp [toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, h0]

theorem toBlocks₂₂_mul' [Fintype m] [Fintype n] (X Y : Matrix (m ⊕ n) (m ⊕ n) R) (hX : X.toBlocks₂₁ = 0) :
    (X * Y).toBlocks₂₂ = X.toBlocks₂₂ * Y.toBlocks₂₂ := by
  ext i j
  have h0 : ∀ k, X (Sum.inr i) (Sum.inl k) = 0 := fun k => by simpa [toBlocks₂₁] using congrFun (congrFun hX i) k
  simp [toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, h0]

theorem toBlocks₁₁_one' [DecidableEq m] [DecidableEq n] : (1 : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ = 1 := by
  ext i j; simp [toBlocks₁₁, one_apply]

theorem toBlocks₂₂_one' [DecidableEq m] [DecidableEq n] : (1 : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ = 1 := by
  ext i j; simp [toBlocks₂₂, one_apply]

end Blocks

section Lattice
variable {O G ι : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Group G] [Fintype ι] [DecidableEq ι]

theorem lattice_split (ρ : G →* Matrix ι ι O) (W : Submodule (FractionRing O) (ι → FractionRing O))
    (inv : ∀ h, ∀ w ∈ W, (ρ h).map (algebraMap O (FractionRing O)) *ᵥ w ∈ W) (ne_bot : W ≠ ⊥) (ne_top : W ≠ ⊤) :
    ∃ (a b : ℕ) (ρa : G →* Matrix (Fin a) (Fin a) O) (ρb : G →* Matrix (Fin b) (Fin b) O)
      (La : Matrix ι ι O →ₗ[O] Matrix (Fin a) (Fin a) O) (Lb : Matrix ι ι O →ₗ[O] Matrix (Fin b) (Fin b) O),
      a < Fintype.card ι ∧ b < Fintype.card ι ∧ (∀ h, (ρ h).charpoly = (ρa h).charpoly * (ρb h).charpoly) ∧
      (∀ h, ρ h = 1 → ρa h = 1 ∧ ρb h = 1) ∧ (∀ h, ρa h = La (ρ h)) ∧ (∀ h, ρb h = Lb (ρ h)) := by
  classical
  have inj : Function.Injective (algebraMap O (FractionRing O)) := IsFractionRing.injective O (FractionRing O)
  let ι' : (ι → O) →ₗ[O] (ι → FractionRing O) :=
    LinearMap.pi fun k => (Algebra.linearMap O (FractionRing O)).comp (LinearMap.proj k)
  have ι'_apply : ∀ v k, ι' v k = algebraMap O (FractionRing O) (v k) := fun _ _ => rfl
  let N : Submodule O (ι → O) := (W.restrictScalars O).comap ι'
  have memN : ∀ v, v ∈ N ↔ ι' v ∈ W := fun v => Iff.rfl
  obtain ⟨o, ⟨bM, bN, f, c, snf⟩⟩ := N.smithNormalForm (Pi.basisFun O ι)
  have hc : ∀ i, c i ≠ 0 := fun i h0 => bN.ne_zero i (Subtype.ext (by rw [snf, h0, zero_smul]; rfl))
  have fN : ∀ i, bM (f i) ∈ N := by
    intro i
    have h1 : ι' (c i • bM (f i)) ∈ W := by rw [← snf]; exact (bN i).2
    rw [memN]
    rw [map_smul, ← algebraMap_smul (FractionRing O)] at h1
    have h2 := W.smul_mem (algebraMap O (FractionRing O) (c i))⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ ((map_ne_zero_iff _ inj).2 (hc i)), one_smul] at h2
  have zero_off : ∀ x ∈ N, ∀ j ∉ Set.range f, bM.repr x j = 0 := by
    intro x hx j hj
    have hx' : x = ∑ i, (bN.repr ⟨x, hx⟩ i * c i) • bM (f i) := by
      have := congrArg Subtype.val (bN.sum_repr ⟨x, hx⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul, snf, smul_smul] at this
      exact this.symm
    rw [hx', map_sum]
    simp only [map_smul, Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.single_apply, if_neg (fun h => hj ⟨i, h⟩), mul_zero]
  let Mt : G → Matrix ι ι O := fun h => LinearMap.toMatrix bM bM (Matrix.toLin' (ρ h))
  have Mt_mul : ∀ h h', Mt (h * h') = Mt h * Mt h' := fun h h' => by
    simp only [Mt, map_mul, Matrix.toLin'_mul, LinearMap.toMatrix_comp bM bM bM]
  have Mt_map_one : ∀ h, ρ h = 1 → Mt h = 1 := fun h e1 => by
    simp only [Mt, e1, Matrix.toLin'_one, LinearMap.toMatrix_id]
  have Mt_cp : ∀ h, (Mt h).charpoly = (ρ h).charpoly := fun h => by
    rw [LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix _ (Pi.basisFun O ι),
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  have Mt_tri : ∀ h (i : Fin o) j, j ∉ Set.range f → Mt h j (f i) = 0 := by
    intro h i j hj
    simp only [Mt, LinearMap.toMatrix_apply, Matrix.toLin'_apply]
    refine zero_off _ ?_ j hj
    rw [memN]
    have e1 : ι' (ρ h *ᵥ bM (f i)) = (ρ h).map (algebraMap O (FractionRing O)) *ᵥ ι' (bM (f i)) := by
      ext k; simp only [ι'_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
    rw [e1]; exact inv h _ ((memN _).1 (fN i))
  let e : Fin o ⊕ ↥(Set.range f)ᶜ ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f))
  have e_inl : ∀ i, e (Sum.inl i) = f i := fun i => by simp [e, Equiv.Set.sumCompl_apply_inl]
  have e_inr : ∀ j, e (Sum.inr j) = (j : ι) := fun j => by simp [e, Equiv.Set.sumCompl_apply_inr]
  let Nb : G → Matrix (Fin o ⊕ ↥(Set.range f)ᶜ) (Fin o ⊕ ↥(Set.range f)ᶜ) O := fun h => (Mt h).submatrix e e
  have Nb_mul_apply : ∀ h h', Nb (h * h') = Nb h * Nb h' := fun h h' => by
    simp only [Nb, Mt_mul, Matrix.submatrix_mul_equiv]
  have hlowerLeftZero : ∀ h, (Nb h).toBlocks₂₁ = 0 := fun h => by
    ext j i
    simp only [toBlocks₂₁, of_apply, Nb, submatrix_apply, e_inl, e_inr, Matrix.zero_apply]
    exact Mt_tri h i j j.2
  have Nb_cp : ∀ h, (ρ h).charpoly = (Nb h).toBlocks₁₁.charpoly * (Nb h).toBlocks₂₂.charpoly := fun h => by
    rw [← charpoly_fromBlocks_zero₂₁ _ (Nb h).toBlocks₁₂, ← hlowerLeftZero h, fromBlocks_toBlocks, ← Mt_cp h,
      ← charpoly_reindex e.symm (Mt h), reindex_apply, Equiv.symm_symm]
  have Nb_one : ∀ h, ρ h = 1 → Nb h = 1 := fun h e1 => by simp only [Nb, Mt_map_one h e1, submatrix_one_equiv]
  let eb := Fintype.equivFin ↥(Set.range f)ᶜ
  let La : Matrix ι ι O →ₗ[O] Matrix (Fin o) (Fin o) O :=
    { toFun := fun X => ((LinearMap.toMatrix bM bM (Matrix.toLin' X)).submatrix e e).toBlocks₁₁
      map_add' := fun X Y => by ext i j; simp [toBlocks₁₁, map_add]
      map_smul' := fun r X => by ext i j; simp [toBlocks₁₁, map_smul] }
  let Lb : Matrix ι ι O →ₗ[O] Matrix (Fin (Fintype.card ↥(Set.range f)ᶜ)) (Fin (Fintype.card ↥(Set.range f)ᶜ)) O :=
    { toFun := fun X => ((LinearMap.toMatrix bM bM (Matrix.toLin' X)).submatrix e e).toBlocks₂₂.submatrix eb.symm eb.symm
      map_add' := fun X Y => by ext i j; simp [toBlocks₂₂, map_add]
      map_smul' := fun r X => by ext i j; simp [toBlocks₂₂, map_smul] }
  let ρa : G →* Matrix (Fin o) (Fin o) O :=
    { toFun := fun h => La (ρ h)
      map_one' := by
        show (Nb 1).toBlocks₁₁ = 1
        rw [Nb_one 1 (map_one ρ), toBlocks₁₁_one']
      map_mul' := fun h h' => by
        show (Nb (h * h')).toBlocks₁₁ = (Nb h).toBlocks₁₁ * (Nb h').toBlocks₁₁
        rw [Nb_mul_apply]; exact toBlocks₁₁_mul' _ _ (hlowerLeftZero h') }
  let ρb : G →* Matrix (Fin (Fintype.card ↥(Set.range f)ᶜ)) (Fin (Fintype.card ↥(Set.range f)ᶜ)) O :=
    { toFun := fun h => Lb (ρ h)
      map_one' := by
        show (Nb 1).toBlocks₂₂.submatrix eb.symm eb.symm = 1
        rw [Nb_one 1 (map_one ρ), toBlocks₂₂_one', submatrix_one_equiv]
      map_mul' := fun h h' => by
        show (Nb (h * h')).toBlocks₂₂.submatrix eb.symm eb.symm =
          (Nb h).toBlocks₂₂.submatrix eb.symm eb.symm * (Nb h').toBlocks₂₂.submatrix eb.symm eb.symm
        rw [Nb_mul_apply, toBlocks₂₂_mul' _ _ (hlowerLeftZero h), submatrix_mul_equiv] }
  have hcard : Fintype.card ι = o + Fintype.card ↥(Set.range f)ᶜ := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
  have hQ : 0 < Fintype.card ↥(Set.range f)ᶜ := by
    rw [Fintype.card_pos_iff]
    by_contra hQe
    rw [not_nonempty_iff] at hQe
    apply ne_top
    have hall : ∀ j, bM j ∈ N := fun j => by
      by_cases hj : j ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hj; exact fN i
      · exact (hQe.false ⟨j, hj⟩).elim
    have hsingle : ∀ k, ι' (Pi.single k (1 : O)) ∈ W := fun k => by
      rw [← memN, ← bM.sum_repr (Pi.single k (1 : O))]
      exact N.sum_mem fun j _ => N.smul_mem _ (hall j)
    rw [eq_top_iff]
    rintro w -
    rw [← (Pi.basisFun (FractionRing O) ι).sum_repr w]
    refine W.sum_mem fun k _ => W.smul_mem _ ?_
    have : ι' (Pi.single k (1 : O)) = Pi.basisFun (FractionRing O) ι k := by
      ext m; rw [ι'_apply, Pi.basisFun_apply]; by_cases hmk : m = k <;> simp [hmk]
    rw [← this]; exact hsingle k
  have ho : 0 < o := by
    rcases Nat.eq_zero_or_pos o with h0 | h0
    · exfalso
      subst h0
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne_bot
      obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O) (Finset.univ.image w)
      have hint : ∀ k, ∃ x : O, algebraMap O (FractionRing O) x = (b : O) • w k :=
        fun k => hb _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      choose v hv using hint
      have hvN : v ∈ N := by
        rw [memN]
        have : ι' v = (b : O) • w := by ext k; rw [ι'_apply, hv]; rfl
        rw [this]; exact W.smul_of_tower_mem _ hw
      have h00 : (⟨v, hvN⟩ : N) = 0 := by rw [← bN.sum_repr ⟨v, hvN⟩]; simp
      have hv0 : v = 0 := congrArg Subtype.val h00
      apply hw0
      ext k
      have h1 := hv k
      rw [hv0, Pi.zero_apply, map_zero, Algebra.smul_def] at h1
      have hb0 : algebraMap O (FractionRing O) b ≠ 0 := (map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero b)
      exact (mul_eq_zero.1 h1.symm).resolve_left hb0
    · exact h0
  refine ⟨o, Fintype.card ↥(Set.range f)ᶜ, ρa, ρb, La, Lb, by omega, by omega, fun h => ?_,
    fun h e1 => ⟨?_, ?_⟩, fun h => rfl, fun h => rfl⟩
  · show _ = (Nb h).toBlocks₁₁.charpoly * ((Nb h).toBlocks₂₂.submatrix eb.symm eb.symm).charpoly
    rw [← reindex_apply, charpoly_reindex]; exact Nb_cp h
  · show (Nb h).toBlocks₁₁ = 1
    rw [Nb_one h e1, toBlocks₁₁_one']
  · show (Nb h).toBlocks₂₂.submatrix eb.symm eb.symm = 1
    rw [Nb_one h e1, toBlocks₂₂_one', submatrix_one_equiv]

end Lattice

end ArtinAllFieldsProofs.CharacterZeros.ConstAux
