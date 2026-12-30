import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.CentraliserProperness
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationCharts.DeterminantBaseChange
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.AdditiveCharacter
section
open Matrix Polynomial
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.BlockIntegralVolume
section ultra
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}
variable (K) in
def oK : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
theorem mem_integers_iff_norm_le_one₁₉ {x : K} : x ∈ oK K ↔ ‖x‖ ≤ 1 := Iff.rfl
theorem norm_of_integral {x : K} (h : IsIntegral (oK K) x) : ‖x‖ ≤ 1 := by
  obtain ⟨Q, hQ, e⟩ := h
  by_contra hx
  push Not at hx
  have hd : Q.natDegree ≠ 0 := fun h0 => by
    have := Polynomial.eq_one_of_monic_natDegree_zero hQ h0
    simp [this] at e
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at e
  simp only [hQ.coeff_natDegree, map_one, one_mul] at e
  have h1 : ‖∑ i ∈ Finset.range Q.natDegree, (algebraMap (oK K) K) (Q.coeff i) * x ^ i‖ < ‖x‖ ^ Q.natDegree := by
    have hp : 0 < ‖x‖ ^ Q.natDegree := by positivity
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (C := ‖x‖ ^ (Q.natDegree - 1)) (by positivity) fun i hi => ?_) ?_
    · rw [norm_mul, norm_pow]
      have h2 : ‖(algebraMap (oK K) K) (Q.coeff i)‖ ≤ 1 := (Q.coeff i).2
      have h3 : ‖x‖ ^ i ≤ ‖x‖ ^ (Q.natDegree - 1) :=
        pow_le_pow_right₀ hx.le (by have := Finset.mem_range.1 hi; omega)
      calc _ ≤ 1 * ‖x‖ ^ (Q.natDegree - 1) := mul_le_mul h2 h3 (by positivity) zero_le_one
        _ = _ := one_mul _
    · exact pow_lt_pow_right₀ hx (by omega)
  rw [eq_neg_of_add_eq_zero_left e, norm_neg, norm_pow] at h1
  exact lt_irrefl _ h1
theorem coeff_of_integral {t : Matrix (Fin n) (Fin n) K} (h : IsIntegral (oK K) t) (i : ℕ) :
    ‖t.charpoly.coeff i‖ ≤ 1 := by
  let L := AlgebraicClosure K
  let tL : Matrix (Fin n) (Fin n) L := t.map (algebraMap K L)
  have hc : tL.charpoly = t.charpoly.map (algebraMap K L) := Matrix.charpoly_map t (algebraMap K L)
  have hr : ∀ a ∈ tL.charpoly.roots, IsIntegral (oK K) a := by
    intro a ha
    obtain ⟨Q, hQ, e⟩ := h
    have hn : Nonempty (Fin n) := by
      by_contra hn
      have : IsEmpty (Fin n) := not_nonempty_iff.1 hn
      have h1 : tL.charpoly = 1 := by rw [Matrix.charpoly]; exact Matrix.det_isEmpty
      simp at ha
    refine ⟨Q, hQ, ?_⟩
    have hs : a ∈ spectrum L tL := Matrix.mem_spectrum_iff_isRoot_charpoly.2 ((mem_roots'.1 ha).2)
    have e1 : aeval tL (Q.map (algebraMap (oK K) L)) = 0 := by
      rw [aeval_map_algebraMap]
      have : aeval tL Q = (aeval t Q).map (algebraMap K L) := by
        have := Polynomial.aeval_algHom_apply (((Algebra.ofId K L).mapMatrix (m := Fin n)).restrictScalars (oK K)) t Q
        simp at this
        exact this
      rw [this, show aeval t Q = 0 from e]; simp
    have e2 := spectrum.subset_polynomial_aeval tL (Q.map (algebraMap (oK K) L)) ⟨a, hs, rfl⟩
    rw [e1, spectrum.zero_eq] at e2
    have e3 : (Q.map (algebraMap (oK K) L)).eval a = 0 := e2
    rwa [eval_map] at e3
  have hsp : tL.charpoly = (tL.charpoly.roots.map fun a => X - C a).prod := by
    have := (IsAlgClosed.splits tL.charpoly).eq_prod_roots
    rwa [(Matrix.charpoly_monic tL).leadingCoeff, C_1, one_mul] at this
  have hl : tL.charpoly ∈ Polynomial.lifts (integralClosure (oK K) L).val.toRingHom := by
    rw [hsp]
    refine Subsemiring.multiset_prod_mem _ _ fun p hp => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
    have ia : a ∈ integralClosure (oK K) L := hr a ha
    exact ⟨X - C ⟨a, ia⟩, by simp⟩
  obtain ⟨s, hs⟩ := (lifts_iff_coeff_lifts _).1 hl i
  have h1 : IsIntegral (oK K) (algebraMap K L (t.charpoly.coeff i)) := by
    rw [← coeff_map, ← hc, ← hs]; exact s.2
  exact norm_of_integral ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K L).injective).1 h1)
theorem integral_of_coeff {t : Matrix (Fin n) (Fin n) K} (h : ∀ i, ‖t.charpoly.coeff i‖ ≤ 1) :
    IsIntegral (oK K) t := by
  have hl : t.charpoly ∈ Polynomial.lifts (algebraMap (oK K) K) :=
    (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, h i⟩, rfl⟩
  obtain ⟨Q, e, d, hQ⟩ := lifts_and_natDegree_eq_and_monic hl t.charpoly_monic
  refine ⟨Q, hQ, ?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap K, e]; exact t.aeval_self_charpoly
theorem integral_mul {t s : Matrix (Fin n) (Fin n) K} (c : t * s = s * t) (ht : IsIntegral (oK K) t)
    (hs : IsIntegral (oK K) s) : IsIntegral (oK K) (t * s) := by
  have hc : ∀ a ∈ ({t, s} : Set (Matrix (Fin n) (Fin n) K)), ∀ b ∈ ({t, s} : Set (Matrix (Fin n) (Fin n) K)), a * b = b * a := by
    rintro a (rfl | rfl) b (rfl | rfl) <;> simp [c]
  letI := Algebra.adjoinCommRingOfComm (oK K) (fun a_ ha_ b_ hb_ _ => (hc) a_ ha_ b_ hb_)
  let A := Algebra.adjoin (oK K) ({t, s} : Set (Matrix (Fin n) (Fin n) K))
  have hinj : Function.Injective A.val := Subtype.val_injective
  let t' : A := ⟨t, Algebra.subset_adjoin (by simp)⟩
  let s' : A := ⟨s, Algebra.subset_adjoin (by simp)⟩
  have h1 : IsIntegral (oK K) t' := (isIntegral_algHom_iff A.val hinj).1 ht
  have h2 : IsIntegral (oK K) s' := (isIntegral_algHom_iff A.val hinj).1 hs
  exact (isIntegral_algHom_iff A.val hinj).2 (IsIntegral.mul h1 h2)
end ultra
section blocks
variable {R : Type} [CommRing R] {a b : ℕ}
theorem aeval_units_inv_mul_mul {n : ℕ} (D : (Matrix (Fin n) (Fin n) R)ˣ) (Y : Matrix (Fin n) (Fin n) R) (q : R[X]) :
    aeval ((D⁻¹).val * Y * D.val) q = (D⁻¹).val * aeval Y q * D.val := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, add_mul]
  | monomial n c =>
    have hp : ((D⁻¹).val * Y * D.val) ^ n = (D⁻¹).val * Y ^ n * D.val := by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        calc _ = (D⁻¹).val * Y ^ m * (D.val * (D⁻¹).val) * Y * D.val := by noncomm_ring
          _ = _ := by simp [mul_assoc]
    simp only [aeval_monomial, hp]
    rw [Algebra.algebraMap_eq_smul_one]
    simp [Matrix.smul_mul, Matrix.mul_smul]
theorem conjTranspose_aeval [StarRing R] {n : ℕ} (X : Matrix (Fin n) (Fin n) R) (q : R[X]) :
    (aeval X q)ᴴ = aeval Xᴴ (q.map (starRingEnd R)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, conjTranspose_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, starRingEnd_apply]
def bdM (x : Matrix (Fin a) (Fin a) R) (y : Matrix (Fin b) (Fin b) R) : Matrix (Fin (a + b)) (Fin (a + b)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x 0 0 y)
theorem blockDiag_mul_blockDiag₄ (x x' : Matrix (Fin a) (Fin a) R) (y y' : Matrix (Fin b) (Fin b) R) :
    bdM x y * bdM x' y' = bdM (x * x') (y * y') := by
  simp [bdM, Matrix.fromBlocks_multiply, Matrix.submatrix_mul_equiv]
theorem blockDiag_one_one₂ : bdM (1 : Matrix (Fin a) (Fin a) R) (1 : Matrix (Fin b) (Fin b) R) = 1 := by
  simp [bdM, Matrix.fromBlocks_one]
theorem blockDiag_add_add (x x' : Matrix (Fin a) (Fin a) R) (y y' : Matrix (Fin b) (Fin b) R) :
    bdM (x + x') (y + y') = bdM x y + bdM x' y' := by
  have : Matrix.fromBlocks (x + x') 0 0 (y + y') = Matrix.fromBlocks x 0 0 y + Matrix.fromBlocks x' 0 0 y' := by
    simp [Matrix.fromBlocks_add]
  simp only [bdM, this]
  rfl
theorem blockDiag_smul_smul (c : R) (x : Matrix (Fin a) (Fin a) R) (y : Matrix (Fin b) (Fin b) R) :
    bdM (c • x) (c • y) = c • bdM x y := by
  have : Matrix.fromBlocks (c • x) 0 0 (c • y) = c • Matrix.fromBlocks x 0 0 y := by
    simp [Matrix.fromBlocks_smul]
  simp only [bdM, this]
  rfl
theorem eq_of_blockDiag_eq {x x' : Matrix (Fin a) (Fin a) R} {y y' : Matrix (Fin b) (Fin b) R} (h : bdM x y = bdM x' y') : x = x' ∧ y = y' := by
  have := (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective h
  have := Matrix.fromBlocks_inj.1 this
  exact ⟨this.1, this.2.2.2⟩
def bdA : (Matrix (Fin a) (Fin a) R × Matrix (Fin b) (Fin b) R) →ₐ[R] Matrix (Fin (a + b)) (Fin (a + b)) R where
  toFun p := bdM p.1 p.2
  map_one' := blockDiag_one_one₂
  map_mul' p q := (blockDiag_mul_blockDiag₄ _ _ _ _).symm
  map_zero' := by simp [bdM]
  map_add' p q := blockDiag_add_add _ _ _ _
  commutes' r := by
    change bdM (algebraMap R _ r) (algebraMap R _ r) = _
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, blockDiag_smul_smul, blockDiag_one_one₂, Algebra.algebraMap_eq_smul_one]
theorem aeval_bd (x : Matrix (Fin a) (Fin a) R) (y : Matrix (Fin b) (Fin b) R) (f : R[X]) :
    aeval (bdM x y) f = bdM (aeval x f) (aeval y f) := by
  have h1 := Polynomial.aeval_algHom_apply (bdA (R := R) (a := a) (b := b)) (x, y) f
  have h2 := Polynomial.aeval_algHom_apply (AlgHom.fst R (Matrix (Fin a) (Fin a) R) (Matrix (Fin b) (Fin b) R)) (x, y) f
  have h3 := Polynomial.aeval_algHom_apply (AlgHom.snd R (Matrix (Fin a) (Fin a) R) (Matrix (Fin b) (Fin b) R)) (x, y) f
  change aeval x f = (aeval (x, y) f).1 at h2
  change aeval y f = (aeval (x, y) f).2 at h3
  change aeval (bdM x y) f = bdM (aeval (x, y) f).1 (aeval (x, y) f).2 at h1
  rw [h1, h2, h3]
theorem map_blockDiag {S : Type} [CommRing S] (f : R →+* S) (x : Matrix (Fin a) (Fin a) R) (y : Matrix (Fin b) (Fin b) R) :
    (bdM x y).map f = bdM (x.map f) (y.map f) := by
  ext i j
  simp only [bdM, Matrix.reindex_apply, Matrix.map_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
theorem conjTranspose_blockDiag [StarRing R] (x : Matrix (Fin a) (Fin a) R) (y : Matrix (Fin b) (Fin b) R) :
    (bdM x y)ᴴ = bdM xᴴ yᴴ := by
  ext i j
  simp only [bdM, Matrix.reindex_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp [Matrix.conjTranspose_apply]
theorem charpoly_blockDiag₂ (x : Matrix (Fin a) (Fin a) R) (y : Matrix (Fin b) (Fin b) R) :
    (bdM x y).charpoly = x.charpoly * y.charpoly := by
  rw [bdM, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
theorem split_of_comm (m : Matrix (Fin (a + b)) (Fin (a + b)) R) (hm : m * bdM 0 1 = bdM 0 1 * m) :
    ∃ x y, m = bdM x y := by
  obtain ⟨m', rfl⟩ := (Matrix.reindex finSumFinEquiv finSumFinEquiv).surjective m
  rw [← Matrix.fromBlocks_toBlocks m'] at hm ⊢
  have h2 := (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective (a₁ := _ * _) (a₂ := _ * _) (by
    simpa [bdM, Matrix.submatrix_mul_equiv] using hm)
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h2
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul] at h2
  have h3 := Matrix.fromBlocks_inj.1 h2
  refine ⟨m'.toBlocks₁₁, m'.toBlocks₂₂, ?_⟩
  rw [bdM, ← h3.2.1, ← h3.2.2.1]
def BdG : GL (Fin a) R × GL (Fin b) R →* GL (Fin (a + b)) R :=
  (Units.map (bdA (R := R) (a := a) (b := b)).toMonoidHom).comp MulEquiv.prodUnits.symm.toMonoidHom
theorem val_blockDiagGL (p : GL (Fin a) R × GL (Fin b) R) : (BdG p).val = bdM p.1.val p.2.val := rfl
theorem blockDiagGL_injective : Function.Injective (BdG (R := R) (a := a) (b := b)) := fun p q h => by
  have := eq_of_blockDiag_eq (congrArg Units.val h : (BdG p).val = (BdG q).val)
  exact Prod.ext (Units.ext this.1) (Units.ext this.2)
theorem exists_blockDiagGL_eq_of_commute (t : GL (Fin (a + b)) R) (h : t.val * bdM 0 1 = bdM 0 1 * t.val) : ∃ p, BdG p = t := by
  have h' : (t⁻¹).val * bdM 0 1 = bdM 0 1 * (t⁻¹).val := by
    have e1 : (t⁻¹).val * t.val = 1 := by simp
    have e2 : t.val * (t⁻¹).val = 1 := by simp
    calc _ = (t⁻¹).val * bdM 0 1 * (t.val * (t⁻¹).val) := by rw [e2, mul_one]
      _ = (t⁻¹).val * (bdM 0 1 * t.val) * (t⁻¹).val := by noncomm_ring
      _ = (t⁻¹).val * (t.val * bdM 0 1) * (t⁻¹).val := by rw [h]
      _ = ((t⁻¹).val * t.val) * bdM 0 1 * (t⁻¹).val := by noncomm_ring
      _ = _ := by rw [e1, one_mul]
  obtain ⟨x, y, e⟩ := split_of_comm _ h
  obtain ⟨x', y', e'⟩ := split_of_comm _ h'
  have c1 : bdM x y * bdM x' y' = 1 := by rw [← e, ← e']; simp
  have c2 : bdM x' y' * bdM x y = 1 := by rw [← e, ← e']; simp
  rw [blockDiag_mul_blockDiag₄, ← blockDiag_one_one₂] at c1 c2
  have d1 := eq_of_blockDiag_eq c1
  have d2 := eq_of_blockDiag_eq c2
  exact ⟨(⟨x, x', d1.1, d2.1⟩, ⟨y, y', d1.2, d2.2⟩), Units.ext (by rw [val_blockDiagGL]; exact e.symm)⟩
theorem map_blockDiagGL {S : Type} [CommRing S] (f : R →+* S) (p : GL (Fin a) R × GL (Fin b) R) :
    Matrix.GeneralLinearGroup.map f (BdG p) = BdG (Matrix.GeneralLinearGroup.map f p.1, Matrix.GeneralLinearGroup.map f p.2) :=
  Units.ext (map_blockDiag f _ _)
end blocks
section idx
variable {G G' : Type} [Group G] [Group G']
def mQ (A B C : Subgroup G) : ℂ := ((A ⊔ B).relIndex C : ℂ) / Nat.card (A ⊓ B : Subgroup G)
theorem mQ_map_of_injective (f : G →* G') (hf : Function.Injective f) (A B C : Subgroup G) :
    mQ (A.map f) (B.map f) (C.map f) = mQ A B C := by
  rw [mQ, mQ, ← Subgroup.map_sup, ← Subgroup.map_inf _ _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]
  congr 2
  exact Nat.card_congr (Subgroup.equivMapOfInjective _ f hf).toEquiv.symm
theorem mQ_prod_eq_mul {H : Type} [Group H] (A B C : Subgroup G) (A' B' C' : Subgroup H) :
    mQ (A.prod A') (B.prod B') (C.prod C') = mQ A B C * mQ A' B' C' := by
  have e1 : A.prod A' ⊔ B.prod B' = (A ⊔ B).prod (A' ⊔ B') := by
    refine le_antisymm (sup_le (Subgroup.prod_mono le_sup_left le_sup_left) (Subgroup.prod_mono le_sup_right le_sup_right)) ?_
    have h1 : A ⊔ B ≤ (A.prod A' ⊔ B.prod B').comap (MonoidHom.inl G H) := sup_le
      (fun x hx => Subgroup.mem_sup_left (Subgroup.mem_prod.2 ⟨hx, one_mem _⟩))
      fun x hx => Subgroup.mem_sup_right (Subgroup.mem_prod.2 ⟨hx, one_mem _⟩)
    have h2 : A' ⊔ B' ≤ (A.prod A' ⊔ B.prod B').comap (MonoidHom.inr G H) := sup_le
      (fun x hx => Subgroup.mem_sup_left (Subgroup.mem_prod.2 ⟨one_mem _, hx⟩))
      fun x hx => Subgroup.mem_sup_right (Subgroup.mem_prod.2 ⟨one_mem _, hx⟩)
    rintro ⟨x, y⟩ h
    obtain ⟨hx, hy⟩ := Subgroup.mem_prod.1 h
    have : ((x, y) : G × H) = (x, 1) * (1, y) := by simp
    rw [this]
    exact mul_mem (h1 hx) (h2 hy)
  have e2 : A.prod A' ⊓ B.prod B' = (A ⊓ B).prod (A' ⊓ B') := by
    ext ⟨x, y⟩
    simp only [Subgroup.mem_inf, Subgroup.mem_prod]
    tauto
  have e3 : ∀ (P Q : Subgroup G) (P' Q' : Subgroup H), (P.prod P').relIndex (Q.prod Q') = P.relIndex Q * P'.relIndex Q' := by
    intro P Q P' Q'
    have e := Subgroup.index_prod (P.subgroupOf Q) (P'.subgroupOf Q')
    rw [Subgroup.relIndex, Subgroup.relIndex, Subgroup.relIndex, ← e,
      ← Subgroup.index_comap_of_surjective (f := (Subgroup.prodEquiv Q Q').toMonoidHom) _ (Subgroup.prodEquiv Q Q').surjective]
    congr 1
  have e4 : ∀ (P : Subgroup G) (P' : Subgroup H), Nat.card (P.prod P' : Subgroup (G × H)) = Nat.card P * Nat.card P' := fun P P' => by
    rw [← Nat.card_prod]; exact Nat.card_congr (Subgroup.prodEquiv P P').toEquiv
  rw [mQ, mQ, mQ, e1, e2, e3, e4]
  push_cast
  rw [div_mul_div_comm]
end idx
end UnitaryTraceFormula.BlockIntegralVolume
end
end
section
open scoped Topology ENNReal Classical
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.BlockIntegralVolume
open SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.Ct
theorem index_sup_mul_card_inf {A : Type} [CommGroup A] (Γ T₀ S : Subgroup A) (hS : S ≤ T₀) :
    (Γ ⊔ S).index * Nat.card (Γ ⊓ T₀ : Subgroup A) = (Γ ⊔ T₀).index * S.relIndex T₀ * Nat.card (Γ ⊓ S : Subgroup A) := by
  have e1 := Subgroup.relIndex_mul_index (sup_le_sup_left hS Γ)
  have e2 : (Γ ⊔ S).relIndex (Γ ⊔ T₀) = (Γ ⊔ S).relIndex T₀ := by
    have := Subgroup.relIndex_sup_left T₀ (Γ ⊔ S)
    rwa [sup_assoc, sup_of_le_right hS] at this
  have e3 := Subgroup.relIndex_mul_relIndex S ((Γ ⊔ S) ⊓ T₀) T₀ (le_inf le_sup_right hS) inf_le_right
  have e4 : ((Γ ⊔ S) ⊓ T₀).relIndex T₀ = (Γ ⊔ S).relIndex T₀ := Subgroup.inf_relIndex_right _ _
  have e5 : (Γ ⊔ S) ⊓ T₀ = S ⊔ (Γ ⊓ T₀) := by rw [sup_comm, sup_inf_assoc_of_le _ hS]
  have e6 : S.relIndex (S ⊔ (Γ ⊓ T₀)) = S.relIndex (Γ ⊓ T₀) := Subgroup.relIndex_sup_left _ _
  have e7 := Subgroup.relIndex_mul_relIndex ⊥ (Γ ⊓ S) (Γ ⊓ T₀) bot_le (inf_le_inf_left Γ hS)
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at e7
  have e8 : (Γ ⊓ S).relIndex (Γ ⊓ T₀) = S.relIndex (Γ ⊓ T₀) := by
    rw [← Subgroup.inf_relIndex_right S (Γ ⊓ T₀)]
    congr 1
    ext z
    simp only [Subgroup.mem_inf]
    exact ⟨fun h => ⟨h.2, h.1, hS h.2⟩, fun h => ⟨h.2.1, h.1⟩⟩
  rw [e5] at e3 e4
  rw [e6, e4] at e3
  rw [e2] at e1
  rw [e8] at e7
  rw [← e1, ← e3, ← e7]
  ring
theorem relIndex_sup_mul_card_inf {G : Type} [Group G] (T Γ T₀ S : Subgroup G) (hΓ : Γ ≤ T) (hT₀ : T₀ ≤ T) (hS : S ≤ T₀)
    (hc : ∀ s ∈ T, ∀ t ∈ T, s * t = t * s) :
    (Γ ⊔ S).relIndex T * Nat.card (Γ ⊓ T₀ : Subgroup G) =
      (Γ ⊔ T₀).relIndex T * S.relIndex T₀ * Nat.card (Γ ⊓ S : Subgroup G) := by
  let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := fun a b => Subtype.ext (hc _ a.2 _ b.2) }
  have h := index_sup_mul_card_inf (Γ.subgroupOf T) (T₀.subgroupOf T) (S.subgroupOf T) (fun z hz => Subgroup.mem_subgroupOf.2 (hS (Subgroup.mem_subgroupOf.1 hz)))
  have c : ∀ {P Q : Subgroup G}, P ≤ T → Nat.card (P.subgroupOf T ⊓ Q.subgroupOf T : Subgroup T) = Nat.card (P ⊓ Q : Subgroup G) := by
    intro P Q hP
    refine Nat.card_congr ⟨fun z => ⟨z.1.1, z.2.1, z.2.2⟩, fun z => ⟨⟨z.1, hP z.2.1⟩, z.2.1, z.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [c hΓ, c hΓ, ← Subgroup.subgroupOf_sup hΓ (hS.trans hT₀), ← Subgroup.subgroupOf_sup hΓ hT₀, Subgroup.relIndex_subgroupOf hT₀] at h
  exact h
theorem mem_sup_mul {G : Type} [Group G] {Γ S : Subgroup G} (hc : ∀ s ∈ Γ, ∀ t ∈ S, s * t = t * s) {h : G}
    (hh : h ∈ Γ ⊔ S) : ∃ g ∈ Γ, ∃ s ∈ S, h = g * s := by
  let L : Subgroup G :=
    { carrier := {h | ∃ g ∈ Γ, ∃ s ∈ S, h = g * s}
      one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨g, hg, s, hs, rfl⟩ ⟨g', hg', s', hs', rfl⟩
        refine ⟨g * g', mul_mem hg hg', s * s', mul_mem hs hs', ?_⟩
        rw [mul_assoc, ← mul_assoc s, ← hc _ hg' _ hs]; group
      inv_mem' := by
        rintro _ ⟨g, hg, s, hs, rfl⟩
        refine ⟨g⁻¹, inv_mem hg, s⁻¹, inv_mem hs, ?_⟩
        rw [mul_inv_rev]
        exact ((show Commute g s from hc _ hg _ hs).inv_inv).eq.symm }
  have : Γ ⊔ S ≤ L := sup_le (fun g hg => ⟨g, hg, 1, one_mem _, by simp⟩) fun s hs => ⟨1, one_mem _, s, hs, by simp⟩
  exact this hh
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
def B (U : Subgroup G) (z : G) : Set G := {w | z⁻¹ * w ∈ U}
theorem B_open {U : Subgroup G} (hU : IsOpen (U : Set G)) (z : G) : IsOpen (B U z) :=
  hU.preimage (continuous_const_mul z⁻¹)
theorem int_B {U : Subgroup G} (hU : IsOpen (U : Set G)) {a : G → ℝ≥0∞} (ia : ∀ j ∈ U, ∀ x, a (x * j) = a x) (z : G) :
    ∫⁻ w in B U z, a w ∂μ = a z * μ U := by
  have h : ∀ w ∈ B U z, a w = a z := fun w hw => by
    have := ia _ hw z
    simpa using this
  rw [setLIntegral_congr_fun (B_open hU z).measurableSet h, setLIntegral_const]
  congr 1
  exact measure_preimage_mul μ z⁻¹ _
def O (Γ U : Subgroup G) (y : G) : Set G := {w | ∃ g ∈ Γ, w ∈ B U (g * y)}
theorem O_open {U : Subgroup G} (Γ : Subgroup G) (hU : IsOpen (U : Set G)) (y : G) : IsOpen (O Γ U y) := by
  have : O Γ U y = ⋃ g ∈ Γ, B U (g * y) := by ext w; simp [O]
  rw [this]
  exact isOpen_biUnion fun g _ => B_open hU _
theorem int_O {Γ U W : Subgroup G} (hU : IsOpen (U : Set G)) [Countable Γ] {a : G → ℝ≥0∞}
    (ia : ∀ j ∈ U, ∀ x, a (x * j) = a x) (ha : ∀ x, ∑' t : Γ, a (t * x) = 1) (y : G) (hW : W ≤ Γ)
    (hW' : ∀ g ∈ Γ, g ∈ W ↔ y⁻¹ * g * y ∈ U) (hfin : Finite W) :
    (Nat.card W : ℝ≥0∞) * ∫⁻ w in O Γ U y, a w ∂μ = μ U := by
  have ma : Measurable a := lc_meas (lc_of hU ia)
  have key : ∀ w, ∑' g : Γ, (B U (g * y)).indicator a w = (O Γ U y).indicator (fun w => (Nat.card W : ℝ≥0∞) * a w) w := by
    intro w
    have e1 : ∀ g : Γ, (B U (g * y)).indicator a w = ({g : Γ | w ∈ B U (g * y)}).indicator (fun _ => a w) g := by
      intro g
      by_cases h : w ∈ B U (g * y) <;> simp [Set.indicator, h]
    rw [tsum_congr e1, ← tsum_subtype, ENNReal.tsum_set_const]
    by_cases hw : w ∈ O Γ U y
    · obtain ⟨g0, hg0, hb⟩ := hw
      have hO : w ∈ O Γ U y := ⟨g0, hg0, hb⟩
      rw [Set.indicator_of_mem hO]
      have e2 : {g : Γ | w ∈ B U (g * y)} = (fun z : Γ => (⟨g0, hg0⟩ : Γ) * z) '' ((W.subgroupOf Γ : Subgroup Γ) : Set Γ) := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, Subgroup.mem_subgroupOf, B]
        constructor
        · intro h
          refine ⟨⟨g0, hg0⟩⁻¹ * g, ?_, by simp⟩
          refine (hW' _ (by simp [mul_mem, g.2, hg0])).2 ?_
          have : y⁻¹ * ((((⟨g0, hg0⟩ : Γ)⁻¹ * g : Γ)) : G) * y = (g0 * y)⁻¹ * w * ((g * y)⁻¹ * w)⁻¹ := by
            simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
          rw [this]
          exact mul_mem hb (inv_mem h)
        · rintro ⟨z, hz, rfl⟩
          have h1 := (hW' _ z.2).1 hz
          have : ((⟨g0, hg0⟩ * z : Γ) * y : G)⁻¹ * w = (y⁻¹ * z * y)⁻¹ * ((g0 * y)⁻¹ * w) := by
            simp only [Subgroup.coe_mul]; group
          rw [this]
          exact mul_mem (inv_mem h1) hb
      rw [e2, (mul_right_injective _).encard_image]
      congr 1
      have : Finite (W.subgroupOf Γ) := Finite.of_injective (fun z => (⟨z.1.1, z.2⟩ : W)) fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : W => z.1) h))
      rw [← (Set.toFinite _).cast_ncard_eq, ← Nat.card_coe_set_eq]
      have e : Nat.card (((W.subgroupOf Γ : Subgroup Γ) : Set Γ)) = Nat.card W :=
        Nat.card_congr (⟨fun z => ⟨z.1.1, z.2⟩, fun z => ⟨⟨z.1, hW z.2⟩, z.2⟩, fun _ => rfl, fun _ => rfl⟩ : ((W.subgroupOf Γ : Subgroup Γ) : Set Γ) ≃ W)
      rw [e]; norm_cast
    · rw [Set.indicator_of_notMem hw]
      have : {g : Γ | w ∈ B U (g * y)} = ∅ := Set.eq_empty_of_forall_notMem fun g hg => hw ⟨g, g.2, hg⟩
      simp [this]
  calc (Nat.card W : ℝ≥0∞) * ∫⁻ w in O Γ U y, a w ∂μ = ∫⁻ w in O Γ U y, (Nat.card W : ℝ≥0∞) * a w ∂μ :=
        (lintegral_const_mul _ ma).symm
    _ = ∫⁻ w, (O Γ U y).indicator (fun w => (Nat.card W : ℝ≥0∞) * a w) w ∂μ :=
        (lintegral_indicator (O_open Γ hU y).measurableSet _).symm
    _ = ∫⁻ w, ∑' g : Γ, (B U (g * y)).indicator a w ∂μ := lintegral_congr fun w => (key w).symm
    _ = ∑' g : Γ, ∫⁻ w, (B U (g * y)).indicator a w ∂μ :=
        lintegral_tsum fun g => (ma.indicator (B_open hU _).measurableSet).aemeasurable
    _ = ∑' g : Γ, a (g * y) * μ U := tsum_congr fun g => by
        rw [lintegral_indicator (B_open hU _).measurableSet, int_B hU ia]
    _ = μ U := by rw [ENNReal.tsum_mul_right, ha, one_mul]
theorem int_D {T Γ U S : Subgroup G} (hU : IsOpen (U : Set G)) [Countable Γ] {a : G → ℝ≥0∞}
    (ia : ∀ j ∈ U, ∀ x, a (x * j) = a x) (ha : ∀ x, ∑' t : Γ, a (t * x) = 1) (hΓ : Γ ≤ T)
    (hc : ∀ s ∈ T, ∀ t ∈ T, s * t = t * s) (x : G) (hST : S ≤ T) (hS : ∀ t ∈ T, t ∈ S ↔ x⁻¹ * t * x ∈ U)
    (hfin : Finite (Γ ⊓ S : Subgroup G)) (hidx : (Γ ⊔ S).relIndex T ≠ 0) :
    (Nat.card (Γ ⊓ S : Subgroup G) : ℝ≥0∞) * ∫⁻ w in {w | ∃ t ∈ T, ∃ u ∈ U, w = t * x * u}, a w ∂μ =
      ((Γ ⊔ S).relIndex T : ℝ≥0∞) * μ U := by
  have cΓS : ∀ s ∈ Γ, ∀ t ∈ S, s * t = t * s := fun s hs t ht => hc s (hΓ hs) t (hST ht)
  have hHT : Γ ⊔ S ≤ T := sup_le hΓ hST
  have : ((Γ ⊔ S).subgroupOf T).FiniteIndex := ⟨hidx⟩
  have : Finite (T ⧸ (Γ ⊔ S).subgroupOf T) := inferInstance
  let _ : Fintype (T ⧸ (Γ ⊔ S).subgroupOf T) := Fintype.ofFinite _
  let r : T ⧸ (Γ ⊔ S).subgroupOf T → G := fun q => (q.out : T).1
  have hr : ∀ q, r q ∈ T := fun q => q.out.2
  have cover : {w | ∃ t ∈ T, ∃ u ∈ U, w = t * x * u} = ⋃ q, O Γ U (r q * x) := by
    ext w
    constructor
    · rintro ⟨t, ht, u, hu, rfl⟩
      let q : T ⧸ (Γ ⊔ S).subgroupOf T := QuotientGroup.mk ⟨t, ht⟩
      have hq : (q.out)⁻¹ * ⟨t, ht⟩ ∈ (Γ ⊔ S).subgroupOf T := QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
      have hq' : (r q)⁻¹ * t ∈ Γ ⊔ S := Subgroup.mem_subgroupOf.1 hq
      obtain ⟨g, hg, s, hs, e⟩ := mem_sup_mul cΓS hq'
      refine Set.mem_iUnion.2 ⟨q, g, hg, ?_⟩
      have e' : t = g * r q * s := by
        have : t = r q * (g * s) := by rw [← e]; group
        rw [this, ← mul_assoc, hc _ (hr q) _ (hΓ hg)]
      change (g * (r q * x))⁻¹ * (t * x * u) ∈ U
      have : (g * (r q * x))⁻¹ * (t * x * u) = (x⁻¹ * s * x) * u := by rw [e']; group
      rw [this]
      exact mul_mem ((hS s (hST hs)).1 hs) hu
    · intro hw
      obtain ⟨q, g, hg, hb⟩ := Set.mem_iUnion.1 hw
      exact ⟨g * r q, mul_mem (hΓ hg) (hr q), _, hb, by group⟩
  have disj : Pairwise (Function.onFun Disjoint fun q => O Γ U (r q * x)) := by
    intro q q' hne
    refine Set.disjoint_left.2 ?_
    rintro w ⟨g, hg, hb⟩ ⟨g', hg', hb'⟩
    apply hne
    have hb1 : (g * (r q * x))⁻¹ * w ∈ U := hb
    have hb2 : (g' * (r q' * x))⁻¹ * w ∈ U := hb'
    have zT : (g' * r q')⁻¹ * (g * r q) ∈ T :=
      mul_mem (inv_mem (mul_mem (hΓ hg') (hr q'))) (mul_mem (hΓ hg) (hr q))
    have hz : x⁻¹ * ((g' * r q')⁻¹ * (g * r q)) * x = ((g' * (r q' * x))⁻¹ * w) * ((g * (r q * x))⁻¹ * w)⁻¹ := by group
    have zS : (g' * r q')⁻¹ * (g * r q) ∈ S := (hS _ zT).2 (hz ▸ mul_mem hb2 (inv_mem hb1))
    have c1 := hc _ (hΓ hg) _ (hr q)
    have c2 := hc _ (hΓ hg') _ (hr q')
    have hv : (r q')⁻¹ * r q = g' * ((g' * r q')⁻¹ * (g * r q)) * g⁻¹ := by rw [c1, c2]; group
    have hvH : (r q')⁻¹ * r q ∈ Γ ⊔ S := by
      rw [hv]
      exact mul_mem (mul_mem (Subgroup.mem_sup_left hg') (Subgroup.mem_sup_right zS)) (Subgroup.mem_sup_left (inv_mem hg))
    have h3 : (q'.out)⁻¹ * q.out ∈ (Γ ⊔ S).subgroupOf T := Subgroup.mem_subgroupOf.2 hvH
    have := QuotientGroup.eq.2 h3
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    exact this.symm
  have hO : ∀ q, (Nat.card (Γ ⊓ S : Subgroup G) : ℝ≥0∞) * ∫⁻ w in O Γ U (r q * x), a w ∂μ = μ U := fun q =>
    int_O hU ia ha _ inf_le_left (fun g hg => by
      have e : (r q * x)⁻¹ * g * (r q * x) = x⁻¹ * g * x := by
        have := hc g (hΓ hg) _ (hr q)
        calc _ = x⁻¹ * ((r q)⁻¹ * (g * r q)) * x := by group
          _ = _ := by rw [this]; group
      rw [e, ← hS g (hΓ hg)]
      simp [Subgroup.mem_inf, hg]) hfin
  rw [cover, lintegral_iUnion (fun q => (O_open Γ hU _).measurableSet) disj, tsum_fintype, Finset.mul_sum,
    Finset.sum_congr rfl fun q _ => hO q, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rfl
theorem val_D {T Γ T₀ U : Subgroup G} (hUo : IsOpen (U : Set G)) (hUc : IsCompact (U : Set G)) [Countable Γ] {a : G → ℝ≥0∞}
    (ia : ∀ j ∈ U, ∀ x, a (x * j) = a x) (ha : ∀ x, ∑' t : Γ, a (t * x) = 1) (hΓ : Γ ≤ T) (hT₀ : T₀ ≤ T)
    (hc : ∀ s ∈ T, ∀ t ∈ T, s * t = t * s) (hfin : Finite (Γ ⊓ T₀ : Subgroup G)) (hi : (Γ ⊔ T₀).relIndex T ≠ 0) (x : G)
    (h1 : ∀ t ∈ T, x⁻¹ * t * x ∈ U → t ∈ T₀) (h2 : (U.map (MulAut.conj x).toMonoidHom).relIndex T₀ ≠ 0) :
    ∫⁻ w in {w | ∃ t ∈ T, ∃ u ∈ U, w = t * x * u}, a w ∂μ ≠ ⊤ ∧
    (∫⁻ w in {w | ∃ t ∈ T, ∃ u ∈ U, w = t * x * u}, a w ∂μ).toReal = μ.real U *
      (((Γ ⊔ T₀).relIndex T : ℝ) / Nat.card (Γ ⊓ T₀ : Subgroup G)) * ((U.map (MulAut.conj x).toMonoidHom).relIndex T₀ : ℝ) := by
  set V := U.map (MulAut.conj x).toMonoidHom with hV
  have hVm : ∀ t, t ∈ V ↔ x⁻¹ * t * x ∈ U := fun t => by
    simp only [hV, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have : x⁻¹ * (x * u * x⁻¹) * x = u := by group
      rwa [this]
    · intro h
      exact ⟨_, h, by group⟩
  have hST : T ⊓ V ≤ T := inf_le_left
  have hS : ∀ t ∈ T, t ∈ T ⊓ V ↔ x⁻¹ * t * x ∈ U := fun t ht => by simp [Subgroup.mem_inf, ht, hVm]
  have hS0 : T ⊓ V ≤ T₀ := fun t ht => h1 t ht.1 ((hVm t).1 ht.2)
  have hrel : (T ⊓ V).relIndex T₀ = V.relIndex T₀ := by
    rw [← Subgroup.inf_relIndex_right V T₀]
    congr 1
    ext z
    simp only [Subgroup.mem_inf]
    exact ⟨fun h => ⟨h.2, hS0 h⟩, fun h => ⟨hT₀ h.2, h.1⟩⟩
  have idx := relIndex_sup_mul_card_inf T Γ T₀ (T ⊓ V) hΓ hT₀ hS0 hc
  rw [hrel] at idx
  have hfin' : Finite (Γ ⊓ (T ⊓ V) : Subgroup G) :=
    Finite.of_injective (Subgroup.inclusion (inf_le_inf_left Γ hS0)) (Subgroup.inclusion_injective _)
  have hm : Nat.card (Γ ⊓ (T ⊓ V) : Subgroup G) ≠ 0 := Nat.card_pos.ne'
  have hc0 : Nat.card (Γ ⊓ T₀ : Subgroup G) ≠ 0 := Nat.card_pos.ne'
  have hn : (Γ ⊔ T ⊓ V).relIndex T ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at idx
    exact (mul_ne_zero (mul_ne_zero hi h2) hm) idx.symm
  have D := int_D (μ := μ) hUo ia ha hΓ hc x hST hS hfin' hn
  have hμ : μ U ≠ ⊤ := hUc.measure_lt_top.ne
  have hm' : (Nat.card (Γ ⊓ (T ⊓ V) : Subgroup G) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm
  have hI : ∫⁻ w in {w | ∃ t ∈ T, ∃ u ∈ U, w = t * x * u}, a w ∂μ ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top hm'] at D
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hμ D.symm
  refine ⟨hI, ?_⟩
  have D' := congrArg ENNReal.toReal D
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at D'
  have idxR : ((Γ ⊔ T ⊓ V).relIndex T : ℝ) * Nat.card (Γ ⊓ T₀ : Subgroup G) =
      (Γ ⊔ T₀).relIndex T * V.relIndex T₀ * Nat.card (Γ ⊓ (T ⊓ V) : Subgroup G) := by exact_mod_cast idx
  have hmR : (Nat.card (Γ ⊓ (T ⊓ V) : Subgroup G) : ℝ) ≠ 0 := by exact_mod_cast hm
  have hcR : (Nat.card (Γ ⊓ T₀ : Subgroup G) : ℝ) ≠ 0 := by exact_mod_cast hc0
  refine mul_left_cancel₀ hmR ?_
  rw [D']
  change _ * μ.real U = _
  field_simp
  linear_combination μ.real U * idxR
theorem orb_gen (μ : Measure G) [IsTwoSidedHaarMeasure μ] (Γ T T₀ U : Subgroup G) (F : G → ℂ) (hUo : IsOpen (U : Set G))
    (hUc : IsCompact (U : Set G)) (hΓ : Γ ≤ T) (hT₀ : T₀ ≤ T)
    (hc : ∀ s ∈ T, ∀ t ∈ T, s * t = t * s) (hd : ∀ Q : Set G, IsCompact Q → (Q ∩ Γ).Finite) (hi : (Γ ⊔ T₀).relIndex T ≠ 0)
    (hfin : Finite (Γ ⊓ T₀ : Subgroup G)) (hFT : ∀ t ∈ T, ∀ x, F (t * x) = F x) (hFU : ∀ u ∈ U, ∀ x, F (x * u) = F x)
    (hF : ∀ x, F x ≠ 0 → (∀ t ∈ T, x⁻¹ * t * x ∈ U → t ∈ T₀) ∧ (U.map (MulAut.conj x).toMonoidHom).relIndex T₀ ≠ 0)
    (hfs : {d : DoubleCoset.Quotient (T : Set G) U | F d.out ≠ 0}.Finite) :
    discreteQuotientIntegral Γ μ F = μ.real U * (((Γ ⊔ T₀).relIndex T : ℂ) / Nat.card (Γ ⊓ T₀ : Subgroup G)) *
      ∑ᶠ d : DoubleCoset.Quotient (T : Set G) U, ((U.map (MulAut.conj d.out).toMonoidHom).relIndex T₀ : ℂ) * F d.out := by
  have dsc : MeetsCompactsFinitely Γ := hd
  obtain ⟨a, ia, ha⟩ := dsc.exJ hUo hUc
  have := dsc.disc
  have : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have ma : Measurable a := lc_meas (lc_of hUo ia)
  have mF := lc_meas (lc_of hUo hFU)
  rw [dsc.eq ma ha mF fun t ht x => hFT t (hΓ ht) x]
  have aF : ∀ x, a x < ⊤ := fun x => by
    have := ENNReal.le_tsum (f := fun t : Γ => a (t * x)) 1
    rw [ha] at this
    exact (by simpa using this : a x ≤ 1).trans_lt ENNReal.one_lt_top
  let C : DoubleCoset.Quotient (T : Set G) U → Set G := fun d => {w | ∃ t ∈ T, ∃ u ∈ U, w = t * d.out * u}
  have hC : ∀ d w, w ∈ C d ↔ DoubleCoset.mk T U w = d := by
    intro d w
    have e := CompatibilityTheory.DoubleCoset.eq T U d.out w
    rw [CompatibilityTheory.DoubleCoset.out_eq'] at e
    exact ⟨fun h => (e.2 h).symm, fun h => e.1 h.symm⟩
  have FC : ∀ d w, w ∈ C d → F w = F d.out := by
    rintro d _ ⟨t, ht, u, hu, rfl⟩
    rw [hFU u hu, hFT t ht]
  have hCo : ∀ d, MeasurableSet (C d) := fun d => by
    have : C d = ⋃ t ∈ T, B U (t * d.out) := by
      ext w
      simp only [C, Set.mem_iUnion, Set.mem_ofPred_eq, B, exists_prop]
      constructor
      · rintro ⟨t, ht, u, hu, rfl⟩
        refine ⟨t, ht, ?_⟩
        have : (t * d.out)⁻¹ * (t * d.out * u) = u := by group
        rwa [this]
      · rintro ⟨t, ht, h⟩
        exact ⟨t, ht, _, h, by group⟩
    rw [this]
    exact (isOpen_biUnion fun t _ => B_open hUo _).measurableSet
  let D := hfs.toFinset
  have hD : ∀ d, d ∈ D ↔ F d.out ≠ 0 := fun d => by simp [D]
  have dec : ∀ w, (a w).toReal • F w = ∑ d ∈ D, F d.out * (((C d).indicator (fun w => (a w).toReal) w : ℝ) : ℂ) := by
    intro w
    have hw := (hC (DoubleCoset.mk T U w) w).2 rfl
    have ht : ∀ d, d ≠ DoubleCoset.mk T U w → F d.out * (((C d).indicator (fun w => (a w).toReal) w : ℝ) : ℂ) = 0 := fun d hd => by
      have : w ∉ C d := fun h => hd ((hC d w).1 h).symm
      simp [Set.indicator_of_notMem this]
    by_cases h : DoubleCoset.mk T U w ∈ D
    · rw [Finset.sum_eq_single_of_mem _ h fun d _ hd => ht d hd, Set.indicator_of_mem hw, ← FC _ _ hw, Complex.real_smul, mul_comm]
    · have h0 : F w = 0 := by
        rw [FC _ _ hw]
        by_contra h1
        exact h ((hD _).2 h1)
      rw [h0, smul_zero]
      refine (Finset.sum_eq_zero fun d hd => ht d fun e => h (e ▸ hd)).symm
  have vd := fun d (hd : d ∈ D) => val_D (μ := μ) hUo hUc ia ha hΓ hT₀ hc hfin hi d.out (hF _ ((hD d).1 hd)).1 (hF _ ((hD d).1 hd)).2
  have hint : ∀ d ∈ D, Integrable (fun w => ((C d).indicator (fun w => (a w).toReal) w)) μ := fun d hd => by
    have := integrable_toReal_of_lintegral_ne_top (μ := μ.restrict (C d)) ma.aemeasurable (vd d hd).1
    exact (IntegrableOn.integrable_indicator this (hCo d))
  have hval : ∀ d ∈ D, ∫ w, (((C d).indicator (fun w => (a w).toReal) w : ℝ) : ℂ) ∂μ = ((μ.real U *
      (((Γ ⊔ T₀).relIndex T : ℝ) / Nat.card (Γ ⊓ T₀ : Subgroup G)) * ((U.map (MulAut.conj d.out).toMonoidHom).relIndex T₀ : ℝ) : ℝ) : ℂ) := fun d hd => by
    rw [integral_complex_ofReal, integral_indicator (hCo d), integral_toReal ma.aemeasurable (.of_forall aF)]
    exact congrArg _ (vd d hd).2
  simp_rw [dec]
  rw [integral_finset_sum D fun d hd => ((hint d hd).ofReal).const_mul _,
    finsum_eq_sum_of_support_subset (s := D) _ fun d hd => by
      have : F d.out ≠ 0 := right_ne_zero_of_mul hd
      simpa [D] using this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [integral_const_mul, hval d hd]
  push_cast
  ring
end UnitaryTraceFormula.BlockIntegralVolume
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.BlockIntegralVolume
theorem cyc_poly {k R : Type} [Field k] [CommRing R] (f : k →+* R) {n : ℕ} (A : Matrix (Fin n) (Fin n) k) {w : Fin n → k}
    (hw : (SimpleTraceFormula.SupercuspidalOrbitalVanishing.cm A w).det ≠ 0) {x : Matrix (Fin n) (Fin n) R} (hx : x * A.map f = A.map f * x) :
    ∃ q : R[X], x = aeval (A.map f) q := by
  set G := A.map f with hG
  let W : Matrix (Fin n) (Fin n) R := (SimpleTraceFormula.SupercuspidalOrbitalVanishing.cm A w).map f
  let w' : Fin n → R := fun i => f (w i)
  have hdet : IsUnit W.det := by
    have : W.det = f (SimpleTraceFormula.SupercuspidalOrbitalVanishing.cm A w).det := (RingHom.map_det f _).symm
    rw [this]
    exact hw.isUnit.map f
  have Wc : ∀ i : Fin n, (fun b => W b i) = G ^ (i : ℕ) *ᵥ w' := fun i => by
    have e : G ^ (i : ℕ) = (A ^ (i : ℕ)).map f := by rw [hG, Matrix.map_pow]
    rw [e]
    funext a
    exact RingHom.map_mulVec f (A ^ (i : ℕ)) w a
  let c : Fin n → R := W⁻¹ *ᵥ (x *ᵥ w')
  let q : R[X] := ∑ i, C (c i) * X ^ (i : ℕ)
  have hq : aeval G q = ∑ i, c i • G ^ (i : ℕ) := by
    simp [q, map_sum, Algebra.smul_def]
  have e0 : aeval G q *ᵥ w' = W *ᵥ c := by
    rw [hq, Matrix.sum_mulVec]
    ext a
    simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    change _ = ∑ i, W a i * c i
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← congrFun (Wc i) a, mul_comm]
  have e1 : W *ᵥ c = x *ᵥ w' := by
    change W *ᵥ (W⁻¹ *ᵥ (x *ᵥ w')) = _
    rw [Matrix.mulVec_mulVec (x *ᵥ w'), Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have cQ : ∀ i : ℕ, aeval G q * G ^ i = G ^ i * aeval G q := fun i => by
    have : aeval G (q * X ^ i) = aeval G (X ^ i * q) := by rw [mul_comm]
    simpa using this
  have e2 : x * W = aeval G q * W := by
    ext a i
    have col : ∀ M : Matrix (Fin n) (Fin n) R, (M * W) a i = (M *ᵥ (G ^ (i : ℕ) *ᵥ w')) a := fun M => by
      rw [← Wc i]; rfl
    rw [col, col, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, cQ, (Commute.pow_right (show Commute x G from hx) (i : ℕ)).eq,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e0, e1]
  refine ⟨q, ?_⟩
  have := congrArg (· * W⁻¹) e2
  simpa [mul_assoc, Matrix.mul_nonsing_inv _ hdet] using this
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
theorem val_adelicEmbedding (γ : GL (Fin N) E) : (gA γ).val = γ.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := rfl
theorem adelicEmbedding_mul (a b : GL (Fin N) E) : gA (a * b) = gA a * gA b := map_mul _ _ _
theorem adelicEmbedding_inv (a : GL (Fin N) E) : gA a⁻¹ = (gA a)⁻¹ := map_inv (Matrix.GeneralLinearGroup.map (n := Fin N) (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) a
theorem adelicEmbedding_injective : Function.Injective (gA : GL (Fin N) E → SimpleTraceFormula.GF E N) := fun a b h => by
  refine Units.ext (Matrix.map_injective (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).injective ?_)
  exact congrArg Units.val h
theorem star_adelicEmbedding (δ : GL (Fin N) E) : star (gA δ) = gA (star δ) := Units.ext (by
  refine Matrix.ext fun i j => ?_
  change star ((gA δ).val j i) = (gA (star δ)).val i j
  simp only [val_adelicEmbedding, Matrix.map_apply, Units.coe_star, Matrix.star_apply]
  exact (algebraMap_star_comm _).symm)
def TwistedCentralizerInf (γ δ : GL (Fin N) E) : Subgroup (SimpleTraceFormula.GF E N) := UnitaryBaseChange.twC (gA δ) ⊓ Subgroup.centralizer {gA γ}
theorem mem_twistedCentralizerInf_iff {γ δ : GL (Fin N) E} {t : SimpleTraceFormula.GF E N} : t ∈ TwistedCentralizerInf γ δ ↔
    t.valᴴ * (gA δ).val * t.val = (gA δ).val ∧ t.val * (gA γ).val = (gA γ).val * t.val := by
  rw [TwistedCentralizerInf, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  refine and_congr ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩ ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
theorem key {γ δ : GL (Fin N) E} (hδ : δ⁻¹ * star γ * δ = γ⁻¹) (q : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)[X]) :
    aeval (gA γ⁻¹).val (q.map (starRingEnd _)) = ((gA δ)⁻¹).val * (aeval (gA γ).val q)ᴴ * (gA δ).val := by
  have e : gA γ⁻¹ = (gA δ)⁻¹ * star (gA γ) * gA δ := by rw [star_adelicEmbedding, ← adelicEmbedding_inv, ← adelicEmbedding_mul, ← adelicEmbedding_mul, hδ]
  rw [conjTranspose_aeval, ← aeval_units_inv_mul_mul, e]
  rfl
theorem Tz_le_Cz {γ δ : GL (Fin N) E} (hδ : δ⁻¹ * star γ * δ = γ⁻¹) : AdelicNormOneTorus γ ≤ TwistedCentralizerInf γ δ := by
  refine (Subgroup.closure_le _).2 ?_
  rintro t ⟨q, h1, h2⟩
  rw [SetLike.mem_coe, mem_twistedCentralizerInf_iff]
  have hk := key hδ q
  rw [← h1] at hk
  rw [hk] at h2
  have e : (gA δ).val * ((gA δ)⁻¹).val = 1 := by simp
  refine ⟨?_, ?_⟩
  · calc _ = ((gA δ).val * ((gA δ)⁻¹).val) * (t.valᴴ * (gA δ).val * t.val) := by rw [e, one_mul]
      _ = (gA δ).val * (((gA δ)⁻¹).val * t.valᴴ * (gA δ).val * t.val) := by noncomm_ring
      _ = _ := by rw [h2, mul_one]
  · rw [h1]
    have : aeval (gA γ).val (q * X) = aeval (gA γ).val (X * q) := by rw [mul_comm]
    simpa using this
theorem Cz_le_Tz_of_separable {γ δ : GL (Fin N) E} (hs : γ.val.charpoly.Separable) (hδ : δ⁻¹ * star γ * δ = γ⁻¹) : TwistedCentralizerInf γ δ ≤ AdelicNormOneTorus γ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro t _
    rw [Subsingleton.elim t 1]
    exact one_mem _
  intro t ht
  obtain ⟨h1, h2⟩ := mem_twistedCentralizerInf_iff.1 ht
  obtain ⟨w, hw⟩ := SimpleTraceFormula.SupercuspidalOrbitalVanishing.ex_cyc hN hs
  obtain ⟨q, hq⟩ : ∃ q : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)[X], t.val = aeval (gA γ).val q := cyc_poly (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ.val hw h2
  refine Subgroup.subset_closure ⟨q, hq, ?_⟩
  rw [key hδ q, ← hq]
  calc _ = ((gA δ)⁻¹).val * (t.valᴴ * (gA δ).val * t.val) := by noncomm_ring
    _ = 1 := by rw [h1]; simp
theorem adelicNormOneTorus_eq_twistedCentralizerInf {γ δ : GL (Fin N) E} (hs : γ.val.charpoly.Separable) (hδ : δ⁻¹ * star γ * δ = γ⁻¹) : AdelicNormOneTorus γ = TwistedCentralizerInf γ δ :=
  le_antisymm (Tz_le_Cz hδ) (Cz_le_Tz_of_separable hs hδ)
theorem mul_comm_of_mem_Tz {γ δ : GL (Fin N) E} (hs : γ.val.charpoly.Separable) (hδ : δ⁻¹ * star γ * δ = γ⁻¹) :
    ∀ s ∈ AdelicNormOneTorus γ, ∀ t ∈ AdelicNormOneTorus γ, s * t = t * s := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact fun s _ t _ => Subsingleton.elim _ _
  intro s hs' t ht
  obtain ⟨w, hw⟩ := SimpleTraceFormula.SupercuspidalOrbitalVanishing.ex_cyc hN hs
  obtain ⟨q, hq⟩ : ∃ q : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)[X], s.val = aeval (gA γ).val q := cyc_poly (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ.val hw (mem_twistedCentralizerInf_iff.1 (Tz_le_Cz hδ hs')).2
  obtain ⟨q', hq'⟩ : ∃ q : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)[X], t.val = aeval (gA γ).val q := cyc_poly (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ.val hw (mem_twistedCentralizerInf_iff.1 (Tz_le_Cz hδ ht)).2
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, hq, hq', ← map_mul, ← map_mul, mul_comm]
def HasIntegralLocalCharpoly (t : SimpleTraceFormula.GF E N) : Prop := ∀ (w : Pl E) (n : ℕ), ‖(cp w t).val.charpoly.coeff n‖ ≤ 1
theorem hasIntegralLocalCharpoly_mul {t s : SimpleTraceFormula.GF E N} (c : t * s = s * t) (ht : HasIntegralLocalCharpoly t) (hs : HasIntegralLocalCharpoly s) : HasIntegralLocalCharpoly (t * s) := by
  intro w n
  have e : (cp w (t * s)).val = (cp w t).val * (cp w s).val := by rw [map_mul]; rfl
  have cc : (cp w t).val * (cp w s).val = (cp w s).val * (cp w t).val := by
    rw [← e, c, map_mul]; rfl
  rw [e]
  exact coeff_of_integral (integral_mul cc (integral_of_coeff (ht w)) (integral_of_coeff (hs w))) n
theorem hasIntegralLocalCharpoly_one : HasIntegralLocalCharpoly (1 : SimpleTraceFormula.GF E N) := by
  intro w n
  rw [map_one]
  exact coeff_of_integral isIntegral_one n
theorem val_localComponent_star (t : SimpleTraceFormula.GF E N) (w : Pl E) :
    (cp w (star t)).val = ((cp (cP w) t).val.map (UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl w))).transpose := by
  refine Matrix.ext fun i j => ?_
  exact DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) (AutomorphyLiftingStatement.cPl_cPl w) (t.val j i)
theorem hasIntegralLocalCharpoly_star {t : SimpleTraceFormula.GF E N} (ht : HasIntegralLocalCharpoly t) : HasIntegralLocalCharpoly (star t) := by
  intro w n
  rw [val_localComponent_star, Matrix.charpoly_transpose, Matrix.charpoly_map, Polynomial.coeff_map, UnitaryLift.norm_cL]
  exact ht _ n
theorem hasIntegralLocalCharpoly_conj (D : SimpleTraceFormula.GF E N) {t : SimpleTraceFormula.GF E N} (ht : HasIntegralLocalCharpoly t) : HasIntegralLocalCharpoly (D * t * D⁻¹) := by
  intro w n
  have e : (cp w (D * t * D⁻¹)).val = (cp w D).val * (cp w t).val * ((cp w D)⁻¹).val := by
    rw [map_mul, map_mul, map_inv]; rfl
  rw [e, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  exact ht w n
theorem hasIntegralLocalCharpoly_inv {γ δ : GL (Fin N) E} {t : SimpleTraceFormula.GF E N} (h : t ∈ TwistedCentralizerInf γ δ) (ht : HasIntegralLocalCharpoly t) : HasIntegralLocalCharpoly t⁻¹ := by
  have h1 : star t * gA δ * t = gA δ := (Subgroup.mem_inf.1 h).1
  have e : t⁻¹ = (gA δ)⁻¹ * star t * ((gA δ)⁻¹)⁻¹ := by
    rw [inv_inv]
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    calc _ = (gA δ)⁻¹ * (star t * gA δ * t) := by group
      _ = 1 := by rw [h1]; simp
  rw [e]
  exact hasIntegralLocalCharpoly_conj _ (hasIntegralLocalCharpoly_star ht)
theorem hasIntegralLocalCharpoly_of_entries {t : SimpleTraceFormula.GF E N} (h : ∀ i j, t.val i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) : HasIntegralLocalCharpoly t := by
  intro w n
  let M : Matrix (Fin N) (Fin N) (oK (Fv E w)) := Matrix.of fun i j => ⟨(cp w t).val i j, (h i j) w⟩
  have e : (cp w t).val = M.map (oK (Fv E w)).subtype := by ext i j; rfl
  rw [e, Matrix.charpoly_map, Polynomial.coeff_map]
  exact (M.charpoly.coeff n).2
theorem mem_adelicNormOneTorusCompact_iff {γ δ : GL (Fin N) E} (hs : γ.val.charpoly.Separable) (hδ : δ⁻¹ * star γ * δ = γ⁻¹) {t : SimpleTraceFormula.GF E N} :
    t ∈ AdelicNormOneTorusCompact γ ↔ t ∈ AdelicNormOneTorus γ ∧ HasIntegralLocalCharpoly t := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure ⟨h.1, h.2⟩⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact ⟨hx.1, hx.2⟩
  | one => exact ⟨one_mem _, hasIntegralLocalCharpoly_one⟩
  | mul x y _ _ hx hy => exact ⟨mul_mem hx.1 hy.1, hasIntegralLocalCharpoly_mul (mul_comm_of_mem_Tz hs hδ _ hx.1 _ hy.1) hx.2 hy.2⟩
  | inv x _ hx => exact ⟨inv_mem hx.1, hasIntegralLocalCharpoly_inv (Tz_le_Cz hδ hx.1) hx.2⟩
end UnitaryTraceFormula.BlockIntegralVolume
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open NumberField Polynomial Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.BlockIntegralVolume
theorem conj_k {k : Type} [Field k] {n : ℕ} (g g' : GL (Fin n) k) (h : g.val.charpoly.Separable)
    (e : g'.val.charpoly = g.val.charpoly) : ∃ x : GL (Fin n) k, g' = x * g * x⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨w, hw⟩ := SimpleTraceFormula.SupercuspidalOrbitalVanishing.ex_cyc hn h
  obtain ⟨w', hw'⟩ := SimpleTraceFormula.SupercuspidalOrbitalVanishing.ex_cyc hn (e ▸ h)
  have h1 := SimpleTraceFormula.SupercuspidalOrbitalVanishing.mul_cm_comp (A := g.val) (w := w) hn
  have h2 := SimpleTraceFormula.SupercuspidalOrbitalVanishing.mul_cm_comp (A := g'.val) (w := w') hn
  rw [e] at h2
  let W : GL (Fin n) k := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hw
  let W' : GL (Fin n) k := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hw'
  have c1 : (W⁻¹ * g * W).val = Matrix.of fun j i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ g.val.charpoly).coeff j := by
    have : (g * W).val = W.val * Matrix.of fun j i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ g.val.charpoly).coeff j := h1
    rw [mul_assoc, Units.val_mul, this, ← mul_assoc]
    simp
  have c2 : (W'⁻¹ * g' * W').val = Matrix.of fun j i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ g.val.charpoly).coeff j := by
    have : (g' * W').val = W'.val * Matrix.of fun j i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ g.val.charpoly).coeff j := h2
    rw [mul_assoc, Units.val_mul, this, ← mul_assoc]
    simp
  have c : W⁻¹ * g * W = W'⁻¹ * g' * W' := Units.ext (c1.trans c2.symm)
  refine ⟨W' * W⁻¹, ?_⟩
  calc g' = W' * (W'⁻¹ * g' * W') * W'⁻¹ := by group
    _ = W' * (W⁻¹ * g * W) * W'⁻¹ := by rw [c]
    _ = _ := by group
theorem charpoly_conjTranspose_eq_map {R : Type} [CommRing R] [StarRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Mᴴ.charpoly = M.charpoly.map (starRingEnd R) := by
  have : Mᴴ = (M.map (starRingEnd R))ᵀ := by ext i j; simp [Matrix.conjTranspose_apply, starRingEnd_apply]
  rw [this, Matrix.charpoly_transpose, Matrix.charpoly_map]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
theorem phi_star (φ : E →+* ℂ) (a : E) : φ (star a) = conj (φ a) := IsCMField.complexEmbedding_complexConj _ φ a
theorem ex_δ {γ : GL (Fin N) E} (hP : IsUnitCircleSeparable N γ.val.charpoly) : ∃ δ : GL (Fin N) E, δ⁻¹ * star γ * δ = γ⁻¹ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨hm, hd, hs, hr⟩ := hP
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := ⟨(IsAlgClosed.lift (R := ℚ) (S := E) (M := ℂ)).toRingHom⟩
  have c1 : (star γ).val.charpoly = γ.val.charpoly.map (starRingEnd E) := charpoly_conjTranspose_eq_map γ.val
  have eqC : (γ⁻¹).val.charpoly = (star γ).val.charpoly := by
    apply Polynomial.map_injective φ φ.injective
    set Q1 := ((star γ).val.charpoly).map φ with hQ1
    set Q2 := ((γ⁻¹).val.charpoly).map φ with hQ2
    set p := γ.val.charpoly.map φ with hp
    have hps : p.Separable := hs.map
    have hpm : p.Monic := hm.map φ
    have hpd : p.natDegree = N := by rw [hp, hm.natDegree_map, hd]
    let S := p.roots.toFinset
    have hS : S.card = N := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hps), ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hpd]
    have hz : ∀ z ∈ S, p.IsRoot z ∧ ‖z‖ = 1 := fun z h => by
      have : p.IsRoot z := (Polynomial.mem_roots'.1 (Multiset.mem_toFinset.1 h)).2
      exact ⟨this, hr φ z this⟩
    have r1 : ∀ z ∈ S, Q1.IsRoot z⁻¹ := fun z h => by
      obtain ⟨a, b⟩ := hz z h
      have e : Q1 = p.map (starRingEnd ℂ) := by
        rw [hQ1, c1, hp, Polynomial.map_map, Polynomial.map_map]
        congr 1
        ext x
        exact phi_star φ x
      rw [e, Complex.inv_eq_conj b]
      exact a.map
    have r2 : ∀ z ∈ S, Q2.IsRoot z⁻¹ := fun z h => by
      obtain ⟨a, b⟩ := hz z h
      let Zu : GL (Fin N) ℂ := Matrix.GeneralLinearGroup.map φ γ
      have e1 : Zu.val.charpoly = p := Matrix.charpoly_map _ _
      have e2 : (Zu⁻¹).val.charpoly = Q2 := by
        have : Zu⁻¹ = Matrix.GeneralLinearGroup.map φ γ⁻¹ := (map_inv _ _).symm
        rw [this]
        exact Matrix.charpoly_map _ _
      have z0 : z ≠ 0 := fun h0 => by simp [h0] at b
      have m1 : ((Units.mk0 z z0 : ℂˣ) : ℂ) ∈ spectrum ℂ Zu.val := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (e1 ▸ a)
      have m2 := spectrum.inv_mem_iff.1 m1
      have m3 := Matrix.mem_spectrum_iff_isRoot_charpoly.1 m2
      rw [e2] at m3
      simpa using m3
    refine sub_eq_zero.1 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (Q2 - Q1) (S.image (·⁻¹)) ?_ ?_)
    · intro y hy
      obtain ⟨z, h, rfl⟩ := Finset.mem_image.1 hy
      have a1 : Q1.eval z⁻¹ = 0 := r1 z h
      have a2 : Q2.eval z⁻¹ = 0 := r2 z h
      rw [Polynomial.eval_sub, a1, a2, sub_zero]
    · rw [Finset.card_image_of_injective _ inv_injective, hS]
      have m1 : Q1.Monic := (Matrix.charpoly_monic _).map φ
      have m2 : Q2.Monic := (Matrix.charpoly_monic _).map φ
      have d1 : Q1.natDegree = N := by rw [hQ1, (Matrix.charpoly_monic _).natDegree_map]; simp
      have d2 : Q2.natDegree = N := by rw [hQ2, (Matrix.charpoly_monic _).natDegree_map]; simp
      have := Polynomial.degree_sub_lt (p := Q2) (q := Q1) (by rw [Polynomial.degree_eq_natDegree m1.ne_zero, Polynomial.degree_eq_natDegree m2.ne_zero, d1, d2]) m2.ne_zero (by rw [m1.leadingCoeff, m2.leadingCoeff])
      rw [Polynomial.degree_eq_natDegree m2.ne_zero, d2] at this
      by_cases h0 : Q2 - Q1 = 0
      · rw [h0]; simpa using hN
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).2 this
  have sep : (star γ).val.charpoly.Separable := c1 ▸ hs.map
  obtain ⟨x, hx⟩ := conj_k (star γ) γ⁻¹ sep eqC
  refine ⟨x⁻¹, ?_⟩
  rw [inv_inv, ← hx]
theorem regularSemisimple_of_separable_charpoly {n : ℕ} {γ : GL (Fin n) E} (hs : γ.val.charpoly.Separable) : IsRegularSemisimpleUnit (E := E) n γ := by
  have e : minpoly E γ.val = γ.val.charpoly :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral _)) γ.val.charpoly_monic
    (Matrix.minpoly_dvd_charpoly _) (by simp [SimpleTraceFormula.SupercuspidalOrbitalVanishing.minpoly_deg hs])).symm
  exact ⟨e ▸ hs, SimpleTraceFormula.SupercuspidalOrbitalVanishing.minpoly_deg hs⟩
theorem ell {n : ℕ} {γ : GL (Fin (n + 1)) E} (hP : IsUnitCircleSeparable (n + 1) γ.val.charpoly) : (A0 E n).EllI γ := fun i z hz =>
  hP.2.2.2 (AutomorphicRepresentationsGL.coE i) z (by
    have e : ((A0 E n).ψ i γ.val) = γ.val.map (AutomorphicRepresentationsGL.coE i) := rfl
    rwa [e, Matrix.charpoly_map] at hz)
theorem e0_rat (b : GL (Fin N) E) : e0 E N (rat (E := E) b) = gA b := Units.ext (by
  change (matrixEquivTensor (Fin N) E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).symm ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ b.val) = _
  rw [matrixEquivTensor_apply_symm]
  simp [val_adelicEmbedding])
theorem tensorMatrixEquiv_star₃ (y : FiniteAdelicAlgebra E (StandardMatrixAlgebra E N)) : TensorMatrixEquiv E N (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star y) = (TensorMatrixEquiv E N (AutomorphicRepresentationsGL.FiniteAdeles₄ E) y)ᴴ := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [star_add, map_add, ha, hb, Matrix.conjTranspose_add]
  | tmul a m =>
    rw [TensorProduct.star_tmul]
    change (matrixEquivTensor (Fin N) E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).symm (star a ⊗ₜ star m) = ((matrixEquivTensor (Fin N) E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).symm (a ⊗ₜ m))ᴴ
    rw [matrixEquivTensor_apply_symm, matrixEquivTensor_apply_symm]
    refine Matrix.ext fun i j => ?_
    change star a * algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star (m j i)) = star (a * algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (m j i))
    rw [star_mul', algebraMap_star_comm]
theorem e0_star (x : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E N)) : e0 E N (star x) = star (e0 E N x) := Units.ext (tensorMatrixEquiv_star₃ x.val)
theorem idx_ne {n : ℕ} {γ δ : GL (Fin (n + 1)) E} (hP : IsUnitCircleSeparable (n + 1) γ.val.charpoly) (hδ : δ⁻¹ * star γ * δ = γ⁻¹) :
    (Tq γ ⊔ AdelicNormOneTorusCompact γ).relIndex (AdelicNormOneTorus γ) ≠ 0 := by
  have hs := hP.2.2.1
  obtain ⟨-, Q, hQ, hQ2⟩ := UnitaryBaseChange.UnitaryTorusNorm.torPrp (A0 E n) (Nat.succ_pos n) δ γ (regularSemisimple_of_separable_charpoly hs) (ell hP) hδ
  have hQ' : IsCompact (e0 E (n + 1) '' Q) := hQ.image (e0 E (n + 1)).continuous
  have fac : ∀ s ∈ AdelicNormOneTorus γ, ∃ t ∈ Tq γ, ∃ q ∈ e0 E (n + 1) '' Q, s = t * q ∧ q ∈ AdelicNormOneTorus γ := by
    intro s hs'
    have hc : s ∈ TwistedCentralizerInf γ δ := Tz_le_Cz hδ hs'
    obtain ⟨c1, c2⟩ := Subgroup.mem_inf.1 hc
    have c1' : star s * gA δ * s = gA δ := c1
    have c2' := Subgroup.mem_centralizer_singleton_iff.1 c2
    have h1 : (e0 E (n + 1)).symm s ∈ twC (rat (E := E) δ) ⊓ Subgroup.centralizer {rat (E := E) γ} := by
      refine Subgroup.mem_inf.2 ⟨?_, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
      · apply (e0 E (n + 1)).injective
        simp only [map_mul, e0_star, e0_rat, MulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
        exact c1'
      · apply (e0 E (n + 1)).injective
        simp only [map_mul, e0_rat, ContinuousMulEquiv.apply_symm_apply]
        exact c2'
    obtain ⟨t, ht, q, hq, ee⟩ := hQ2 _ h1
    obtain ⟨t1, t2⟩ := Subgroup.mem_inf.1 ht
    have t1' : star t * δ * t = δ := t1
    have t2' := Subgroup.mem_centralizer_singleton_iff.1 t2
    have gt : gA t ∈ AdelicNormOneTorus γ := by
      rw [adelicNormOneTorus_eq_twistedCentralizerInf hs hδ]
      refine Subgroup.mem_inf.2 ⟨?_, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
      · change star (gA t) * gA δ * gA t = gA δ
        rw [star_adelicEmbedding, ← adelicEmbedding_mul, ← adelicEmbedding_mul, t1']
      · rw [← adelicEmbedding_mul, ← adelicEmbedding_mul, t2']
    have e : s = gA t * e0 E (n + 1) q := by
      have := congrArg (e0 E (n + 1)) ee
      rwa [ContinuousMulEquiv.apply_symm_apply, map_mul, e0_rat] at this
    refine ⟨gA t, Subgroup.mem_inf.2 ⟨gt, t, rfl⟩, _, ⟨q, hq, rfl⟩, e, ?_⟩
    have : e0 E (n + 1) q = (gA t)⁻¹ * s := by rw [e]; group
    rw [this]
    exact mul_mem (inv_mem gt) hs'
  have Jint : ∀ t ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1)), HasIntegralLocalCharpoly t := fun t ht =>
    hasIntegralLocalCharpoly_of_entries fun a b v => (SymplecticTransfer.mem_integralGLSubgroup.1 (AutomorphicRepresentationsGL.Loc.mem_Kf.1 ht v)).1 a b
  have Jo : IsOpen (AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1)) : Set (SimpleTraceFormula.GF E (n + 1))) := LocalHarmonicAnalysis.NumberFieldFlath.Kf_open
  obtain ⟨F, -, hF⟩ := hQ'.elim_nhds_subcover (fun x => {y | x⁻¹ * y ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1))}) fun x _ =>
    (Jo.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp [one_mem])
  let ρ : SimpleTraceFormula.GF E (n + 1) → AdelicNormOneTorus γ := fun x =>
    if h : ∃ z ∈ AdelicNormOneTorus γ, x⁻¹ * z ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1)) then ⟨h.choose, h.choose_spec.1⟩ else 1
  have hρ : ∀ x, (∃ z ∈ AdelicNormOneTorus γ, x⁻¹ * z ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1))) → x⁻¹ * (ρ x).1 ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1)) := fun x h => by
    simp only [ρ, dif_pos h]
    exact h.choose_spec.2
  have hfin : Finite (AdelicNormOneTorus γ ⧸ (Tq γ ⊔ AdelicNormOneTorusCompact γ).subgroupOf (AdelicNormOneTorus γ)) := by
    refine Finite.of_surjective (fun x : F => (QuotientGroup.mk (ρ x.1) : AdelicNormOneTorus γ ⧸ (Tq γ ⊔ AdelicNormOneTorusCompact γ).subgroupOf (AdelicNormOneTorus γ))) fun c => ?_
    obtain ⟨⟨s, hs'⟩, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨t, ht, q, hq, rfl, qT⟩ := fac s hs'
    obtain ⟨x, hx, hqx⟩ := Set.mem_iUnion₂.1 (hF hq)
    refine ⟨⟨x, hx⟩, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)⟩
    have hz := hρ x ⟨q, qT, hqx⟩
    set z := ρ x with hzdef
    have d : z.1⁻¹ * q ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1)) := by
      have : z.1⁻¹ * q = (x⁻¹ * z.1)⁻¹ * (x⁻¹ * q) := by group
      rw [this]
      exact mul_mem (inv_mem hz) hqx
    have dT : z.1⁻¹ * q ∈ AdelicNormOneTorus γ := mul_mem (inv_mem z.2) qT
    have d0 : z.1⁻¹ * q ∈ AdelicNormOneTorusCompact γ := Subgroup.subset_closure ⟨dT, Jint _ d⟩
    have cm := mul_comm_of_mem_Tz hs hδ _ (Subgroup.mem_inf.1 ht).1 _ (inv_mem z.2)
    have : ((z⁻¹ * ⟨t * q, hs'⟩ : AdelicNormOneTorus γ) : SimpleTraceFormula.GF E (n + 1)) = t * (z.1⁻¹ * q) := by
      change z.1⁻¹ * (t * q) = _
      rw [← mul_assoc, ← cm, mul_assoc]
    rw [this]
    exact mul_mem (Subgroup.mem_sup_left ht) (Subgroup.mem_sup_right d0)
  exact Subgroup.index_ne_zero_of_finite
theorem fin_units {n : ℕ} {γ δ : GL (Fin (n + 1)) E} (hP : IsUnitCircleSeparable (n + 1) γ.val.charpoly) (hδ : δ⁻¹ * star γ * δ = γ⁻¹) :
    Finite (Tq γ ⊓ AdelicNormOneTorusCompact γ : Subgroup (SimpleTraceFormula.GF E (n + 1))) := by
  have hs := hP.2.2.1
  obtain ⟨T⟩ := UnitaryBaseChange.UnitaryTorusNorm.exTorF (A0 E n) (Nat.succ_pos n) (regularSemisimple_of_separable_charpoly hs) (ell hP)
  let S : ∀ j, Set (T.K j) := fun j => {x | IsIntegral ℤ x ∧ ∀ φ : T.K j →+* ℂ, ‖φ x‖ ≤ 1}
  have Sf : ∀ j, (S j).Finite := fun j => NumberField.Embeddings.finite_of_norm_le (T.K j) ℂ 1
  have pf : (Set.pi Set.univ S).Finite := Set.Finite.pi fun j => Sf j
  let f : (∀ j, T.K j) → Matrix (Fin (n + 1)) (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := fun y => (T.ι y).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
  have hz0 : star γ * δ * γ = δ := by
    have : star γ * δ = δ * γ⁻¹ := by rw [← hδ]; group
    rw [this]; group
  have hsub : (fun r : SimpleTraceFormula.GF E (n + 1) => r.val) '' (Tq γ ⊓ AdelicNormOneTorusCompact γ : Subgroup (SimpleTraceFormula.GF E (n + 1))) ⊆ f '' Set.pi Set.univ S := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨hq, h0⟩ := Subgroup.mem_inf.1 hr
    obtain ⟨hz, r', rfl⟩ := Subgroup.mem_inf.1 hq
    change gA r' ∈ AdelicNormOneTorus γ at hz
    change gA r' ∈ AdelicNormOneTorusCompact γ at h0
    obtain ⟨c1, c2⟩ := Subgroup.mem_inf.1 (Tz_le_Cz hδ hz)
    have c1' : star r' * δ * r' = δ := by
      apply adelicEmbedding_injective
      rw [adelicEmbedding_mul, adelicEmbedding_mul, ← star_adelicEmbedding]
      exact c1
    have c2' : r' * γ = γ * r' := by
      apply adelicEmbedding_injective
      rw [adelicEmbedding_mul, adelicEmbedding_mul]
      exact Subgroup.mem_centralizer_singleton_iff.1 c2
    have hb : Commute r'.val γ.val := congrArg Units.val c2'
    obtain ⟨y, hy⟩ := UnitaryBaseChange.UnitaryTorusNorm.centralizer_of_regular (A0 E n) T.ι T.inj T.hg (Nat.succ_pos n) (regularSemisimple_of_separable_charpoly hs) T.dim hb
    have hy' : T.ι y = r'.val := hy
    have bar := T.bar (AlgHom.id E (StandardMatrixAlgebra E (n + 1))) (fun _ => rfl) (z := δ.val) (congrArg Units.val hz0) y
    change star (T.ι y) * δ.val = δ.val * T.ι (star y) at bar
    have ysy : star y * y = 1 := by
      apply T.inj
      rw [map_mul, map_one, hy']
      have e : δ.val * (T.ι (star y) * r'.val) = δ.val * 1 := by
        rw [← mul_assoc, ← bar, hy', mul_one]
        exact congrArg Units.val c1'
      exact (Units.mul_right_inj δ).1 e
    have iC := ((mem_adelicNormOneTorusCompact_iff hs hδ).1 h0).2
    have hco : ∀ i, ∃ a : 𝓞 E, (a : E) = r'.val.charpoly.coeff i := fun i => LocalHarmonicAnalysis.WeilRepresentationPresentation.int_of fun v => by
      have h := iC v i
      have e : (cp v (gA r')).val = r'.val.map (AdelicSymplecticBasics.toV v) := rfl
      rwa [e, Matrix.charpoly_map, Polynomial.coeff_map] at h
    have e1 : aeval y r'.val.charpoly = 0 := by
      apply T.inj
      rw [map_zero, ← Polynomial.aeval_algHom_apply, hy']
      exact Matrix.aeval_self_charpoly _
    refine ⟨y, fun j _ => ⟨?_, fun φ => ?_⟩, ?_⟩
    · have ej : aeval (y j) r'.val.charpoly = 0 := by
        have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom E T.K j) y r'.val.charpoly
        rw [e1, map_zero] at this
        exact this
      have hl : r'.val.charpoly.map (algebraMap E (T.K j)) ∈ Polynomial.lifts (algebraMap (integralClosure ℤ (T.K j)) (T.K j)) :=
        (Polynomial.lifts_iff_coeff_lifts _).2 fun i => by
          obtain ⟨a, ha⟩ := hco i
          rw [Polynomial.coeff_map, ← ha]
          have : IsIntegral ℤ (algebraMap E (T.K j) (a : E)) :=
            (NumberField.RingOfIntegers.isIntegral_coe a).map (algebraMap E (T.K j)).toIntAlgHom
          exact ⟨⟨_, this⟩, rfl⟩
      obtain ⟨Q', e, -, hQ'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((Matrix.charpoly_monic _).map _)
      have hi : IsIntegral (integralClosure ℤ (T.K j)) (y j) := ⟨Q', hQ', by
        rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap (T.K j), e, Polynomial.aeval_map_algebraMap]
        exact ej⟩
      exact isIntegral_trans _ hi
    · have h1 : star (y j) * y j = 1 := congrFun ysy j
      have h2 := congrArg φ h1
      rw [map_mul, phi_star, map_one, Complex.conj_mul'] at h2
      have h3 : ‖φ (y j)‖ ^ 2 = 1 := by exact_mod_cast h2
      nlinarith [norm_nonneg (φ (y j))]
    · change (T.ι y).map _ = _
      rw [hy']
      rfl
  have fin := (pf.image f).subset hsub
  have := Set.Finite.of_finite_image fin (Units.val_injective.injOn)
  exact this.to_subtype
end UnitaryTraceFormula.BlockIntegralVolume
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open NumberField Polynomial Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.BlockIntegralVolume
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
theorem measure_eq_normOneTorus_quotientMeasure (γ : GL (Fin N) E) : mG γ = mQ (Tq γ) (AdelicNormOneTorusCompact γ) (AdelicNormOneTorus γ) := rfl
theorem mem_Cz_conj_iff {γ δ x : GL (Fin N) E} (t : SimpleTraceFormula.GF E N) :
    t ∈ TwistedCentralizerInf (x * γ * x⁻¹) (star x⁻¹ * δ * x⁻¹) ↔ (gA x)⁻¹ * t * gA x ∈ TwistedCentralizerInf γ δ := by
  set h := gA x with hh
  set D := gA δ with hD
  set G := gA γ with hG
  have eD : gA (star x⁻¹ * δ * x⁻¹) = (star h)⁻¹ * D * h⁻¹ := by
    rw [adelicEmbedding_mul, adelicEmbedding_mul, ← star_adelicEmbedding, adelicEmbedding_inv, star_inv]
  have eG : gA (x * γ * x⁻¹) = h * G * h⁻¹ := by rw [adelicEmbedding_mul, adelicEmbedding_mul, adelicEmbedding_inv]
  have eS : star (h⁻¹ * t * h) = star h * star t * (star h)⁻¹ := by
    simp only [star_mul, star_inv, mul_assoc]
  rw [TwistedCentralizerInf, TwistedCentralizerInf, Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff, eG, ← hG]
  refine and_congr ?_ ?_
  · change star t * gA _ * t = gA _ ↔ star _ * D * _ = D
    rw [eD, eS]
    generalize star h = s
    generalize star t = u
    constructor
    · intro e
      calc s * u * s⁻¹ * D * (h⁻¹ * t * h) = s * (u * (s⁻¹ * D * h⁻¹) * t) * h := by group
        _ = s * (s⁻¹ * D * h⁻¹) * h := by rw [e]
        _ = D := by group
    · intro e
      calc u * (s⁻¹ * D * h⁻¹) * t = s⁻¹ * (s * u * s⁻¹ * D * (h⁻¹ * t * h)) * h⁻¹ := by group
        _ = s⁻¹ * D * h⁻¹ := by rw [e]
  · constructor
    · intro e
      calc h⁻¹ * t * h * G = h⁻¹ * (t * (h * G * h⁻¹)) * h := by group
        _ = h⁻¹ * (h * G * h⁻¹ * t) * h := by rw [e]
        _ = _ := by group
    · intro e
      calc t * (h * G * h⁻¹) = h * (h⁻¹ * t * h * G) * h⁻¹ := by group
        _ = h * (G * (h⁻¹ * t * h)) * h⁻¹ := by rw [e]
        _ = _ := by group
theorem mG_eq_of_charpoly_eq {γ γ' : GL (Fin N) E} (hP : IsUnitCircleSeparable N γ.val.charpoly) (he : γ'.val.charpoly = γ.val.charpoly) : mG γ' = mG γ := by
  obtain ⟨δ, hδ⟩ := ex_δ hP
  have hs := hP.2.2.1
  obtain ⟨x, rfl⟩ := conj_k γ γ' hs he
  have hs' : (x * γ * x⁻¹).val.charpoly.Separable := he ▸ hs
  have hδ' : (star x⁻¹ * δ * x⁻¹)⁻¹ * star (x * γ * x⁻¹) * (star x⁻¹ * δ * x⁻¹) = (x * γ * x⁻¹)⁻¹ := by
    simp only [star_mul, star_inv, _root_.mul_inv_rev, _root_.inv_inv]
    calc _ = x * (δ⁻¹ * star γ * δ) * x⁻¹ := by group
      _ = _ := by rw [hδ]; group
  have eTz : AdelicNormOneTorus (x * γ * x⁻¹) = (AdelicNormOneTorus γ).map (MulAut.conj (gA x)).toMonoidHom := by
    ext t
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, adelicNormOneTorus_eq_twistedCentralizerInf hs' hδ', adelicNormOneTorus_eq_twistedCentralizerInf hs hδ, mem_Cz_conj_iff]
  have cI : ∀ t : SimpleTraceFormula.GF E N, HasIntegralLocalCharpoly t ↔ HasIntegralLocalCharpoly ((gA x)⁻¹ * t * gA x) := fun t => ⟨fun h => by
      have := hasIntegralLocalCharpoly_conj (gA x)⁻¹ h
      rwa [inv_inv] at this, fun h => by
      have := hasIntegralLocalCharpoly_conj (gA x) h
      have e : gA x * ((gA x)⁻¹ * t * gA x) * (gA x)⁻¹ = t := by group
      rwa [e] at this⟩
  have eT0 : AdelicNormOneTorusCompact (x * γ * x⁻¹) = (AdelicNormOneTorusCompact γ).map (MulAut.conj (gA x)).toMonoidHom := by
    ext t
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_adelicNormOneTorusCompact_iff hs' hδ', mem_adelicNormOneTorusCompact_iff hs hδ, eTz, Subgroup.mem_map_equiv, MulAut.conj_symm_apply, ← cI]
  have eTq : Tq (x * γ * x⁻¹) = (Tq γ).map (MulAut.conj (gA x)).toMonoidHom := by
    ext t
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, Tq, Tq, Subgroup.mem_inf, Subgroup.mem_inf, eTz, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨r, rfl⟩
      refine ⟨x⁻¹ * r * x, ?_⟩
      change gA _ = (gA x)⁻¹ * gA r * gA x
      rw [adelicEmbedding_mul, adelicEmbedding_mul, adelicEmbedding_inv]
    · rintro ⟨r, hr⟩
      refine ⟨x * r * x⁻¹, ?_⟩
      have hr' : gA r = (gA x)⁻¹ * t * gA x := hr
      change gA _ = t
      rw [adelicEmbedding_mul, adelicEmbedding_mul, adelicEmbedding_inv, hr']
      group
  rw [measure_eq_normOneTorus_quotientMeasure, measure_eq_normOneTorus_quotientMeasure, eTq, eT0, eTz, mQ_map_of_injective _ (MulAut.conj (gA x)).injective]
theorem not_root {a : ℕ} {A : E[X]} (hP : IsUnitCircleSeparable a A) : A.coeff 0 ≠ 0 := fun h0 => by
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := ⟨(IsAlgClosed.lift (R := ℚ) (S := E) (M := ℂ)).toRingHom⟩
  have : (A.map φ).IsRoot 0 := by
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, h0, map_zero]
  have := hP.2.2.2 φ 0 this
  simp at this
theorem ex_gl {a : ℕ} {A : E[X]} (hP : IsUnitCircleSeparable a A) : ∃ γ : GL (Fin a) E, γ.val.charpoly = A := by
  have hm := hP.1
  have hd := hP.2.1
  have hne : A ≠ 0 := hm.ne_zero
  let h := AdjoinRoot.powerBasis hne
  have hdim : h.dim = a := (AdjoinRoot.powerBasis_dim hne).trans hd
  have c0 : (Algebra.leftMulMatrix h.basis h.gen).charpoly = A :=
    (charpoly_leftMulMatrix h).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic hm)
  let M := Matrix.reindex (finCongr hdim) (finCongr hdim) (Algebra.leftMulMatrix h.basis h.gen)
  have c : M.charpoly = A := by rw [Matrix.charpoly_reindex, c0]
  have hdet : M.det ≠ 0 := fun h0 => by
    have := Matrix.det_eq_sign_charpoly_coeff M
    rw [h0, c] at this
    exact not_root hP ((mul_eq_zero.1 this.symm).resolve_left (by simp))
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, c⟩
end UnitaryTraceFormula.BlockIntegralVolume
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open NumberField Polynomial Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.BlockIntegralVolume
theorem map_aeval' {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    (aeval M p).map f = aeval (M.map f) (p.map f) := by
  have := Polynomial.map_aeval_eq_aeval_map (ψ := f.mapMatrix (m := Fin n)) (φ := f) (by
    ext a i j; simp [Matrix.algebraMap_matrix_apply]; split_ifs <;> simp) p M
  simpa using this
theorem comm_aeval {R : Type} [CommRing R] {n : ℕ} {x G : Matrix (Fin n) (Fin n) R} (h : x * G = G * x) (f : R[X]) :
    x * aeval G f = aeval G f * x := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  | monomial n c =>
    rw [aeval_monomial]
    exact ((Algebra.commute_algebraMap_right c x).mul_right (Commute.pow_right (show Commute x G from h) n)).eq
theorem split_G {R : Type} [CommRing R] {a b : ℕ} (X : GL (Fin a) R) (Y : GL (Fin b) R) (f : R[X])
    (h0 : aeval X.val f = 0) (h1 : aeval Y.val f = 1) (t : GL (Fin (a + b)) R)
    (ht : t.val * (BdG (X, Y)).val = (BdG (X, Y)).val * t.val) : ∃ p, BdG p = t := by
  have e := comm_aeval ht f
  rw [val_blockDiagGL, aeval_bd, h0, h1] at e
  exact exists_blockDiagGL_eq_of_commute t e
theorem star_Bd {R : Type} [CommRing R] [StarRing R] {a b : ℕ} (p : GL (Fin a) R × GL (Fin b) R) :
    star (BdG p) = BdG (star p.1, star p.2) := Units.ext (conjTranspose_blockDiag _ _)
theorem int_bd {K : Type} [NormedField K] [IsUltrametricDist K] {a b : ℕ} {x : Matrix (Fin a) (Fin a) K}
    {y : Matrix (Fin b) (Fin b) K} (h : IsIntegral (oK K) (bdM x y)) : IsIntegral (oK K) x ∧ IsIntegral (oK K) y := by
  obtain ⟨Q, hQ, e⟩ := h
  have e' : aeval (bdM x y) (Q.map (algebraMap (oK K) K)) = 0 := by
    rw [aeval_map_algebraMap, aeval_def]; exact e
  rw [aeval_bd] at e'
  have z : bdM (0 : Matrix (Fin a) (Fin a) K) (0 : Matrix (Fin b) (Fin b) K) = 0 := by simp [bdM]
  rw [← z] at e'
  obtain ⟨c1, c2⟩ := eq_of_blockDiag_eq e'
  rw [aeval_map_algebraMap] at c1 c2
  exact ⟨⟨Q, hQ, by rw [← aeval_def]; exact c1⟩, ⟨Q, hQ, by rw [← aeval_def]; exact c2⟩⟩
theorem coeff_bd {K : Type} [NormedField K] [IsUltrametricDist K] {a b : ℕ} {x : Matrix (Fin a) (Fin a) K}
    {y : Matrix (Fin b) (Fin b) K} (hx : ∀ n, ‖x.charpoly.coeff n‖ ≤ 1) (hy : ∀ n, ‖y.charpoly.coeff n‖ ≤ 1) (n : ℕ) :
    ‖(bdM x y).charpoly.coeff n‖ ≤ 1 := by
  have l1 : x.charpoly ∈ Polynomial.lifts (algebraMap (oK K) K) := (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hx i⟩, rfl⟩
  have l2 : y.charpoly ∈ Polynomial.lifts (algebraMap (oK K) K) := (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hy i⟩, rfl⟩
  obtain ⟨s, hs⟩ := (lifts_iff_coeff_lifts _).1 (mul_mem l1 l2) n
  rw [charpoly_blockDiag₂, ← hs]
  exact s.2
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
theorem gA_BdG (p : GL (Fin a) E × GL (Fin b) E) : gA (BdG p) = BdG (gA p.1, gA p.2) := map_blockDiagGL _ p
theorem hasIntegralLocalCharpoly_blockDiagGL_iff (p : SimpleTraceFormula.GF E a × SimpleTraceFormula.GF E b) : HasIntegralLocalCharpoly (BdG p) ↔ HasIntegralLocalCharpoly p.1 ∧ HasIntegralLocalCharpoly p.2 := by
  have e : ∀ w : Pl E, (cp w (BdG p)).val = bdM (cp w p.1).val (cp w p.2).val := fun w =>
    congrArg Units.val (map_blockDiagGL (AutomorphicRepresentationsGL.ev w) p)
  constructor
  · intro h
    refine ⟨fun w n => ?_, fun w n => ?_⟩
    · have := int_bd (integral_of_coeff (t := bdM (cp w p.1).val (cp w p.2).val) fun i => by rw [← e]; exact h w i)
      exact coeff_of_integral this.1 n
    · have := int_bd (integral_of_coeff (t := bdM (cp w p.1).val (cp w p.2).val) fun i => by rw [← e]; exact h w i)
      exact coeff_of_integral this.2 n
  · rintro ⟨h1, h2⟩ w n
    rw [e]
    exact coeff_bd (h1 w) (h2 w) n
section
variable {γA δA : GL (Fin a) E} {γB δB : GL (Fin b) E}
theorem hδD (hA : δA⁻¹ * star γA * δA = γA⁻¹) (hB : δB⁻¹ * star γB * δB = γB⁻¹) :
    (BdG (δA, δB))⁻¹ * star (BdG (γA, γB)) * BdG (δA, δB) = (BdG (γA, γB))⁻¹ := by
  rw [star_Bd, ← map_inv, ← map_mul, ← map_mul, ← map_inv]
  exact congrArg BdG (Prod.ext hA hB)
theorem blockDiagGL_mem_twistedCentralizerInf_iff (p : SimpleTraceFormula.GF E a × SimpleTraceFormula.GF E b) :
    BdG p ∈ TwistedCentralizerInf (BdG (γA, γB)) (BdG (δA, δB)) ↔ p.1 ∈ TwistedCentralizerInf γA δA ∧ p.2 ∈ TwistedCentralizerInf γB δB := by
  rw [mem_twistedCentralizerInf_iff, mem_twistedCentralizerInf_iff, mem_twistedCentralizerInf_iff, gA_BdG, gA_BdG]
  simp only [val_blockDiagGL, conjTranspose_blockDiag, blockDiag_mul_blockDiag₄]
  constructor
  · rintro ⟨e1, e2⟩
    obtain ⟨a1, b1⟩ := eq_of_blockDiag_eq e1
    obtain ⟨a2, b2⟩ := eq_of_blockDiag_eq e2
    exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    rw [a1, a2, b1, b2]
    exact ⟨rfl, rfl⟩
theorem Cz_BdG_eq_map_prod {f : E[X]} (h0 : aeval γA.val f = 0) (h1 : aeval γB.val f = 1) :
    TwistedCentralizerInf (BdG (γA, γB)) (BdG (δA, δB)) = ((TwistedCentralizerInf γA δA).prod (TwistedCentralizerInf γB δB)).map BdG := by
  ext t
  constructor
  · intro ht
    have k0 : aeval (gA γA).val (f.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) = 0 := by
      rw [val_adelicEmbedding, ← map_aeval', h0]; simp
    have k1 : aeval (gA γB).val (f.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) = 1 := by
      rw [val_adelicEmbedding, ← map_aeval', h1]; simp
    have hc := (mem_twistedCentralizerInf_iff.1 ht).2
    rw [gA_BdG] at hc
    obtain ⟨p, rfl⟩ := split_G (gA γA) (gA γB) _ k0 k1 t hc
    exact ⟨p, Subgroup.mem_prod.2 ((blockDiagGL_mem_twistedCentralizerInf_iff p).1 ht), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (blockDiagGL_mem_twistedCentralizerInf_iff p).2 (Subgroup.mem_prod.1 hp)
theorem mG_BdG_eq_mul {f : E[X]} (h0 : aeval γA.val f = 0) (h1 : aeval γB.val f = 1) (hA : δA⁻¹ * star γA * δA = γA⁻¹)
    (hB : δB⁻¹ * star γB * δB = γB⁻¹) (sA : γA.val.charpoly.Separable) (sB : γB.val.charpoly.Separable)
    (sD : (BdG (γA, γB)).val.charpoly.Separable) : mG (BdG (γA, γB)) = mG γA * mG γB := by
  have hD := hδD hA hB
  have eTz : AdelicNormOneTorus (BdG (γA, γB)) = ((AdelicNormOneTorus γA).prod (AdelicNormOneTorus γB)).map BdG := by
    rw [adelicNormOneTorus_eq_twistedCentralizerInf sD hD, adelicNormOneTorus_eq_twistedCentralizerInf sA hA, adelicNormOneTorus_eq_twistedCentralizerInf sB hB, Cz_BdG_eq_map_prod h0 h1]
  have eT0 : AdelicNormOneTorusCompact (BdG (γA, γB)) = ((AdelicNormOneTorusCompact γA).prod (AdelicNormOneTorusCompact γB)).map BdG := by
    ext t
    rw [mem_adelicNormOneTorusCompact_iff sD hD]
    constructor
    · rintro ⟨ht, ic⟩
      rw [eTz] at ht
      obtain ⟨p, hp, rfl⟩ := ht
      obtain ⟨c1, c2⟩ := (hasIntegralLocalCharpoly_blockDiagGL_iff p).1 ic
      obtain ⟨d1, d2⟩ := Subgroup.mem_prod.1 hp
      exact ⟨p, Subgroup.mem_prod.2 ⟨(mem_adelicNormOneTorusCompact_iff sA hA).2 ⟨d1, c1⟩, (mem_adelicNormOneTorusCompact_iff sB hB).2 ⟨d2, c2⟩⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨d1, d2⟩ := Subgroup.mem_prod.1 hp
      obtain ⟨e1, c1⟩ := (mem_adelicNormOneTorusCompact_iff sA hA).1 d1
      obtain ⟨e2, c2⟩ := (mem_adelicNormOneTorusCompact_iff sB hB).1 d2
      exact ⟨eTz ▸ ⟨p, Subgroup.mem_prod.2 ⟨e1, e2⟩, rfl⟩, (hasIntegralLocalCharpoly_blockDiagGL_iff p).2 ⟨c1, c2⟩⟩
  have eTq : Tq (BdG (γA, γB)) = ((Tq γA).prod (Tq γB)).map BdG := by
    ext t
    constructor
    · intro ht
      obtain ⟨hz, r, hr⟩ := Subgroup.mem_inf.1 ht
      have hr' : gA r = t := hr
      have hz' := hz
      rw [eTz] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      obtain ⟨d1, d2⟩ := Subgroup.mem_prod.1 hp
      have hc := Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 (Tz_le_Cz hD hz')).2
      rw [← hr', ← adelicEmbedding_mul, ← adelicEmbedding_mul] at hc
      have hc' := congrArg Units.val (adelicEmbedding_injective hc)
      obtain ⟨q, rfl⟩ := split_G γA γB f h0 h1 r hc'
      rw [gA_BdG] at hr'
      have := blockDiagGL_injective hr'
      refine ⟨p, Subgroup.mem_prod.2 ⟨Subgroup.mem_inf.2 ⟨d1, q.1, ?_⟩, Subgroup.mem_inf.2 ⟨d2, q.2, ?_⟩⟩, rfl⟩
      · exact congrArg Prod.fst this
      · exact congrArg Prod.snd this
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨d1, d2⟩ := Subgroup.mem_prod.1 hp
      obtain ⟨z1, r1, e1⟩ := Subgroup.mem_inf.1 d1
      obtain ⟨z2, r2, e2⟩ := Subgroup.mem_inf.1 d2
      refine Subgroup.mem_inf.2 ⟨eTz ▸ ⟨p, Subgroup.mem_prod.2 ⟨z1, z2⟩, rfl⟩, BdG (r1, r2), ?_⟩
      change gA _ = _
      rw [gA_BdG]
      exact congrArg BdG (Prod.ext e1 e2)
  rw [measure_eq_normOneTorus_quotientMeasure, eTq, eT0, eTz, mQ_map_of_injective _ blockDiagGL_injective, mQ_prod_eq_mul, ← measure_eq_normOneTorus_quotientMeasure, ← measure_eq_normOneTorus_quotientMeasure]
end
end UnitaryTraceFormula.BlockIntegralVolume
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Matrix
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
open BlockIntegralVolume
theorem mpr : VolumeMultiplicative := by
  intro E _ _ _
  refine ⟨fun N γ hP => ?_, fun a b A B hA hB hAB => ?_⟩
  · have sp := Classical.epsilon_spec (p := fun g : GL (Fin N) E => g.val.charpoly = γ.val.charpoly) ⟨γ, rfl⟩
    refine ⟨(mG_eq_of_charpoly_eq hP sp).symm, ?_⟩
    rcases N with _ | n
    · have : Finite (SimpleTraceFormula.GF E 0) := Finite.of_subsingleton
      exact ⟨Subgroup.index_ne_zero_of_finite, inferInstance⟩
    · obtain ⟨δ, hδ⟩ := ex_δ hP
      exact ⟨idx_ne hP hδ, fin_units hP hδ⟩
  · have sA := Classical.epsilon_spec (ex_gl hA)
    have sB := Classical.epsilon_spec (ex_gl hB)
    have sD := Classical.epsilon_spec (ex_gl hAB)
    set γA := Classical.epsilon fun g : GL (Fin a) E => g.val.charpoly = A with hγA
    set γB := Classical.epsilon fun g : GL (Fin b) E => g.val.charpoly = B with hγB
    have cD : (BdG (γA, γB)).val.charpoly = A * B := by rw [val_blockDiagGL, charpoly_blockDiag₂, sA, sB]
    have hD : IsUnitCircleSeparable (a + b) (BdG (γA, γB)).val.charpoly := cD ▸ hAB
    have e1 : mP (a + b) (A * B) = mG (BdG (γA, γB)) := mG_eq_of_charpoly_eq hD (sD.trans cD.symm)
    have eA : mP a A = mG γA := rfl
    have eB : mP b B = mG γB := rfl
    obtain ⟨δA, hδA⟩ := ex_δ (sA.symm ▸ hA)
    obtain ⟨δB, hδB⟩ := ex_δ (sB.symm ▸ hB)
    obtain ⟨u, v, huv⟩ : IsCoprime A B := hAB.2.2.1.isCoprime
    have h0 : aeval γA.val (u * A) = 0 := by
      rw [map_mul, ← sA, Matrix.aeval_self_charpoly, mul_zero]
    have h1 : aeval γB.val (u * A) = 1 := by
      have e : u * A = 1 - v * B := by rw [← huv]; ring
      rw [e, map_sub, map_mul, map_one, ← sB, Matrix.aeval_self_charpoly, mul_zero, sub_zero]
    rw [e1, eA, eB]
    exact mG_BdG_eq_mul h0 h1 hδA hδB (sA ▸ hA.2.2.1) (sB ▸ hB.2.2.1) hD.2.2.1
theorem orb : OrbitalIntegralCountingForm := fun G _ _ _ _ μ _ Γ T T₀ U F hUo hUc hΓ hT₀ hc hd hi hfin hFT hFU hF hfs =>
  orb_gen μ Γ T T₀ U F hUo hUc hΓ hT₀ hc hd hi hfin hFT hFU hF hfs
end UnitaryTraceFormula
end
end
