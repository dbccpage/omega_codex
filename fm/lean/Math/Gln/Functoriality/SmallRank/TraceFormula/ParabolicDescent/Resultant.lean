import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.GeometricSums
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.QuadraticReciprocity
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.NonSplitPlaces
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.HermitianSigns
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylCharacterFormula.StableSubspaces
section
open Polynomial Matrix
noncomputable section
namespace UnitaryTraceFormula.ParabolicDescentClasses
section
variable {k : Type} [Field k] {a b : ℕ}
theorem det_sub_scalar (y : Matrix (Fin b) (Fin b) k) (r : k) :
    (y - algebraMap k _ r).det = (-1) ^ b * y.charpoly.eval r := by
  have := Matrix.det_neg (scalar (Fin b) r - y)
  rw [neg_sub, Fintype.card_fin] at this
  rw [Matrix.eval_charpoly, ← this]
  rfl
theorem det_aeval_prod (y : Matrix (Fin b) (Fin b) k) (s : Multiset k) :
    (aeval y (s.map fun r => X - C r).prod).det =
      (-1) ^ (s.card * b) * resultant (s.map fun r => X - C r).prod y.charpoly s.card b := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have hd : ((s.map fun r => X - C r).prod : k[X]).natDegree = s.card := natDegree_multiset_prod_X_sub_C_eq_card s
    have := resultant_mul_left (X - C r) (s.map fun r => X - C r).prod y.charpoly b (by simp)
    rw [natDegree_X_sub_C, hd] at this
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Matrix.det_mul, Multiset.card_cons, ih, add_comm s.card 1, this,
      resultant_X_sub_C_left _ _ _ (by simp)]
    have e : aeval y (X - C r : k[X]) = y - algebraMap k _ r := by simp
    rw [e, det_sub_scalar]
    ring
theorem det_aeval {A : k[X]} (hA : A.Monic) (ha : A.natDegree = a) (y : Matrix (Fin b) (Fin b) k) :
    (aeval y A).det = (-1) ^ (a * b) * A.resultant y.charpoly a b := by
  let φ := algebraMap k (AlgebraicClosure k)
  apply φ.injective
  have h1 : (A.map φ) = ((A.map φ).roots.map fun r => X - C r).prod :=
    ((IsAlgClosed.splits _).eq_prod_roots_of_monic (hA.map φ))
  have hc : (A.map φ).roots.card = a := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map, ha]
  have h2 := det_aeval_prod (y.map φ) (A.map φ).roots
  rw [← h1, hc, Matrix.charpoly_map, resultant_map_map] at h2
  have e : aeval (y.map φ) (A.map φ) = (aeval y A).map φ := by
    rw [aeval_map_algebraMap]
    exact aeval_algHom_apply ((Algebra.ofId k (AlgebraicClosure k)).mapMatrix) y A
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h2
  rw [h2, map_mul, map_pow, map_neg, map_one]
def SylvesterOperator₂ (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) :
    (Fin a → Fin b → k) →ₗ[k] (Fin a → Fin b → k) where
  toFun u := x * Matrix.of u - Matrix.of u * y
  map_add' u v := by
    show x * (Matrix.of u + Matrix.of v) - (Matrix.of u + Matrix.of v) * y = _
    rw [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c u := by
    show x * (c • Matrix.of u) - (c • Matrix.of u) * y = c • (x * Matrix.of u - Matrix.of u * y)
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
theorem sylvesterOperator₂_apply (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (u) :
    SylvesterOperator₂ x y u = x * Matrix.of u - Matrix.of u * y := rfl
def Lc (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) : Matrix (Fin a × Fin b) (Fin a × Fin b) k :=
  ((charmatrix x).map (aeval yᵀ : k[X] →ₐ[k] _).toRingHom).comp _ _ _ _ k
theorem Lc_apply (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (i j) :
    Lc x y i j = (if i.1 = j.1 then y j.2 i.2 else 0) - if i.2 = j.2 then x i.1 j.1 else 0 := by
  obtain ⟨i, i'⟩ := i; obtain ⟨j, j'⟩ := j
  have e : ((aeval yᵀ : k[X] →ₐ[k] _).toRingHom (charmatrix x i j)) =
      (if i = j then yᵀ else 0) - algebraMap k _ (x i j) := by
    rw [charmatrix_apply]
    by_cases h : i = j <;> simp [h]
  simp only [Lc, Matrix.comp_apply, Matrix.map_apply, e]
  by_cases h : i = j <;> by_cases h' : i' = j' <;> simp [h, h', Matrix.algebraMap_matrix_apply]
theorem det_Lc (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) :
    (Lc x y).det = (-1) ^ (a * b) * x.charpoly.resultant y.charpoly a b := by
  have := Matrix.det_det (M := charmatrix x) (aeval yᵀ : k[X] →ₐ[k] _).toRingHom
  rw [Lc, ← this]
  show (aeval yᵀ x.charpoly).det = _
  rw [det_aeval (a := a) (Matrix.charpoly_monic x) (by simp [Matrix.charpoly_natDegree_eq_dim]), Matrix.charpoly_transpose]
theorem det_sylvesterOperator (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) :
    LinearMap.det (SylvesterOperator₂ x y) = x.charpoly.resultant y.charpoly a b := by
  let e := LinearEquiv.curry k k (Fin a) (Fin b)
  have h : SylvesterOperator₂ x y = e.toLinearMap ∘ₗ Matrix.toLin' (-Lc x y) ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext; intro u; funext i j
    have : (e.toLinearMap ∘ₗ Matrix.toLin' (-Lc x y) ∘ₗ e.symm.toLinearMap) u i j =
        ((-Lc x y) *ᵥ (e.symm u)) (i, j) := rfl
    rw [this]
    have h1 : ∑ p, ∑ q, (if i = p then y q j else 0) * u p q = ∑ q, u i q * y q j := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_; simp [mul_comm]
    have h2 : ∑ p, ∑ q, (if j = q then x i p else 0) * u p q = ∑ p, x i p * u p j :=
      Finset.sum_congr rfl fun q _ => by simp
    simp only [sylvesterOperator₂_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type]
    simp [e, LinearEquiv.curry]
    simp only [Lc_apply, sub_mul, Finset.sum_sub_distrib]
    rw [h1, h2]; ring
  rw [h, LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_neg, det_Lc]
  simp [← mul_assoc, ← mul_pow]
end
end UnitaryTraceFormula.ParabolicDescentClasses
end
end
section
open Finset Equiv Equiv.Perm Matrix
set_option linter.unusedVariables false
noncomputable section
namespace AlternantLaplaceExpansion
variable {a b : ℕ}

def eS (S : Finset (Fin (a + b))) (hS : S.card = a) (hC : Sᶜ.card = b) : Fin a ⊕ Fin b ≃ Fin (a + b) :=
  Equiv.ofBijective (Sum.elim (S.orderEmbOfFin hS) (Sᶜ.orderEmbOfFin hC)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    apply Function.Injective.sumElim (S.orderEmbOfFin hS).injective (Sᶜ.orderEmbOfFin hC).injective
    intro i k h
    have h1 := S.orderEmbOfFin_mem hS i
    have h2 := Sᶜ.orderEmbOfFin_mem hC k
    rw [h] at h1
    exact (mem_compl.1 h2) h1)

variable (S : Finset (Fin (a + b))) (hS : S.card = a) (hC : Sᶜ.card = b)

lemma subsetSumEquiv_inl (i : Fin a) : eS S hS hC (Sum.inl i) = S.orderEmbOfFin hS i := rfl
lemma subsetSumEquiv_inr (k : Fin b) : eS S hS hC (Sum.inr k) = Sᶜ.orderEmbOfFin hC k := rfl

def pS : Perm (Fin (a + b)) := finSumFinEquiv.symm.trans (eS S hS hC)
def gS : Perm (Fin (a + b)) := (eS S hS hC).symm.trans finSumFinEquiv

lemma gS_eq_inv : gS S hS hC = (pS S hS hC)⁻¹ := by
  ext t; rfl

lemma gS_orderEmbOfFin (i : Fin a) : gS S hS hC (S.orderEmbOfFin hS i) = Fin.castAdd b i := by
  have : (eS S hS hC).symm (S.orderEmbOfFin hS i) = Sum.inl i := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [gS, this]

lemma gS_orderEmbOfFin_compl (k : Fin b) : gS S hS hC (Sᶜ.orderEmbOfFin hC k) = Fin.natAdd a k := by
  have : (eS S hS hC).symm (Sᶜ.orderEmbOfFin hC k) = Sum.inr k := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [gS, this]

lemma ex_in {s : Fin (a + b)} (h : s ∈ S) : ∃ i, S.orderEmbOfFin hS i = s := by
  have : s ∈ Set.range (S.orderEmbOfFin hS) := by
    rw [range_orderEmbOfFin]; exact h
  exact this

lemma ex_out {s : Fin (a + b)} (h : s ∉ S) : ∃ k, Sᶜ.orderEmbOfFin hC k = s := by
  have : s ∈ Set.range (Sᶜ.orderEmbOfFin hC) := by
    rw [range_orderEmbOfFin]; simpa using h
  exact this

lemma gS_lt_iff {s t : Fin (a + b)} (hst : s < t) :
    gS S hS hC s < gS S hS hC t ↔ ¬ (s ∉ S ∧ t ∈ S) := by
  by_cases hs : s ∈ S <;> by_cases ht : t ∈ S
  · obtain ⟨i, rfl⟩ := ex_in S hS hs
    obtain ⟨j, rfl⟩ := ex_in S hS ht
    have : i < j := (S.orderEmbOfFin hS).lt_iff_lt.1 hst
    simp only [gS_orderEmbOfFin, hs, ht, not_true_eq_false, false_and, not_false_eq_true, iff_true]
    have h' := Fin.lt_def.1 this
    simp only [Fin.lt_def, Fin.val_castAdd]
    omega
  · obtain ⟨i, rfl⟩ := ex_in S hS hs
    obtain ⟨k, rfl⟩ := ex_out S hC ht
    simp only [gS_orderEmbOfFin, gS_orderEmbOfFin_compl, hs, ht, not_true_eq_false, false_and, not_false_eq_true, iff_true]
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · obtain ⟨k, rfl⟩ := ex_out S hC hs
    obtain ⟨i, rfl⟩ := ex_in S hS ht
    simp only [gS_orderEmbOfFin, gS_orderEmbOfFin_compl, hs, ht, not_false_eq_true, and_self, not_true_eq_false, iff_false]
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · obtain ⟨k, rfl⟩ := ex_out S hC hs
    obtain ⟨j, rfl⟩ := ex_out S hC ht
    have : k < j := (Sᶜ.orderEmbOfFin hC).lt_iff_lt.1 hst
    simp only [gS_orderEmbOfFin_compl, hs, ht, not_false_eq_true, iff_true, and_false]
    have h' := Fin.lt_def.1 this
    simp only [Fin.lt_def, Fin.val_natAdd]
    omega

lemma rank_eq (i : Fin a) :
    ((Iio (S.orderEmbOfFin hS i)).filter (· ∈ S)).card = (i : ℕ) := by
  have : (Iio (S.orderEmbOfFin hS i)).filter (· ∈ S) = (Iio i).map (S.orderEmbOfFin hS).toEmbedding := by
    ext t
    simp only [mem_filter, mem_Iio, mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ := ex_in S hS h2
      exact ⟨j, (S.orderEmbOfFin hS).lt_iff_lt.1 h1, rfl⟩
    · rintro ⟨j, h1, rfl⟩
      exact ⟨(S.orderEmbOfFin hS).lt_iff_lt.2 h1, S.orderEmbOfFin_mem hS j⟩
  rw [this, card_map, Fin.card_Iio]

include hS in
lemma sum_rank : ∑ t ∈ S, ((Iio t).filter (· ∈ S)).card = a * (a - 1) / 2 := by
  have h1 : S = (univ : Finset (Fin a)).map (S.orderEmbOfFin hS).toEmbedding := by
    ext t
    simp only [mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    exact ⟨fun h => ex_in S hS h, fun ⟨i, h⟩ => h ▸ S.orderEmbOfFin_mem hS i⟩
  conv_lhs => rw [h1]
  rw [sum_map]
  simp only [RelEmbedding.coe_toEmbedding]
  have h2 : ∀ i : Fin a, ((Iio (S.orderEmbOfFin hS i)).filter (· ∈ (univ : Finset (Fin a)).map (S.orderEmbOfFin hS).toEmbedding)).card = (i : ℕ) := by
    intro i; rw [← h1]; exact rank_eq S hS i
  simp only [h2]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) a, sum_range_id]

lemma sign_pS : sign (pS S hS hC) = (-1 : ℤˣ) ^ (∑ j ∈ S, (j : ℕ) + S.card * (S.card - 1) / 2) := by
  have h0 : sign (pS S hS hC) = sign (gS S hS hC) := by rw [gS_eq_inv, sign_inv]
  rw [h0, sign_eq_prod_prod_Iio]
  have h1 : ∀ t : Fin (a + b), (∏ s ∈ Iio t, (if gS S hS hC s < gS S hS hC t then (1 : ℤˣ) else -1))
      = if t ∈ S then (-1 : ℤˣ) ^ ((Iio t).filter (· ∉ S)).card else 1 := by
    intro t
    have : ∀ s ∈ Iio t, (if gS S hS hC s < gS S hS hC t then (1 : ℤˣ) else -1)
        = if s ∉ S ∧ t ∈ S then -1 else 1 := by
      intro s hs
      by_cases h : s ∉ S ∧ t ∈ S
      · rw [if_pos h, if_neg]; rw [gS_lt_iff S hS hC (mem_Iio.1 hs)]; simpa using h
      · rw [if_neg h, if_pos]; rw [gS_lt_iff S hS hC (mem_Iio.1 hs)]; exact h
    rw [prod_congr rfl this]
    by_cases ht : t ∈ S
    · simp only [ht, and_true, if_true]
      rw [prod_ite]; simp
    · simp [ht]
  simp only [h1]
  rw [prod_ite_mem, univ_inter, prod_pow_eq_pow_sum]
  have h2 : ∑ t ∈ S, ((Iio t).filter (· ∉ S)).card + ∑ t ∈ S, ((Iio t).filter (· ∈ S)).card
      = ∑ j ∈ S, (j : ℕ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [add_comm, card_filter_add_card_filter_not, Fin.card_Iio]
  rw [sum_rank S hS] at h2
  rw [hS, ← h2, add_assoc, ← two_mul, pow_add, pow_mul]
  simp

end AlternantLaplaceExpansion
end
end
section
open Finset Equiv Equiv.Perm Matrix
set_option linter.unusedVariables false
noncomputable section
namespace AlternantLaplaceExpansion
variable {a b : ℕ} {R : Type*} [CommRing R]
variable (S : Finset (Fin (a + b))) (hS : S.card = a) (hC : Sᶜ.card = b)

def ShufflePermutation (p : Perm (Fin a) × Perm (Fin b)) : Perm (Fin (a + b)) :=
  finSumFinEquiv.symm.trans ((Equiv.Perm.sumCongr p.1 p.2).trans (eS S hS hC))

lemma Ph_castAdd (p : Perm (Fin a) × Perm (Fin b)) (i : Fin a) :
    ShufflePermutation S hS hC p (Fin.castAdd b i) = S.orderEmbOfFin hS (p.1 i) := by
  simp [ShufflePermutation, subsetSumEquiv_inl]

lemma Ph_natAdd (p : Perm (Fin a) × Perm (Fin b)) (k : Fin b) :
    ShufflePermutation S hS hC p (Fin.natAdd a k) = Sᶜ.orderEmbOfFin hC (p.2 k) := by
  simp [ShufflePermutation, subsetSumEquiv_inr]

lemma sign_shufflePermutation (p : Perm (Fin a) × Perm (Fin b)) :
    sign (ShufflePermutation S hS hC p) = sign (pS S hS hC) * (sign p.1 * sign p.2) := by
  have : ShufflePermutation S hS hC p = pS S hS hC * ((finSumFinEquiv.symm.trans (Equiv.Perm.sumCongr p.1 p.2)).trans finSumFinEquiv) := by
    ext t; simp [ShufflePermutation, pS]
  rw [this, Perm.sign_mul, sign_symm_trans_trans, sign_sumCongr]

def rA (M : Matrix (Fin (a + b)) (Fin (a + b)) R) : Matrix (Fin a) (Fin a) R :=
  of fun i j => M (S.orderEmbOfFin hS i) (Fin.castAdd b j)
def rB (M : Matrix (Fin (a + b)) (Fin (a + b)) R) : Matrix (Fin b) (Fin b) R :=
  of fun i j => M (Sᶜ.orderEmbOfFin hC i) (Fin.natAdd a j)

lemma fiber (M : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    ∑ σ ∈ univ.filter (fun σ : Perm (Fin (a + b)) => univ.image (fun i : Fin a => σ (Fin.castAdd b i)) = S),
      ((sign σ : ℤ) : R) * ∏ j, M (σ j) j
    = ((sign (pS S hS hC) : ℤ) : R) * (rA S hS M).det * (rB S hC M).det := by
  have hval : ∀ p : Perm (Fin a) × Perm (Fin b), ((sign (ShufflePermutation S hS hC p) : ℤ) : R) * ∏ j, M (ShufflePermutation S hS hC p j) j
      = ((sign (pS S hS hC) : ℤ) : R) * ((((sign p.1 : ℤ) : R) * ∏ i, rA S hS M (p.1 i) i) *
        (((sign p.2 : ℤ) : R) * ∏ k, rB S hC M (p.2 k) k)) := by
    intro p
    rw [sign_shufflePermutation, Fin.prod_univ_add]
    simp only [Ph_castAdd, Ph_natAdd, rA, rB, of_apply]
    push_cast
    ring
  have hbij : ∑ p : Perm (Fin a) × Perm (Fin b), ((sign (ShufflePermutation S hS hC p) : ℤ) : R) * ∏ j, M (ShufflePermutation S hS hC p j) j
      = ∑ σ ∈ univ.filter (fun σ : Perm (Fin (a + b)) => univ.image (fun i : Fin a => σ (Fin.castAdd b i)) = S),
      ((sign σ : ℤ) : R) * ∏ j, M (σ j) j := by
    refine sum_bij (fun p _ => ShufflePermutation S hS hC p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p _
      simp only [mem_filter, mem_univ, true_and]
      ext t
      simp only [mem_image, mem_univ, true_and, Ph_castAdd]
      constructor
      · rintro ⟨i, rfl⟩
        exact S.orderEmbOfFin_mem hS _
      · intro ht
        obtain ⟨i, rfl⟩ := ex_in S hS ht
        exact ⟨p.1.symm i, by simp⟩
    · intro p _ q _ h
      refine Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun k => ?_)
      · have := congrArg (fun f : Perm (Fin (a + b)) => f (Fin.castAdd b i)) h
        simp only [Ph_castAdd] at this
        exact (S.orderEmbOfFin hS).injective this
      · have := congrArg (fun f : Perm (Fin (a + b)) => f (Fin.natAdd a k)) h
        simp only [Ph_natAdd] at this
        exact (Sᶜ.orderEmbOfFin hC).injective this
    · intro σ hσ
      have hσ' := (mem_filter.1 hσ).2
      let π : Perm (Fin a ⊕ Fin b) := finSumFinEquiv.trans (σ.trans (eS S hS hC).symm)
      have hm : Set.MapsTo π (Set.range Sum.inl) (Set.range Sum.inl) := by
        rintro _ ⟨i, rfl⟩
        have h1 : σ (Fin.castAdd b i) ∈ S := by
          rw [← hσ']; exact mem_image_of_mem (fun i : Fin a => σ (Fin.castAdd b i)) (mem_univ i)
        obtain ⟨i', hi'⟩ := ex_in S hS h1
        refine ⟨i', ?_⟩
        have h2 : π (Sum.inl i) = (eS S hS hC).symm (σ (Fin.castAdd b i)) := by
          simp [π]
        rw [h2, Equiv.eq_symm_apply, subsetSumEquiv_inl, hi']
      obtain ⟨⟨τ, ρ⟩, h⟩ := mem_sumCongrHom_range_of_perm_mapsTo_inl hm
      have h' : Equiv.Perm.sumCongr τ ρ = π := h
      refine ⟨(τ, ρ), mem_univ _, ?_⟩
      ext t
      simp only [ShufflePermutation, h']
      simp [π]
  rw [← hbij, sum_congr rfl fun p _ => hval p, Fintype.sum_prod_type, det_apply' (rA S hS M), det_apply' (rB S hC M)]
  simp only [← mul_sum, ← sum_mul]
  ring

theorem laplace (M : Matrix (Fin (a + b)) (Fin (a + b)) R) (F : Finset (Fin (a + b)) → R)
    (hF : ∀ S (hS : S.card = a) (hC : Sᶜ.card = b),
      F S = ((sign (pS S hS hC) : ℤ) : R) * (rA S hS M).det * (rB S hC M).det) :
    M.det = ∑ S ∈ powersetCard a univ, F S := by
  rw [det_apply', ← sum_fiberwise_of_maps_to (s := univ) (t := powersetCard a univ)
    (g := fun σ : Perm (Fin (a + b)) => univ.image fun i : Fin a => σ (Fin.castAdd b i))]
  · refine sum_congr rfl fun S hS => ?_
    have hS' : S.card = a := (mem_powersetCard.1 hS).2
    have hC : Sᶜ.card = b := by rw [card_compl, hS']; simp
    rw [hF S hS' hC, fiber]
  · intro σ _
    refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
    rw [card_image_of_injective]
    · simp
    · intro i j h
      exact Fin.castAdd_injective _ _ (σ.injective h)

end AlternantLaplaceExpansion
end
end
section
open scoped Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.UnitaryOrbitalIntegral
section abs
variable {G H : Type} [Group G] [Group H] (φ : G ≃* H) (γ : G) (U : Subgroup G) (K' : Subgroup H) (s : Setoid H)

def DoubleCosetConjugateClass (d : DoubleCoset.Quotient ((Subgroup.centralizer {γ} : Subgroup G) : Set G) U) : Quotient s :=
  Quotient.mk s (φ (d.out⁻¹ * γ * d.out))

variable {φ γ U K' s}

theorem rel_of (hU : ∀ u, u ∈ U ↔ φ u ∈ K') (hs : ∀ x y, s.r x y ↔ ∃ k ∈ K', y = k * x * k⁻¹) {x y : G}
    (h : s.r (φ (x⁻¹ * γ * x)) (φ (y⁻¹ * γ * y))) :
    ∃ t ∈ (Subgroup.centralizer {γ} : Subgroup G), ∃ u ∈ U, y = t * x * u := by
  obtain ⟨k, hk, e⟩ := (hs _ _).1 h
  obtain ⟨u, rfl⟩ := φ.surjective k
  have hu : u ∈ U := (hU u).2 hk
  have e' : y⁻¹ * γ * y = u * (x⁻¹ * γ * x) * u⁻¹ := by
    apply φ.injective; rw [e]; simp only [map_mul, map_inv]
  refine ⟨y * u * x⁻¹, ?_, u⁻¹, inv_mem hu, by group⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  have : γ = y * (u * (x⁻¹ * γ * x) * u⁻¹) * y⁻¹ := by rw [← e']; group
  calc y * u * x⁻¹ * γ = y * (u * (x⁻¹ * γ * x) * u⁻¹) * y⁻¹ * (y * u * x⁻¹) := by group
    _ = _ := by rw [← this]

theorem rel_mk (hU : ∀ u, u ∈ U ↔ φ u ∈ K') (hs : ∀ x y, s.r x y ↔ ∃ k ∈ K', y = k * x * k⁻¹) {x y : G}
    {t u : G} (ht : t ∈ (Subgroup.centralizer {γ} : Subgroup G)) (hu : u ∈ U) (e : y = t * x * u) :
    s.r (φ (x⁻¹ * γ * x)) (φ (y⁻¹ * γ * y)) := by
  refine (hs _ _).2 ⟨φ u⁻¹, (hU _).1 (inv_mem hu), ?_⟩
  rw [map_inv, inv_inv, ← map_inv, ← map_mul, ← map_mul]
  have c : t⁻¹ * γ * t = γ := by
    have := Subgroup.mem_centralizer_singleton_iff.1 ht
    rw [mul_assoc, ← this]; group
  congr 1
  rw [e]
  calc (t * x * u)⁻¹ * γ * (t * x * u) = u⁻¹ * x⁻¹ * (t⁻¹ * γ * t) * x * u := by group
    _ = _ := by rw [c]; group

theorem Ps_inj (hU : ∀ u, u ∈ U ↔ φ u ∈ K') (hs : ∀ x y, s.r x y ↔ ∃ k ∈ K', y = k * x * k⁻¹) :
    Function.Injective (DoubleCosetConjugateClass φ γ U s) := fun d d' h => by
  have r : s.r _ _ := Quotient.exact h
  obtain ⟨t, ht, u, hu, e⟩ := rel_of hU hs r
  rw [← CompatibilityTheory.DoubleCoset.out_eq' _ _ d, ← CompatibilityTheory.DoubleCoset.out_eq' _ _ d']
  exact (CompatibilityTheory.DoubleCoset.eq _ _ _ _).2 ⟨t, ht, u, hu, e⟩

theorem Ps_rel (d) : s.r (DoubleCosetConjugateClass φ γ U s d).out (φ (d.out⁻¹ * γ * d.out)) := Quotient.exact (Quotient.out_eq _)

theorem Ps_range (hU : ∀ u, u ∈ U ↔ φ u ∈ K') (hs : ∀ x y, s.r x y ↔ ∃ k ∈ K', y = k * x * k⁻¹) :
    Set.range (DoubleCosetConjugateClass φ γ U s) = {c : Quotient s | c.out ∈ {y | ∃ x : G, y = φ (x⁻¹ * γ * x)}} := by
  ext c
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨k, hk, e⟩ := (hs _ _).1 (s.symm (Ps_rel (φ := φ) (γ := γ) (U := U) (s := s) d))
    obtain ⟨u, rfl⟩ := φ.surjective k
    refine ⟨d.out * u⁻¹, ?_⟩
    rw [e]; simp only [map_mul, map_inv, mul_inv_rev, inv_inv]; group
  · rintro ⟨x, hx⟩
    refine ⟨DoubleCoset.mk _ _ x, ?_⟩
    have hd := CompatibilityTheory.DoubleCoset.out_eq' (Subgroup.centralizer {γ} : Subgroup G) U (DoubleCoset.mk _ _ x)
    obtain ⟨t, ht, u, hu, e⟩ := (CompatibilityTheory.DoubleCoset.eq _ _ _ _).1 hd
    have r := rel_mk (γ := γ) hU hs ht hu e
    rw [← Quotient.out_eq c, hx]
    exact Quotient.sound r

theorem sum_match (hU : ∀ u, u ∈ U ↔ φ u ∈ K') (hs : ∀ x y, s.r x y ↔ ∃ k ∈ K', y = k * x * k⁻¹)
    (g : G → ℂ) (h : H → ℂ) (hh : ∀ x y, s.r x y → h x = h y) (hg : ∀ x, g x = h (φ (x⁻¹ * γ * x))) :
    ∑ᶠ d : DoubleCoset.Quotient ((Subgroup.centralizer {γ} : Subgroup G) : Set G) U, g d.out =
      ∑ᶠ c ∈ {c : Quotient s | c.out ∈ {y | ∃ x : G, y = φ (x⁻¹ * γ * x)}}, h c.out := by
  rw [← Ps_range hU hs, finsum_mem_range (Ps_inj hU hs)]
  exact finsum_congr fun d => by rw [hg]; exact (hh _ _ (Ps_rel d)).symm

theorem fin_match (hU : ∀ u, u ∈ U ↔ φ u ∈ K') (hs : ∀ x y, s.r x y ↔ ∃ k ∈ K', y = k * x * k⁻¹)
    (p : G → Prop) (S : Set (Quotient s)) (hS : S.Finite)
    (h : ∀ d : DoubleCoset.Quotient ((Subgroup.centralizer {γ} : Subgroup G) : Set G) U, p d.out → DoubleCosetConjugateClass φ γ U s d ∈ S) :
    {d : DoubleCoset.Quotient ((Subgroup.centralizer {γ} : Subgroup G) : Set G) U | p d.out}.Finite :=
  Set.Finite.of_injOn (f := DoubleCosetConjugateClass φ γ U s) (fun d hd => h d hd) (Ps_inj hU hs).injOn hS

theorem fin_of [TopologicalSpace G] [IsTopologicalGroup G] (Γ T₀ : Subgroup G) (hUo : IsOpen (U : Set G))
    (hΓ : ∀ s ∈ Γ, s ∈ U → s ∈ T₀) (hf : Finite (Γ ⊓ T₀ : Subgroup G)) (Q : Set G) (hQ : IsCompact Q) :
    (Q ∩ Γ).Finite := by
  obtain ⟨t, -, ht⟩ := hQ.elim_nhds_subcover (fun x => {y | x⁻¹ * y ∈ U}) fun x _ =>
    ((hUo.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp [one_mem U]))
  have key : ∀ x : G, ({y | x⁻¹ * y ∈ U} ∩ (Γ : Set G)).Finite := fun x => by
    by_cases hne : ({y | x⁻¹ * y ∈ U} ∩ (Γ : Set G)).Nonempty
    · obtain ⟨a, ha, ha'⟩ := hne
      have f : ((Γ ⊓ T₀ : Subgroup G) : Set G).Finite := Set.toFinite _
      refine (f.image (a * ·)).subset fun y hy => ?_
      have hm : a⁻¹ * y ∈ Γ := mul_mem (inv_mem ha') hy.2
      have hu : a⁻¹ * y ∈ U := by
        have := mul_mem (inv_mem (show x⁻¹ * a ∈ U from ha)) (show x⁻¹ * y ∈ U from hy.1)
        simpa [mul_assoc] using this
      exact ⟨a⁻¹ * y, ⟨hm, hΓ _ hm hu⟩, by simp⟩
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact Set.finite_empty
  refine (t.finite_toSet.biUnion fun x _ => key x).subset fun y hy => ?_
  obtain ⟨x, hx, hy'⟩ := Set.mem_iUnion₂.1 (ht hy.1)
  exact Set.mem_iUnion₂.2 ⟨x, hx, hy', hy.2⟩
end abs
end UnitaryTraceFormula.UnitaryOrbitalIntegral
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
section loc
variable {E : Type} [Field E] [NumberField E] {N a b : ℕ} {w : Pl E}
abbrev Kw (w : Pl E) (N : ℕ) : Subgroup (GLv (Fin N) w) := SymplecticTransfer.IntegralGLSubgroup w (Fin N)
def PrincipalCongruenceSubgroup₆ (w : Pl E) (N m : ℕ) : Subgroup (GLv (Fin N) w) :=
  Subgroup.closure {g | g ∈ Kw w N ∧ ∀ i j, ‖(g.val - 1) i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m}
def one (w : Pl E) (N : ℕ) (g : GLv (Fin N) w) : ℂ := if g ∈ Kw w N then 1 else 0
def IsCompactConjugationInvariant (f : GLv (Fin N) w → ℂ) : Prop := IsLocallyConstantCompactSupport₂ f ∧ ∀ k ∈ Kw w N, ∀ x, f (k * x * k⁻¹) = f x
def SupportedOnRegularSemisimple (f : GLv (Fin N) w → ℂ) : Prop := ∀ x, f x ≠ 0 → x.val.charpoly.Separable
def cjK (w : Pl E) (N : ℕ) : Setoid (GLv (Fin N) w) where
  r x y := ∃ k ∈ Kw w N, y = k * x * k⁻¹
  iseqv := ⟨fun x => ⟨1, one_mem _, by simp⟩, fun ⟨k, hk, h⟩ => ⟨k⁻¹, inv_mem hk, by rw [h]; group⟩,
    fun ⟨k, hk, h⟩ ⟨k', hk', h'⟩ => ⟨k' * k, mul_mem hk' hk, by rw [h', h]; group⟩⟩
def T0s (γ : GLv (Fin N) w) : Subgroup (GLv (Fin N) w) :=
  Subgroup.closure {t | Commute t γ ∧ (∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1) ∧ ‖t.val.det‖ = 1}
def SplitOrbitalIntegral (P : (Fv E w)[X]) (f : GLv (Fin N) w → ℂ) : ℂ :=
  ∑ᶠ c ∈ {c : Quotient (cjK w N) | c.out.val.charpoly = P}, ((Kw w N).relIndex (T0s c.out) : ℂ) * f c.out
def blk (x : GLv (Fin a) w) (y : GLv (Fin b) w) (n : Fin a → Fin b → Fv E w) : GLv (Fin (a + b)) w :=
  Classical.epsilon fun g => g.val = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.val (Matrix.of n) 0 y.val)
def flat (f : GLv (Fin (a + b)) w → ℂ) (x : GLv (Fin a) w) (y : GLv (Fin b) w) : ℂ :=
  letI : MeasurableSpace (Fin a → Fin b → Fv E w) := borel _
  ∫ n, f (blk x y n) ∂SymplecticTransfer.normalizedAddHaar _ {n | ‖n‖ ≤ 1}
def leviTransfer (μ : AutomorphicRepresentationsGL.Hecke E) (f : GLv (Fin (a + b)) w → ℂ) (x : GLv (Fin a) w) (y : GLv (Fin b) w) : ℂ :=
  ((μ.loc w (Matrix.GeneralLinearGroup.det x ^ b * Matrix.GeneralLinearGroup.det y ^ a))⁻¹ : ℂˣ) *
    ((‖x.val.det‖ ^ (-(b : ℝ) / 2) * ‖y.val.det‖ ^ (-(a : ℝ) / 2) : ℝ) : ℂ) * flat f x y
def hL (t : GLv (Fin N) w) (f : GLv (Fin N) w → ℂ) (x : GLv (Fin N) w) : ℂ := ∑ᶠ c ∈ UnitaryTraceComparison.dc (Kw w N) t⁻¹, f (x * c.out)
def trK (ρ : Rp (GLv (Fin N) w)) (f : GLv (Fin N) w → ℂ) : ℂ := trR (SymplecticTransfer.normalizedHaar _ (Kw w N)) ρ f
end loc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N a b : ℕ}
def InertCompletion (w : Pl E) (h : cP w = w) : Type := Fv E w
instance (w : Pl E) (h : cP w = w) : NormedField (InertCompletion w h) := inferInstanceAs (NormedField (Fv E w))
instance (w : Pl E) (h : cP w = w) : StarRing (InertCompletion w h) where
  star := UnitaryLift.cL h
  star_involutive x := DefiniteUnitaryGroup.localConj_localConj₂ _ h h x
  star_mul x y := (map_mul (UnitaryLift.cL h) x y).trans (mul_comm (G := Fv E w) _ _)
  star_add := map_add (UnitaryLift.cL h)
def toInertCompletion (w : Pl E) (h : cP w = w) : E →+* InertCompletion w h := algebraMap E (Fv E w)
variable (E N) in
structure ProductTestFunction₅ where
  f : ∀ w : Pl E, GLv (Fin N) w → ℂ
  cj : ∀ w, IsCompactConjugationInvariant (f w)
  ae : ∀ᶠ w in cofinite, f w = one w N
variable (W : UnitaryTraceComparison.Half E)
def fG (τ : ProductTestFunction₅ E N) (g : SimpleTraceFormula.GF E N) : ℂ :=
  if ∀ w, cP w = w → cp w g ∈ Kw w N then ∏ᶠ w ∈ W.W, τ.f w (cp w g) else 0
def fH (τ : ProductTestFunction₅ E N) (x : SimpleTraceFormula.GF E N) : ℂ :=
  if ∀ w ∉ W.W, cp w x ∈ Kw w N then ∏ᶠ w ∈ W.W, τ.f w (cp w (twistedNorm₂ x)) else 0
def EverywhereIntegralSet (E : Type) [Field E] [NumberField E] (N : ℕ) : Set (SimpleTraceFormula.GF E N) := {x | ∀ w, cp w x ∈ Kw w N}
def IsUnitCircleSeparable (N : ℕ) (P : E[X]) : Prop := P.Monic ∧ P.natDegree = N ∧ P.Separable ∧
  ∀ (φ : E →+* ℂ) (z : ℂ), (P.map φ).IsRoot z → ‖z‖ = 1
def gA (γ : GL (Fin N) E) : SimpleTraceFormula.GF E N := Matrix.GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ
def AdelicNormOneTorus (γ : GL (Fin N) E) : Subgroup (SimpleTraceFormula.GF E N) := Subgroup.closure {t | ∃ q : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)[X],
  t.val = aeval (gA γ).val q ∧ aeval (gA γ⁻¹).val (q.map (starRingEnd _)) * t.val = 1}
def AdelicNormOneTorusCompact (γ : GL (Fin N) E) : Subgroup (SimpleTraceFormula.GF E N) :=
  Subgroup.closure {t | t ∈ AdelicNormOneTorus γ ∧ ∀ w n, ‖(cp w t).val.charpoly.coeff n‖ ≤ 1}
def Tq (γ : GL (Fin N) E) : Subgroup (SimpleTraceFormula.GF E N) :=
  AdelicNormOneTorus γ ⊓ (Matrix.GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).range
def mG (γ : GL (Fin N) E) : ℂ := ((Tq γ ⊔ AdelicNormOneTorusCompact γ).relIndex (AdelicNormOneTorus γ) : ℂ) / Nat.card (Tq γ ⊓ AdelicNormOneTorusCompact γ : Subgroup _)
def mP (N : ℕ) (P : E[X]) : ℂ := mG (Classical.epsilon fun γ : GL (Fin N) E => γ.val.charpoly = P)
def alt (l : Fin N → ℤ) (y : Fin N → ℂ) : ℂ := (Matrix.of fun i j : Fin N => y j ^ (l i + ((N : ℤ) - 1 - i))).det
def schurAtRoots (l : Fin N → ℤ) (P : ℂ[X]) : ℂ :=
  let y := Classical.epsilon fun y : Fin N → ℂ => ∏ j, (X - C (y j)) = P
  alt l y / alt 0 y
abbrev Wt (E : Type) [Field E] (N : ℕ) : Type := AutomorphicRepresentationsGL.CP E → Fin N → ℤ
def chi (l : Wt E N) (P : E[X]) : ℂ := ∏ i, schurAtRoots (l i) (P.map (AutomorphicRepresentationsGL.coE i))
def cf (l : Wt E N) (P : E[X]) : ℂ :=
  (2 : ℂ)⁻¹ ^ (UniqueFactorizationMonoid.normalizedFactors P).card * chi l P * mP N P
def StableOrbitalProduct (N : ℕ) (P : E[X]) : ℂ := ∏ᶠ (w : Pl E) (h : cP w = w), (SO N (P.map (toInertCompletion w h)) : ℂ)
def KappaOrbitalProduct (N : ℕ) (A B : E[X]) : ℂ := ∏ᶠ (w : Pl E) (h : cP w = w), (KappaOrbitalIntegral N (A.map (toInertCompletion w h)) (B.map (toInertCompletion w h)) : ℂ)
abbrev Pw (w : Pl E) (P : E[X]) : (Fv E w)[X] := P.map (algebraMap E _)
def St (l : Wt E N) (τ : ProductTestFunction₅ E N) : ℂ := ∑ᶠ P ∈ {P | IsUnitCircleSeparable N P}, cf l P * StableOrbitalProduct N P * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w P) (τ.f w)
def EndoscopicKappaSum (a : ℕ) (l : Wt E N) (τ : ProductTestFunction₅ E N) : ℂ := ∑ᶠ p ∈ {p : E[X] × E[X] | IsUnitCircleSeparable a p.1 ∧ p.2.Monic ∧ IsUnitCircleSeparable N (p.1 * p.2)},
  cf l (p.1 * p.2) * KappaOrbitalProduct N p.1 p.2 * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w (p.1 * p.2)) (τ.f w)
def StableBoxProduct (μ : AutomorphicRepresentationsGL.Hecke E) (l : Wt E a) (l' : Wt E b) (τ : ProductTestFunction₅ E (a + b)) : ℂ :=
  ∑ᶠ p ∈ {p : E[X] × E[X] | IsUnitCircleSeparable a p.1 ∧ IsUnitCircleSeparable b p.2}, cf l p.1 * StableOrbitalProduct a p.1 * (cf l' p.2 * StableOrbitalProduct b p.2) *
    ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w p.1) fun x => SplitOrbitalIntegral (Pw w p.2) fun y => leviTransfer μ (τ.f w) x y
def cS (N a p : ℕ) : ℤ := ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin N)),
  (-1) ^ (Finset.univ.filter fun j : Fin N => (j : ℕ) < a ∧ j ∉ S).card
def sub (l : Fin N → ℤ) (S : Finset (Fin N)) (a : ℕ) (i : Fin a) : ℤ := if h : S.card = a then
  l (S.orderEmbOfFin h i) + ((N : ℤ) - 1 - (S.orderEmbOfFin h i : ℕ)) - ((a : ℤ) - 1 - i) else 0
def sgS (S : Finset (Fin N)) : ℤ := (-1) ^ (∑ j ∈ S, (j : ℕ) + S.card * (S.card - 1) / 2)
structure IsSplittingCharacter (μ : AutomorphicRepresentationsGL.Hecke E) : Prop where
  unit : ∀ x, ‖(μ.χ x : ℂ)‖ = 1
  spl : ∀ w (h : cP w ≠ w) (x : (Fv E w)ˣ), μ.loc (cP w) (Units.map (UnitaryLift.cL (rfl : cP w = cP w)).toMonoidHom x) = (μ.loc w x)⁻¹
  inert : ∀ w, cP w = w → ∀ (x : (Fv E w)ˣ) (m : ℤ), ‖x.val‖ = SymplecticTransfer.qv w ^ m → (μ.loc w x : ℂ) = (-1) ^ m
  inf : ∀ (i : AutomorphicRepresentationsGL.CP E) (z : ℂˣ), (μ.χ ((1, Pi.mulSingle i z), 1) : ℂ) = ‖z.val‖ / z.val
def centralSignProduct (μ : AutomorphicRepresentationsGL.Hecke E) (a b : ℕ) : ℂ := ∏ᶠ w ∈ W.W, (μ.loc w ((-1) ^ (a * b)) : ℂ)
def wt {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 N}
    (l : AlgebraicWeight₂ A) : Wt E N := fun i => l.a (AutomorphicRepresentationsGL.coE i)
def Emb {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 N) :
    Prop := ∀ i, A.φ i = (InfinitePlace.mk (A.φ i)).embedding
def Big (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) : Prop :=
  UnitaryLift.Unr E ∧ ∀ w : Pl E, cP w = w → (N : ℝ) ^ 2 ≤ SymplecticTransfer.qv w
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
def WeylCharacterFormulaGeneralLinear : Prop := ∀ (N d : ℕ) (l : Fin N → ℤ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ), DefiniteUnitaryGroup.IsHighestWeightRep l ξ → ∀ (g : GL (Fin N) ℂ)
  (y : Fin N → ℂ), g.val = Matrix.diagonal y → (ξ g).trace * alt 0 y = alt l y
def LaplaceExpansion : Prop := ∀ (a b : ℕ) (l : Fin (a + b) → ℤ) (A B : ℂ[X]), A.Monic → B.Monic → A.natDegree = a → B.natDegree = b →
  (A * B).Separable → (A * B).coeff 0 ≠ 0 → schurAtRoots l (A * B) * A.resultant B a b =
    ∑ S ∈ Finset.powersetCard a Finset.univ, (sgS S : ℂ) * schurAtRoots (sub l S a) A * schurAtRoots (sub l Sᶜ b) B
def ForallCMFields (P : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], P E
def InertPlaceStructure : Prop := ForallCMFields fun E _ _ _ => UnitaryLift.Unr E → ∀ (w : Pl E) (h : cP w = w), ∃ (q : ℕ) (ϖ : InertCompletion w h), IsUnramifiedQuadratic₂ (InertCompletion w h) q ϖ ∧
  (q : ℝ) ^ 2 = SymplecticTransfer.qv w ∧ ‖ϖ‖ = (SymplecticTransfer.qv w)⁻¹ ∧ (∀ N P, IsUnitCircleSeparable N P → SR (P.map (toInertCompletion w h))) ∧
  ∀ (N : ℕ) (g : SimpleTraceFormula.GF E N), (cp w (star g)).val = Matrix.conjTranspose (α := InertCompletion w h) (cp w g).val
def ForallNumberFieldPlaces (P : ∀ (E : Type) [Field E] [NumberField E], Pl E → Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (w : Pl E), P E w
def LocalOrbitalIntegralBasics : Prop := ForallNumberFieldPlaces fun E _ _ w => ∀ N : ℕ,
  (∀ g, g ∈ Kw w N ↔ (∀ i j, ‖g.val i j‖ ≤ 1) ∧ ‖g.val.det‖ = 1) ∧ IsOpen (Kw w N : Set (GLv (Fin N) w)) ∧
  IsCompact (Kw w N : Set (GLv (Fin N) w)) ∧ IsCompactConjugationInvariant (one w N) ∧ PrincipalCongruenceSubgroup₆ w N 0 = Kw w N ∧
  (∀ m, IsOpen (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) ∧ PrincipalCongruenceSubgroup₆ w N (m + 1) ≤ PrincipalCongruenceSubgroup₆ w N m ∧
    (∀ g, g ∈ PrincipalCongruenceSubgroup₆ w N m ↔ g ∈ Kw w N ∧ ∀ i j, ‖(g.val - 1) i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m) ∧
    ∀ k ∈ Kw w N, ∀ g ∈ PrincipalCongruenceSubgroup₆ w N m, k * g * k⁻¹ ∈ PrincipalCongruenceSubgroup₆ w N m) ∧
  (∀ f : GLv (Fin N) w → ℂ, IsLocallyConstantCompactSupport₂ f → ∃ m, BiInv (PrincipalCongruenceSubgroup₆ w N m) f) ∧
  (∀ γ : GLv (Fin N) w, γ.val.charpoly.Separable → (Kw w N).relIndex (T0s γ) ≠ 0 ∧ IsCompact (T0s γ : Set (GLv (Fin N) w)) ∧
    ∀ t, t ∈ T0s γ ↔ Commute t γ ∧ (∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1) ∧ ‖t.val.det‖ = 1) ∧
  (∀ (P : (Fv E w)[X]) (Q : Set (GLv (Fin N) w)), P.Separable → IsCompact Q →
    {c : Quotient (cjK w N) | c.out.val.charpoly = P ∧ ∃ x ∈ Q, ⟦x⟧ = c}.Finite) ∧
  ∀ P : (Fv E w)[X], P.Monic → P.natDegree = N → (∀ n, ‖P.coeff n‖ ≤ 1) → ‖P.coeff 0‖ = 1 →
    ‖P.resultant P.derivative N (N - 1)‖ = 1 → ∃ c : Quotient (cjK w N), c.out ∈ Kw w N ∧ c.out.val.charpoly = P ∧
      (Kw w N).relIndex (T0s c.out) = 1 ∧ ∀ x ∈ Kw w N, x.val.charpoly = P → ⟦x⟧ = c
def TestFunctionTransfer : Prop := LocalOrbitalIntegralBasics → ForallNumberFieldPlaces fun E _ _ w => ∀ (a b : ℕ) (μ : AutomorphicRepresentationsGL.Hecke E),
  (∀ f : GLv (Fin (a + b)) w → ℂ, IsCompactConjugationInvariant f → ∃ (n : ℕ) (g : Fin n → GLv (Fin a) w → ℂ) (h : Fin n → GLv (Fin b) w → ℂ),
    (∀ j, IsCompactConjugationInvariant (g j) ∧ IsCompactConjugationInvariant (h j) ∧ (∃ y, g j = fun x => leviTransfer μ f x y) ∧ (SupportedOnRegularSemisimple f → SupportedOnRegularSemisimple (g j) ∧ SupportedOnRegularSemisimple (h j))) ∧
    (∀ x y, leviTransfer μ f x y = ∑ j, g j x * h j y) ∧
    (SupportedOnRegularSemisimple f → ∀ x y, leviTransfer μ f x y ≠ 0 → (x.val.charpoly * y.val.charpoly).Separable)) ∧
  (∃ m₀, ∀ m ≥ m₀, ∀ f : GLv (Fin (a + b)) w → ℂ, IsCompactConjugationInvariant f → BiInv (PrincipalCongruenceSubgroup₆ w _ m) f →
    (∀ y, BiInv (PrincipalCongruenceSubgroup₆ w a m) fun x => leviTransfer μ f x y) ∧ ∀ x, BiInv (PrincipalCongruenceSubgroup₆ w b m) fun y => leviTransfer μ f x y) ∧
  (∀ f f' : GLv (Fin (a + b)) w → ℂ, IsLocallyConstantCompactSupport₂ f → IsLocallyConstantCompactSupport₂ f' → ∀ c : ℂ, leviTransfer μ (c • f + f') = c • leviTransfer μ f + leviTransfer μ f') ∧
  (0 < a → 0 < b → ∀ f : GLv (Fin (a + b)) w → ℂ, IsLocallyConstantCompactSupport₂ f → CuspLoc f → leviTransfer μ f = 0) ∧
  ((∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) → (∀ x y, leviTransfer μ (one w (a + b)) x y = one w a x * one w b y) ∧
    ∀ f : GLv (Fin (a + b)) w → ℂ, IsLocallyConstantCompactSupport₂ f → BiInv (Kw w _) f →
      (∀ y, BiInv (Kw w a) fun x => leviTransfer μ f x y) ∧ ∀ x, BiInv (Kw w b) fun y => leviTransfer μ f x y) ∧
  ∀ᶠ u in cofinite, ∀ x : (Fv E u)ˣ, ‖x.val‖ = 1 → μ.loc u x = 1
def ParabolicDescent₂ : Prop := LocalOrbitalIntegralBasics → ForallNumberFieldPlaces fun E _ _ w => ∀ (a b : ℕ) (A B : (Fv E w)[X]) (f : GLv (Fin (a + b)) w → ℂ), A.Monic →
  B.Monic → A.natDegree = a → B.natDegree = b → (A * B).Separable → (A * B).coeff 0 ≠ 0 → IsCompactConjugationInvariant f →
  SplitOrbitalIntegral (A * B) f = ((‖A.resultant B a b‖⁻¹ : ℝ) : ℂ) * SplitOrbitalIntegral A fun x => SplitOrbitalIntegral B fun y => flat f x y
def SplittingCharacterExists₂ : Prop := ForallCMFields fun E _ _ _ => UnitaryLift.Unr E → ∃ μ : AutomorphicRepresentationsGL.Hecke E, IsSplittingCharacter μ
def VolumeMultiplicative : Prop := ForallCMFields fun E _ _ _ => (∀ (N : ℕ) (γ : GL (Fin N) E), IsUnitCircleSeparable N γ.val.charpoly → mG γ = mP N γ.val.charpoly ∧
    (Tq γ ⊔ AdelicNormOneTorusCompact γ).relIndex (AdelicNormOneTorus γ) ≠ 0 ∧ Finite (Tq γ ⊓ AdelicNormOneTorusCompact γ : Subgroup _)) ∧
  ∀ (a b : ℕ) (A B : E[X]), IsUnitCircleSeparable a A → IsUnitCircleSeparable b B → IsUnitCircleSeparable (a + b) (A * B) → mP (a + b) (A * B) = mP a A * mP b B
section adelic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
variable (E N) in
abbrev FiniteAdelicUnitaryGroup₂ : Subgroup (SimpleTraceFormula.GF E N) := UnitarySubgroupOfUnits (Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
variable (E N) in
def cjA : Setoid (FiniteAdelicUnitaryGroup₂ E N) where
  r x y := ∃ k : FiniteAdelicUnitaryGroup₂ E N, k.1 ∈ Subgroup.closure (EverywhereIntegralSet E N) ∧ y = k * x * k⁻¹
  iseqv := ⟨fun x => ⟨1, one_mem _, by simp⟩, fun ⟨k, hk, h⟩ => ⟨k⁻¹, inv_mem hk, by rw [h]; group⟩,
    fun ⟨k, hk, h⟩ ⟨k', hk', h'⟩ => ⟨k' * k, mul_mem hk' hk, by rw [h', h]; group⟩⟩
def T0A (γ : FiniteAdelicUnitaryGroup₂ E N) : Subgroup (SimpleTraceFormula.GF E N) :=
  Subgroup.closure {t | t ∈ FiniteAdelicUnitaryGroup₂ E N ∧ Commute t γ.1 ∧ ∀ w n, ‖(cp w t).val.charpoly.coeff n‖ ≤ 1}
def adelicTorusIndex (γ : FiniteAdelicUnitaryGroup₂ E N) : ℕ := (Subgroup.closure (EverywhereIntegralSet E N)).relIndex (T0A γ)
def adelicKappa (A : E[X]) (γ : FiniteAdelicUnitaryGroup₂ E N) : ℂ :=
  ∏ᶠ (w : Pl E) (h : cP w = w), (kap (K := InertCompletion w h) (A.map (toInertCompletion w h)) (cp w γ.1) : ℂ)
def HasRationalCharpoly (P : E[X]) (γ : FiniteAdelicUnitaryGroup₂ E N) : Prop := γ.1.val.charpoly = P.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
def WeightedCompactClassCount (W : UnitaryTraceComparison.Half E) (O : Set (FiniteAdelicUnitaryGroup₂ E N)) (κ : FiniteAdelicUnitaryGroup₂ E N → ℂ) (τ : ProductTestFunction₅ E N) : ℂ :=
  ∑ᶠ c ∈ {c : Quotient (cjA E N) | c.out ∈ O}, κ c.out * adelicTorusIndex c.out * fG W τ c.out.1
def RH (δ : SimpleTraceFormula.GF E N) (γ : FiniteAdelicUnitaryGroup₂ E N) : Prop := ∃ x d, star x * δ * x = d ∧ twistedNorm₂ d = γ.1 ∧ Commute d γ.1 ∧
  ∀ w, cP w = w → ‖(cp w d).val.det‖ = 1 ∧ ∃ p : (Fv E w)[X], (∀ n, ‖p.coeff n‖ ≤ 1) ∧ (cp w d).val = aeval (cp w γ.1).val p
end adelic
def OrbitalIntegralCountingForm : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ]
  (Γ T T₀ U : Subgroup G) (F : G → ℂ), IsOpen (U : Set G) → IsCompact (U : Set G) → Γ ≤ T → T₀ ≤ T →
  (∀ s ∈ T, ∀ t ∈ T, s * t = t * s) → (∀ Q : Set G, IsCompact Q → (Q ∩ Γ).Finite) → (Γ ⊔ T₀).relIndex T ≠ 0 →
  Finite (Γ ⊓ T₀ : Subgroup G) → (∀ t ∈ T, ∀ x, F (t * x) = F x) → (∀ u ∈ U, ∀ x, F (x * u) = F x) →
  (∀ x, F x ≠ 0 → (∀ t ∈ T, x⁻¹ * t * x ∈ U → t ∈ T₀) ∧ (U.map (MulAut.conj x).toMonoidHom).relIndex T₀ ≠ 0) →
  {d : DoubleCoset.Quotient (T : Set G) U | F d.out ≠ 0}.Finite →
  discreteQuotientIntegral Γ μ F = μ.real U * (((Γ ⊔ T₀).relIndex T : ℂ) / Nat.card (Γ ⊓ T₀ : Subgroup G)) *
    ∑ᶠ d : DoubleCoset.Quotient (T : Set G) U, ((U.map (MulAut.conj d.out).toMonoidHom).relIndex T₀ : ℂ) * F d.out
def LocalInputs₃ : Prop := UnitOrbitalIntegralBasics ∧ InertPlaceStructure ∧ LocalOrbitalIntegralBasics ∧ SimpleTraceFormula.AdelicGroupProperties ∧ Soft ∧ EllipticOrbitProperness
def OrbitalEulerProduct₂ : Prop := LocalInputs₃ → ForallCMFields fun E _ _ _ => UnitaryLift.Unr E → ∀ (N : ℕ) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (a : ℕ) (A B : E[X]),
  IsUnitCircleSeparable a A → B.Monic → IsUnitCircleSeparable N (A * B) → {c : Quotient (cjA E N) | HasRationalCharpoly (A * B) c.out ∧ fG W τ c.out.1 ≠ 0}.Finite ∧
  WeightedCompactClassCount W {γ | HasRationalCharpoly (A * B) γ} (adelicKappa A) τ = KappaOrbitalProduct N A B * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w (A * B)) (τ.f w) ∧
  (∀ᶠ w in cofinite, SplitOrbitalIntegral (Pw w (A * B)) (τ.f w) = 1 ∧ ∀ h : cP w = w, KappaOrbitalIntegral N (A.map (toInertCompletion w h)) (B.map (toInertCompletion w h)) = 1) ∧
  (∀ w h, KappaOrbitalIntegral N (1 : (InertCompletion w h)[X]) ((A * B).map (toInertCompletion w h)) = SO N ((A * B).map (toInertCompletion w h)) ∧
    KappaOrbitalIntegral N ((A * B).map (toInertCompletion w h)) 1 = SO N ((A * B).map (toInertCompletion w h))) ∧
  {P : E[X] | IsUnitCircleSeparable N P ∧ ∃ γ : FiniteAdelicUnitaryGroup₂ E N, HasRationalCharpoly P γ ∧ fG W τ γ.1 ≠ 0}.Finite
def UnitaryOrbitalFormula : Prop := LocalInputs₃ → OrbitalIntegralCountingForm → VolumeMultiplicative → OrbitalEulerProduct₂ → ForallUnitaryMatrixModels fun E _ _ _ N 𝔅 _ _ _ _ _ A q => UnitaryLift.Unr E →
  ∀ (μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)), μ.IsHaarMeasure → μ.IsMulRightInvariant → ∀ (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (γ : UnitarySubgroupOfUnits 𝔅), RE A γ.1 →
  IsUnitCircleSeparable N (minpoly E γ.1.val) ∧ (∃ γ' : FiniteAdelicUnitaryGroup₂ E N, γ'.1 = q.e (rat γ.1) ∧ HasRationalCharpoly (minpoly E γ.1.val) γ') ∧
  discreteQuotientIntegral ((Subgroup.centralizer {γ}).map rationalUnitaryInclusion) μ (fun g => fG W τ (q.e (g⁻¹ * rationalUnitaryInclusion γ * g).1)) =
    μ.real {g | q.e g.1 ∈ EverywhereIntegralSet E N} * mP N (minpoly E γ.1.val) *
      WeightedCompactClassCount W {γ' | ∃ g ∈ FiniteAdelicUnitaryGroup₂ E N, γ'.1 = g⁻¹ * q.e (rat γ.1) * g} 1 τ
def RationalClassesInAdelicClass : Prop := LocalInputs₃ → LandherrMatrixAlgebra → ForallUnitaryMatrixModels fun E _ _ _ N 𝔅 _ _ _ _ _ A q => UnitaryLift.Unr E → ∀ (P : E[X]) (γ' : FiniteAdelicUnitaryGroup₂ E N), IsUnitCircleSeparable N P →
  HasRationalCharpoly P γ' → let C := {c : ConjClasses (UnitarySubgroupOfUnits 𝔅) | RE A c.out.1 ∧ ∃ g ∈ FiniteAdelicUnitaryGroup₂ E N, γ'.1 = g⁻¹ * q.e (rat c.out.1) * g}
  C.Finite ∧ (C.ncard : ℂ) = (2 : ℂ)⁻¹ ^ (UniqueFactorizationMonoid.normalizedFactors P).card *
    ∑ᶠ p ∈ {p : E[X] × E[X] | p.1.Monic ∧ p.2.Monic ∧ p.1 * p.2 = P}, (∏ i, (cS N p.1.natDegree (A.p i) : ℂ)) * adelicKappa p.1 γ'
def TwistedOrbitalFormula : Prop := LocalInputs₃ → OrbitalIntegralCountingForm → VolumeMultiplicative → OrbitalEulerProduct₂ → ForallCMFields fun E _ _ _ => ∀ n, Big E (n + 1) →
  ∀ (μ : Measure (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))), μ.IsHaarMeasure → μ.IsMulRightInvariant →
  ∀ (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E (n + 1)) (δ : (StandardMatrixAlgebra E (n + 1))ˣ), RE (A0 E n) (twistedNorm₂ δ) →
  IsUnitCircleSeparable (n + 1) (minpoly E (twistedNorm₂ δ).val) ∧ (∀ γ', RH (gA δ) γ' → HasRationalCharpoly (minpoly E (twistedNorm₂ δ).val) γ') ∧
  discreteQuotientIntegral ((twC δ).map rat) μ (fun x => fH W τ (e0 E _ (star x * rat δ * x))) =
    μ.real {x | e0 E _ x ∈ EverywhereIntegralSet E (n + 1)} * mP (n + 1) (minpoly E (twistedNorm₂ δ).val) * WeightedCompactClassCount W {γ' | RH (gA δ) γ'} 1 τ
def TwistedClassesInAdelicClass : Prop := LocalInputs₃ → ForallCMFields fun E _ _ _ => ∀ n, Big E (n + 1) → ∀ (P : E[X]) (γ' : FiniteAdelicUnitaryGroup₂ E (n + 1)), IsUnitCircleSeparable (n + 1) P → HasRationalCharpoly P γ' →
  (∀ w, cP w = w → cp w γ'.1 ∈ Kw w (n + 1)) →
  let C := {c : Quotient (twS (StandardMatrixAlgebra E (n + 1))) | RE (A0 E n) (twistedNorm₂ c.out) ∧ RH (gA c.out) γ'}
  C.Finite ∧ (C.ncard : ℂ) = (2 : ℂ)⁻¹ ^ (UniqueFactorizationMonoid.normalizedFactors P).card *
    2 ^ ((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E))
def UnitaryEllipticCount₂ : Prop := ForallUnitaryMatrixModels fun E _ _ _ N 𝔅 _ _ _ _ _ A q => UnitaryLift.Unr E → Emb A → ∀ (l : AlgebraicWeight₂ A) (μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)),
  μ.IsHaarMeasure → μ.IsMulRightInvariant → ∀ (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N), UnitaryEllipticSum A μ l.χ (fun x => fG W τ (q.e x)) =
    μ.real {g | q.e g.1 ∈ EverywhereIntegralSet E N} * ∑ a ∈ Finset.range (N + 1), (∏ i, (cS N a (A.p i) : ℂ)) * EndoscopicKappaSum W a (wt l) τ
def UnitaryCountOfInputs : Prop := LocalInputs₃ → WeylCharacterFormulaGeneralLinear → OrbitalEulerProduct₂ → UnitaryOrbitalFormula → OrbitalIntegralCountingForm → VolumeMultiplicative → RationalClassesInAdelicClass → LandherrMatrixAlgebra → UnitaryEllipticCount₂
def TwistedEllipticCount₂ : Prop := ForallCMFields fun E _ _ _ => ∀ n, Big E (n + 1) → ∀ (l : AlgebraicWeight₂ (A0 E n)) (μ : Measure (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))),
  μ.IsHaarMeasure → μ.IsMulRightInvariant → ∀ (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E (n + 1)),
  TwistedEllipticSum (A0 E n) μ l.χ (fun x => fH W τ (e0 E _ x)) =
    μ.real {x | e0 E _ x ∈ EverywhereIntegralSet E (n + 1)} * 2 ^ ((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E)) * St W (wt l) τ
def TwistedCountReduction : Prop := LocalInputs₃ → WeylCharacterFormulaGeneralLinear → OrbitalEulerProduct₂ → TwistedOrbitalFormula → OrbitalIntegralCountingForm → VolumeMultiplicative → TwistedClassesInAdelicClass → TwistedEllipticCount₂
def Trans : Prop := ForallCMFields fun E _ _ _ => ∀ (W : UnitaryTraceComparison.Half E),
  (∀ N, UnitaryLift.Unr E → ∀ (l : Wt E N) (τ : ProductTestFunction₅ E N), EndoscopicKappaSum W 0 l τ = St W l τ ∧ EndoscopicKappaSum W N l τ = St W l τ) ∧
  ∀ (a b : ℕ) (μ : AutomorphicRepresentationsGL.Hecke E), Big E (a + b) → IsSplittingCharacter μ → 0 < a → 0 < b → ∀ (l : Wt E (a + b)) (τ : ProductTestFunction₅ E (a + b)),
    (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → EndoscopicKappaSum W a l τ = centralSignProduct W μ a b *
      ∑ S ∈ Fintype.piFinset fun _ : AutomorphicRepresentationsGL.CP E => Finset.powersetCard a (Finset.univ : Finset (Fin (a + b))),
        (∏ i, (sgS (S i) : ℂ)) * StableBoxProduct W μ (fun i => sub (l i) (S i) a) (fun i => sub (l i) (S i)ᶜ b) τ
def TransferIdentityOfInputs : Prop := LocalInputs₃ → UnitaryFundamentalLemma → LaplaceExpansion → TestFunctionTransfer → ParabolicDescent₂ → VolumeMultiplicative → OrbitalEulerProduct₂ → Trans
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.UnitaryOrbitalIntegral
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N} (q : HermitianMatrixFrame A)

theorem mem_adelicMaximalCompact_iff₂ {g : SimpleTraceFormula.GF E N} : g ∈ EverywhereIntegralSet E N ↔ g ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N) := AutomorphicRepresentationsGL.Loc.mem_Kf.symm
theorem closure_KA_eq_Kf : Subgroup.closure (EverywhereIntegralSet E N) = AutomorphicRepresentationsGL.Loc.Kf E (Fin N) := by
  have : EverywhereIntegralSet E N = (AutomorphicRepresentationsGL.Loc.Kf E (Fin N) : Set (SimpleTraceFormula.GF E N)) := Set.ext fun _ => mem_adelicMaximalCompact_iff₂
  rw [this, Subgroup.closure_eq]

theorem frame_mem_finiteAdelicUnitaryGroup_iff (x : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅) : q.e x ∈ FiniteAdelicUnitaryGroup₂ E N ↔ x ∈ UnitaryBaseChange.UnitarySubgroupOfUnits (UnitaryBaseChange.FiniteAdelicAlgebra E 𝔅) := by
  show star (q.e x) * q.e x = 1 ↔ star x * x = 1
  rw [← q.e_star, ← map_mul]; exact map_eq_one_iff _ q.e.injective

def phi : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 ≃* FiniteAdelicUnitaryGroup₂ E N where
  toFun g := ⟨q.e g.1, (frame_mem_finiteAdelicUnitaryGroup_iff q _).2 g.2⟩
  invFun y := ⟨q.e.symm y.1, (frame_mem_finiteAdelicUnitaryGroup_iff q _).1 (by simpa using y.2)⟩
  left_inv g := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
theorem phi_val (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : (phi q g).1 = q.e g.1 := rfl

def ConjugatedFrameEmbedding (z : SimpleTraceFormula.GF E N) : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 →* SimpleTraceFormula.GF E N :=
  (MulAut.conj z⁻¹).toMonoidHom.comp ((FiniteAdelicUnitaryGroup₂ E N).subtype.comp (phi q).toMonoidHom)
theorem conjugatedFrameEmbedding_apply (z : SimpleTraceFormula.GF E N) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : ConjugatedFrameEmbedding q z g = z⁻¹ * q.e g.1 * z := by
  simp [ConjugatedFrameEmbedding, phi_val]
theorem Fi_injective (z : SimpleTraceFormula.GF E N) : Function.Injective (ConjugatedFrameEmbedding q z) := fun a b h => by
  rw [conjugatedFrameEmbedding_apply, conjugatedFrameEmbedding_apply] at h
  exact (phi q).injective (Subtype.ext (by simpa [phi_val] using h))

def HasIntegralCharpoly (t : SimpleTraceFormula.GF E N) : Prop := ∀ w n, ‖(cp w t).val.charpoly.coeff n‖ ≤ 1
theorem Ig_conj_iff (z t : SimpleTraceFormula.GF E N) : HasIntegralCharpoly (z⁻¹ * t * z) ↔ HasIntegralCharpoly t := by
  have : ∀ w, (cp w (z⁻¹ * t * z)).val.charpoly = (cp w t).val.charpoly := fun w => by
    have := Matrix.charpoly_units_conj (cp w z)⁻¹ (cp w t).val
    simpa [map_mul, map_inv] using this
  simp only [HasIntegralCharpoly, this]

variable (γ : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅)
def T1 : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := Subgroup.centralizer {rationalUnitaryInclusion (E := E) γ}
def T0' : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := Subgroup.closure {t | t ∈ T1 (E := E) γ ∧ HasIntegralCharpoly (q.e t.1)}
def U1 : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := (AutomorphicRepresentationsGL.Loc.Kf E (Fin N)).comap ((FiniteAdelicUnitaryGroup₂ E N).subtype.comp (phi q).toMonoidHom)
theorem mem_U1 {u : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅} : u ∈ U1 q ↔ q.e u.1 ∈ EverywhereIntegralSet E N := mem_adelicMaximalCompact_iff₂.symm

theorem T0'_le : T0' q γ ≤ T1 (E := E) γ := (Subgroup.closure_le _).2 fun _ h => h.1
theorem commute_conjugatedFrameEmbedding_iff (z : SimpleTraceFormula.GF E N) (a b : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : Commute (ConjugatedFrameEmbedding q z a) (ConjugatedFrameEmbedding q z b) ↔ Commute a b := by
  constructor
  · intro h; exact Fi_injective q z (by simpa [map_mul] using h.eq)
  · exact fun h => h.map _
theorem mem_T1 {t : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅} : t ∈ T1 (E := E) γ ↔ Commute t (rationalUnitaryInclusion γ) := by
  rw [T1, Subgroup.mem_centralizer_singleton_iff]; exact ⟨fun h => h, fun h => h⟩

theorem map_T1 (z : SimpleTraceFormula.GF E N) (t : SimpleTraceFormula.GF E N) : t ∈ (T1 (E := E) γ).map (ConjugatedFrameEmbedding q z) ↔
    t ∈ (ConjugatedFrameEmbedding q z).range ∧ Commute t (ConjugatedFrameEmbedding q z (rationalUnitaryInclusion γ)) := by
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, rfl⟩, (commute_conjugatedFrameEmbedding_iff q z _ _).2 ((mem_T1 γ).1 ha)⟩
  · rintro ⟨⟨a, rfl⟩, h⟩; exact ⟨a, (mem_T1 γ).2 ((commute_conjugatedFrameEmbedding_iff q z _ _).1 h), rfl⟩

theorem map_T0 (z : SimpleTraceFormula.GF E N) : (T0' q γ).map (ConjugatedFrameEmbedding q z) =
    Subgroup.closure {t | (t ∈ (ConjugatedFrameEmbedding q z).range ∧ Commute t (ConjugatedFrameEmbedding q z (rationalUnitaryInclusion γ))) ∧ HasIntegralCharpoly t} := by
  rw [T0', MonoidHom.map_closure]
  congr 1
  ext t
  constructor
  · rintro ⟨a, ⟨ha, hi⟩, rfl⟩
    refine ⟨(map_T1 q γ z _).1 ⟨a, ha, rfl⟩, ?_⟩
    rw [conjugatedFrameEmbedding_apply]; exact (Ig_conj_iff _ _).2 hi
  · rintro ⟨h, hi⟩
    obtain ⟨a, ha, rfl⟩ := (map_T1 q γ z _).2 h
    rw [conjugatedFrameEmbedding_apply] at hi
    exact ⟨a, ⟨ha, (Ig_conj_iff _ _).1 hi⟩, rfl⟩

theorem range_conjugatedFrameEmbedding (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : (ConjugatedFrameEmbedding q (q.e x.1)).range = FiniteAdelicUnitaryGroup₂ E N := by
  ext t
  constructor
  · rintro ⟨a, rfl⟩
    have : ConjugatedFrameEmbedding q (q.e x.1) a = ((phi q (x⁻¹ * a * x)).1) := by
      rw [conjugatedFrameEmbedding_apply, phi_val]; simp [map_mul]
    rw [this]; exact Subtype.coe_prop _
  · intro ht
    refine ⟨x * (phi q).symm ⟨t, ht⟩ * x⁻¹, ?_⟩
    have : q.e ((phi q).symm ⟨t, ht⟩).1 = t := congrArg Subtype.val ((phi q).apply_symm_apply ⟨t, ht⟩)
    rw [conjugatedFrameEmbedding_apply]
    simp [map_mul, this, mul_assoc]

def yx (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : FiniteAdelicUnitaryGroup₂ E N := phi q (x⁻¹ * rationalUnitaryInclusion γ * x)
theorem Fi_ratU_eq_yx (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : ConjugatedFrameEmbedding q (q.e x.1) (rationalUnitaryInclusion γ) = (yx q γ x).1 := by
  rw [conjugatedFrameEmbedding_apply, yx, phi_val]; simp [map_mul]

theorem adelicCompactCentraliser_eq_map_frameEmbedding (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : T0A (yx q γ x) = (T0' q γ).map (ConjugatedFrameEmbedding q (q.e x.1)) := by
  rw [map_T0, range_conjugatedFrameEmbedding, Fi_ratU_eq_yx, T0A]
  congr 1
  ext t
  simp only [HasIntegralCharpoly, Set.mem_setOf_eq, SetLike.mem_coe, and_assoc]

theorem adelicCompactCentraliser_le_unitaryGroup (y : FiniteAdelicUnitaryGroup₂ E N) : T0A y ≤ FiniteAdelicUnitaryGroup₂ E N := (Subgroup.closure_le _).2 fun _ h => h.1

theorem idx_eq (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) :
    ((U1 q).map (MulAut.conj x).toMonoidHom).relIndex (T0' q γ) = adelicTorusIndex (yx q γ x) := by
  rw [adelicTorusIndex, adelicCompactCentraliser_eq_map_frameEmbedding, closure_KA_eq_Kf, ← Subgroup.relIndex_map_map_of_injective _ _ (Fi_injective q (q.e x.1)),
    ← Subgroup.inf_relIndex_right, ← Subgroup.inf_relIndex_right (AutomorphicRepresentationsGL.Loc.Kf E (Fin N))]
  congr 1
  ext t
  simp only [Subgroup.mem_inf]
  refine and_congr_left fun ht => ?_
  obtain ⟨a, -, rfl⟩ := ht
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, e⟩
    have : ConjugatedFrameEmbedding q (q.e x.1) a = q.e u.1 := by
      rw [← e, conjugatedFrameEmbedding_apply]; simp [MulAut.conj_apply, map_mul]; group
    rw [this]; exact mem_adelicMaximalCompact_iff₂.1 ((mem_U1 q).1 hu)
  · intro h
    refine ⟨_, ⟨x⁻¹ * a * x, ?_, rfl⟩, ?_⟩
    · refine (mem_U1 q).2 (mem_adelicMaximalCompact_iff₂.2 ?_)
      rw [conjugatedFrameEmbedding_apply] at h
      simpa [map_mul, mul_assoc] using h
    · congr 1
      simp [MulAut.conj_apply, mul_assoc]

theorem localComponent_conj₃ (w : Pl E) (k y : SimpleTraceFormula.GF E N) : cp w (k * y * k⁻¹) = cp w k * cp w y * (cp w k)⁻¹ := by
  simp [map_mul, map_inv]

theorem productTestFunction_conj_of_mem_maximalCompact (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) {k : SimpleTraceFormula.GF E N} (hk : k ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N)) (y : SimpleTraceFormula.GF E N) :
    fG W τ (k * y * k⁻¹) = fG W τ y := by
  have hk' : ∀ w, cp w k ∈ Kw w N := mem_adelicMaximalCompact_iff₂.2 hk
  have h1 : ∀ w, τ.f w (cp w (k * y * k⁻¹)) = τ.f w (cp w y) := fun w => by
    rw [localComponent_conj₃]; exact (τ.cj w).2 _ (hk' w) _
  have h2 : ∀ w, cp w (k * y * k⁻¹) ∈ Kw w N ↔ cp w y ∈ Kw w N := fun w => by
    rw [localComponent_conj₃]
    constructor
    · intro h
      have := mul_mem (mul_mem (inv_mem (hk' w)) h) (hk' w)
      simpa [mul_assoc] using this
    · intro h
      exact mul_mem (mul_mem (hk' w) h) (inv_mem (hk' w))
  simp only [fG, h1, h2]

theorem adelicCompactCentraliser_conj (k y : FiniteAdelicUnitaryGroup₂ E N) : T0A (k * y * k⁻¹) = (T0A y).map (MulAut.conj k.1).toMonoidHom := by
  rw [T0A, T0A, MonoidHom.map_closure]
  congr 1
  ext t
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨k.1⁻¹ * t * k.1, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact mul_mem (mul_mem (inv_mem k.2) h1) k.2
    · have e : (k * y * k⁻¹).1 = k.1 * y.1 * k.1⁻¹ := by simp
      rw [e] at h2
      have := h2.eq
      show k.1⁻¹ * t * k.1 * y.1 = y.1 * (k.1⁻¹ * t * k.1)
      calc k.1⁻¹ * t * k.1 * y.1 = k.1⁻¹ * (t * (k.1 * y.1 * k.1⁻¹)) * k.1 := by group
        _ = k.1⁻¹ * ((k.1 * y.1 * k.1⁻¹) * t) * k.1 := by rw [this]
        _ = _ := by group
    · exact (Ig_conj_iff _ _).2 h3
    · simp [MulAut.conj_apply, mul_assoc]
  · rintro ⟨a, ⟨h1, h2, h3⟩, rfl⟩
    have e : (k * y * k⁻¹).1 = k.1 * y.1 * k.1⁻¹ := by simp
    refine ⟨?_, ?_, ?_⟩
    · exact mul_mem (mul_mem k.2 h1) (inv_mem k.2)
    · rw [e]
      have := h2.eq
      show k.1 * a * k.1⁻¹ * (k.1 * y.1 * k.1⁻¹) = k.1 * y.1 * k.1⁻¹ * (k.1 * a * k.1⁻¹)
      calc k.1 * a * k.1⁻¹ * (k.1 * y.1 * k.1⁻¹) = k.1 * (a * y.1) * k.1⁻¹ := by group
        _ = k.1 * (y.1 * a) * k.1⁻¹ := by rw [this]
        _ = _ := by group
    · have := (Ig_conj_iff k.1⁻¹ a).2 h3
      rw [inv_inv] at this
      exact this

theorem adelicCentraliserIndex_conj {k : FiniteAdelicUnitaryGroup₂ E N} (hk : k.1 ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N)) (y : FiniteAdelicUnitaryGroup₂ E N) : adelicTorusIndex (k * y * k⁻¹) = adelicTorusIndex y := by
  rw [adelicTorusIndex, adelicTorusIndex, adelicCompactCentraliser_conj, closure_KA_eq_Kf]
  have : AutomorphicRepresentationsGL.Loc.Kf E (Fin N) = (AutomorphicRepresentationsGL.Loc.Kf E (Fin N)).map (MulAut.conj k.1).toMonoidHom := by
    ext t
    constructor
    · intro h
      exact ⟨k.1⁻¹ * t * k.1, mul_mem (mul_mem (inv_mem hk) h) hk, by simp [MulAut.conj_apply, mul_assoc]⟩
    · rintro ⟨a, ha, rfl⟩
      exact mul_mem (mul_mem hk ha) (inv_mem hk)
  conv_lhs => rw [this]
  exact Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj k.1).injective

theorem U1_open (S : SoftAt A) : IsOpen (U1 q : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) := by
  have : (U1 q : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) = (fun g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => q.e g.1) ⁻¹' (AutomorphicRepresentationsGL.Loc.Kf E (Fin N) : Set _) := rfl
  rw [this]
  exact LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.preimage (q.e.continuous.comp continuous_subtype_val)

theorem U1_cpt (S : SoftAt A) : IsCompact (U1 q : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) := by
  haveI := S.2.2.1
  have hs : Continuous (star : FiniteAdelicAlgebra E 𝔅 → FiniteAdelicAlgebra E 𝔅) := S.2.1
  have hsH : Continuous (star : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅) :=
    Units.continuous_iff.2 ⟨hs.comp Units.continuous_val, hs.comp Units.continuous_coe_inv⟩
  have hc : IsClosed ((UnitaryBaseChange.UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) : Subgroup (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) : Set (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) :=
    isClosed_eq (hsH.mul continuous_id) continuous_const
  have e1 : IsCompact (q.e ⁻¹' (AutomorphicRepresentationsGL.Loc.Kf E (Fin N) : Set (SimpleTraceFormula.GF E N))) :=
    q.e.toHomeomorph.isCompact_preimage.2 AutomorphicRepresentationsGL.Loc.Kf_compact
  exact hc.isClosedEmbedding_subtypeVal.isCompact_preimage e1
end UnitaryTraceFormula.UnitaryOrbitalIntegral
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.UnitaryOrbitalIntegral
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem ev_am (w : Pl E) (a : E) : AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a) = algebraMap E (Fv E w) a := rfl

theorem ae_le (a : E) : ∀ᶠ w : Pl E in cofinite, ‖algebraMap E (Fv E w) a‖ ≤ 1 :=
  AutomorphicRepresentationsGL.Loc.ev_int (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a)

theorem ae_eq {a : E} (ha : a ≠ 0) : ∀ᶠ w : Pl E in cofinite, ‖algebraMap E (Fv E w) a‖ = 1 := by
  filter_upwards [ae_le a, ae_le a⁻¹] with w h1 h2
  rw [map_inv₀, norm_inv] at h2
  have hp : 0 < ‖algebraMap E (Fv E w) a‖ := norm_pos_iff.2 (by simpa using ha)
  exact le_antisymm h1 (by rwa [inv_le_one₀ hp] at h2)

theorem ae_good {P : E[X]} (hN : 0 < N) (hP : IsUnitCircleSeparable N P) : ∀ᶠ w : Pl E in cofinite,
    (∀ n, ‖(Pw w P).coeff n‖ ≤ 1) ∧ ‖(Pw w P).coeff 0‖ = 1 ∧
      ‖(Pw w P).resultant (Pw w P).derivative N (N - 1)‖ = 1 := by
  obtain ⟨hm, hd, hs, hr⟩ := hP
  have c0 : P.coeff 0 ≠ 0 := fun h => by
    obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
    have := hr φ 0 (by simp [IsRoot, Polynomial.eval_map, ← Polynomial.coeff_zero_eq_eval_zero, h, eval₂_at_zero])
    simp at this
  have r0 : P.resultant P.derivative N (N - 1) ≠ 0 := by
    have := Polynomial.resultant_ne_zero P P.derivative hs
    rwa [Polynomial.natDegree_derivative, hd] at this
  have h1 : ∀ᶠ w : Pl E in cofinite, ∀ n ∈ Finset.range (N + 1), ‖(Pw w P).coeff n‖ ≤ 1 :=
    (Filter.eventually_all_finset _).2 fun n _ => by simpa [Pw, coeff_map] using ae_le (P.coeff n)
  filter_upwards [h1, ae_eq c0, ae_eq r0] with w a b c
  refine ⟨fun n => ?_, by simpa [Pw, coeff_map] using b, ?_⟩
  · by_cases hn : n ∈ Finset.range (N + 1)
    · exact a n hn
    · have : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by simp at hn; omega)
      simp [Pw, coeff_map, this]
  · rw [Pw, Polynomial.derivative_map, Polynomial.resultant_map_map]; exact c

theorem det_le {t : SimpleTraceFormula.GF E N} (ht : HasIntegralCharpoly t) (w : Pl E) : ‖(cp w t).val.det‖ ≤ 1 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, norm_mul]
  have : ‖((-1 : Fv E w) ^ Fintype.card (Fin N))‖ = 1 := by simp
  rw [this, one_mul]; exact ht w 0

theorem star_le {a : AutomorphicRepresentationsGL.FiniteAdeles₄ E} {w : Pl E} (h : ‖AutomorphicRepresentationsGL.ev (cP w) a‖ ≤ 1) : ‖AutomorphicRepresentationsGL.ev w (star a)‖ ≤ 1 := by
  have e := (UnitaryLift.cA E).val a (cP w)
  rw [show AutomorphyLiftingStatement.conjPlace E (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w] at e
  have h' : Valued.v (a (cP w)) ≤ 1 := Valued.toNormedField.norm_le_one_iff.1 h
  refine Valued.toNormedField.norm_le_one_iff.2 ?_
  show Valued.v ((UnitaryLift.cA E).c a w) ≤ 1
  rw [e]; exact h'

theorem unit_det {t : SimpleTraceFormula.GF E N} (hu : t ∈ FiniteAdelicUnitaryGroup₂ E N) (ht : HasIntegralCharpoly t) (w : Pl E) : ‖(cp w t).val.det‖ = 1 := by
  have e : star t.val * t.val = 1 := congrArg Units.val hu
  have d := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one] at d
  have hc : ∀ u : Pl E, (cp u t).val.det = AutomorphicRepresentationsGL.ev u t.val.det := fun u => (RingHom.map_det (AutomorphicRepresentationsGL.ev u) t.val).symm
  have h1 := det_le ht w
  have h2 := star_le (a := t.val.det) (w := w) (by rw [← hc]; exact det_le ht _)
  have h3 := congrArg (fun x => ‖AutomorphicRepresentationsGL.ev w x‖) d
  simp only [map_mul, norm_mul, map_one, norm_one] at h3
  rw [hc] at h1 ⊢
  nlinarith [norm_nonneg (AutomorphicRepresentationsGL.ev w t.val.det), norm_nonneg (AutomorphicRepresentationsGL.ev w (star t.val.det))]

theorem map_cp_T0A_le_T0s (y : FiniteAdelicUnitaryGroup₂ E N) (w : Pl E) : (T0A y).map (cp w) ≤ T0s (cp w y.1) := by
  rw [T0A, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨t, ⟨h1, h2, h3⟩, rfl⟩
  exact Subgroup.subset_closure ⟨h2.map _, h3 w, unit_det h1 h3 w⟩

theorem charpoly_localComponent_of_charpoly_eq_map {P : E[X]} {y : SimpleTraceFormula.GF E N} (hy : y.val.charpoly = P.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) (w : Pl E) :
    (cp w y).val.charpoly = Pw w P := by
  have : (cp w y).val = y.val.map (AutomorphicRepresentationsGL.ev w) := rfl
  rw [this, Matrix.charpoly_map, hy, Polynomial.map_map]
  rfl

theorem compactCentraliser_le_maximalCompact_of_norm_resultant (h : LocalOrbitalIntegralBasics) {P : E[X]} (hP : IsUnitCircleSeparable N P) {y : SimpleTraceFormula.GF E N}
    (hy : y.val.charpoly = P.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) {w : Pl E} (h1 : cp w y ∈ Kw w N)
    (g1 : ∀ n, ‖(Pw w P).coeff n‖ ≤ 1) (g2 : ‖(Pw w P).coeff 0‖ = 1)
    (g3 : ‖(Pw w P).resultant (Pw w P).derivative N (N - 1)‖ = 1) : T0s (cp w y) ≤ Kw w N := by
  have good := (h E w N).2.2.2.2.2.2.2.2.2
  obtain ⟨c, c1, c2, c3, c4⟩ := good (Pw w P) (hP.1.map _) (by rw [Pw, hP.1.natDegree_map, hP.2.1]) g1 g2 g3
  have e := c4 (cp w y) h1 (charpoly_localComponent_of_charpoly_eq_map hy w)
  have r : (cjK w N).r (cp w y) c.out := Quotient.exact (e.trans (Quotient.out_eq c).symm)
  obtain ⟨k, hk, ek⟩ := r
  have hle : T0s c.out ≤ Kw w N := Subgroup.relIndex_eq_one.1 c3
  rw [T0s, Subgroup.closure_le]
  rintro t ⟨t1, t2, t3⟩
  have m : k * t * k⁻¹ ∈ T0s c.out := by
    refine Subgroup.subset_closure ⟨?_, ?_, ?_⟩
    · rw [ek]; exact t1.map (MulAut.conj k).toMonoidHom
    · have : (k * t * k⁻¹).val.charpoly = t.val.charpoly := by
        simpa [Matrix.coe_units_inv] using Matrix.charpoly_units_conj k t.val
      rw [this]; exact t2
    · have : (k * t * k⁻¹).val.det = t.val.det := Matrix.det_units_conj k t.val
      rw [this]; exact t3
  have m' := mul_mem (mul_mem (inv_mem hk) (hle m)) hk
  simpa [mul_assoc] using m'

theorem adelicCentraliserIndex_ne_zero (h : LocalOrbitalIntegralBasics) (hN : 0 < N) {P : E[X]} (hP : IsUnitCircleSeparable N P) (y : FiniteAdelicUnitaryGroup₂ E N) (hy : HasRationalCharpoly P y) : adelicTorusIndex y ≠ 0 := by
  have ev : ∀ᶠ w : Pl E in cofinite, T0s (cp w y.1) ≤ Kw w N := by
    filter_upwards [ae_good hN hP, AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ y.1] with w ⟨g1, g2, g3⟩ hm
    exact compactCentraliser_le_maximalCompact_of_norm_resultant h hP hy hm g1 g2 g3
  have hfin : {w : Pl E | ¬ T0s (cp w y.1) ≤ Kw w N}.Finite := ev
  haveI := hfin.to_subtype
  let f : {w : Pl E | ¬ T0s (cp w y.1) ≤ Kw w N} → Subgroup (SimpleTraceFormula.GF E N) := fun w => (Kw w.1 N).comap (cp w.1)
  have sep : ∀ w : Pl E, (cp w y.1).val.charpoly.Separable := fun w => by
    rw [charpoly_localComponent_of_charpoly_eq_map hy w]; exact hP.2.2.1.map
  have h1 : ∀ w, (f w).relIndex (T0A y) ≠ 0 := fun w => by
    rw [Subgroup.relIndex_comap]
    exact fun e => ((h E w.1 N).2.2.2.2.2.2.2.1 _ (sep w.1)).1
      (Subgroup.relIndex_eq_zero_of_le_right (map_cp_T0A_le_T0s y w.1) e)
  have h2 := Subgroup.relIndex_iInf_ne_zero h1
  rw [adelicTorusIndex, closure_KA_eq_Kf]
  intro e
  rw [← Subgroup.inf_relIndex_right] at e h2
  refine h2 (Subgroup.relIndex_eq_zero_of_le_left ?_ e)
  intro t ht
  refine ⟨AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun w => ?_, ht.2⟩
  by_cases hw : T0s (cp w y.1) ≤ Kw w N
  · exact hw (map_cp_T0A_le_T0s y w ⟨t, ht.2, rfl⟩)
  · exact (Subgroup.mem_iInf.1 ht.1) ⟨w, hw⟩
end UnitaryTraceFormula.UnitaryOrbitalIntegral
end
end
section
open Finset Matrix Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace AlternantLaplaceExpansion
variable {a b N : ℕ}

def V (y : Fin N → ℂ) : ℂ := ∏ i, ∏ j, if i < j then y i - y j else 1

lemma alt0 (y : Fin N → ℂ) : UnitaryTraceFormula.alt 0 y = V y := by
  have h1 : (Matrix.of fun i j : Fin N => y j ^ ((0 : Fin N → ℤ) i + ((N : ℤ) - 1 - i)))
      = ((vandermonde (y ∘ Fin.rev))ᵀ).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    have h : ((0 : Fin N → ℤ) i + ((N : ℤ) - 1 - i)) = ((Fin.rev i : Fin N) : ℕ) := by
      have := i.isLt
      simp only [Fin.val_rev, Pi.zero_apply]
      omega
    simp only [of_apply, submatrix_apply, transpose_apply, vandermonde_apply, Function.comp,
      Fin.revPerm_apply, Fin.rev_rev, h, zpow_natCast]
  rw [UnitaryTraceFormula.alt, h1, det_submatrix_equiv_self, det_transpose, det_vandermonde, V]
  have h2 : ∀ i : Fin N, ∏ j ∈ Ioi i, ((y ∘ Fin.rev) j - (y ∘ Fin.rev) i)
      = ∏ j, if i < j then (y ∘ Fin.rev) j - (y ∘ Fin.rev) i else 1 := by
    intro i
    rw [← prod_filter]
    exact prod_congr (by ext j; simp) fun _ _ => rfl
  simp only [h2]
  rw [prod_comm, ← Equiv.prod_comp Fin.revPerm]
  refine prod_congr rfl fun i _ => ?_
  rw [← Equiv.prod_comp Fin.revPerm]
  refine prod_congr rfl fun j _ => ?_
  simp [Fin.rev_lt_rev]

lemma V_ne {y : Fin N → ℂ} (hy : Function.Injective y) : V y ≠ 0 := by
  refine prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => ?_
  split_ifs with h
  · exact sub_ne_zero.2 fun e => (ne_of_lt h) (hy e)
  · exact one_ne_zero

lemma V_append (x : Fin a → ℂ) (z : Fin b → ℂ) :
    V (Fin.append x z) = V x * V z * ∏ i, ∏ j, (x i - z j) := by
  have h1 : ∀ (i : Fin a) (j : Fin a), (Fin.castAdd b i < Fin.castAdd b j) ↔ i < j := by
    intro i j; simp only [Fin.lt_def, Fin.val_castAdd]
  have h2 : ∀ (i : Fin b) (j : Fin b), (Fin.natAdd a i < Fin.natAdd a j) ↔ i < j := by
    intro i j; simp only [Fin.lt_def, Fin.val_natAdd]; omega
  have h3 : ∀ (i : Fin a) (j : Fin b), Fin.castAdd b i < Fin.natAdd a j := by
    intro i j
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h4 : ∀ (i : Fin a) (j : Fin b), ¬ Fin.natAdd a j < Fin.castAdd b i := by
    intro i j
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  simp only [V, Fin.prod_univ_add, Fin.append_left, Fin.append_right, h1, h2, h3, h4, if_true, if_false,
    prod_const_one, mul_one, prod_mul_distrib]
  ring

lemma res_eq (x : Fin a → ℂ) (z : Fin b → ℂ) :
    (∏ i, (X - C (x i))).resultant (∏ j, (X - C (z j))) a b = ∏ i, ∏ j, (x i - z j) := by
  have hd : (∏ j, (X - C (z j)) : ℂ[X]).natDegree = b := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]; simp
  have hd' : (∏ i, (X - C (x i)) : ℂ[X]).natDegree = a := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]; simp
  have := resultant_prod_left univ (fun i => (X - C (x i) : ℂ[X])) (∏ j, (X - C (z j))) b
    (by simp) hd.le
  rw [hd'] at this
  rw [this]
  refine prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hd.le, eval_prod]
  simp

lemma ex_roots (a : ℕ) (A : ℂ[X]) (hA : A.Monic) (da : A.natDegree = a) :
    ∃ x : Fin a → ℂ, ∏ i, (X - C (x i)) = A := by
  have hs : A.Splits := IsAlgClosed.splits A
  have hc : A.roots.card = a := by rw [← hs.natDegree_eq_card_roots, da]
  have hp := hs.eq_prod_roots_of_monic hA
  obtain ⟨L, hL⟩ : ∃ L : List ℂ, (L : Multiset ℂ) = A.roots := ⟨_, Multiset.coe_toList _⟩
  have hl : L.length = a := by rw [← hc, ← hL]; simp
  subst hl
  refine ⟨L.get, ?_⟩
  rw [hp, ← hL]
  have : ∏ i : Fin L.length, (X - C (L.get i)) = (List.ofFn fun i : Fin L.length => (X - C (L.get i) : ℂ[X])).prod := by
    rw [List.prod_ofFn]
  rw [this]
  simp only [Multiset.map_coe, Multiset.prod_coe]
  congr 1
  apply List.ext_get <;> simp

theorem schur_eq_alternant_div (l : Fin N → ℤ) (P : ℂ[X]) (y : Fin N → ℂ) (hP : ∏ j, (X - C (y j)) = P)
    (hy : Function.Injective y) : UnitaryTraceFormula.schurAtRoots l P = UnitaryTraceFormula.alt l y / UnitaryTraceFormula.alt 0 y ∧ UnitaryTraceFormula.alt 0 y ≠ 0 := by
  refine ⟨?_, by rw [alt0]; exact V_ne hy⟩
  have h' : ∏ j, (X - C ((Classical.epsilon fun y : Fin N → ℂ => ∏ j, (X - C (y j)) = P) j)) = P :=
    Classical.epsilon_spec (p := fun y : Fin N → ℂ => ∏ j, (X - C (y j)) = P) ⟨y, hP⟩
  simp only [UnitaryTraceFormula.schurAtRoots]
  generalize (Classical.epsilon fun y : Fin N → ℂ => ∏ j, (X - C (y j)) = P) = y' at h'
  have hy' : Function.Injective y' := by
    apply separable_prod_X_sub_C_iff.1
    rw [h', ← hP]
    exact separable_prod_X_sub_C_iff.2 hy
  have hex : ∀ j, ∃ i, y i = y' j := by
    intro j
    have h0 : eval (y' j) P = 0 := by
      rw [← h', eval_prod]
      exact prod_eq_zero (mem_univ j) (by simp)
    rw [← hP, eval_prod, prod_eq_zero_iff] at h0
    obtain ⟨i, _, hi⟩ := h0
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
    exact ⟨i, hi.symm⟩
  choose f hf using hex
  have hfi : Function.Injective f := fun i j h => hy' (by rw [← hf, ← hf, h])
  let σ : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)
  have key : ∀ m : Fin N → ℤ, UnitaryTraceFormula.alt m y' = ((Equiv.Perm.sign σ : ℤ) : ℂ) * UnitaryTraceFormula.alt m y := by
    intro m
    have : (Matrix.of fun i j : Fin N => y' j ^ (m i + ((N : ℤ) - 1 - i)))
        = (Matrix.of fun i j : Fin N => y j ^ (m i + ((N : ℤ) - 1 - i))).submatrix id σ := by
      ext i j
      simp only [of_apply, submatrix_apply, id]
      rw [← hf j]
      rfl
    rw [UnitaryTraceFormula.alt, this, det_permute']
    rfl
  have hs : ((Equiv.Perm.sign σ : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [key, key, mul_div_mul_left _ _ hs]

end AlternantLaplaceExpansion
end
end
section
open Finset Matrix Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace AlternantLaplaceExpansion
variable {a b : ℕ}

lemma alt_expand (l : Fin (a + b) → ℤ) (x : Fin a → ℂ) (z : Fin b → ℂ) :
    UnitaryTraceFormula.alt l (Fin.append x z) = ∑ S ∈ powersetCard a (univ : Finset (Fin (a + b))),
      (UnitaryTraceFormula.sgS S : ℂ) * UnitaryTraceFormula.alt (UnitaryTraceFormula.sub l S a) x * UnitaryTraceFormula.alt (UnitaryTraceFormula.sub l Sᶜ b) z := by
  refine laplace _ _ fun S hS hC => ?_
  have h1 : (UnitaryTraceFormula.sgS S : ℂ) = ((Equiv.Perm.sign (pS S hS hC) : ℤ) : ℂ) := by
    rw [sign_pS, UnitaryTraceFormula.sgS]
    simp
  have h2 : UnitaryTraceFormula.alt (UnitaryTraceFormula.sub l S a) x = (rA S hS (Matrix.of fun i j : Fin (a + b) =>
      Fin.append x z j ^ (l i + (((a + b : ℕ) : ℤ) - 1 - i)))).det := by
    rw [UnitaryTraceFormula.alt, rA]
    congr 1
    ext i j
    simp only [of_apply, Fin.append_left, UnitaryTraceFormula.sub, hS, dif_pos]
    congr 1
    ring
  have h3 : UnitaryTraceFormula.alt (UnitaryTraceFormula.sub l Sᶜ b) z = (rB S hC (Matrix.of fun i j : Fin (a + b) =>
      Fin.append x z j ^ (l i + (((a + b : ℕ) : ℤ) - 1 - i)))).det := by
    rw [UnitaryTraceFormula.alt, rB]
    congr 1
    ext i j
    simp only [of_apply, Fin.append_right, UnitaryTraceFormula.sub, hC, dif_pos]
    congr 1
    ring
  rw [h1, h2, h3]

end AlternantLaplaceExpansion
end
end
section
open Finset Matrix Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula

theorem schurAtRoots_eq_alternant_div {N : ℕ} (l : Fin N → ℤ) (P : ℂ[X]) (y : Fin N → ℂ) (hP : ∏ j, (X - C (y j)) = P)
    (hy : Function.Injective y) : schurAtRoots l P = alt l y / alt 0 y ∧ alt 0 y ≠ 0 :=
  AlternantLaplaceExpansion.schur_eq_alternant_div l P y hP hy

theorem lap : LaplaceExpansion := by
  intro a b l A B hA hB da db hsep h0
  obtain ⟨x, hx⟩ := AlternantLaplaceExpansion.ex_roots a A hA da
  obtain ⟨z, hz⟩ := AlternantLaplaceExpansion.ex_roots b B hB db
  have hy : ∏ j, (X - C (Fin.append x z j)) = A * B := by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, hx, hz]
  have hyi : Function.Injective (Fin.append x z) :=
    separable_prod_X_sub_C_iff.1 (hy ▸ hsep)
  have hxi : Function.Injective x := fun i j h =>
    Fin.castAdd_injective _ _ (hyi (by simpa only [Fin.append_left] using h))
  have hzi : Function.Injective z := fun i j h =>
    Fin.natAdd_injective _ _ (hyi (by simpa only [Fin.append_right] using h))
  obtain ⟨e1, n1⟩ := AlternantLaplaceExpansion.schur_eq_alternant_div l _ _ hy hyi
  have r : A.resultant B a b = ∏ i, ∏ j, (x i - z j) := by
    rw [← hx, ← hz]; exact AlternantLaplaceExpansion.res_eq x z
  have v : alt 0 (Fin.append x z) = alt 0 x * alt 0 z * ∏ i, ∏ j, (x i - z j) := by
    simp only [AlternantLaplaceExpansion.alt0, AlternantLaplaceExpansion.V_append]
  have nx : alt 0 x ≠ 0 := (AlternantLaplaceExpansion.schur_eq_alternant_div 0 A x hx hxi).2
  have nz : alt 0 z ≠ 0 := (AlternantLaplaceExpansion.schur_eq_alternant_div 0 B z hz hzi).2
  have nr : (∏ i, ∏ j, (x i - z j)) ≠ 0 := by
    intro h; rw [v, h, mul_zero] at n1; exact n1 rfl
  have hsum : ∑ S ∈ powersetCard a (univ : Finset (Fin (a + b))),
      (sgS S : ℂ) * schurAtRoots (sub l S a) A * schurAtRoots (sub l Sᶜ b) B =
      (alt l (Fin.append x z)) / (alt 0 x * alt 0 z) := by
    rw [AlternantLaplaceExpansion.alt_expand, sum_div]
    refine sum_congr rfl fun S _ => ?_
    rw [(AlternantLaplaceExpansion.schur_eq_alternant_div _ A x hx hxi).1, (AlternantLaplaceExpansion.schur_eq_alternant_div _ B z hz hzi).1]
    field_simp
  rw [hsum, e1, r, v]
  field_simp

end UnitaryTraceFormula
end
end
section
open Polynomial Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SymplecticTransfer (IsIntegralMatrix₃)
noncomputable section
namespace UnitaryTraceFormula.ParabolicDescentClasses
section gen
variable {k : Type} [Field k] {a b : ℕ}
def bm (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (n : Matrix (Fin a) (Fin b) k) :
    Matrix (Fin (a + b)) (Fin (a + b)) k := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x n 0 y)
theorem blockTriangular_mul₃ (x x' : Matrix (Fin a) (Fin a) k) (y y' : Matrix (Fin b) (Fin b) k) (n n' : Matrix (Fin a) (Fin b) k) :
    bm x y n * bm x' y' n' = bm (x * x') (y * y') (x * n' + n * y') := by
  simp [bm, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
theorem blockTriangular_one₃ : bm (1 : Matrix (Fin a) (Fin a) k) (1 : Matrix (Fin b) (Fin b) k) 0 = 1 := by
  simp [bm, Matrix.reindex_apply, Matrix.fromBlocks_one]
theorem det_blockTriangular_eq_mul₂ (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (n) : (bm x y n).det = x.det * y.det := by
  rw [bm, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
theorem charpoly_blockTriangular_eq_mul (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (n) :
    (bm x y n).charpoly = x.charpoly * y.charpoly := by
  rw [bm, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁]
theorem blockTriangular_castAdd_castAdd₃ (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (n) (i j) :
    bm x y n (Fin.castAdd b i) (Fin.castAdd b j) = x i j := by simp [bm, Matrix.reindex_apply]
theorem blockTriangular_castAdd_natAdd (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (n) (i j) :
    bm x y n (Fin.castAdd b i) (Fin.natAdd a j) = n i j := by simp [bm, Matrix.reindex_apply]
theorem blockTriangular_natAdd_castAdd₂ (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (n) (i j) :
    bm x y n (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by simp [bm, Matrix.reindex_apply]
theorem blockTriangular_natAdd_natAdd₃ (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (n) (i j) :
    bm x y n (Fin.natAdd a i) (Fin.natAdd a j) = y i j := by simp [bm, Matrix.reindex_apply]
def gB (x : GL (Fin a) k) (y : GL (Fin b) k) (n : Matrix (Fin a) (Fin b) k) : GL (Fin (a + b)) k :=
  ⟨bm x.val y.val n, bm (x⁻¹).val (y⁻¹).val (-((x⁻¹).val * n * (y⁻¹).val)), by
    have h : x.val * ((x⁻¹).val * n * (y⁻¹).val) = n * (y⁻¹).val := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc x.val, Units.mul_inv, Matrix.one_mul]
    rw [blockTriangular_mul₃, Units.mul_inv, Units.mul_inv, Matrix.mul_neg, h, neg_add_cancel, blockTriangular_one₃], by
    have h : (x⁻¹).val * n * (y⁻¹).val * y.val = (x⁻¹).val * n := by
      rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [blockTriangular_mul₃, Units.inv_mul, Units.inv_mul, Matrix.neg_mul, h, add_neg_cancel, blockTriangular_one₃]⟩
theorem val_blockTriangularGL (x : GL (Fin a) k) (y : GL (Fin b) k) (n) : (gB x y n).val = bm x.val y.val n := rfl
theorem blockTriangularGL_inv (x : GL (Fin a) k) (y : GL (Fin b) k) (n) :
    (gB x y n)⁻¹ = gB x⁻¹ y⁻¹ (-((x⁻¹).val * n * (y⁻¹).val)) :=
  Units.ext rfl
theorem blockTriangularGL_mul (x x' : GL (Fin a) k) (y y' : GL (Fin b) k) (n n') :
    gB x y n * gB x' y' n' = gB (x * x') (y * y') (x.val * n' + n * y'.val) :=
  Units.ext (by rw [Units.val_mul, val_blockTriangularGL, val_blockTriangularGL, val_blockTriangularGL, blockTriangular_mul₃]; rfl)
theorem blockTriangularGL_one : gB (1 : GL (Fin a) k) (1 : GL (Fin b) k) 0 = 1 := Units.ext blockTriangular_one₃
theorem ex_blocks (Z : Matrix (Fin (a + b)) (Fin (a + b)) k) : ∃ P Q R S, Z = Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (P : Matrix (Fin a) (Fin a) k) (Q : Matrix (Fin a) (Fin b) k) (R : Matrix (Fin b) (Fin a) k) (S : Matrix (Fin b) (Fin b) k)) := by
  let W := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm Z
  refine ⟨W.toBlocks₁₁, W.toBlocks₁₂, W.toBlocks₂₁, W.toBlocks₂₂, ?_⟩
  rw [Matrix.fromBlocks_toBlocks]
  ext i j; simp [W, Matrix.reindex_apply]
theorem exists_blockTriangularGL_of_val_eq (z : GL (Fin (a + b)) k) {P : Matrix (Fin a) (Fin a) k} {S : Matrix (Fin b) (Fin b) k} {Q}
    (h : z.val = bm P S Q) : ∃ (s : GL (Fin a) k) (t : GL (Fin b) k), s.val = P ∧ t.val = S ∧ z = gB s t Q := by
  have hd : P.det * S.det ≠ 0 := by
    rw [← det_blockTriangular_eq_mul₂ P S Q, ← h]; exact ((Matrix.isUnit_iff_isUnit_det _).1 z.isUnit).ne_zero
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero P (left_ne_zero_of_mul hd),
    Matrix.GeneralLinearGroup.mkOfDetNeZero S (right_ne_zero_of_mul hd), rfl, rfl, Units.ext ?_⟩
  rw [h, val_blockTriangularGL]; rfl
theorem eq_zero_of_intertwines_of_resultant_ne_zero {x : Matrix (Fin a) (Fin a) k} {y : Matrix (Fin b) (Fin b) k}
    (h : x.charpoly.resultant y.charpoly a b ≠ 0) {u : Matrix (Fin a) (Fin b) k} (e : x * u = u * y) : u = 0 := by
  have h0 : LinearMap.det (SylvesterOperator₂ x y) ≠ 0 := by rwa [det_sylvesterOperator]
  let u' : Fin a → Fin b → k := u
  have h1 : SylvesterOperator₂ x y u' = 0 := by rw [sylvesterOperator₂_apply]; exact sub_eq_zero.2 e
  have : u' = 0 := (LinearMap.equivOfDetNeZero _ h0).injective (by
    show SylvesterOperator₂ x y u' = SylvesterOperator₂ x y 0
    rw [map_zero, h1])
  exact this
theorem inter {x x' : GL (Fin a) k} {y y' : GL (Fin b) k} (z : GL (Fin (a + b)) k)
    (h1 : x'.val.charpoly.resultant y.val.charpoly a b ≠ 0) (h2 : y'.val.charpoly.resultant x.val.charpoly b a ≠ 0)
    (e : z * gB x y 0 = gB x' y' 0 * z) :
    ∃ (s : GL (Fin a) k) (t : GL (Fin b) k), z = gB s t 0 ∧ s * x = x' * s ∧ t * y = y' * t := by
  obtain ⟨P, Q, R, S, hz⟩ := ex_blocks z.val
  have e' : z.val * bm x.val y.val 0 = bm x'.val y'.val 0 * z.val := by
    have := congrArg Units.val e
    simpa only [Units.val_mul, val_blockTriangularGL] using this
  rw [hz] at e'
  simp only [bm, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply] at e'
  have e2 := congrArg (fun W => W.submatrix finSumFinEquiv finSumFinEquiv) e'
  simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add] at e2
  obtain ⟨c1, c2, c3, c4⟩ := Matrix.fromBlocks_inj.1 e2
  have hQ : Q = 0 := eq_zero_of_intertwines_of_resultant_ne_zero h1 c2.symm
  have hR : R = 0 := eq_zero_of_intertwines_of_resultant_ne_zero h2 c3.symm
  subst hQ hR
  obtain ⟨s, t, rfl, rfl, hst⟩ := exists_blockTriangularGL_of_val_eq z (P := P) (S := S) (Q := 0) hz
  exact ⟨s, t, hst, Units.ext c1, Units.ext c4⟩
end gen
end UnitaryTraceFormula.ParabolicDescentClasses
end
end
section
open Polynomial Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SymplecticTransfer (IsIntegralMatrix₃)
noncomputable section
namespace UnitaryTraceFormula.ParabolicDescentClasses
section gen
variable {k : Type} [Field k] {a b : ℕ}
def nU (u : Matrix (Fin a) (Fin b) k) : GL (Fin (a + b)) k := gB 1 1 u
theorem blockUnipotent_add₃ (u d : Matrix (Fin a) (Fin b) k) : nU (u + d) = nU u * nU d := by
  simp [nU, blockTriangularGL_mul, add_comm]
theorem blockUnipotent_inv₅ (u : Matrix (Fin a) (Fin b) k) : (nU u)⁻¹ = nU (-u) := by
  simp [nU, blockTriangularGL_inv]
def conjugatedLeviEmbedding (u : Matrix (Fin a) (Fin b) k) : GL (Fin a) k × GL (Fin b) k →* GL (Fin (a + b)) k where
  toFun r := gB r.1 r.2 (r.1.val * u - u * r.2.val)
  map_one' := by simp [blockTriangularGL_one]
  map_mul' r r' := by
    rw [blockTriangularGL_mul]; congr 1
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
theorem conjugatedLeviEmbedding_apply (u : Matrix (Fin a) (Fin b) k) (r) : conjugatedLeviEmbedding u r = gB r.1 r.2 (r.1.val * u - u * r.2.val) := rfl
theorem pH_eq_conj_nU (u : Matrix (Fin a) (Fin b) k) (r) : conjugatedLeviEmbedding u r = (nU u)⁻¹ * gB r.1 r.2 0 * nU u := by
  rw [blockUnipotent_inv₅, nU, nU, blockTriangularGL_mul, blockTriangularGL_mul, conjugatedLeviEmbedding_apply]
  simp [sub_eq_add_neg]
theorem conj_D (s : GL (Fin a) k) (t : GL (Fin b) k) (u : Matrix (Fin a) (Fin b) k) :
    gB s t 0 * nU u * (gB s t 0)⁻¹ = nU (s.val * u * (t⁻¹).val) := by
  simp [nU, blockTriangularGL_inv, blockTriangularGL_mul, -Matrix.coe_units_inv]
end gen
section norm
variable {F : Type} [NormedField F] [IsUltrametricDist F]
def UltrametricIntegers₂ (F : Type) [NormedField F] [IsUltrametricDist F] : Subring F where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by simp
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' {x} hx := by simpa using hx
theorem norm_charpoly_coeff_le_one_of_entries {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (h : ∀ i j, ‖M i j‖ ≤ 1) (m : ℕ) : ‖M.charpoly.coeff m‖ ≤ 1 := by
  let M' : Matrix (Fin n) (Fin n) (UltrametricIntegers₂ F) := fun i j => ⟨M i j, h i j⟩
  have e : M = M'.map (UltrametricIntegers₂ F).subtype := by ext i j; rfl
  rw [e, Matrix.charpoly_map, coeff_map]
  exact (M'.charpoly.coeff m).2
def nv (F : Type) [NormedField F] : AbsoluteValue F ℝ := NormedField.toAbsoluteValue F
theorem normAbsoluteValue_apply (x : F) : nv F x = ‖x‖ := rfl
theorem isNonarchimedean_normAbsoluteValue₂ : IsNonarchimedean (nv F) := fun x y => IsUltrametricDist.norm_add_le_max x y
theorem norm_coeff_le_one_iff_gaussNorm_le_one (p : F[X]) : (∀ n, ‖p.coeff n‖ ≤ 1) ↔ p.gaussNorm (nv F) 1 ≤ 1 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := p.exists_eq_gaussNorm (nv F) 1
    rw [hi, one_pow, mul_one]; exact h i
  · intro h n
    have := p.le_gaussNorm (nv F) zero_le_one n
    rw [one_pow, mul_one] at this
    exact this.trans h
theorem one_le_gaussNorm_of_monic₂ {p : F[X]} (h : p.Monic) : 1 ≤ p.gaussNorm (nv F) 1 := by
  have := p.le_gaussNorm (nv F) zero_le_one p.natDegree
  rw [one_pow, mul_one, coeff_natDegree, h.leadingCoeff, normAbsoluteValue_apply, norm_one] at this
  exact this
theorem gauss {p q : F[X]} (hp : p.Monic) (hq : q.Monic) :
    (∀ n, ‖(p * q).coeff n‖ ≤ 1) ↔ (∀ n, ‖p.coeff n‖ ≤ 1) ∧ ∀ n, ‖q.coeff n‖ ≤ 1 := by
  rw [norm_coeff_le_one_iff_gaussNorm_le_one, norm_coeff_le_one_iff_gaussNorm_le_one, norm_coeff_le_one_iff_gaussNorm_le_one, gaussNorm_mul isNonarchimedean_normAbsoluteValue₂ one_pos]
  have h1 := one_le_gaussNorm_of_monic₂ hp; have h2 := one_le_gaussNorm_of_monic₂ hq
  constructor
  · intro h; constructor <;> nlinarith
  · rintro ⟨a, b⟩; nlinarith
end norm
section idx
variable {G₁ G₂ : Type} [Group G₁] [Group G₂]
theorem relIndex_prod (H₁ T₁ : Subgroup G₁) (H₂ T₂ : Subgroup G₂) :
    (H₁.prod H₂).relIndex (T₁.prod T₂) = H₁.relIndex T₁ * H₂.relIndex T₂ := by
  have e : (H₁.prod H₂).subgroupOf (T₁.prod T₂) =
      ((H₁.subgroupOf T₁).prod (H₂.subgroupOf T₂)).comap (Subgroup.prodEquiv T₁ T₂).toMonoidHom := by
    ext x; simp [Subgroup.mem_prod, Subgroup.mem_subgroupOf]
    exact Iff.rfl
  rw [Subgroup.relIndex, e, Subgroup.index_comap_of_surjective _ (MulEquiv.surjective _), Subgroup.index_prod]
  rfl
theorem orbit_card {S Y : Type} [Group S] (σ : S → Y) (H : Subgroup S) (h : ∀ r r', σ r = σ r' ↔ r⁻¹ * r' ∈ H) :
    (Set.range σ).ncard = H.index := by
  let f : S ⧸ H → Set.range σ := Quotient.lift (fun r => ⟨σ r, r, rfl⟩) (fun r r' e => Subtype.ext ((h r r').2 (QuotientGroup.leftRel_apply.1 e)))
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨r⟩ ⟨r'⟩ e
      exact Quotient.sound (QuotientGroup.leftRel_apply.2 ((h r r').1 (congrArg Subtype.val e)))
    · rintro ⟨_, r, rfl⟩; exact ⟨Quotient.mk _ r, rfl⟩
  rw [Subgroup.index, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective f hb)).symm
end idx
end UnitaryTraceFormula.ParabolicDescentClasses
end
end
section
open Polynomial Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SymplecticTransfer (IsIntegralMatrix₃)
noncomputable section
namespace UnitaryTraceFormula.ParabolicDescentClasses
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
theorem blk_eq (x : GLv (Fin a) w) (y : GLv (Fin b) w) (n : Fin a → Fin b → Fv E w) :
    UnitaryTraceFormula.blk x y n = gB x y (Matrix.of n) := by
  have := Classical.epsilon_spec (p := fun g : GLv (Fin (a + b)) w => g.val = Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks x.val (Matrix.of n) 0 y.val)) ⟨gB x y (Matrix.of n), rfl⟩
  exact Units.ext this
theorem integral_blockTriangular_iff {x : Matrix (Fin a) (Fin a) (Fv E w)} {y : Matrix (Fin b) (Fin b) (Fv E w)} {n : Matrix (Fin a) (Fin b) (Fv E w)} :
    IsIntegralMatrix₃ w (bm x y n) ↔ IsIntegralMatrix₃ w x ∧ IsIntegralMatrix₃ w y ∧ IsIntegralMatrix₃ w n := by
  constructor
  · intro h
    exact ⟨fun i j => by simpa [blockTriangular_castAdd_castAdd₃] using h (Fin.castAdd b i) (Fin.castAdd b j),
      fun i j => by simpa [blockTriangular_natAdd_natAdd₃] using h (Fin.natAdd a i) (Fin.natAdd a j),
      fun i j => by simpa [blockTriangular_castAdd_natAdd] using h (Fin.castAdd b i) (Fin.natAdd a j)⟩
  · rintro ⟨h1, h2, h3⟩ i j
    induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j => simpa [blockTriangular_castAdd_castAdd₃] using h1 i j
      | right j => simpa [blockTriangular_castAdd_natAdd] using h3 i j
    | right i => induction j using Fin.addCases with
      | left j => simp [blockTriangular_natAdd_castAdd₂]
      | right j => simpa [blockTriangular_natAdd_natAdd₃] using h2 i j
theorem blockTriangularGL_mem_maximalCompact_iff {x : GLv (Fin a) w} {y : GLv (Fin b) w} {n : Matrix (Fin a) (Fin b) (Fv E w)} :
    gB x y n ∈ Kw w (a + b) ↔ x ∈ Kw w a ∧ y ∈ Kw w b ∧ IsIntegralMatrix₃ w n := by
  simp only [Kw, SymplecticTransfer.mem_integralGLSubgroup, blockTriangularGL_inv, val_blockTriangularGL, integral_blockTriangular_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, -⟩
    exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩, h3⟩
  · rintro ⟨⟨h1, h4⟩, ⟨h2, h5⟩, h3⟩
    exact ⟨⟨h1, h2, h3⟩, h4, h5, ((h4.mul h3).mul h5).neg⟩
theorem pH_mem_Kw_iff {u : Matrix (Fin a) (Fin b) (Fv E w)} {r : GLv (Fin a) w × GLv (Fin b) w} :
    conjugatedLeviEmbedding u r ∈ Kw w (a + b) ↔ r.1 ∈ Kw w a ∧ r.2 ∈ Kw w b ∧ IsIntegralMatrix₃ w (r.1.val * u - u * r.2.val) := blockTriangularGL_mem_maximalCompact_iff
theorem blockUnipotent_mem_maximalCompact {u : Matrix (Fin a) (Fin b) (Fv E w)} (h : IsIntegralMatrix₃ w u) : nU u ∈ Kw w (a + b) :=
  blockTriangularGL_mem_maximalCompact_iff.2 ⟨one_mem _, one_mem _, h⟩
theorem charpoly_pH (u : Matrix (Fin a) (Fin b) (Fv E w)) (r) :
    (conjugatedLeviEmbedding u r).val.charpoly = r.1.val.charpoly * r.2.val.charpoly := charpoly_blockTriangular_eq_mul _ _ _
theorem det_pH (u : Matrix (Fin a) (Fin b) (Fv E w)) (r) : (conjugatedLeviEmbedding u r).val.det = r.1.val.det * r.2.val.det := det_blockTriangular_eq_mul₂ _ _ _
theorem det_le {n : ℕ} {t : Matrix (Fin n) (Fin n) (Fv E w)} (h : ∀ m, ‖t.charpoly.coeff m‖ ≤ 1) : ‖t.det‖ ≤ 1 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, norm_mul]
  simpa using h 0
def Tc {n : ℕ} (t γ : GLv (Fin n) w) : Prop := Commute t γ ∧ (∀ m, ‖t.val.charpoly.coeff m‖ ≤ 1) ∧ ‖t.val.det‖ = 1
theorem pH_injective (u : Matrix (Fin a) (Fin b) (Fv E w)) : Function.Injective (conjugatedLeviEmbedding u) := by
  intro r r' e
  have e' : bm r.1.val r.2.val (r.1.val * u - u * r.2.val) = bm r'.1.val r'.2.val (r'.1.val * u - u * r'.2.val) :=
    congrArg Units.val e
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun e' (Fin.castAdd b i)) (Fin.castAdd b j)
    rwa [blockTriangular_castAdd_castAdd₃, blockTriangular_castAdd_castAdd₃] at this
  · refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun e' (Fin.natAdd a i)) (Fin.natAdd a j)
    rwa [blockTriangular_natAdd_natAdd₃, blockTriangular_natAdd_natAdd₃] at this
theorem Tc_pH_pH_iff (u : Matrix (Fin a) (Fin b) (Fv E w)) {r x : GLv (Fin a) w × GLv (Fin b) w} :
    Tc (conjugatedLeviEmbedding u r) (conjugatedLeviEmbedding u x) ↔ Tc r.1 x.1 ∧ Tc r.2 x.2 := by
  have c : Commute (conjugatedLeviEmbedding u r) (conjugatedLeviEmbedding u x) ↔ Commute r.1 x.1 ∧ Commute r.2 x.2 := by
    constructor
    · intro h
      have e : r * x = x * r := pH_injective u (by rw [map_mul, map_mul]; exact h)
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    · rintro ⟨h1, h2⟩
      have e : r * x = x * r := Prod.ext h1 h2
      show _ * _ = _ * _
      rw [← map_mul, ← map_mul, e]
  simp only [Tc, c, charpoly_pH, det_pH, norm_mul]
  rw [gauss (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)]
  constructor
  · rintro ⟨⟨c1, c2⟩, ⟨d1, d2⟩, e⟩
    have l1 := det_le d1; have l2 := det_le d2
    have n1 := norm_nonneg r.1.val.det; have n2 := norm_nonneg r.2.val.det
    exact ⟨⟨c1, d1, by nlinarith⟩, c2, d2, by nlinarith⟩
  · rintro ⟨⟨c1, d1, e1⟩, c2, d2, e2⟩
    exact ⟨⟨c1, c2⟩, ⟨d1, d2⟩, by rw [e1, e2, one_mul]⟩
theorem exists_eq_pH_of_commute_of_resultant_ne_zero (u : Matrix (Fin a) (Fin b) (Fv E w)) {x : GLv (Fin a) w × GLv (Fin b) w} {t : GLv (Fin (a + b)) w}
    (h1 : x.1.val.charpoly.resultant x.2.val.charpoly a b ≠ 0) (h2 : x.2.val.charpoly.resultant x.1.val.charpoly b a ≠ 0)
    (h : Commute t (conjugatedLeviEmbedding u x)) : ∃ r, t = conjugatedLeviEmbedding u r := by
  have e : nU u * t * (nU u)⁻¹ * gB x.1 x.2 0 = gB x.1 x.2 0 * (nU u * t * (nU u)⁻¹) := by
    have h' : t * ((nU u)⁻¹ * gB x.1 x.2 0 * nU u) = (nU u)⁻¹ * gB x.1 x.2 0 * nU u * t := by
      rw [← pH_eq_conj_nU]; exact h
    calc _ = nU u * (t * ((nU u)⁻¹ * gB x.1 x.2 0 * nU u)) * (nU u)⁻¹ := by group
      _ = _ := by rw [h']; group
  obtain ⟨s, t', hz, -, -⟩ := inter _ h1 h2 e
  refine ⟨(s, t'), ?_⟩
  rw [pH_eq_conj_nU]
  show t = (nU u)⁻¹ * gB s t' 0 * nU u
  rw [← hz]; group
theorem Tc_conj_conj_iff {n : ℕ} (h t γ : GLv (Fin n) w) : Tc (h⁻¹ * t * h) (h⁻¹ * γ * h) ↔ Tc t γ := by
  have c : Commute (h⁻¹ * t * h) (h⁻¹ * γ * h) ↔ Commute t γ := by
    constructor
    · intro e
      have e' : h⁻¹ * t * h * (h⁻¹ * γ * h) = h⁻¹ * γ * h * (h⁻¹ * t * h) := e
      have := congrArg (fun z => h * z * h⁻¹) e'
      show _ * _ = _ * _
      simpa [mul_assoc] using this
    · intro e
      have e' : t * γ = γ * t := e
      show _ * _ = _ * _
      calc _ = h⁻¹ * (t * γ) * h := by group
        _ = _ := by rw [e']; group
  have d : (h⁻¹ * t * h).val.det = t.val.det := by
    have e : (h⁻¹).val.det * h.val.det = 1 := by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
    linear_combination t.val.det * e
  simp only [Tc, c, SimpleTraceFormula.SupercuspidalOrbitalVanishing.charpoly_conj_localGL, d]
def CompactCentraliserCharacterisation (w : Pl E) : Prop := ∀ (N : ℕ) (γ : GLv (Fin N) w), γ.val.charpoly.Separable → ∀ t, t ∈ T0s γ ↔ Tc t γ
theorem compactCentraliser_leviEmbedding_eq_map_prod (hT : CompactCentraliserCharacterisation w) (u : Matrix (Fin a) (Fin b) (Fv E w)) {x : GLv (Fin a) w × GLv (Fin b) w}
    (hs : (x.1.val.charpoly * x.2.val.charpoly).Separable)
    (h1 : x.1.val.charpoly.resultant x.2.val.charpoly a b ≠ 0) (h2 : x.2.val.charpoly.resultant x.1.val.charpoly b a ≠ 0) :
    T0s (conjugatedLeviEmbedding u x) = ((T0s x.1).prod (T0s x.2)).map (conjugatedLeviEmbedding u) := by
  have s1 : x.1.val.charpoly.Separable := hs.of_mul_left
  have s2 : x.2.val.charpoly.Separable := hs.of_mul_right
  ext t
  rw [hT _ _ (by rw [charpoly_pH]; exact hs), Subgroup.mem_map]
  constructor
  · intro h
    obtain ⟨r, rfl⟩ := exists_eq_pH_of_commute_of_resultant_ne_zero u h1 h2 h.1
    obtain ⟨c1, c2⟩ := (Tc_pH_pH_iff u).1 h
    exact ⟨r, ⟨(hT _ _ s1 _).2 c1, (hT _ _ s2 _).2 c2⟩, rfl⟩
  · rintro ⟨r, ⟨c1, c2⟩, rfl⟩
    exact (Tc_pH_pH_iff u).2 ⟨(hT _ _ s1 _).1 c1, (hT _ _ s2 _).1 c2⟩
theorem relIndex_compactCentraliser_leviEmbedding (hT : CompactCentraliserCharacterisation w) (u : Matrix (Fin a) (Fin b) (Fv E w)) {x : GLv (Fin a) w × GLv (Fin b) w}
    (hs : (x.1.val.charpoly * x.2.val.charpoly).Separable)
    (h1 : x.1.val.charpoly.resultant x.2.val.charpoly a b ≠ 0) (h2 : x.2.val.charpoly.resultant x.1.val.charpoly b a ≠ 0) :
    (Kw w (a + b)).relIndex (T0s (conjugatedLeviEmbedding u x)) = ((Kw w (a + b)).comap (conjugatedLeviEmbedding u)).relIndex ((T0s x.1).prod (T0s x.2)) := by
  rw [compactCentraliser_leviEmbedding_eq_map_prod hT u hs h1 h2, Subgroup.relIndex_comap]
theorem idx_conj (hT : CompactCentraliserCharacterisation w) {n : ℕ} {k γ : GLv (Fin n) w} (hk : k ∈ Kw w n) (hs : γ.val.charpoly.Separable) :
    (Kw w n).relIndex (T0s (k * γ * k⁻¹)) = (Kw w n).relIndex (T0s γ) := by
  have e : T0s (k * γ * k⁻¹) = (T0s γ).map (MulAut.conj k).toMonoidHom := by
    have hs' : (k * γ * k⁻¹).val.charpoly.Separable := by
      have := SimpleTraceFormula.SupercuspidalOrbitalVanishing.charpoly_conj_localGL k⁻¹ γ
      rw [inv_inv] at this; rwa [this]
    ext t
    rw [hT _ _ hs', Subgroup.mem_map]
    constructor
    · intro h
      refine ⟨k⁻¹ * t * k, (hT _ _ hs _).2 ?_, by simp [mul_assoc]⟩
      have := (Tc_conj_conj_iff k (t) (k * γ * k⁻¹)).2 h
      simpa [mul_assoc] using this
    · rintro ⟨r, hr, rfl⟩
      have := (Tc_conj_conj_iff k⁻¹ r γ).2 ((hT _ _ hs _).1 hr)
      simpa using this
  rw [e, ← Subgroup.relIndex_comap]
  congr 1
  ext g
  simp only [Subgroup.mem_comap]
  show k * g * k⁻¹ ∈ _ ↔ _
  exact ⟨fun h => by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hk) h) hk, fun h => mul_mem (mul_mem hk h) (inv_mem hk)⟩
end UnitaryTraceFormula.ParabolicDescentClasses
end
end
section
open scoped NumberField Matrix WithZeroTopology Classical
open NumberField Polynomial Matrix WithZero IsDedekindDomain AutomorphyLiftingStatement
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
section abs
variable {k : Type} [Field k] [StarRing k] [Valued k ℤᵐ⁰] {n : Type} [Fintype n] [DecidableEq n]
theorem v_det_conj (hv : ∀ x : k, Valued.v (star x) = Valued.v x) (M G : Matrix n n k) :
    Valued.v (Mᴴ * G * M).det = Valued.v M.det * Valued.v M.det * Valued.v G.det := by
  rw [det_mul, det_mul, det_conjTranspose, map_mul, map_mul, hv, mul_right_comm]
theorem log_eq (hv : ∀ x : k, Valued.v (star x) = Valued.v x) {M G : Matrix n n k} (hM : M.det ≠ 0) (hG : G.det ≠ 0) :
    log (Valued.v (Mᴴ * G * M).det) = log (Valued.v M.det) + log (Valued.v M.det) + log (Valued.v G.det) := by
  have h1 : Valued.v M.det ≠ 0 := (Valuation.ne_zero_iff _).2 hM
  have h2 : Valued.v G.det ≠ 0 := (Valuation.ne_zero_iff _).2 hG
  rw [v_det_conj hv, log_mul (mul_ne_zero h1 h1) h2, log_mul h1 h1]
theorem herm_iff (hv : ∀ x : k, Valued.v (star x) = Valued.v x) {p x β : k} (hp : star p = p)
    (hp' : Valued.v p = exp (-1 : ℤ)) (hx : star x * x + 1 = p) (hβ : β + star β = 1)
    (hN : ∀ u : k, star u = u → Valued.v u = 1 → ∃ t, star t * t = u)
    {G : Matrix n n k} (hG : Gᴴ = G) (h0 : G.det ≠ 0) :
    (∃ M, Mᴴ * G * M = 1) ↔ Even (log (Valued.v G.det)) := by
  constructor
  · rintro ⟨M, h⟩
    have hM : M.det ≠ 0 := fun z => by
      have := congrArg det h
      rw [det_mul, det_mul, z, mul_zero, det_one] at this
      exact zero_ne_one this
    have l := log_eq hv hM h0
    rw [h, det_one, map_one, log_one] at l
    exact ⟨-log (Valued.v M.det), by omega⟩
  intro he
  have hu : IsUnit G := (isUnit_iff_isUnit_det G).2 (Ne.isUnit h0)
  obtain ⟨y, d, hy, e, hd⟩ := DefiniteUnitaryGroup.diag_herm hβ hG hu
  choose t ht using fun i => DefiniteUnitaryGroup.norm_or hp hp' hN (d i) (hd i).1 (hd i).2.ne_zero
  have hp0 : p ≠ 0 := by rintro rfl; rw [map_zero] at hp'; exact exp_ne_zero hp'.symm
  let q : n → Prop := fun i => star (t i) * d i * t i = p
  have ht0 : IsUnit (diagonal t) := isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => Ne.isUnit fun e0 => by
    rcases ht i with h | h <;> simp [e0, hp0.symm] at h)
  have e1 : (y * diagonal t)ᴴ * G * (y * diagonal t) = diagonal fun i => if q i then p else 1 := by
    rw [DefiniteUnitaryGroup.conj_conj, e, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i
    split_ifs with h
    exacts [h, (ht i).resolve_right h]
  have hY0 : (y * diagonal t).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (hy.mul ht0)).ne_zero
  have hq : Even (Fintype.card {i // q i}) := by
    have l := log_eq hv hY0 h0
    have c : (∏ i, if q i then p else 1) = p ^ Fintype.card {i // q i} := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Fintype.card_subtype]
    rw [e1, det_diagonal, c, map_pow, hp', ← WithZero.exp_nsmul, log_exp, smul_neg, nsmul_eq_mul, mul_one] at l
    obtain ⟨r, hr⟩ := he
    exact (Int.even_coe_nat _).1 ⟨-(log (Valued.v (y * diagonal t).det) + r), by omega⟩
  obtain ⟨Y, hY⟩ := DefiniteUnitaryGroup.even_q hx q hq
  have hYu : IsUnit Y := by
    have := DefiniteUnitaryGroup.unit_conj hu (hy.mul ht0)
    rw [e1, ← hY, isUnit_iff_isUnit_det, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right this)
  obtain ⟨Z, hZ⟩ := hYu.exists_right_inv
  refine ⟨y * diagonal t * Z, ?_⟩
  rw [DefiniteUnitaryGroup.conj_conj, e1, ← hY, ← mul_assoc, ← conjTranspose_mul, mul_assoc, hZ]; simp
end abs
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem herm_loc (hU : UnitaryLift.Unr E) {w : AdelicSymplecticBasics.Pl E} (hw : cP w = w) {n : Type} [Fintype n] [DecidableEq n]
    {G : Matrix n n (InertCompletion w hw)} (hG : Gᴴ = G) (h0 : G.det ≠ 0) :
    (∃ M, Mᴴ * G * M = 1) ↔ Even (log ((Valued.v : Valuation (Fv E w) ℤᵐ⁰) G.det)) := by
  let _ := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) hw
  have hv : ∀ x : Fv E w, Valued.v (star x) = Valued.v x := DefiniteUnitaryGroup.valuation_localConj (UnitaryLift.cA E) hw
  have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  obtain ⟨b₀, hb₀⟩ := hU w hw
  set b := algebraMap E (Fv E w) (b₀ : E)
  have hb : Valued.v b ≤ 1 := by rw [DefiniteUnitaryGroup.v_alg]; exact w.valuation_le_one b₀
  have hb' : Valued.v (star b - b) = 1 := by
    change Valued.v (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) hw _ - _) = 1
    rw [DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star, ← map_sub, DefiniteUnitaryGroup.v_alg, hb₀]
  obtain ⟨p, hps, hp⟩ := UnitaryBaseChange.LandherrOddDegree.fixed_unif hv (w.valuedAdicCompletion_surjective E) hb hb'
  obtain ⟨β, hβ, -⟩ := DefiniteUnitaryGroup.exists_beta hb hb'
  have hN := DefiniteUnitaryGroup.norm_onto hv hf (DefiniteUnitaryGroup.int_cpt w)
    (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)) (DefiniteUnitaryGroup.continuous_localConj (UnitaryLift.cA E) hw) hb hb'
  obtain ⟨x, hx⟩ := hN (p - 1) (by rw [star_sub, hps, star_one]) (by
    rw [Valuation.map_sub_swap]; exact Valuation.map_one_sub_of_lt _ (hp ▸ AutomorphyLiftingStatement.exp_lt))
  exact herm_iff (k := Fv E w) hv hps hp (by rw [hx]; ring) hβ hN hG h0
section kap
variable {K : Type} [Field K] [StarRing K] {N a : ℕ}
theorem aeval_conj (W : GL (Fin N) K) (x : Matrix (Fin N) (Fin N) K) (A : K[X]) :
    aeval (W.val * x * W⁻¹.val) A = W.val * aeval x A * W⁻¹.val := by
  have := Polynomial.aeval_algHom_apply (MulSemiringAction.toAlgHom K (Matrix (Fin N) (Fin N) K) (ConjAct.toConjAct W)) x A
  simpa [ConjAct.units_smul_def] using this
theorem kap_iff (A : K[X]) (ha : A.natDegree = a) (γ W : GL (Fin N) K) (γ₁ : Matrix (Fin N) (Fin N) K)
    (hγ : γ.val = W.val * γ₁ * W⁻¹.val) (B : Matrix (Fin N) (Fin a) K) (hB : aeval γ₁ A * B = 0)
    (hk : ∀ X : Matrix (Fin N) (Fin a) K, aeval γ₁ A * X = 0 → ∃ c : Matrix (Fin a) (Fin a) K, X = B * c) :
    (∃ B' : Matrix (Fin N) (Fin A.natDegree) K, B'ᴴ * B' = 1 ∧ aeval γ.val A * B' = 0) ↔
      ∃ M : Matrix (Fin a) (Fin a) K, Mᴴ * (Bᴴ * (W.valᴴ * W.val) * B) * M = 1 := by
  subst ha
  rw [hγ, aeval_conj]
  constructor
  · rintro ⟨B', h1, h2⟩
    obtain ⟨c, hc⟩ := hk (W⁻¹.val * B') (by
      have := congrArg (W⁻¹.val * ·) h2
      simpa [Matrix.mul_assoc] using this)
    have : B' = W.val * B * c := by rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc]; simp
    refine ⟨c, ?_⟩
    rw [← h1, this]; simp [conjTranspose_mul, Matrix.mul_assoc]
  · rintro ⟨M, h⟩
    refine ⟨W.val * B * M, by rw [← h]; simp [conjTranspose_mul, Matrix.mul_assoc], ?_⟩
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W⁻¹.val, Units.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc (aeval γ₁ A), hB, Matrix.zero_mul,
      Matrix.mul_zero]
end kap
end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
section
open scoped Classical
open Finset
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
theorem card_lt (N a : ℕ) (h : a ≤ N) : (univ.filter fun j : Fin N => (j : ℕ) < a).card = a := by
  rw [← Finset.card_map Fin.valEmbedding]
  convert Finset.card_range a
  ext m
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
  exact ⟨fun ⟨j, h1, h2⟩ => h2 ▸ h1, fun hm => ⟨⟨m, by omega⟩, hm, rfl⟩⟩
theorem cS_perm {N a p : ℕ} (T : Finset (Fin N)) (hT : T.card = a) :
    ∑ S ∈ powersetCard p (univ : Finset (Fin N)), ((-1 : ℤ)) ^ (T \ S).card = cS N a p := by
  let T₀ : Finset (Fin N) := univ.filter fun j => (j : ℕ) < a
  have ha : a ≤ N := hT ▸ (Finset.card_le_univ T).trans_eq (Fintype.card_fin N)
  obtain ⟨e⟩ : Nonempty ({x // x ∈ T} ≃ {x // x ∈ T₀}) :=
    ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hT, T₀, card_lt N a ha])⟩
  let σ := e.extendSubtype
  have hσ : ∀ x, x ∈ T ↔ σ x ∈ T₀ := fun x =>
    ⟨fun h => e.extendSubtype_mem x h, fun h => by_contra fun c => e.extendSubtype_not_mem x c h⟩
  unfold cS
  refine Finset.sum_nbij' (fun S => S.map σ.toEmbedding) (fun S => S.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro S hS; rw [mem_powersetCard] at hS ⊢; exact ⟨subset_univ _, by rw [card_map]; exact hS.2⟩
  · intro S hS; rw [mem_powersetCard] at hS ⊢; exact ⟨subset_univ _, by rw [card_map]; exact hS.2⟩
  · intro S _; ext x; simp
  · intro S _; ext x; simp
  · intro S _
    congr 1
    rw [← card_map σ.toEmbedding]
    congr 1; ext y
    obtain ⟨x, rfl⟩ := σ.surjective y
    simp only [mem_map_equiv, mem_sdiff, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply, hσ, T₀]
theorem sum_neg_one_pow_card_sdiff_eq_prod_sum_powersetCard {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} (p : I → ℕ) (T : Finset (I × Fin N)) :
    ∑ Q ∈ (univ : Finset (Finset (I × Fin N))).filter (fun Q => ∀ i, (univ.filter fun b => (i, b) ∈ Q).card = p i),
      ((-1 : ℤ)) ^ (T \ Q).card =
    ∏ i, ∑ R ∈ powersetCard (p i) (univ : Finset (Fin N)), ((-1 : ℤ)) ^ ((univ.filter fun b => (i, b) ∈ T) \ R).card := by
  rw [Finset.prod_univ_sum]
  refine Finset.sum_nbij' (fun Q i => univ.filter fun b => (i, b) ∈ Q) (fun R => univ.filter fun x => x.2 ∈ R x.1)
    ?_ ?_ ?_ ?_ ?_
  · intro Q hQ
    simp only [mem_filter, mem_univ, true_and] at hQ
    simp only [Fintype.mem_piFinset, mem_powersetCard, subset_univ, true_and]
    exact hQ
  · intro R hR
    simp only [Fintype.mem_piFinset, mem_powersetCard, subset_univ, true_and] at hR
    simp only [mem_univ, true_and, mem_filter]
    intro i; convert hR i using 2; ext b; simp
  · intro Q _; ext ⟨i, b⟩; simp
  · intro R _; funext i; ext b; simp
  · intro Q _
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [← UnitaryBaseChange.Ct.sum_cN_eq_card (Equiv.refl (I × Fin N))]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold UnitaryBaseChange.Ct.cN
    congr 1; ext b; simp
theorem ind_sum {J : Type} [Fintype J] (s t : J → ℤ) (hs : ∀ j, s j = 1 ∨ s j = -1) (ht : ∀ j, t j = 1 ∨ t j = -1) :
    (if ∀ j, s j = t j then (2 : ℤ) ^ Fintype.card J else 0) = ∑ S ∈ (univ : Finset J).powerset, ∏ j ∈ S, s j * t j := by
  have e := Finset.prod_add (fun j => s j * t j) (fun _ => (1 : ℤ)) (univ : Finset J)
  simp only [prod_const_one, mul_one] at e
  rw [← e]
  split_ifs with h
  · rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [h j]; rcases ht j with h' | h' <;> rw [h'] <;> norm_num
  · push Not at h
    obtain ⟨j, hj⟩ := h
    refine (Finset.prod_eq_zero (mem_univ j) ?_).symm
    rcases hs j with h1 | h1 <;> rcases ht j with h2 | h2 <;> rw [h1, h2] at hj ⊢ <;> simp_all
end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
section
open scoped Classical
open Finset
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
theorem pow_iff (a b : ℕ) : ((-1 : ℤ) ^ a = (-1) ^ b) ↔ Even (a + b) := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb <;>
    rw [ha.neg_one_pow, hb.neg_one_pow, Nat.even_add]
  · simp [ha, hb]
  · simp [ha, Nat.not_even_iff_odd.2 hb]
  · simp [hb, Nat.not_even_iff_odd.2 ha]
  · simp [Nat.not_even_iff_odd.2 ha, Nat.not_even_iff_odd.2 hb]
theorem comb {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {N : ℕ} (β' : I × Fin N → J)
    (p : I → ℕ) (m : J → ℕ) (Q₀ : Finset (I × Fin N)) (hQ₀ : ∀ j, Even ((Q₀.filter fun x => β' x = j).card + m j))
    (deg : Finset J → ℕ) (hdeg : ∀ S i, (univ.filter fun r => β' (i, r) ∈ S).card = deg S) :
    (2 : ℤ) ^ Fintype.card J * ((univ : Finset (Finset (I × Fin N))).filter fun Q =>
      (∀ i, (univ.filter fun r => (i, r) ∈ Q).card = p i) ∧ ∀ j, Even ((Q.filter fun x => β' x = j).card + m j)).card =
    ∑ S ∈ (univ : Finset J).powerset, (∏ i, (cS N (deg S) (p i) : ℤ)) *
      (-1) ^ (((univ.filter fun x => β' x ∈ S) \ Q₀).card) := by
  let X : J → Finset (I × Fin N) := fun j => univ.filter fun x => β' x = j
  let T : Finset J → Finset (I × Fin N) := fun S => univ.filter fun x => β' x ∈ S
  let s : Finset (I × Fin N) → J → ℤ := fun Q j => (-1) ^ ((X j \ Q).card)
  have hs : ∀ Q j, s Q j = 1 ∨ s Q j = -1 := fun Q j => by
    rcases Nat.even_or_odd ((X j \ Q).card) with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  have cX : ∀ Q j, (X j \ Q).card + (Q.filter fun x => β' x = j).card = (X j).card := fun Q j => by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x h h' => (mem_sdiff.1 h).2 (mem_filter.1 h').1)]
    congr 1; ext x; by_cases h : x ∈ Q <;> simp [X, h]
  have hv : ∀ Q, (∀ j, Even ((Q.filter fun x => β' x = j).card + m j)) ↔ ∀ j, s Q₀ j = s Q j := fun Q => by
    refine forall_congr' fun j => ?_
    rw [pow_iff]
    have c1 := cX Q j
    have c2 := cX Q₀ j
    have h0 := hQ₀ j
    rw [Nat.even_iff] at h0
    rw [Nat.even_iff, Nat.even_iff]
    constructor <;> intro h <;> omega
  have sub : ∀ S Q, (T S \ Q).card = ∑ j ∈ S, (X j \ Q).card := fun S Q => by
    rw [card_eq_sum_card_fiberwise (s := T S \ Q) (f := β') (t := S) fun x hx => (mem_filter.1 (mem_sdiff.1 hx).1).2]
    refine sum_congr rfl fun j hj => ?_
    congr 1; ext x
    simp only [T, X, mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, h⟩, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨⟨hj, h⟩, rfl⟩
  have hprod : ∀ S Q, ∏ j ∈ S, s Q₀ j * s Q j = (-1) ^ ((T S \ Q₀).card) * (-1) ^ ((T S \ Q).card) := fun S Q => by
    rw [prod_mul_distrib, sub, sub, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum]
  have hT : ∀ S i, (univ.filter fun r => (i, r) ∈ T S).card = deg S := fun S i => by
    rw [← hdeg S i]; congr 1; ext r; simp [T]
  let F := (univ : Finset (Finset (I × Fin N))).filter fun Q => ∀ i, (univ.filter fun r => (i, r) ∈ Q).card = p i
  have e1 : ((univ : Finset (Finset (I × Fin N))).filter fun Q =>
      (∀ i, (univ.filter fun r => (i, r) ∈ Q).card = p i) ∧ ∀ j, Even ((Q.filter fun x => β' x = j).card + m j)) =
      F.filter fun Q => ∀ j, s Q₀ j = s Q j := by
    rw [filter_filter]; congr 1; ext Q; rw [hv]
  rw [e1, card_filter, Nat.cast_sum, mul_sum]
  calc ∑ Q ∈ F, (2 : ℤ) ^ Fintype.card J * ((if ∀ j, s Q₀ j = s Q j then 1 else 0 : ℕ) : ℤ)
      = ∑ Q ∈ F, ∑ S ∈ (univ : Finset J).powerset, ∏ j ∈ S, s Q₀ j * s Q j := by
        refine sum_congr rfl fun Q _ => ?_
        rw [← ind_sum _ _ (hs Q₀) (hs Q)]
        split_ifs <;> simp
    _ = ∑ S ∈ (univ : Finset J).powerset, (-1) ^ ((T S \ Q₀).card) * ∑ Q ∈ F, (-1) ^ ((T S \ Q).card) := by
        rw [sum_comm]; refine sum_congr rfl fun S _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun Q _ => hprod S Q
    _ = _ := by
        refine sum_congr rfl fun S _ => ?_
        rw [sum_neg_one_pow_card_sdiff_eq_prod_sum_powersetCard p (T S), mul_comm]
        congr 1
        refine prod_congr rfl fun i _ => ?_
        rw [cS_perm _ (hT S i)]
end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
theorem weylCharacterFormulaGeneralLinear_holds : WeylCharacterFormulaGeneralLinear := by
  intro N d l ξ h g y e
  have a := WeylCharacterFormula₂.main_det h g y e
  have e0 : alt (0 : Fin N → ℤ) y = (Matrix.of fun i j : Fin N => y j ^ WeylCharacterFormula₂.rh N i).det := by
    unfold alt
    congr 1
    ext i j
    simp [WeylCharacterFormula₂.rh]
  have e1 : alt l y = (Matrix.of fun i j : Fin N => y j ^ (WeylCharacterFormula₂.rh N + l) i).det := by
    unfold alt
    congr 1
    ext i j
    simp only [Matrix.of_apply, Pi.add_apply, WeylCharacterFormula₂.rh]
    congr 1
    ring
  rw [e0, e1]
  exact a
end UnitaryTraceFormula
end
end
