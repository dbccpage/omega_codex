import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.FactoredVectorLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Twists.ConstantFormGL1

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.UnitarityCentralCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂

section
variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

noncomputable def zI (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (z : 𝕜ˣ) : (Ad k)ˣ where
  val := 1 + infiniteInclusion (A.s i (z.val - 1))
  inv := 1 + infiniteInclusion (A.s i (z.inv - 1))
  val_inv := by
    have : (1 + infiniteInclusion (A.s i (z.val - 1))) * (1 + infiniteInclusion (A.s i (z.inv - 1))) = 1 + infiniteInclusion (A.s i ((z.val - 1) + (z.inv - 1) + (z.val - 1) * (z.inv - 1))) := by
      rw [map_add, map_add, map_mul, map_add, map_add, map_mul]; ring
    rw [this, show (z.val - 1) + (z.inv - 1) + (z.val - 1) * (z.inv - 1) = z.val * z.inv - 1 by ring, z.val_inv, sub_self, map_zero, map_zero, add_zero]
  inv_val := by
    have : (1 + infiniteInclusion (A.s i (z.inv - 1))) * (1 + infiniteInclusion (A.s i (z.val - 1))) = 1 + infiniteInclusion (A.s i ((z.inv - 1) + (z.val - 1) + (z.inv - 1) * (z.val - 1))) := by
      rw [map_add, map_add, map_mul, map_add, map_add, map_mul]; ring
    rw [this, show (z.inv - 1) + (z.val - 1) + (z.inv - 1) * (z.val - 1) = z.inv * z.val - 1 by ring, z.inv_val, sub_self, map_zero, map_zero, add_zero]

theorem jA_dia_eq_dia_zI (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (z : 𝕜ˣ) : (jA A i (blockScalarDiagonal n z) : G k n) = blockScalarDiagonal n (zI A i z) := by
  apply Units.ext
  ext a b
  show (1 + ((1 + ((blockScalarDiagonal n z : GL (Fin n) 𝕜).val - 1).map (A.s i) : Matrix (Fin n) (Fin n) (EE k)) - 1).map infiniteInclusion : Matrix (Fin n) (Fin n) (Ad k)) a b = (diagonal fun c : Fin n => if c.val < n then ((zI A i z : (Ad k)ˣ) : Ad k) else 1) a b
  rw [add_sub_cancel_left]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply]
  show _ + infiniteInclusion (A.s i ((diagonal fun c : Fin n => if c.val < n then (z : 𝕜) else 1) a b - _)) = _
  by_cases h : a = b
  · subst h
    simp only [one_apply_eq, diagonal_apply_eq, if_pos a.isLt]; rfl
  · simp only [one_apply_ne h, diagonal_apply_ne _ h, sub_self, map_zero, add_zero]

theorem gI_jI_eq_ite (A : UniformInfinitePlaces k 𝕜 ι) (i j : ι) (u : GL (Fin n) 𝕜) : A.gI j (A.infinitePlaceEmbedding₃ i u) = if j = i then u else 1 := by
  apply Units.ext
  ext a b
  show A.E ((1 + (u.val - 1).map (A.s i) : Matrix (Fin n) (Fin n) (EE k)) a b) j = _
  simp only [Matrix.add_apply, Matrix.map_apply, map_add, Pi.add_apply]
  have e1 : A.E (A.s i ((u.val - 1) a b)) = Pi.single i ((u.val - 1) a b) := by
    show A.E (A.E.symm _) = _
    rw [RingEquiv.apply_symm_apply]
  have e2 : A.E ((1 : Matrix (Fin n) (Fin n) (EE k)) a b) j = (1 : Matrix (Fin n) (Fin n) 𝕜) a b := by
    by_cases h : a = b
    · subst h; simp
    · simp [one_apply_ne h]
  rw [e1, e2]
  by_cases h : j = i
  · subst h; rw [if_pos rfl, Pi.single_eq_same, Matrix.sub_apply]; ring
  · rw [if_neg h, Pi.single_eq_of_ne h, add_zero]; rfl

theorem coF_scalar_mul [AdeleTopologyProperties k] (c : k) (φ : G k n → ℂ) (Z : (Ad k)ˣ) (e : ℂ) (h : ∀ g, φ (blockScalarDiagonal n Z * g) = e * φ g) (j : ℕ) : ∀ g, coF c φ j (blockScalarDiagonal n Z * g) = e * coF c φ j g := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro g
    show step c _ (coF c φ j) (blockScalarDiagonal n Z * g) = e * step c _ (coF c φ j) g
    unfold step avg
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← mul_assoc, ← GeneralLinearForms.Proofs₂.ConstantFormGLOne.scalarMatrix_mul_comm₂, mul_assoc, ih]; ring
end

theorem main : AdelicAnalysis.St_char → St_unC := by
  intro hch k _ _ _ 𝕜 _ ι _ A n c v κ W h hne i z g
  obtain ⟨η, hη, descentField1, _⟩ := (hch k).1 ⟨n, h.pos, v, h.cusp⟩
  obtain ⟨⟨y₀, hy₀, hκ⟩, hco⟩ := h.fct
  choose gj hgj using hne
  obtain ⟨x, hx⟩ := exists_forall_placeComponent_eq A (Function.update gj i g)
  have c1 := coF_scalar_mul (c : k) (v : G k n → ℂ) (zI A i z) (η (zI A i z)) (fun g => descentField1 _ g) (n - 1 - 0) (y₀ * jE x)
  have e1 : blockScalarDiagonal n (zI A i z) * (y₀ * jE x) = y₀ * jE (A.infinitePlaceEmbedding₃ i (blockScalarDiagonal n z) * x) := by
    rw [map_mul, ← mul_assoc, GeneralLinearForms.Proofs₂.ConstantFormGLOne.scalarMatrix_mul_comm₂, mul_assoc y₀, ← jA_dia_eq_dia_zI]; rfl
  have c2 : co (c : k) 0 v (y₀ * jE (A.infinitePlaceEmbedding₃ i (blockScalarDiagonal n z) * x)) = η (zI A i z) * co (c : k) 0 v (y₀ * jE x) := by
    rw [← e1]; exact c1
  rw [hco _ _ hy₀, hco _ _ hy₀] at c2
  have p1 : ∀ j, W j (A.gI j (A.infinitePlaceEmbedding₃ i (blockScalarDiagonal n z) * x)) = if j = i then W i (blockScalarDiagonal n z * g) else W j (gj j) := by
    intro j
    rw [map_mul, gI_jI_eq_ite, hx j]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Function.update_of_ne hj]
  have p2 : ∀ j, W j (A.gI j x) = if j = i then W i g else W j (gj j) := by
    intro j
    rw [hx j]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Function.update_of_ne hj]
  simp only [p1, p2] at c2
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun j => if j = i then W i g else W j (gj j)) (Finset.mem_univ i)] at c2
  simp only [if_true] at c2
  have q : ∏ j ∈ Finset.univ.erase i, (if j = i then W i (blockScalarDiagonal n z * g) else W j (gj j)) = ∏ j ∈ Finset.univ.erase i, W j (gj j) :=
    Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
  have q' : ∏ j ∈ Finset.univ.erase i, (if j = i then W i g else W j (gj j)) = ∏ j ∈ Finset.univ.erase i, W j (gj j) :=
    Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
  rw [q, q'] at c2
  have hR : ∏ j ∈ Finset.univ.erase i, W j (gj j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hgj j
  have c3 : W i (blockScalarDiagonal n z * g) = η (zI A i z) * W i g := by
    have : κ y₀ * (∏ j ∈ Finset.univ.erase i, W j (gj j)) * W i (blockScalarDiagonal n z * g) = κ y₀ * (∏ j ∈ Finset.univ.erase i, W j (gj j)) * (η (zI A i z) * W i g) := by
      linear_combination c2
    exact mul_left_cancel₀ (mul_ne_zero hκ hR) this
  rw [c3, norm_mul, hη.abs _, one_mul]

end GeneralLinearForms.Proofs₂.UnitarityCentralCharacter
