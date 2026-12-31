import Gln.ForMathlib.LinearAlgebra.Determinant.Bounds
import Gln.ForMathlib.LinearAlgebra.Determinant.Pivoting
import Gln.ForMathlib.LinearAlgebra.Rank.Basic
later_mathlib

open Module Set Submodule

variable {K V F Γ ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Module.exists_basis_coe_eq_comp [Fintype κ] [FiniteDimensional K V] {a : ι → V}
    (spans : ⊤ ≤ span K (range a)) (card : Fintype.card κ = finrank K V) :
    ∃ (e : Basis κ K V) (p : κ → ι), ⇑e = a ∘ p :=
  have ⟨p, independent, top⟩ :=
    exists_linearIndependent_comp_of_span_eq (top_unique spans) (by simpa)
  ⟨.mk independent top.ge, p, Basis.coe_mk ..⟩

theorem Matrix.det_smul_eq_sum_adjugate_smul {R : Type*} [CommRing R] [Module R V] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) (v : ι → V) (j : ι) :
    A.det • v j = ∑ l, A.adjugate l j • ∑ i, A i l • v i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, mul_comm, ← Matrix.mul_apply, mul_adjugate, Matrix.one_apply]

namespace Module.Basis

theorem exists_forall_mem_of_span_eq_top [Finite ι] (e : Basis ι K V) {s : Set V}
    (spans : span K s = ⊤) :
    ∃ b : Basis ι K V, ∀ i, b i ∈ s := by
  have := e.finiteDimensional_of_finite
  have := Fintype.ofFinite ι
  obtain ⟨b, p, hb⟩ : ∃ (b : Basis ι K V) (p : ι → s), ⇑b = (↑) ∘ p :=
    exists_basis_coe_eq_comp (by simp [spans]) (finrank_eq_card_basis e).symm
  exact ⟨b, by simp [hb]⟩

variable [Fintype ι] [DecidableEq ι]

section Ring

variable {R : Type*} [CommRing R] [Module R V] (e : Basis ι R V)

theorem det_update (b : Basis ι R V) (i : ι) (x : V) :
    e.det (Function.update b i x) = e.det b * b.repr x i := by
  rw [e.det.eq_smul_basis_det b, AlternatingMap.smul_apply, AlternatingMap.smul_apply, b.det_self,
    b.det_apply, b.toMatrix_update, b.toMatrix_self, ← Matrix.cramer_apply]
  simp

theorem det_smul_eq_sum (θ : ι → V) (x : V) :
    e.det θ • x = ∑ l, e.det (Function.update θ l x) • θ l := by
  refine e.ext_elem fun i ↦ ?_
  simpa [det_apply, toMatrix_update, Matrix.mulVec, dotProduct, Matrix.cramer_apply, toMatrix_apply,
    mul_comm] using congrFun ((e.toMatrix θ).mulVec_cramer (e.repr x)).symm i

end Ring

variable (e : Basis ι K V)

theorem det_mem_and_det_smul_eq_sum {φ : ι → Dual K V} {O : Subring K} {θ : ι → V} {x : V}
    (det_eq : (Matrix.of fun b a ↦ φ b (e a)).det = 1) (hθ : ∀ l b, φ b (θ l) ∈ O)
    (hx : ∀ b, φ b x ∈ O) :
    e.det θ ∈ O ∧ ∃ c : ι → K, (∀ l, c l ∈ O) ∧ e.det θ • x = ∑ l, c l • θ l := by
  have det_mem (θ : ι → V) (hθ : ∀ l b, φ b (θ l) ∈ O) : e.det θ ∈ O := by
    rw [e.det_apply, ← one_mul (Matrix.det _), ← det_eq, ← Matrix.det_mul]
    refine Matrix.det_mem_of_forall_mem fun b l ↦ ?_
    have value := hθ l b
    rw [← e.sum_toMatrix_smul_self θ l] at value
    simpa [Matrix.mul_apply, mul_comm, -sum_toMatrix_smul_self] using value
  have replaced (l : ι) : e.det (Function.update θ l x) ∈ O :=
    det_mem _ <| (Function.forall_update_iff θ fun _ y ↦ ∀ b, φ b y ∈ O).2 ⟨hx, fun k _ ↦ hθ k⟩
  exact ⟨det_mem θ hθ, _, replaced, e.det_smul_eq_sum θ x⟩

theorem exists_coe_eq {x : ι → V} (ne : e.det x ≠ 0) : ∃ b : Basis ι K V, ⇑b = x :=
  have ⟨independent, spans⟩ := e.is_basis_iff_det.2 ne.isUnit
  ⟨.mk independent spans.ge, Basis.coe_mk ..⟩

end Module.Basis

section Largest

variable [CommGroupWithZero Γ] [LinearOrder Γ] [PosMulStrictMono Γ] [ZeroLEOneClass Γ]
  [FunLike F K Γ] [MonoidWithZeroHomClass F K Γ] (v : F) [Fintype κ] [DecidableEq κ] {w : ι → Γ}

variable [Finite ι]

theorem Module.exists_basis_subfamily_weighted_repr_le {a : ι → V} (spans : ⊤ ≤ span K (range a))
    (card : Fintype.card κ = finrank K V) (hw : ∀ i, 0 < w i) :
    ∃ (b : Basis κ K V) (p : κ → ι), ⇑b = a ∘ p ∧ ∀ i j, v (b.repr (a i) j) * w i ≤ w (p j) := by
  have : FiniteDimensional K V := ⟨fg_def.2 ⟨_, finite_range a, top_le_iff.1 spans⟩⟩
  obtain ⟨e, p₀, he⟩ := exists_basis_coe_eq_comp spans card
  have : Nonempty (κ → ι) := ⟨p₀⟩
  obtain ⟨p, largest⟩ := Finite.exists_max fun p : κ → ι ↦ v (e.det (a ∘ p)) * ∏ j, w (p j)
  have pos : 0 < v (e.det (a ∘ p)) * ∏ j, w (p j) :=
    (largest p₀).trans_lt' (by simpa [← he, e.det_self] using Finset.prod_pos fun j _ ↦ hw (p₀ j))
  obtain ⟨b, hb⟩ := e.exists_coe_eq (x := a ∘ p) fun zero ↦ by simp [zero] at pos
  refine ⟨b, p, hb, fun i j ↦ le_of_mul_le_mul_left ?_ pos⟩
  let q := Function.update p j i
  have det_eq : e.det (a ∘ q) = e.det (a ∘ p) * b.repr (a i) j := by
    rw [Function.comp_update, ← hb, e.det_update]
  have weight_eq : (∏ l, w (q l)) * w (p j) = (∏ l, w (p l)) * w i := by
    simp only [q, Function.apply_update fun _ ↦ w, Finset.prod_update_of_mem (Finset.mem_univ j),
      Fintype.prod_eq_mul_prod_compl j fun l ↦ w (p l), Finset.compl_eq_univ_sdiff]
    ac_rfl
  calc (v (e.det (a ∘ p)) * ∏ l, w (p l)) * (v (b.repr (a i) j) * w i)
      = w (p j) * (v (e.det (a ∘ q)) * ∏ l, w (q l)) := by
        rw [mul_comm (w (p j)), mul_assoc _ _ (w (p j)), weight_eq, det_eq, map_mul]
        ac_rfl
    _ ≤ _ := (mul_le_mul_of_nonneg_left (largest q) (hw _).le).trans_eq (mul_comm ..)

theorem Module.exists_linearIndependent_weighted_coeff_le (a : ι → V) (hw : ∀ i, 0 < w i) :
    ∃ (ρ : Fin (finrank K (span K (range a))) → Dual K V) (p : Fin _ → ι),
      LinearIndependent K (a ∘ p) ∧
        ∀ i, (∀ j, v (ρ j (a i)) * w i ≤ w (p j)) ∧ a i = ∑ j, ρ j (a i) • a (p j) := by
  let W := span K (range a)
  let a' (i : ι) : W := ⟨a i, subset_span (mem_range_self i)⟩
  have spans : span K (range a') = ⊤ := (span_range_subtype_eq_top_iff W _).2 rfl
  obtain ⟨b, p, hb, small⟩ :=
    exists_basis_subfamily_weighted_repr_le v spans.ge (Fintype.card_fin _) hw
  choose ρ extension using fun j ↦ (b.coord j).exists_extend
  have coord_eq (i j) : ρ j (a i) = b.repr (a' i) j := congr($(extension j) (a' i))
  have independent : LinearIndependent K (a' ∘ p) := hb ▸ b.linearIndependent
  refine ⟨ρ, p, independent.map' W.subtype W.ker_subtype, fun i ↦ ?_⟩
  simp only [coord_eq]
  exact ⟨small i, by simpa [hb, a'] using congrArg W.subtype (b.sum_repr (a' i)).symm⟩

theorem Module.exists_basis_dual_entries_weighted_le {φ : V →ₗ[K] ι → K} (hφ : Function.Injective φ)
    (card : Fintype.card κ = finrank K V) (hw : ∀ i, 0 < w i) :
    ∃ (b : Basis κ K V) (p : κ → ι), (∀ j i, v (φ (b j) i) * w i ≤ w (p j)) ∧
      ∀ j l, φ (b j) (p l) = if j = l then 1 else 0 := by
  have : FiniteDimensional K V := .of_injective φ hφ
  let ℓ (i : ι) : Dual K V := .proj i ∘ₗ φ
  have spans : span K (range ℓ) = ⊤ := span_eq_top_of_ne_zero fun x ne ↦ by
    simpa [ℓ] using Function.ne_iff.1 ((map_ne_zero_iff φ hφ).2 ne)
  obtain ⟨B, p, hB, small⟩ :=
    exists_basis_subfamily_weighted_repr_le v spans.ge (card.trans Subspace.dual_finrank_eq.symm) hw
  let b := B.dualBasis.map (evalEquiv K V).symm
  have entry (j i) : φ (b j) i = B.repr (ℓ i) j := by
    change ℓ i (b j) = _
    simp [b]
  refine ⟨b, p, fun j i ↦ by simpa only [entry] using small i j, fun j l ↦ ?_⟩
  rw [entry, show ℓ (p l) = B l from congrFun hB.symm l, B.repr_self_apply]
  exact if_congr eq_comm rfl rfl

theorem Matrix.exists_abs_inv_mul_le_one {A : Matrix κ ι K} (hA : LinearIndependent K A.row) :
    ∃ p : κ → ι, (A.submatrix id p).det ≠ 0 ∧ ∀ j i, v (((A.submatrix id p)⁻¹ * A) j i) ≤ 1 := by
  obtain ⟨b, p, small, dual⟩ := exists_basis_dual_entries_weighted_le v (φ := A.vecMulLinear)
    (vecMul_injective_iff.2 hA) (finrank_fintype_fun_eq_card K).symm fun _ ↦ zero_lt_one
  have inverse : Matrix.of b * A.submatrix id p = 1 := Matrix.ext dual
  exact ⟨p, det_ne_zero_of_left_inverse
    inverse, by simpa only [inv_eq_left_inv inverse, mul_one] using! small⟩

end Largest

variable {ι' : Type*} [Finite ι] [Finite ι'] [Fintype κ] [DecidableEq κ] (ω : ι → Dual K V)
  {η : ι' → Dual K V} (separates : ∀ x, (∀ i, η i x = 0) → x = 0)
  (card : Fintype.card κ = finrank K V)
include separates card

theorem Module.exists_basis_coord_mem_range : ∃ e : Basis κ K V,
    ∀ a, e.coord a ∈ range ω ∨ e.coord a ∈ range η ∧ ∀ i, ω i (e a) = 0 := by
  classical
  have injective : Function.Injective (LinearMap.pi (Sum.elim ω η)) :=
    (injective_iff_map_eq_zero _).2 fun x zero ↦ separates x fun i ↦ congrFun zero (.inr i)
  let v : Valuation K NNReal := 1
  let w : ι ⊕ ι' → NNReal := Sum.elim 2 1
  obtain ⟨e, p, best, dual⟩ : ∃ (e : Basis κ K V) (p : κ → ι ⊕ ι'),
      (∀ a i, v (Sum.elim ω η i (e a)) * w i ≤ w (p a)) ∧
        ∀ a b, Sum.elim ω η (p b) (e a) = if a = b then 1 else 0 :=
    exists_basis_dual_entries_weighted_le v injective card (by simp [w])
  refine ⟨e, fun a ↦ ?_⟩
  have coord : Sum.elim ω η (p a) = e.coord a :=
    e.ext fun b ↦ (dual b a).trans (e.repr_self_apply ..).symm
  rcases eq : p a with l | l <;> rw [eq] at coord
  · exact .inl ⟨l, coord⟩
  refine .inr ⟨⟨l, coord⟩, fun i ↦ by_contra fun ne ↦ ?_⟩
  have le : v (ω i (e a)) * 2 ≤ 1 := by simpa [w, eq] using best a (.inl i)
  simp [v, Valuation.one_apply_of_ne_zero ne] at le

theorem Module.exists_basis_det_smul_eq_sum [Nonempty κ] : ∃ (e : Basis κ K V) (j : κ),
    (∀ a, e.coord a ∈ range ω ∪ range η) ∧ ∀ (O : Subring K) (θ : κ → V), (∀ i l, ω i (θ l) ∈ O) →
      (∀ i, ∃ ψ : Dual K V, (∀ l, ψ (θ l) ∈ O) ∧
        ∀ a, (∀ i', ω i' (e a) = 0) → ψ (e a) = η i (e a)) →
      e.det θ ∈ O ∧ ∃ c : κ → K, (∀ l, c l ∈ O) ∧ e.det θ • e j = ∑ l, c l • θ l := by
  obtain ⟨e, adapted⟩ := exists_basis_coord_mem_range ω separates card
  let killed (a : κ) : Prop := ∀ i, ω i (e a) = 0
  let : LinearOrder Prop := Prop.linearOrder
  obtain ⟨j, last⟩ : ∃ j, ∀ b, killed b → killed j := Finite.exists_max killed
  refine ⟨e, j, fun a ↦ (adapted a).imp_right And.left, fun O θ integral modulo ↦ ?_⟩
  have replace (b) : ∃ φ : Dual K V, (∀ l, φ (θ l) ∈ O) ∧
      ∀ a, (killed b → killed a) → φ (e a) = e.coord b (e a) := by
    obtain ⟨i, eq⟩ | ⟨⟨i, eq⟩, hb⟩ := adapted b
    · exact ⟨ω i, integral i, fun _ _ ↦ by rw [eq]⟩
    · obtain ⟨ψ, hψ, agree⟩ := modulo i
      exact ⟨ψ, hψ, fun a imp ↦ eq ▸ agree a (imp hb)⟩
  choose φ hθ agree using replace
  have entry (a b) (imp : killed b → killed a) : φ b (e a) = (1 : Matrix κ κ K) a b :=
    (agree b a imp).trans (e.repr_self_apply ..)
  have det_eq := calc (Matrix.of fun b a ↦ φ b (e a)).det
    _ = (Matrix.of fun a b ↦ φ b (e a)).det := (Matrix.det_transpose _).symm
    _ = (1 : Matrix κ κ K).det := (Matrix.blockTriangular_one (b := killed)).det_congr entry
    _ = 1 := Matrix.det_one
  refine e.det_mem_and_det_smul_eq_sum det_eq (fun l b ↦ hθ b l) fun b ↦ ?_
  simp [entry j b (last b), Matrix.one_apply, ite_mem]
