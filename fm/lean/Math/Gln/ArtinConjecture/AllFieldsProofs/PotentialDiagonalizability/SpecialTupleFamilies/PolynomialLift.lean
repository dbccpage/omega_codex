import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RationalDatumEndFibres
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability Polynomial
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ}

theorem red_val (Xk : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hP : Xk.ExactPositionPoint st h) (ψ : SpecialFibreComponents E) (i : Fin (N + 1)) :
    ((Xk.red st h ψ i).val).map Xk.S.subtype = (h i).val.map (PadicHodge.red ψ) := by
  have m1 : ∀ a b, PadicHodge.red ψ ((h i).val a b) ∈ Xk.S := fun a b => Xk.redS ψ _ (hP.1 i a b).1
  have m2 : ∀ a b, PadicHodge.red ψ (((h i)⁻¹ : GL (Fin n) (IntegersTensorAinf E)).val a b) ∈ Xk.S := fun a b =>
    Xk.redS ψ _ (hP.1 i a b).2
  have ex : ∃ g : GL (Fin n) Xk.S, g.val.map Xk.S.subtype = (h i).val.map (PadicHodge.red ψ) := by
    refine ⟨⟨Matrix.of fun a b => ⟨_, m1 a b⟩, Matrix.of fun a b => ⟨_, m2 a b⟩, ?_, ?_⟩, ?_⟩
    · have := congrArg (·.map (PadicHodge.red ψ)) (h i).mul_inv
      simp only [Matrix.map_mul] at this
      rw [Matrix.map_one _ (map_zero _) (map_one _)] at this
      ext a b
      apply Subtype.ext
      have := congrFun (congrFun this a) b
      simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.of_apply, Matrix.coe_units_inv] at this ⊢
      push_cast
      rw [this]; split_ifs <;> rfl
    · have := congrArg (·.map (PadicHodge.red ψ)) (h i).inv_mul
      simp only [Matrix.map_mul] at this
      rw [Matrix.map_one _ (map_zero _) (map_one _)] at this
      ext a b
      apply Subtype.ext
      have := congrFun (congrFun this a) b
      simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.of_apply, Matrix.coe_units_inv] at this ⊢
      push_cast
      rw [this]; split_ifs <;> rfl
    · ext a b; rfl
  exact Classical.epsilon_spec ex

theorem lift_one (Xk : DistinguishedElementData 𝒦 E)
    (L : ∀ b : SpecialFibreComponents E → Fl p, (∀ ψ, b ψ ∈ Xk.S) → ∃ r ∈ BreuilKisinCoeffSubmodule 𝒦 E Xk.u, ∀ ψ, PadicHodge.red ψ r = b ψ)
    (b : SpecialFibreComponents E → Polynomial Xk.S) (r₀ r₁ : IntegersTensorAinf E)
    (h₀ : r₀ ∈ BreuilKisinCoeffSubmodule 𝒦 E Xk.u) (h₁ : r₁ ∈ BreuilKisinCoeffSubmodule 𝒦 E Xk.u)
    (e₀ : ∀ ψ, (((b ψ).eval 0 : Xk.S) : Fl p) = PadicHodge.red ψ r₀) (e₁ : ∀ ψ, (((b ψ).eval 1 : Xk.S) : Fl p) = PadicHodge.red ψ r₁) :
    ∃ r : Polynomial (IntegersTensorAinf E), (∀ k, r.coeff k ∈ BreuilKisinCoeffSubmodule 𝒦 E Xk.u) ∧
      (∀ ψ, r.map (PadicHodge.red ψ).toRingHom = (b ψ).map Xk.S.subtype) ∧ r.eval 0 = r₀ ∧ r.eval 1 = r₁ := by
  have fin : Finite (SpecialFibreComponents E) := (PadicHodge.coeffAinfFacts_holds (p := p)).fin E inferInstance
  have _ := Fintype.ofFinite (SpecialFibreComponents E)
  choose c hc hcr using fun k : ℕ => L (fun ψ => ((b ψ).coeff k : Fl p)) fun ψ => ((b ψ).coeff k).2
  let D : ℕ := Finset.univ.sup fun ψ => (b ψ).natDegree
  let q : Polynomial (IntegersTensorAinf E) := ∑ k ∈ Finset.range (D + 1), C (c k) * Polynomial.X ^ k
  have qc : ∀ k, q.coeff k = if k < D + 1 then c k else 0 := fun k => by
    simp only [q, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  have qm : ∀ k, q.coeff k ∈ BreuilKisinCoeffSubmodule 𝒦 E Xk.u := fun k => by
    rw [qc]; split_ifs
    · exact hc k
    · exact zero_mem _
  have qr : ∀ ψ, q.map (PadicHodge.red ψ).toRingHom = (b ψ).map Xk.S.subtype := fun ψ => by
    ext k
    rw [coeff_map, coeff_map, qc]
    split_ifs with hk
    · exact hcr k ψ
    · have : (b ψ).natDegree < k := lt_of_le_of_lt
        ((Finset.le_sup (f := fun ψ => (b ψ).natDegree) (Finset.mem_univ ψ))) (by omega)
      rw [coeff_eq_zero_of_natDegree_lt this, map_zero, map_zero]
  have ev : ∀ (a : IntegersTensorAinf E), ∀ ψ, PadicHodge.red ψ (q.eval a) = ((b ψ).map Xk.S.subtype).eval (PadicHodge.red ψ a) := fun a ψ => by
    rw [← qr ψ, eval_map]; exact (eval₂_hom (PadicHodge.red ψ).toRingHom a).symm
  have evS : ∀ (x : Xk.S) ψ, ((b ψ).map Xk.S.subtype).eval (x : Fl p) = (((b ψ).eval x : Xk.S) : Fl p) :=
    fun x ψ => by rw [eval_map]; exact eval₂_hom Xk.S.subtype x
  refine ⟨q + C (r₀ - q.eval 0) * (1 - Polynomial.X) + C (r₁ - q.eval 1) * Polynomial.X, fun k => ?_, fun ψ => ?_, ?_, ?_⟩
  · have e0 : q.eval 0 ∈ BreuilKisinCoeffSubmodule 𝒦 E Xk.u := by rw [← coeff_zero_eq_eval_zero]; exact qm 0
    have e1 : q.eval 1 ∈ BreuilKisinCoeffSubmodule 𝒦 E Xk.u := by
      rw [eval_eq_sum_range]; exact Submodule.sum_mem _ fun k _ => by simpa using qm k
    simp only [coeff_add, mul_sub, mul_one, coeff_sub, coeff_C, coeff_C_mul, coeff_X]
    refine add_mem (add_mem (qm k) (sub_mem ?_ ?_)) ?_
    · split_ifs <;> simp [sub_mem h₀ e0]
    · split_ifs <;> simp [sub_mem h₀ e0]
    · split_ifs <;> simp [sub_mem h₁ e1]
  · have z0 : PadicHodge.red ψ (r₀ - q.eval 0) = 0 := by
      rw [map_sub, ev, map_zero, ← e₀ ψ, ← evS 0 ψ]; simp
    have z1 : PadicHodge.red ψ (r₁ - q.eval 1) = 0 := by
      rw [map_sub, ev, map_one, ← e₁ ψ, ← evS 1 ψ]; simp
    rw [Polynomial.map_add, Polynomial.map_add, qr, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at z0 z1 ⊢
    rw [z0, z1]; simp
  · simp
  · simp

theorem lift_fam (Xk : DistinguishedElementData 𝒦 E)
    (L : ∀ b : SpecialFibreComponents E → Fl p, (∀ ψ, b ψ ∈ Xk.S) → ∃ r ∈ BreuilKisinCoeffSubmodule 𝒦 E Xk.u, ∀ ψ, PadicHodge.red ψ r = b ψ)
    (st : Fin N → SgK 𝒦 E × ℕ) (h h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hP : Xk.ExactPositionPoint st h) (hP' : Xk.ExactPositionPoint st h')
    (H : SpecialFibreComponents E → Fin (N + 1) → GL (Fin n) (Polynomial Xk.S))
    (e0 : ∀ ψ i, (H ψ i).val.map (Polynomial.eval 0) = (Xk.red st h ψ i).val)
    (e1 : ∀ ψ i, (H ψ i).val.map (Polynomial.eval 1) = (Xk.red st h' ψ i).val) :
    ∃ t : Fin (N + 1) → Matrix (Fin n) (Fin n) (Polynomial (IntegersTensorAinf E)),
      (∀ i a b k, (t i a b).coeff k ∈ BreuilKisinCoeffSubmodule 𝒦 E Xk.u) ∧
      (∀ i ψ, (t i).map (mapRingHom (PadicHodge.red ψ).toRingHom) = (H ψ i).val.map (mapRingHom Xk.S.subtype)) ∧
      (∀ i, (t i).map (evalRingHom 0) = (h i).val) ∧ (∀ i, (t i).map (evalRingHom 1) = (h' i).val) := by
  have E0 : ∀ i a b ψ, ((((H ψ i).val a b).eval 0 : Xk.S) : Fl p) = PadicHodge.red ψ ((h i).val a b) := fun i a b ψ => by
    have := congrFun (congrFun (e0 ψ i) a) b
    rw [Matrix.map_apply] at this
    rw [this]
    exact congrFun (congrFun (red_val Xk st h hP ψ i) a) b
  have E1 : ∀ i a b ψ, ((((H ψ i).val a b).eval 1 : Xk.S) : Fl p) = PadicHodge.red ψ ((h' i).val a b) := fun i a b ψ => by
    have := congrFun (congrFun (e1 ψ i) a) b
    rw [Matrix.map_apply] at this
    rw [this]
    exact congrFun (congrFun (red_val Xk st h' hP' ψ i) a) b
  choose r r1 r2 r3 r4 using fun (i : Fin (N + 1)) (a b : Fin n) =>
    lift_one Xk L (fun ψ => (H ψ i).val a b) _ _ (hP.1 i a b).1 (hP'.1 i a b).1 (E0 i a b) (E1 i a b)
  refine ⟨fun i => Matrix.of (r i), fun i a b k => r1 i a b k, fun i ψ => ?_, fun i => ?_, fun i => ?_⟩
  · refine Matrix.ext fun a b => ?_; exact r2 i a b ψ
  · ext a b; exact r3 i a b
  · ext a b; exact r4 i a b
end ArtinAllFieldsProofs.RationalDatumEndFibres
