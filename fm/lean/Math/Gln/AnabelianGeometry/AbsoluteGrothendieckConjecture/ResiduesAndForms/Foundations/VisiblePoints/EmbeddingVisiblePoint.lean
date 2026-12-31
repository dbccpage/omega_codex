import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.FunctionFieldPresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Main

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem map_mvPolynomial_eval_comp {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    (g : R →+* A) (f : A →+* B) {n : ℕ} (v : Fin n → A) (P : MvPolynomial (Fin n) R) :
    f (eval₂ g v P) = eval₂ (f.comp g) (fun j => f (v j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C, RingHom.comp_apply]
  | add p q hp hq => rw [eval₂_add, eval₂_add, map_add, hp, hq]
  | mul_X p j hp => rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, map_mul, hp]

theorem t2a_emb {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) {d : ℕ} {HH : Type} [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
    {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y]
    {u : Y → Fin (d + 1) → HH} {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}
    (h : isHyperplaneMomentData K d HH D' u M x) (Ω : Type) [Field Ω] [Algebra HH Ω]
    (k0 : Type) [Field k0] [Algebra k0 Ω] (a : Fin (d + 1)) (c : K →+* k0)
    (hc : ∀ c0, algebraMap k0 Ω (c c0) = algebraMap HH Ω (extensionConstHom K d HH c0))
    (th : Fin (d + 1) → k0)
    (hth : ∀ l, l ≠ a → algebraMap k0 Ω (th l) = algebraMap HH Ω (extensionVar K d HH l)) (y : Y)
    (σ : IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))) →ₐ[k0] Ω)
    (hσ : ∀ z : IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))),
      (z : Ω) = algebraMap HH Ω (extensionVar K d HH a) → σ z = algebraMap HH Ω (extensionVar K d HH a)) :
    ∃ y' : Y, ∀ j, σ ⟨algebraMap HH Ω (u y j), IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ =
      algebraMap HH Ω (u y' j) := by
  classical
  let F := IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j)))
  have hvF : ∀ j, algebraMap HH Ω (u y j) ∈ F :=
    fun j => IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩
  let vF : Fin (d + 1) → F := fun j => ⟨algebraMap HH Ω (u y j), hvF j⟩
  let Q : Fin (d + 1) → Ω := fun j => σ (vF j)
  have hQ0 : Q 0 = 1 := by
    have : vF 0 = 1 := Subtype.ext (by simp [vF, h.2.2.1 y])
    simp only [Q, this, map_one]
  have hua : algebraMap HH Ω (u y a) ≠ 0 := (map_ne_zero _).mpr (h.2.2.2.1 y a)
  have hθ := congrArg (algebraMap HH Ω) (h.2.2.2.2.2.2.2.2.2.2 y)
  rw [map_sum, map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hθ
  have heq : algebraMap HH Ω (extensionVar K d HH a) =
      -(∑ l ∈ Finset.univ.erase a, algebraMap k0 Ω (th l) * algebraMap HH Ω (u y l)) /
        algebraMap HH Ω (u y a) := by
    rw [eq_div_iff hua]
    have e : ∑ l ∈ Finset.univ.erase a, algebraMap k0 Ω (th l) * algebraMap HH Ω (u y l) =
        ∑ l ∈ Finset.univ.erase a, algebraMap HH Ω (extensionVar K d HH l * u y l) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [hth l (Finset.ne_of_mem_erase hl), map_mul]
    rw [e, map_mul] at *
    linear_combination hθ
  have htF : algebraMap HH Ω (extensionVar K d HH a) ∈ F := by
    rw [heq]
    exact div_mem (neg_mem (sum_mem fun l _ => mul_mem (F.algebraMap_mem _) (hvF l))) (hvF a)
  let θF : Fin (d + 1) → F := fun l =>
    if l = a then ⟨algebraMap HH Ω (extensionVar K d HH a), htF⟩ else algebraMap k0 F (th l)
  have hθF : ∀ l, (θF l : Ω) = algebraMap HH Ω (extensionVar K d HH l) := by
    intro l
    by_cases hl : l = a
    · subst hl; simp [θF]
    · simp only [θF, hl, if_false]
      exact hth l hl
  have hσθ : ∀ l, σ (θF l) = algebraMap HH Ω (extensionVar K d HH l) := by
    intro l
    by_cases hl : l = a
    · subst hl
      exact hσ _ (hθF l)
    · have : θF l = algebraMap k0 F (th l) := by simp [θF, hl]
      rw [this, AlgHom.commutes]
      exact hth l hl
  have hsumF : ∑ l, θF l * vF l = 0 := by
    apply Subtype.ext
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, hθF, vF,
      IntermediateField.coe_zero]
    have := congrArg (algebraMap HH Ω) (h.2.2.2.2.2.2.2.2.2.2 y)
    rw [map_sum, map_zero] at this
    simpa only [map_mul] using this
  have hQθ : ∑ j, algebraMap HH Ω (extensionVar K d HH j) * Q j = 0 := by
    have := congrArg σ hsumF
    rw [map_sum, map_zero] at this
    simpa only [map_mul, hσθ] using this
  have hσc : ((σ : F →+* Ω).comp ((algebraMap k0 F).comp c)) =
      (algebraMap HH Ω).comp (extensionConstHom K d HH) := by
    ext c0
    simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.commutes, hc]
  have hPQ : ∀ (n : ℕ) (P : MvPolynomial (Fin (d + 1)) K), P.IsHomogeneous n →
      eval₂ (extensionConstHom K d HH) (u y) P = 0 →
      eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) Q P = 0 := by
    intro n P _ hP
    have e1 := map_mvPolynomial_eval_comp ((algebraMap k0 F).comp c) (σ : F →+* Ω) vF P
    rw [hσc] at e1
    have hz : eval₂ ((algebraMap k0 F).comp c) vF P = 0 := by
      apply Subtype.ext
      have e2 := map_mvPolynomial_eval_comp ((algebraMap k0 F).comp c) (F.val : F →+* Ω) vF P
      have e3 : (F.val : F →+* Ω).comp ((algebraMap k0 F).comp c) =
          (algebraMap HH Ω).comp (extensionConstHom K d HH) := by
        ext c0
        simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, IntermediateField.coe_val]
        exact hc c0
      rw [e3] at e2
      have e4 := map_mvPolynomial_eval_comp (extensionConstHom K d HH) (algebraMap HH Ω) (u y) P
      rw [hP, map_zero] at e4
      simp only [IntermediateField.coe_zero]
      exact e2.trans (by simpa [vF] using e4.symm)
    calc eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) Q P
        = (σ : F →+* Ω) (eval₂ ((algebraMap k0 F).comp c) vF P) := e1.symm
      _ = 0 := by rw [hz, map_zero]
  have hQne : Q ≠ 0 := fun h0 => by
    have := congrFun h0 0
    rw [hQ0] at this
    exact one_ne_zero this
  obtain ⟨y', c', hc'⟩ := hyperplaneSectionPoints_holds K hK d HH D' Y u M Γ x h Ω Q hQne hQθ y hPQ
  have hc1 : c' = 1 := by
    have := hc' 0
    rw [hQ0, h.2.2.1 y', map_one, mul_one] at this
    exact this.symm
  refine ⟨y', fun j => ?_⟩
  have := hc' j
  rw [hc1, one_mul] at this
  exact this

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
