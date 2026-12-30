import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.CurveComparison

namespace AbsoluteGrothendieck.KummerClassesFrobenius.KummerConstantExtension
open AbsoluteGrothendieck.CurvePicardCorrespondences
noncomputable section

theorem algebraicIndependent_algebraMap_mul {L K σ : Type} [Field L] [Field K] [Algebra L K] {x : σ → K} (hx : AlgebraicIndependent L x)
    {c : L} (hc : c ≠ 0) : AlgebraicIndependent L (fun i : σ => algebraMap L K c * x i) := by
  have hi : Function.Injective (MvPolynomial.aeval (R := L) (fun i : σ => MvPolynomial.C c * (MvPolynomial.X i : MvPolynomial σ L))) := by
    have e : (MvPolynomial.aeval (R := L) (fun i : σ => MvPolynomial.C c⁻¹ * (MvPolynomial.X i : MvPolynomial σ L))).comp
        (MvPolynomial.aeval (R := L) (fun i : σ => MvPolynomial.C c * (MvPolynomial.X i : MvPolynomial σ L))) = AlgHom.id L _ := by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C, AlgHom.id_apply,
        MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    intro p p' hp
    have h1 := AlgHom.congr_fun e p
    have h2 := AlgHom.congr_fun e p'
    rw [AlgHom.comp_apply, AlgHom.id_apply] at h1 h2
    rw [← h1, ← h2, hp]
  have e2 : MvPolynomial.aeval (R := L) (fun i : σ => algebraMap L K c * x i) = (MvPolynomial.aeval (R := L) x).comp
      (MvPolynomial.aeval (R := L) (fun i : σ => MvPolynomial.C c * (MvPolynomial.X i : MvPolynomial σ L))) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X]
  rw [algebraicIndependent_iff_injective_aeval, e2, AlgHom.coe_comp]
  exact (algebraicIndependent_iff_injective_aeval.mp hx).comp hi

theorem algebraicIndependent_inv_mul_succ {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {θ : Fin (n + 1) → K}
    (h : AlgebraicIndependent k θ) : θ 0 ≠ 0 ∧ AlgebraicIndependent k (fun i : Fin n => (θ 0)⁻¹ * θ i.succ) := by
  have h0 : θ 0 ≠ 0 := h.ne_zero 0
  refine ⟨h0, ?_⟩
  have h1 : AlgebraicIndependent k (Sum.elim (fun i : Fin n => θ i.succ) (fun _ : Unit => θ 0)) := by
    have := h.comp (Sum.elim Fin.succ (fun _ : Unit => (0 : Fin (n + 1)))) (by
      rintro (a | a) (b | b) hab
      · simpa using hab
      · exact absurd hab (Fin.succ_ne_zero a)
      · exact absurd hab.symm (Fin.succ_ne_zero b)
      · rfl)
    convert this using 1
    funext i
    cases i <;> rfl
  have h2 := (AlgebraicIndependent.sumElim_iff.mp h1).2
  rw [← IntermediateField.algebraicIndependent_adjoin_iff] at h2
  have hm : θ 0 ∈ IntermediateField.adjoin k (Set.range fun _ : Unit => θ 0) :=
    IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
  have h3 := algebraicIndependent_algebraMap_mul h2 (c := (⟨θ 0, hm⟩ : IntermediateField.adjoin k (Set.range fun _ : Unit => θ 0))⁻¹)
    (inv_ne_zero fun e => h0 (congrArg Subtype.val e))
  exact h3.restrictScalars (algebraMap k _).injective

theorem rationalTateModule_map_bijective_of_torsion {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (hf : Function.Injective f)
    (ht : ∀ (n : ℕ) (y : B), 1 ≤ n → n • y = 0 → ∃ x : A, f x = y) (l : ℕ) [hl : Fact l.Prime] :
    Function.Bijective (RationalTateModuleMap l f) ∧ ∀ φ : RationalTateModule l A, RationalTateModuleMap l f φ ∈ IntegralTateLattice l B ↔ φ ∈ IntegralTateLattice l A := by
  have hat : ∀ (φ : RationalTateModule l A) (x : ℚ_[l]), (RationalTateModuleMap l f φ).at x = f (φ.at x) := fun _ _ => rfl
  refine ⟨⟨fun φ ψ h => RationalTateModule.ext fun x => hf (by rw [← hat, ← hat, h]), fun ψ => ?_⟩, fun φ => ?_⟩
  · obtain ⟨r, hr, h0⟩ := (ψ : VlS l B).2
    have hex : ∀ x : ℚ_[l], ∃ a : A, f a = ψ.at x := by
      intro x
      have hl1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
      have hten := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hl1).mul_const ‖x‖
      rw [zero_mul] at hten
      obtain ⟨m, hm⟩ := (hten.eventually (ge_mem_nhds hr)).exists
      refine ht (l ^ m) _ (Nat.one_le_pow _ _ hl.out.pos) ?_
      have e : (l ^ m) • ψ.at x = (ψ : VlS l B).1 ((l ^ m) • x) := (map_nsmul (ψ : VlS l B).1 _ _).symm
      rw [e]
      apply h0
      rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow]
      exact hm
    choose a ha using hex
    let φ : ℚ_[l] →+ A := AddMonoidHom.mk' a fun x y => hf (by rw [map_add, ha, ha, ha, RationalTateModule.at_add])
    refine ⟨(⟨φ, r, hr, fun x hx => hf ?_⟩ : VlS l A), RationalTateModule.ext fun x => ha x⟩
    rw [map_zero]
    exact (ha x).trans (h0 x hx)
  · exact ⟨fun h x hx => hf (by rw [← hat, h x hx, map_zero]), fun h x hx => by rw [hat, h x hx, map_zero]⟩

end
end AbsoluteGrothendieck.KummerClassesFrobenius.KummerConstantExtension
