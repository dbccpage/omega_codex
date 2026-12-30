import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraPolynomial.PolynomialFromRelation

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Matrix
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem eq_sum_inv_mulVec_smul_mulVec_vm {S : Type} [Field S] (B : Matrix (Fin r) (Fin r) S) (hB : IsUnit B.det)
    (w : Fin r → S) {R : Type} [CommRing R] (φ : R →+* S) :
    w = ∑ i, (B⁻¹ *ᵥ w) i • B *ᵥ vectorMapRingHom φ (Pi.single i 1) := by
  calc w = B *ᵥ (B⁻¹ *ᵥ w) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
    _ = B *ᵥ ∑ i, (B⁻¹ *ᵥ w) i • Pi.single i 1 := by
        congr 1; funext k; simp [Finset.sum_apply, Pi.single_apply]
    _ = _ := by rw [mulVec_sum_smul]; simp only [vm_single_one]

theorem span_mulVec_vm_growth_space (hGr : GradedOrGrowthStatement CC μ0 r) (hLink : LinkStatement CC μ0 r) (hDec : WeightZeroOneDecomposition CC μ0 r)
    (y y' : Point CC μ0 r) {R : Type} [CommRing R] (ι : R →+* y.Ψ) (φ : R →+* y'.Ψ)
    (al : CC →+* R) (D : R → R) (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) (Fin r) y.Ψ)
    (B' : Matrix (Fin r) (Fin r) y'.Ψ) (hle : ∀ f, ‖φ f‖ ≤ ‖ι f‖)
    (hιal : ∀ c, ι (al c) = algebraMap CC y.Ψ c) (hφal : ∀ c, φ (al c) = algebraMap CC y'.Ψ c)
    (hιD : ∀ f, ι (D f) = y.D (ι f)) (hφD : ∀ f, φ (D f) = y'.D (φ f))
    (hB : y.Gauge B (A.map ι)) (hB' : y'.Gauge B' (A.map φ))
    (Γ : Finset CC) (x : CC) (lam : ℝ) (hlam : 0 < lam) (hμ : μ0 ≤ lam) (hsep : IsSeparatedPointSet Γ lam)
    (hx : x ∈ Γ) (hact : y.Acts Γ lam)
    (M : CC → Matrix (Fin r) (Fin r) R) (hM1 : ∀ w, ∑ x' ∈ Γ, M x' *ᵥ w = w)
    (hMG : ∀ x' ∈ Γ, ∀ w, B *ᵥ vectorMapRingHom ι (M x' *ᵥ w) ∈ y.GrowthSpace₂ x' lam)
    {m : ℕ} (n : Fin m → Fin r → R) (hnN : ∀ j, ∃ u, n j = M x *ᵥ u)
    (hNn : ∀ u, M x *ᵥ u ∈ Submodule.span R (Set.range n)) :
    (Submodule.span y'.Ψ (Set.range (fun j => B' *ᵥ vectorMapRingHom φ (n j))) : Set (Fin r → y'.Ψ)) =
      y'.GrowthSpace₂ x lam := by
  obtain ⟨_, hW, _, _, _⟩ := hGr y'
  obtain ⟨W, hWeq⟩ := hW x lam hμ
  have hL := hLink y y' R ι φ al D A B B' hle hιal hφal hιD hφD hB hB'
  have hmem : ∀ x' ∈ Γ, ∀ w, B' *ᵥ vectorMapRingHom φ (M x' *ᵥ w) ∈ y'.GrowthSpace₂ x' lam :=
    fun x' hx' w => hL.2 x' lam _ (hMG x' hx' w)
  have hspanR : ∀ u, B' *ᵥ vectorMapRingHom φ (M x *ᵥ u) ∈
      Submodule.span y'.Ψ (Set.range (fun j => B' *ᵥ vectorMapRingHom φ (n j))) := by
    intro u
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hNn u)
    exact (Submodule.mem_span_range_iff_exists_fun y'.Ψ).2
      ⟨fun i => φ (c i), by rw [← hc, mulVec_vm_sum_smul]⟩
  apply Set.Subset.antisymm
  · rw [← hWeq]
    refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨j, rfl⟩
    obtain ⟨u, hu⟩ := hnN j
    show B' *ᵥ vectorMapRingHom φ (n j) ∈ (W : Set (Fin r → y'.Ψ))
    rw [hWeq, hu]
    exact hmem x hx u
  · intro w hw
    have hact' := hL.1 Γ lam hlam hμ hact
    obtain ⟨e, -, he⟩ := hDec y' Γ lam hlam hμ hsep hact'
    obtain ⟨-, hefix, -, hekill, -⟩ := he x hx
    have key : ∀ u, e x (B' *ᵥ vectorMapRingHom φ u) ∈
        Submodule.span y'.Ψ (Set.range (fun j => B' *ᵥ vectorMapRingHom φ (n j))) := by
      intro u
      have hu : B' *ᵥ vectorMapRingHom φ u = ∑ x' ∈ Γ, B' *ᵥ vectorMapRingHom φ (M x' *ᵥ u) := by
        conv_lhs => rw [← hM1 u]
        rw [vm_sum, Matrix.mulVec_sum]
      rw [hu, map_sum]
      refine Submodule.sum_mem _ fun x' hx' => ?_
      by_cases hxx : x' = x
      · subst hxx
        rw [hefix _ (hmem x' hx u)]
        exact hspanR u
      · rw [hekill x' lam le_rfl (hsep x hx x' hx' (Ne.symm hxx)) _ (hmem x' hx' u)]
        exact Submodule.zero_mem _
    have h3 : e x w = ∑ i, (B'⁻¹ *ᵥ w) i • e x (B' *ᵥ vectorMapRingHom φ (Pi.single i 1)) := by
      conv_lhs => rw [eq_sum_inv_mulVec_smul_mulVec_vm B' hB'.1 w φ]
      rw [map_sum]
      simp_rw [map_smul]
    rw [← hefix w hw, SetLike.mem_coe, h3]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (key _)

end
end AbsoluteGrothendieck.DifferentialModuleFamily
