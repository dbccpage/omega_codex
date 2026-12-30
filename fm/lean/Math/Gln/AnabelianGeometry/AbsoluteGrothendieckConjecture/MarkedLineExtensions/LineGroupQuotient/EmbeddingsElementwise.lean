import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.FieldAction

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne Polynomial
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ k} {ι : Kb k →+* Qb p} {N : Subgroup E} {KK : Type} [Field KK]
  [Algebra (Qb p) KK] {ac : Gam pr p ι →* RingAut KK} {t : KK} {m : ℕ} {x : Fin (m + 3) → E}
  {y : Fin (m + 2) → ℚ_[p]}

theorem exists_embedding_apply_eq_action (hT : IsGaloisFieldOverLine pr x p ι N ac t y) {R : Type} [Field R] (j φ : KK →+* R)
    (hφ : ∀ z ∈ (Qb p)⟮t⟯, φ z = j z) (z : KK) :
    ∃ g : Gam pr p ι, (g : E × padicAbsGaloisGroup p).2 = 1 ∧ φ z = j (ac g z) := by
  classical
  set F := (Qb p)⟮t⟯ with hF
  let O : Set KK := {w | ∃ g : Gam pr p ι, (g : E × padicAbsGaloisGroup p).2 = 1 ∧ ac g z = w}
  have hfin : O.Finite := by
    have h0 : minpoly F z ≠ 0 := minpoly.ne_zero (hT.alg z).isIntegral
    apply ((minpoly F z).rootSet_finite KK).subset
    rintro _ ⟨g, hg, rfl⟩
    let σ : KK →ₐ[F] KK := { (ac g).toRingHom with commutes' := fun f ↦ action_fixes_adjoin_of_snd_eq_one hT hg f.2 }
    rw [Polynomial.mem_rootSet_of_ne h0]
    change Polynomial.aeval (σ z) (minpoly F z) = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  set s := hfin.toFinset with hs
  let P : KK[X] := ∏ w ∈ s, (X - C w)
  have hz : z ∈ s := hfin.mem_toFinset.2 ⟨1, rfl, by rw [map_one]; rfl⟩
  have hperm : ∀ h : Gam pr p ι, (h : E × padicAbsGaloisGroup p).2 = 1 → P.map (ac h).toRingHom = P := by
    intro h hh
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_nbij' (fun w ↦ ac h w) (fun w ↦ ac h⁻¹ w) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨g, hg, rfl⟩ := hfin.mem_toFinset.1 hw
      refine hfin.mem_toFinset.2 ⟨h * g, ?_, ?_⟩
      · change (h : E × padicAbsGaloisGroup p).2 * (g : E × padicAbsGaloisGroup p).2 = 1
        rw [hh, hg, one_mul]
      · rw [map_mul]; rfl
    · intro w hw
      obtain ⟨g, hg, rfl⟩ := hfin.mem_toFinset.1 hw
      refine hfin.mem_toFinset.2 ⟨h⁻¹ * g, ?_, ?_⟩
      · change (h : E × padicAbsGaloisGroup p).2⁻¹ * (g : E × padicAbsGaloisGroup p).2 = 1
        rw [hh, hg, inv_one, one_mul]
      · rw [map_mul]; rfl
    · intro w _
      rw [map_inv]
      exact (ac h).symm_apply_apply w
    · intro w _
      rw [map_inv]
      exact (ac h).apply_symm_apply w
    · intro w _
      rfl
  have hcoef : ∀ i, P.coeff i ∈ F := by
    intro i
    apply hT.fix
    intro h hh
    have h2 := congrArg (fun q ↦ Polynomial.coeff q i) (hperm h hh)
    simpa [Polynomial.coeff_map] using h2
  have hmap : P.map φ = P.map j := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact hφ _ (hcoef i)
  have h0 : (P.map j).eval (φ z) = 0 := by
    rw [← hmap, Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.eval_prod,
      Finset.prod_eq_zero hz (by simp), map_zero]
  rw [Polynomial.eval_map, Polynomial.eval₂_finsetProd, Finset.prod_eq_zero_iff] at h0
  obtain ⟨w, hw, hw0⟩ := h0
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at hw0
  obtain ⟨g, hg, rfl⟩ := hfin.mem_toFinset.1 hw
  exact ⟨g, hg, hw0⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
