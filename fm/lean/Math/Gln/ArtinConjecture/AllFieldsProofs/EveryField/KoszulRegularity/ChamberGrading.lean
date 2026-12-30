import Gln.ArtinConjecture.AllFields.Lifts.PrincipalSeries.IwahoriGrading
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
open Function ArtinAllFields ArtinAllFields.Loc ArtinAllFields.Top ArtinAllFields.GaloisLifts.Fn
variable {N : ℕ} {F Λ A : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F] [CommRing Λ] [CommGroup A]
  {U : Subgroup Fˣ} {q : (Fin N → Fˣ) →* A}


theorem exists_grading (hU : IsDeep Λ U) (hq : ∀ t, q t = 1 ↔ ∀ i, t i ∈ U) :
    ∃ gr : (GL (Fin N) F ⧸ Loc.iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ) →ₗ[Λ] A →₀ (GL (Fin N) F ⧸ Loc.iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ), (∀ v, ∑ e ∈ (gr v).support, gr v e = v) ∧
      ∀ t v e, gr (tor Λ U t v) (q t * e) = tor Λ U t (gr v e) := by
  obtain ⟨θ, lc, θn, θt, -⟩ := IwahoriGrading.exists_frame hU hq
  have ext {v w : (GL (Fin N) F ⧸ Loc.iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ)} (h : ∀ g, integ Λ U v g = integ Λ U w g) : v = w := integ_injective hU (funext h)
  have mem (v : (GL (Fin N) F ⧸ Loc.iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ)) : integ Λ U v ∈ framedFlagSchwartzFunctions (Fin N) Λ U := (range_integ hU).le ⟨v, rfl⟩
  have ex (f) (h : f ∈ framedFlagSchwartzFunctions (Fin N) Λ U) : ∃ v : (GL (Fin N) F ⧸ Loc.iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ), integ Λ U v = f := (range_integ hU).ge h
  have kt (t) (v : (GL (Fin N) F ⧸ Loc.iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ)) (g) : integ Λ U (tor Λ U t v) g = integ Λ U v (g * diag t⁻¹) := by rw [integ_tor hU, map_inv]
  generalize integ (ι := Fin N) Λ U = k at ext mem ex kt
  choose c h using fun v e => ex (fun g => if θ g = e then k v g else 0) ⟨lc.comp₂ (mem v).1 fun x y => if x = e then y else 0,
    fun g n m => by simp only [θn g n m, (mem v).2.1 g n m], fun g t m => by simp only [θt, (hq t).2 m, mul_one, (mem v).2.2.1 g t m],
    (mem v).2.2.2.imp fun _ h => ⟨h.1, fun _ m => h.2 (ite_ne_right_iff.1 m).2⟩⟩
  have fin (v) : (support (c v)).Finite := by
    obtain ⟨C, hC, s⟩ := (mem v).2.2.2
    refine (StageAnnihilator.finite_image lc hC).subset (support_subset_iff'.2 fun e n => ext fun g => by_contra fun z => n ?_)
    rw [h, map_zero] at z
    obtain ⟨rfl, z'⟩ := ite_ne_right_iff.1 z
    obtain ⟨x, m, n, u, rfl⟩ := s z'
    exact ⟨x, m, (θn x _ u).symm⟩
  refine ⟨⟨⟨fun v => .ofSupportFinite _ (fin v), ?_⟩, ?_⟩, fun v => ext fun g => ?_, fun t v e => ext fun g => ?_⟩
  · refine fun _ _ => Finsupp.ext fun e => ext fun g => ?_
    simp [Finsupp.ofSupportFinite_coe, h, ite_add_ite]
  · refine fun _ _ => Finsupp.ext fun e => ext fun g => ?_
    simp [Finsupp.ofSupportFinite_coe, h]
  · rw [map_sum, Finset.sum_apply, Finset.sum_eq_single (θ g)]
    · simp [Finsupp.ofSupportFinite_coe, h]
    · intro e _ n; simp [Finsupp.ofSupportFinite_coe, h, n.symm]
    · intro n
      rw [Finsupp.notMem_support_iff.1 n, map_zero]; rfl
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.ofSupportFinite_coe, h, kt, θt]
    simp only [map_inv q, mul_inv_eq_iff_eq_mul, mul_comm e]

end ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
