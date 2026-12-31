import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.TrivialityCriterion
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.ArtinFiniteLevels
set_option linter.unusedSectionVars false
open DworkFamily.St (Qb AbsGaloisRat Fld Gal Zb)
open ArtinGalois.Aut ArtinGalois.Par

variable {F : Fld} [NumberField F] {n : ℕ}

def hom (ρ : AbsGaloisRat → GL (Fin n) ℂ) (h : ArtinRep F ρ) : Gal F →* GL (Fin n) ℂ :=
  MonoidHom.mk' (fun g => ρ (g : AbsGaloisRat)) fun a b => h.1 a a.2 b b.2

theorem rho_one (ρ : AbsGaloisRat → GL (Fin n) ℂ) (h : ArtinRep F ρ) : ρ 1 = 1 := (hom ρ h).map_one

theorem rho_inv (ρ : AbsGaloisRat → GL (Fin n) ℂ) (h : ArtinRep F ρ) {g : AbsGaloisRat} (hg : g ∈ Gal F) : ρ g⁻¹ = (ρ g)⁻¹ :=
  (hom ρ h).map_inv ⟨g, hg⟩

theorem level (ρ : AbsGaloisRat → GL (Fin n) ℂ) (h : ArtinRep F ρ) :
    ∃ L : Fld, FiniteDimensional ℚ L ∧ CharactersWithLocalConditions.GalOver F L ∧ ∀ g ∈ Gal L, ρ g = 1 := by
  haveI : IsGalois F Qb := inferInstance
  let σ : Gal(Qb/F) →* GL (Fin n) ℂ := (hom ρ h).comp (ArtinSatoTate.UnramifiedEulerFactors.dn (k := F)).symm.toMonoidHom
  have c1 : Continuous fun u : Gal(Qb/F) => ((ArtinSatoTate.UnramifiedEulerFactors.dn (k := F)).symm u : AbsGaloisRat) := by
    let φ : Gal(Qb/F) →* AbsGaloisRat := (Gal F).subtype.comp (ArtinSatoTate.UnramifiedEulerFactors.dn (k := F)).symm.toMonoidHom
    refine continuous_of_continuousAt_one φ ?_
    rw [ContinuousAt, map_one, Filter.tendsto_def]
    intro s hs
    obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb s).1 hs
    obtain ⟨S, hS⟩ := IntermediateField.fg_def.1 (IntermediateField.fg_of_fg_toSubalgebra E
      (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 hE)))
    refine (krullTopology_mem_nhds_one_iff F Qb _).2 ⟨IntermediateField.adjoin F S,
      haveI := hS.1.to_subtype
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun u hu => hsub ?_⟩
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_
    have hle : E ≤ (IntermediateField.adjoin F S).restrictScalars ℚ := by
      rw [← hS.2, IntermediateField.adjoin_le_iff]
      exact IntermediateField.subset_adjoin F S
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hu y (hle hy)
  have c2 : Continuous fun u : Gal(Qb/F) => (σ u).val :=
    h.2.comp_continuous c1 fun u => SetLike.coe_mem _
  have hc : Continuous σ := by
    refine Units.continuous_iff.2 ⟨c2, ?_⟩
    have := c2.comp (continuous_inv (G := Gal(Qb/F)))
    refine this.congr fun u => ?_
    show (σ u⁻¹).val = _
    rw [map_inv]
  obtain ⟨M, hMf, hM⟩ := ((ArtinSatoTate.openKer F Qb n σ).1).1 hc
  obtain ⟨M₀, hf, hG, hsub⟩ := ArtinSatoTate.UnramifiedEulerFactors.enlarge (k := F) M
  refine ⟨M₀, hf, hG, fun g hg => ?_⟩
  have hgF : g ∈ Gal F := by
    exact IntermediateField.fixingSubgroup_antitone hG.1 hg
  have := hM _ (hsub ⟨g, hgF⟩ hg)
  simp only [σ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
  exact this

theorem conj_mem {L : Fld} (hL : CharactersWithLocalConditions.GalOver F L) {g h : AbsGaloisRat} (hg : g ∈ Gal F) (hh : h ∈ Gal L) :
    g * h * g⁻¹ ∈ Gal L := hL.2 g hg h hh

theorem bad_nat (L : Fld) [FiniteDimensional ℚ L] : ∃ N : ℕ, N ≠ 0 ∧ ∀ (P : Ideal Zb), P.IsPrime → (N : Zb) ∉ P →
    ∀ g : AbsGaloisRat, (∀ x : Zb, g • x - x ∈ P) → g ∈ Gal L := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ L
  have halg : IsAlgebraic ℤ (α : Qb) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨d, hd, hdi⟩ := halg.exists_integral_multiple
  let a : Zb := ⟨d • (α : Qb), hdi⟩
  let S : Finset Qb := ((minpoly ℚ (a : Qb)).aroots Qb).toFinset
  let δ : Qb := ∏ s ∈ S.erase (a : Qb), ((a : Qb) - s)
  have hs : ∀ s ∈ S, IsIntegral ℤ s := by
    intro s hs
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hs
    obtain ⟨σ, rfl⟩ : ∃ σ : AbsGaloisRat, σ (a : Qb) = s := by
      refine IsConjRoot.exists_algEquiv ?_
      exact ((isConjRoot_iff_aeval_eq_zero (Algebra.IsIntegral.isIntegral _)).2 hs.2).symm
    exact (a : Zb).2.map (σ.toAlgHom.restrictScalars ℤ)
  have hδ : IsIntegral ℤ δ := IsIntegral.prod _ fun s h => (a.2).sub (hs s (Finset.mem_of_mem_erase h))
  have hδ0 : δ ≠ 0 := Finset.prod_ne_zero_iff.2 fun s h => sub_ne_zero.2 (Finset.ne_of_mem_erase h).symm
  have hd0 : (⟨δ, hδ⟩ : Zb) ≠ 0 := fun e => hδ0 (congrArg Subtype.val e)
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℤ, c ≠ 0 ∧ (⟨δ, hδ⟩ : Zb) ∣ (c : Zb) := by
    set z : Zb := ⟨δ, hδ⟩
    have hi : IsIntegral ℤ z := Algebra.IsIntegral.isIntegral z
    refine ⟨(minpoly ℤ z).coeff 0, fun e => ?_, ?_⟩
    · obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.2 e
      have h1 : Polynomial.aeval z (minpoly ℤ z) = 0 := minpoly.aeval _ _
      rw [hq, map_mul, Polynomial.aeval_X, mul_eq_zero] at h1
      have hq0 : q ≠ 0 := fun e => minpoly.ne_zero hi (by rw [hq, e, mul_zero])
      have := minpoly.IsIntegrallyClosed.degree_le_of_ne_zero hq0 (h1.resolve_left hd0)
      rw [hq, Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hq0] at this
      norm_cast at this
      omega
    · have h1 : Polynomial.aeval z (minpoly ℤ z) = 0 := minpoly.aeval _ _
      rw [← Polynomial.X_mul_divX_add (minpoly ℤ z), map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h1
      refine ⟨-Polynomial.aeval z (minpoly ℤ z).divX, ?_⟩
      rw [eq_intCast] at h1
      exact (eq_neg_of_add_eq_zero_right h1).trans (mul_neg z _).symm
  refine ⟨c.natAbs, Int.natAbs_ne_zero.2 hc0, fun P hP hNP g hg => ?_⟩
  have hdP : (⟨δ, hδ⟩ : Zb) ∉ P := fun h => hNP (by
    have hcP : (c : Zb) ∈ P := P.mem_of_dvd hc h
    rcases Int.natAbs_eq c with e | e <;> rw [e] at hcP
    · rw [Int.cast_natCast] at hcP; exact hcP
    · rw [Int.cast_neg, P.neg_mem_iff, Int.cast_natCast] at hcP; exact hcP)
  have hfix : g (a : Qb) = a := by
    by_contra hne
    have hm : g (a : Qb) ∈ S := by
      rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
      refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
      show Polynomial.aeval (g.toAlgHom (a : Qb)) _ = 0
      rw [Polynomial.aeval_algHom_apply g.toAlgHom, minpoly.aeval, map_zero]
    have hm' : g (a : Qb) ∈ S.erase (a : Qb) := Finset.mem_erase.2 ⟨hne, hm⟩
    refine hdP ?_
    have hr : IsIntegral ℤ (∏ s ∈ (S.erase (a : Qb)).erase (g (a : Qb)), ((a : Qb) - s)) := IsIntegral.prod _ fun s h =>
        (a.2).sub (hs s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
    let r : Zb := ⟨_, hr⟩
    have e : (⟨δ, hδ⟩ : Zb) = (a - g • a : Zb) * r := by
      apply Subtype.ext
      exact (Finset.mul_prod_erase _ (fun s => (a : Qb) - s) hm').symm
    rw [e]
    refine P.mul_mem_right _ ?_
    have := P.neg_mem (hg a)
    simpa using this
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_
  have hα' : g (α : Qb) = α := by
    have : (d : Qb) * g (α : Qb) = (d : Qb) * α := by
      simpa [a, zsmul_eq_mul] using hfix
    exact mul_left_cancel₀ (by exact_mod_cast hd) this
  have hL : (IntermediateField.adjoin ℚ {(α : Qb)}) = L := by
    exact (IntermediateField.lift_adjoin_simple ℚ L α).symm.trans ((congrArg IntermediateField.lift hα).trans (IntermediateField.lift_top ℚ L))
  rw [← hL] at hy
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => obtain rfl : x = (α : Qb) := hx; exact hα'
  | algebraMap q => exact g.commutes q
  | add x y _ _ ex ey => rw [map_add, ex, ey]
  | inv x _ ex => rw [map_inv₀, ex]
  | mul x y _ _ ex ey => rw [map_mul, ex, ey]

theorem fin_dvd (N : ℕ) (hN : N ≠ 0) : ∀ᶠ v : RamanujanSelberg.Pl F in Filter.cofinite, (N : 𝓞 F) ∉ v.asIdeal := by
  rw [Filter.eventually_cofinite]
  refine (Ideal.finite_factors (I := Ideal.span {(N : 𝓞 F)}) (by simpa using hN)).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq, not_not] at hv
  simpa [Ideal.dvd_span_singleton] using hv

end ArtinGaloisProofs.ArtinFiniteLevels
end
