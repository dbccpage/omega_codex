import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.SplitCompletely
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.PlacesOverExtension
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam (PlaceLiesAbove Lies Base)

theorem mem_gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff k g

theorem gal_anti {k k' : Fld} (h : k ≤ k') {g : AbsGaloisRat} (hg : g ∈ Gal k') : g ∈ Gal k :=
  mem_gal.2 fun x hx => mem_gal.1 hg x (h hx)

theorem gal_sup {k k' : Fld} {g : AbsGaloisRat} (h1 : g ∈ Gal k) (h2 : g ∈ Gal k') : g ∈ Gal (k ⊔ k') := by
  show g ∈ (k ⊔ k').fixingSubgroup
  rw [IntermediateField.fixingSubgroup_sup]
  exact ⟨h1, h2⟩

theorem under_smul {k : Fld} {P : Ideal Zb} {g : AbsGaloisRat} (hg : g ∈ Gal k) : (g • P).under (𝓞 k) = P.under (𝓞 k) := by
  ext x
  simp only [Ideal.under_def, Ideal.mem_comap]
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (algebraMap (𝓞 k) Zb x) = algebraMap (𝓞 k) Zb x := by
    apply Subtype.ext
    exact mem_gal.1 ((Gal k).inv_mem hg) _ (x : k).2
  rw [this]

theorem smul_max {P : Ideal Zb} [P.IsMaximal] (g : AbsGaloisRat) : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

theorem two_out {E : Fld} (hE : Module.finrank ℚ E = 2) {a b : AbsGaloisRat} (ha : a ∉ Gal E) (hb : b ∉ Gal E) :
    b * a ∈ Gal E := by
  haveI : Algebra.IsQuadraticExtension ℚ E := ⟨hE⟩
  have key : ∀ g : AbsGaloisRat, g ∈ Gal E ↔ AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := Qb) E g = 1 := fun g => by
    constructor
    · intro hg
      ext x
      exact (AlgEquiv.restrictNormal_commutes g E x).trans (mem_gal.1 hg x x.2)
    · intro h1
      refine mem_gal.2 fun x hx => ?_
      have := AlgEquiv.restrictNormal_commutes g E ⟨x, hx⟩
      rw [show AlgEquiv.restrictNormal g E = AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := Qb) E g from rfl, h1] at this
      exact this.symm
  have hc : Nat.card (E ≃ₐ[ℚ] E) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hE]
  obtain ⟨y, hy, huniq⟩ := (Nat.card_eq_two_iff' (1 : E ≃ₐ[ℚ] E)).1 hc
  rw [key] at ha hb ⊢
  rw [map_mul, huniq _ ha, huniq _ hb]
  by_contra hyy
  have e := huniq _ hyy
  exact hy (mul_left_cancel (e.trans (mul_one y).symm))

theorem ex_out (E F' : Fld) [NumberField E] [IsTotallyComplex E] [NumberField F'] [IsTotallyReal F'] :
    ∃ g ∈ Gal F', g ∉ Gal E := by
  by_contra hc
  push Not at hc
  have hle : E ≤ F' := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup F']
    exact (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => mem_gal.1 (hc g hg) x hx
  letI : Algebra E F' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ E F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsAlgebraic E F' := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  haveI := IsTotallyReal.of_algebra E F'
  have h1 := IsTotallyReal.finrank (K := E)
  have h2 := IsTotallyComplex.finrank (K := E)
  have h3 := IsTotallyReal.nrComplexPlaces_eq_zero (K := E)
  have h4 := IsTotallyComplex.nrRealPlaces_eq_zero (K := E)
  have h5 := Module.finrank_pos (R := ℚ) (M := E)
  omega

theorem ex_top (B : Base) {F F' : Fld} [NumberField F] [NumberField F'] [IsTotallyReal F'] (h : F ≤ F')
    {v : RamanujanSelberg.Pl F} {v' : RamanujanSelberg.Pl F'} (hv' : PlaceLiesAbove v' v) (vt : RamanujanSelberg.Pl ↥(B.E ⊔ F)) (hvt : PlaceLiesAbove vt v) :
    ∃ vt' : RamanujanSelberg.Pl ↥(B.E ⊔ F'), PlaceLiesAbove vt' v' ∧ PlaceLiesAbove vt' vt := by
  obtain ⟨P, hP, hPt, hPv⟩ := hvt
  obtain ⟨Q, hQ, hQ', hQv⟩ := hv'
  have hR : ∃ R : Ideal Zb, R.IsMaximal ∧ R.under (𝓞 ↥(B.E ⊔ F)) = vt.asIdeal ∧ R.under (𝓞 F') = v'.asIdeal := by
    haveI := hP.isPrime
    haveI := hQ.isPrime
    haveI := hQ
    obtain ⟨g, hg, hgQ⟩ := CharactersWithLocalConditions.trans_primes F P Q (hPv.trans hQv.symm)
    by_cases hgE : g ∈ Gal B.E
    · refine ⟨Q, hQ, ?_, hQ'⟩
      rw [hgQ, under_smul (gal_sup hgE hg), hPt]
    · obtain ⟨τ, hτ, hτE⟩ := ex_out B.E F'
      refine ⟨τ • Q, smul_max τ, ?_, by rw [under_smul hτ, hQ']⟩
      rw [hgQ, smul_smul, under_smul (gal_sup (two_out B.dE hgE hτE) ((Gal F).mul_mem (gal_anti h hτ) hg)), hPt]
  obtain ⟨R, hR, hRt, hRv⟩ := hR
  haveI := hR.isPrime
  refine ⟨⟨R.under (𝓞 ↥(B.E ⊔ F')), inferInstance, ?_⟩, ⟨R, hR, rfl, hRv⟩, ⟨R, hR, rfl, hRt⟩⟩
  intro hb
  letI : Algebra F' ↥(B.E ⊔ F') := (IntermediateField.inclusion (le_sup_right : F' ≤ B.E ⊔ F')).toRingHom.toAlgebra
  haveI : IsScalarTower F' ↥(B.E ⊔ F') Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply v'.ne_bot
  rw [← hRv, ← Ideal.under_under (B := 𝓞 ↥(B.E ⊔ F')) R, hb, Ideal.under_bot]
end ArtinGaloisProofs.PlacesOverExtension
