import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.RealSubfield

set_option autoImplicit false

open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over Cosets IsAbelianProPQuotient₂ SmallV sqrtF I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum)
noncomputable section
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff gal_sup gal_le gal_open same_smul)
namespace ArtinGaloisProofs.InertiaIndexTwoSplitting

theorem finIdx {F : Fld} (fd : FiniteDimensional ℚ F) : (Gal F).FiniteIndex := by
  have : Finite (AbsGaloisRat ⧸ Gal F) := Subgroup.quotient_finite_of_isOpen _ (gal_open fd)
  exact Subgroup.finiteIndex_of_finite_quotient

end ArtinGaloisProofs.InertiaIndexTwoSplitting

open ArtinGaloisProofs.InertiaIndexTwoSplitting in
theorem ArtinGalois.BNodes23.inertiaG_holds : ArtinGalois.BNodes23.InertiaG := by
  unfold ArtinGalois.BNodes23.InertiaG
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 c Pv dW aw hc hSV hW
  obtain ⟨hcR, hc1⟩ := c_facts d9 hc
  have hcM := not_mem_gal_kM_of_neg (d7 := d7) hc1
  have hO : Over p Pv := hSV.1
  have fkM := ArtinGaloisProofs.InducedHodgeTateWeightStep.finiteDimensional_compositum d7
  have hMo : IsOpen (Gal d7.frakKCompositumM : Set AbsGaloisRat) := gal_open fkM
  have hle : Gal d7.frakKCompositumM ≤ Gal (R d7) := gal_le R_le
  have h2 := relIndex_two hcR hc1
  have hcc : ∀ τ : ArtinSoluble.GQ, ArtinSoluble.GQ.IsComplexConjugation τ → τ ∈ Gal (R d7) ∧ τ ∉ Gal d7.frakKCompositumM :=
    fun τ ⟨ι, hι⟩ => cc_facts (d2 := d2) (τ := τ) ⟨ι, hι⟩
  have hv : (⟨Pv, hO.1⟩ : ArtinSoluble.QPlace).char = p := ArtinSoluble.QPlace.char_eq_of_mem Fact.out hO.2
  have hs : (⟨Pv, hO.1⟩ : ArtinSoluble.QPlace).D ⊓ Gal (R d7) ≤ Gal d7.frakKCompositumM := by
    rintro g ⟨hgD, hgR⟩
    have hd : g ∈ DecompositionGroupAt Pv := by
      show g • Pv = Pv
      exact congrArg ArtinSoluble.QPlace.ideal hgD
    exact mem_gal_kM_of_mem_decomposition hO hd hgR
  have := finIdx fkM
  have hn : 1 ≤ (Gal d7.frakKCompositumM).relIndex (⟨Pv, hO.1⟩ : ArtinSoluble.QPlace).D :=
    Nat.one_le_iff_ne_zero.2 fun h =>
      Subgroup.FiniteIndex.index_ne_zero (Subgroup.index_eq_zero_of_relIndex_eq_zero h)
  obtain ⟨g, a, hgI, hga, hinv, hram⟩ :=
    ArtinSoluble.ClassicalResults.anticyclotomic_rank_proof (p := p) hMo hle h2 hcc hv hs hn
  have ha0 : a 0 (g 0) ≠ 1 := fun h => ((hga 0 0).1 h) rfl
  let lam : AbsGaloisRat → ℤ_[p] := fun h => if hh : h ∈ Gal d7.frakKCompositumM then Multiplicative.toAdd (a 0 ⟨h, hh⟩) else 0
  have lam_eq : ∀ (h : AbsGaloisRat) (hh : h ∈ Gal d7.frakKCompositumM), lam h = Multiplicative.toAdd (a 0 ⟨h, hh⟩) :=
    fun h hh => dif_pos hh
  have hGk : ∀ h ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M), h ∈ Gal d7.frakKCompositumM := fun h hh => gal_le (ArtinGaloisProofs.HodgeTateWeightRelation.compositum_le_base_sup_auxiliaryField_sup d9) hh
  have hom : ∀ x ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M), ∀ y ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M), lam (x * y) = lam x + lam y := by
    intro x hx y hy
    rw [lam_eq _ (hGk x hx), lam_eq _ (hGk y hy), lam_eq _ (mul_mem (hGk x hx) (hGk y hy))]
    rw [show (⟨x * y, mul_mem (hGk x hx) (hGk y hy)⟩ : Gal d7.frakKCompositumM) = ⟨x, hGk x hx⟩ * ⟨y, hGk y hy⟩ from rfl,
      map_mul, toAdd_mul]
  have cont : ContinuousOn lam (Gal (d2.k ⊔ d9.F ⊔ d6.M)) := by
    have : ContinuousOn lam (Gal d7.frakKCompositumM) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : Set.domRestrict (Gal d7.frakKCompositumM : Set AbsGaloisRat) lam = fun x => Multiplicative.toAdd (a 0 x) :=
        funext fun x => lam_eq x.1 x.2
      rw [e]
      exact continuous_toAdd.comp (a 0).continuous
    exact this.mono fun h hh => hGk h hh
  have inv : ∀ h ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M), lam (c * h * c⁻¹) = -lam h := by
    intro h hh
    have hk := hGk h hh
    have hy : c * h * c⁻¹ ∈ Gal d7.frakKCompositumM := by
      rcases mem_gal_or_mul_mem_gal (mul_mem (mul_mem hcR (hle hk)) (inv_mem hcR)) hcR hc1 with h1 | h1
      · exact h1
      · exact absurd (by simpa using mul_mem h1 (inv_mem hk)) hcM
    rw [lam_eq _ hy, lam_eq _ hk, hinv 0 c hcR hcM ⟨h, hk⟩ ⟨_, hy⟩ rfl, toAdd_inv]
  have ram : ∀ P : Ideal Zb, P.IsMaximal → ¬ LieOverSamePlace d7.frakKCompositumM P Pv → ¬ LieOverSamePlace d7.frakKCompositumM P (c • Pv) →
      ∀ h ∈ Ine P ⊓ Gal (d2.k ⊔ d9.F ⊔ d6.M), lam h = 0 := by
    rintro P hP hn1 hn2 h ⟨hI, hG⟩
    rw [lam_eq _ (hGk h hG)]
    have hw : ∀ s ∈ Gal (R d7), s • (⟨Pv, hO.1⟩ : ArtinSoluble.QPlace) ≠ ⟨P, hP⟩ := by
      intro s hsR e
      have e' : s • Pv = P := congrArg ArtinSoluble.QPlace.ideal e
      rcases mem_gal_or_mul_mem_gal hsR hcR hc1 with h1 | h1
      · apply hn1
        rw [← e']
        exact same_smul h1 Pv
      · apply hn2
        rw [← e']
        have hcc2 : c * c ∈ Gal d7.frakKCompositumM := (mem_gal_or_mul_mem_gal hcR hcR hc1).resolve_left hcM
        have e1 : s • Pv = (s * c) • (c⁻¹ • Pv) := by rw [smul_smul, mul_inv_cancel_right]
        have e2 : c • Pv = (c * c) • (c⁻¹ • Pv) := by rw [smul_smul, mul_inv_cancel_right]
        rw [e1, e2]
        exact Eq.trans (same_smul h1 _) (Eq.symm (same_smul hcc2 _))
    rw [hram 0 ⟨P, hP⟩ hw ⟨h, hGk h hG⟩ hI, toAdd_one]
  obtain ⟨ℓ, hℓ, -⟩ := hW.univ lam hom cont inv ram
  have fG : FiniteDimensional ℚ (d2.k ⊔ d9.F ⊔ d6.M : Fld) := by
    have := (ArtinGaloisProofs.HodgeTateWeightRelation.F_facts d9).2
    have := ArtinGaloisProofs.InducedHodgeTateWeightStep.fd_M d6
    infer_instance
  have := finIdx fG
  have hm := (Gal (d2.k ⊔ d9.F ⊔ d6.M)).normalCore.pow_index_mem (g 0 : AbsGaloisRat)
  have hxG : (g 0 : AbsGaloisRat) ^ (Gal (d2.k ⊔ d9.F ⊔ d6.M)).normalCore.index ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M) :=
    Subgroup.normalCore_le _ hm
  have hxI : (g 0 : AbsGaloisRat) ^ (Gal (d2.k ⊔ d9.F ⊔ d6.M)).normalCore.index ∈ Ine Pv := pow_mem (hgI 0) _
  refine ⟨_, ⟨hxI, hxG⟩, fun h0 => ?_⟩
  have e := hℓ _ hxG
  rw [h0, map_zero, lam_eq _ (hGk _ hxG)] at e
  have e3 : (⟨(g 0 : AbsGaloisRat) ^ (Gal (d2.k ⊔ d9.F ⊔ d6.M)).normalCore.index, hGk _ hxG⟩ : Gal d7.frakKCompositumM) =
      (g 0) ^ (Gal (d2.k ⊔ d9.F ⊔ d6.M)).normalCore.index := Subtype.ext (by simp)
  rw [e3, map_pow, toAdd_pow] at e
  have hne : Multiplicative.toAdd (a 0 (g 0)) ≠ 0 := fun h =>
    ha0 (by rw [← ofAdd_toAdd (a 0 (g 0)), h, ofAdd_zero])
  exact smul_ne_zero Subgroup.FiniteIndex.index_ne_zero hne e
