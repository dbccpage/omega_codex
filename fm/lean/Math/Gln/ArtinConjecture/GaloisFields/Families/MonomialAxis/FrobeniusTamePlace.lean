import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.ConjugateCharacters
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open ArtinGalois.Fam (Base Datum Coef F0)
open DworkFamily.St (AbsGaloisRat Gal)
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly

variable {B : Base} {D : Datum B} (A : F0 D) {Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B} {S : Setting B.p} (f : ArtinGalois.ReciprocityTheoremAssembly.Fits Δ A S)
variable {c : Coef B} (k : PadicCoefficientRing₂ B.p) (hk : k.O = ArtinGalois.Fam.Oof B c.Ep) (hv : A.ValIn c)

include f in
theorem conj_toGQ_mem_gal_sup {g : 𝔾 B.p} (hg : g ∈ S.K1) (b : ZMod B.p) :
    (A.t (sig A b))⁻¹ * toAbsoluteGalois B.p g * A.t (sig A b) ∈ Gal (D.kF ⊔ A.M) := by
  have := kq_mem_gal_sup A (toGQ_mem_gal_of_mem A f (K1_facts hg).1) b
  rw [kq_toGQ_eq_conj_of_mem_K1 A f hg] at this
  exact this

include f in
theorem conjugateAxis_inv {g : 𝔾 B.p} (hg : g ∈ S.K1) (b : ZMod B.p) :
    A.xj (sig A b) (toAbsoluteGalois B.p g)⁻¹ = - A.xj (sig A b) (toAbsoluteGalois B.p g) := by
  simp only [F0.xj]
  have e : (A.t (sig A b))⁻¹ * (toAbsoluteGalois B.p g)⁻¹ * A.t (sig A b) =
      ((A.t (sig A b))⁻¹ * toAbsoluteGalois B.p g * A.t (sig A b))⁻¹ := by group
  rw [e, a_inv A (conj_toGQ_mem_gal_sup A f hg b)]

include f in
theorem xi_eq_iff {g : 𝔾 B.p} (hg : g ∈ S.K1) (i j : ZMod B.p) :
    S.ξ i g = S.ξ j g ↔ A.xj (sig A i) (toAbsoluteGalois B.p g) = A.xj (sig A j) (toAbsoluteGalois B.p g) := by
  constructor
  · intro h
    funext l
    have := congrArg (fun z : Multiplicative (Fin S.d → ℤ_[B.p]) => Multiplicative.toAdd z (Fin.cast f.d.symm l)) h
    simp only [xi_K1 A f hg] at this
    simpa using this
  · intro h
    apply Multiplicative.toAdd.injective
    funext l
    rw [xi_K1 A f hg, xi_K1 A f hg, h]

theorem p_notMem {w : Place B.p} (hw : w ∉ pPlaces B.p) {v : QPlace} (hch : w.char = ↑v.char) :
    (B.p : AlgebraicIntegers₃) ∉ v.ideal := by
  rw [QPlace.natCast_mem_iff]
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq v.char_prime B.fp.out).1 hd
  exact hw (by change w.char = Filter.Germ.const B.p; rw [hch, this]; rfl)

include f in
theorem psi_eq_K1 (hS : SIn) (h11 : ConjugateFrobeniusLemma) (hF10 : ArtinGalois.Fam.AxisWeightMapUnique) {w : Place B.p} (hfix : w.IsFixed)
    (hwp : w ∉ pPlaces B.p) {φ : 𝔾 B.p} (hφ : w.IsFrob S.K1 φ) (i j : ZMod B.p) (hξ : S.ξ i φ = S.ξ j φ) :
    monomialCocycle₂ A k hk hv i φ = monomialCocycle₂ A k hk hv j φ := by
  by_cases hij : i = j
  · rw [hij]
  have hg := hφ.1
  obtain ⟨v, hch, -, hD, hI, hFr⟩ := hS.Place_IsFixed_exists_qPlace hfix
  haveI := finiteDimensional_Kt₂ A
  haveI : NumberField A.TildeCompositumField := FrobeniusInertiaGalois₂.nf _
  have hFrob : DworkFamily.St.IsFrob A.TildeCompositumField v.ideal (toAbsoluteGalois B.p φ)⁻¹ := frob_bridge (mem_K1_iff_toGQ_mem_gal A f) hD hI hFr hφ
  have hne : sig A i ≠ sig A j := fun h => hij ((sig A).injective h)
  have hR := (h11 hF10 B D A A.TildeCompositumField (finiteDimensional_Kt₂ A) le_rfl v.ideal (toAbsoluteGalois B.p φ)⁻¹ v.isMaximal (p_notMem hwp hch) hFrob
    (sig A i) (sig A j) hne).1
  have hx : A.xj (sig A i) (toAbsoluteGalois B.p φ)⁻¹ = A.xj (sig A j) (toAbsoluteGalois B.p φ)⁻¹ := by
    rw [conjugateAxis_inv A f hg, conjugateAxis_inv A f hg, (xi_eq_iff A f hg i j).1 hξ]
  have hψ := hR hx
  have e : ∀ s, (A.t s)⁻¹ * (toAbsoluteGalois B.p φ)⁻¹ * A.t s = ((A.t s)⁻¹ * toAbsoluteGalois B.p φ * A.t s)⁻¹ := fun s => by group
  rw [e, e, psi_inv A (conj_toGQ_mem_gal_sup A f hg i), psi_inv A (conj_toGQ_mem_gal_sup A f hg j), inv_inj] at hψ
  apply Units.ext; apply Subtype.ext
  rw [coe_monomialCocycle_eq_axisCharacterValue_conj A f k hk hv hg, coe_monomialCocycle_eq_axisCharacterValue_conj A f k hk hv hg]
  simp only [axisCharacterValue, hψ]

include f in
theorem dist_K1 (hS : SIn) (h11 : ConjugateFrobeniusLemma) (hF10 : ArtinGalois.Fam.AxisWeightMapUnique) {w : Place B.p} (hfix : w.IsFixed)
    (hwp : w ∉ pPlaces B.p) (hspl : w.Split S.F S.K1) {φ : 𝔾 B.p} (hφ : w.IsFrob S.K1 φ) (i j : ZMod B.p)
    (hξ : S.ξ i φ = S.ξ j φ) : i = j := by
  by_contra hij
  have hg := hφ.1
  obtain ⟨v, hch, -, hD, hI, hFr⟩ := hS.Place_IsFixed_exists_qPlace hfix
  haveI := finiteDimensional_Kt₂ A
  haveI : NumberField A.TildeCompositumField := FrobeniusInertiaGalois₂.nf _
  have hFrob : DworkFamily.St.IsFrob A.TildeCompositumField v.ideal (toAbsoluteGalois B.p φ)⁻¹ := frob_bridge (mem_K1_iff_toGQ_mem_gal A f) hD hI hFr hφ
  have hne : sig A i ≠ sig A j := fun h => hij ((sig A).injective h)
  have hdec : DworkFamily.St.DecompositionGroupAt v.ideal ⊓ Gal D.F ≤ Gal A.TildeCompositumField := by
    rintro h ⟨hdD, hdF⟩
    have hvD : h ∈ v.D := by rw [QPlace.D_eq]; exact hdD
    obtain ⟨h', hh'D, hh'⟩ := hD.surjOn hvD
    have hF' : h' ∈ S.F := (f.F h').2 (by rw [hh']; exact hdF)
    have := hspl ⟨hh'D, hF'⟩
    rw [← hh']; exact (mem_K1_iff_toGQ_mem_gal A f h').1 this
  have hR := (h11 hF10 B D A A.TildeCompositumField (finiteDimensional_Kt₂ A) le_rfl v.ideal (toAbsoluteGalois B.p φ)⁻¹ v.isMaximal (p_notMem hwp hch) hFrob
    (sig A i) (sig A j) hne).2 hdec
  apply hR
  rw [conjugateAxis_inv A f hg, conjugateAxis_inv A f hg, (xi_eq_iff A f hg i j).1 hξ]

end ArtinGaloisProofs.rk_ax
