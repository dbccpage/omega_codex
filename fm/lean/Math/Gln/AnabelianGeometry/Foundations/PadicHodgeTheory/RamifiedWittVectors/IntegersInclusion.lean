import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.PadicIntegersAlgebra
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.PadicIntegersHomUnique
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.ResidueMap
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.Uniformizer
noncomputable section
open Classical
namespace PadicSections.G.WittVectorPadicAlgebra
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.LocalFieldIntegersDefinitions PadicSections.G.LocalIntegersPadicAlgebra

variable {l : ℕ} [hl : Fact l.Prime]

abbrev cAlg : Algebra ℤ_[l] ℂ_[l] := ((algebraMap ℚ_[l] ℂ_[l]).comp PadicInt.Coe.ringHom).toAlgebra

abbrev oAlg (O : Type) [CommRing O] [CharP O l] : Algebra ℤ_[l] O :=
  ((ZMod.castHom (dvd_refl l) O).comp (PadicInt.toZMod)).toAlgebra

abbrev wAlg (O : Type) [CommRing O] [CharP O l] : Algebra ℤ_[l] (WittVector l O) :=
  ((WittVector.map (ZMod.castHom (dvd_refl l) O)).comp (WittVector.equiv l).symm.toRingHom).toAlgebra

theorem cnorm (x : ℤ_[l]) : ‖algebraMap ℚ_[l] ℂ_[l] (x : ℚ_[l])‖ ≤ 1 := by
  have h := PadicComplex.norm_extends' l (x : ℚ_[l])
  have e : ((x : ℚ_[l]) : ℂ_[l]) = algebraMap ℚ_[l] ℂ_[l] (x : ℚ_[l]) := rfl
  rw [e] at h; rw [h]; exact PadicInt.norm_le_one x

theorem padicComplex_norm_prime_lt_one₂ : ‖(l : ℂ_[l])‖ < 1 := by
  rw [PadicSections.G.LocalFieldUniformizer.padicComplex_norm_prime₁₅]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.out.one_lt)

def θA {O : Type} [CommRing O] [CharP O l] (θ₀ : WittVector l O →+* ℂ_[l]) (hb : ∀ w, ‖θ₀ w‖ ≤ 1) :
    letI := wAlg (l := l) O; letI := cAlg (l := l); WittVector l O →ₐ[ℤ_[l]] ℂ_[l] :=
  letI := wAlg (l := l) O; letI := cAlg (l := l)
  { θ₀ with
    commutes' := fun x => by
      have := PadicSections.G.PadicIntHomCharP.padicInt_ringHom_ext_of_norm_le_one (θ₀.comp (algebraMap ℤ_[l] (WittVector l O)))
        ((algebraMap ℚ_[l] ℂ_[l]).comp PadicInt.Coe.ringHom) (fun y => hb _) (fun y => cnorm y) padicComplex_norm_prime_lt_one₂
      exact congrArg (fun f => f x) this }

def ιA (k : FinitePadicSubfield l) : letI := integersPadicIntAlgebra k; letI := cAlg (l := l); LocalFieldIntegerSubring k →ₐ[ℤ_[l]] ℂ_[l] :=
  letI := integersPadicIntAlgebra k; letI := cAlg (l := l)
  { (algebraMap k.1 ℂ_[l]).comp (LocalFieldIntegerSubring k).subtype with commutes' := fun x => rfl }

theorem ιA_apply (k : FinitePadicSubfield l) (c : LocalFieldIntegerSubring k) : ιA k c = ((c : k.1) : ℂ_[l]) := rfl

def wittConstantCoeffAlgHom (O : Type) [CommRing O] [CharP O l] :
    letI := wAlg (l := l) O; letI := oAlg (l := l) O; WittVector l O →ₐ[ℤ_[l]] O :=
  letI := wAlg (l := l) O; letI := oAlg (l := l) O
  { WittVector.constantCoeff with
    commutes' := fun x => by
      have h1 := PadicSections.G.PadicIntHomCharP.padicInt_ringHom_eq_appr_one (WittVector.constantCoeff.comp (algebraMap ℤ_[l] (WittVector l O)))
        (CharP.cast_eq_zero O l) x
      have h2 := PadicSections.G.PadicIntHomCharP.padicInt_ringHom_eq_appr_one (algebraMap ℤ_[l] O) (CharP.cast_eq_zero O l) x
      exact h1.trans h2.symm }

def ρA {B : Type} [Field B] [CharP B l] {O : ValuationSubring B} [CharP O l] (k : FinitePadicSubfield l) (ρ : LocalFieldIntegerSubring k →+* O) :
    letI := integersPadicIntAlgebra k; letI := oAlg (l := l) O; LocalFieldIntegerSubring k →ₐ[ℤ_[l]] O :=
  letI := integersPadicIntAlgebra k; letI := oAlg (l := l) O
  { ρ with
    commutes' := fun x => by
      have h1 := PadicSections.G.PadicIntHomCharP.padicInt_ringHom_eq_appr_one (ρ.comp (algebraMap ℤ_[l] (LocalFieldIntegerSubring k))) (CharP.cast_eq_zero O l) x
      have h2 := PadicSections.G.PadicIntHomCharP.padicInt_ringHom_eq_appr_one (algebraMap ℤ_[l] O) (CharP.cast_eq_zero O l) x
      exact h1.trans h2.symm }

def mapA (O : Type) [CommRing O] [CharP O l] (g : O →+* O) :
    letI := wAlg (l := l) O; WittVector l O →ₐ[ℤ_[l]] WittVector l O :=
  letI := wAlg (l := l) O
  { WittVector.map g with
    commutes' := fun x => by
      show WittVector.map g (WittVector.map (ZMod.castHom (dvd_refl l) O) _) = WittVector.map (ZMod.castHom (dvd_refl l) O) _
      ext n
      rw [WittVector.map_coeff, WittVector.map_coeff]
      have : g.comp (ZMod.castHom (dvd_refl l) O) = ZMod.castHom (dvd_refl l) O := RingHom.ext_zmod _ _
      exact congrArg (fun f : ZMod l →+* O => f (((WittVector.equiv l).symm.toRingHom x).coeff n)) this }
end PadicSections.G.WittVectorPadicAlgebra
