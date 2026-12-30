import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.AbstractRings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.QuotientFamily
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.TorsionFreeLevel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.FamilyStatements
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.LocalComponents
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Density
noncomputable section
namespace ArtinSoluble.L.Multivectors.Germ
open ArtinGalois.Fam ArtinGaloisProofs.F9_germ Iwasawa Filter
open DworkFamily.St (Ql)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {B : ArtinGalois.Fam.Base} {D D' : Datum B} {c : Coef B} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝔊 : Loci D c} (𝓕 : FamilyThroughAnchor 𝔊 φ0)

scoped instance (priority := high) wg_commGroup (D : Datum B) : CommGroup (WeightGroup D) := inferInstance
scoped instance (priority := high) wg_group (D : Datum B) : Group (WeightGroup D) := (wg_commGroup D).toGroup
scoped instance (priority := high) wg_topologicalSpace (D : Datum B) : TopologicalSpace (WeightGroup D) := inferInstance

theorem mu_one {χ : Arith D} {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (h : EvSr χ f) : χ.μ = 1 ↔ ∀ w : WeightGroup D, f (of c.O (w, 1)) = 1 :=
  MonoidHom.ext_iff.trans (forall_congr' fun w => by rw [h.2.1]; simp)

theorem delta_eq {χ : Arith D} {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (h : EvSr χ f) (d) : χ.δ d = f (of c.O (1, d)) := by rw [h.2.1]; simp

variable (hF : Main.FamilyTheorems)
include hF

structure Chart where
  D₂ : Datum B
  𝔊₂ : Loci D₂ c
  φ₂ : RamanujanSelberg.G D₂.K D₂.N → ℂ
  fam : FamilyThroughAnchor 𝔊₂ φ₂
  K_eq : D₂.K = D.K
  max : D₂.P = ∅ ∧ ∀ u : RamanujanSelberg.Pl D₂.F, ↑B.p ∈ u.asIdeal → ¬ D₂.nn ≤ u.asIdeal
  unr : ∀ w, UnrAt w φ₂
  ν : WeightGroup D × Dg D →ₜ* WeightGroup D₂ × Dg D₂
  sur : Function.Surjective ν
  ker : ∀ g, ν g = 1 ↔ g.2 = 1
  q : 𝓕.TT →+* fam.TT
  h : 𝓕.A
  ne : 𝓕.x0 h ≠ 0
  is : IsChart (S := WeightDiamondIwasawaAlgebra D c) (S₂ := WeightDiamondIwasawaAlgebra D₂ c) (push c.O ν).toRingHom q (algebraMap _ _ h)
  good : ∀ x : 𝓕.TT →+* Ql B.p, x (algebraMap _ _ h) ≠ 0 → 𝓕.Good x
  appr : ∀ χ (x : fam.TT →+* Ql B.p) Fs, 𝓕.Appr χ (x.comp q) Fs → x.comp q (algebraMap _ _ h) ≠ 0 →
    ∃ ψ Gs, fam.Appr ψ x Gs ∧ ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, IsCuspidalBaseChange₃ (Fs n) (Gs n)

omit hF in
theorem ovDeg_self {k : DworkFamily.St.Fld} [NumberField k] {v w : RamanujanSelberg.Pl k} {f} : LiesOverWithResidueDegree w v f ↔ w = v ∧ f = 1 := by
  rw [LiesOverWithResidueDegree, liesOver_iff_eq]
  refine and_congr_right fun e => ?_
  rw [e, eq_comm]; exact Nat.pow_eq_self_iff (NumberField.HeightOneSpectrum.one_lt_absNorm v)

end ArtinSoluble.L.Multivectors.Germ
