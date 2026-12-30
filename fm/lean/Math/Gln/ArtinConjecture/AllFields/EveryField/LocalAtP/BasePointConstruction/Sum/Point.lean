import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.ChainPoint
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.VariableInjective
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.Part01
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.Part03
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.Part04
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem sum_pt (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0)
    (g : TamePrimesSquareInput s A) (a n : ℕ) :
    ∃ (𝔓 𝔩 𝔣 : Ideal (PlainUniversalRing O D Unit n)) (Φ : PlainUniversalRing O D Unit n →ₐ[O] PowerSeries (ResidueField O)),
      IsPBase (disc n) A 𝔓 (quiet D (a + n)) ∧ 𝔩.IsPrime ∧ 𝔩 ≤ RingHom.ker ((rootPt O s l h a n).hom O) ∧ 𝔩 ≤ 𝔓 ∧
      𝔣.IsPrime ∧ 𝔣 ≤ 𝔓 ∧ 𝔣 ≤ RingHom.ker Φ ∧ IsSumPt O s Φ ∧
      ∀ᶠ S in far A, conditionSolutionIdeal O (disc n) D.F (.diag { modp := True }) S ≤ 𝔩 ⊓ 𝔣 := by
  obtain ⟨T, hTS, hT, -, γ, hγ, det⟩ := g
  have hM := (exists_M (O := O) s h a n).choose_spec (RootBound₂ O s h a n) (M0_le_rootBound s h a n)
  let e' : D.K.Prime → Fin (n + 1) → R0 O n := fun w i => if hw : Wild w then 0 else rootCharts O s h a n ⟨w, hw⟩ i
  have he' : ∀ (v : TamePrime D.K) i, e' v.1 i = rootCharts O s h a n v i := fun v i => by simp only [e', dif_neg v.2]
  obtain ⟨R, _, _, _, 𝔮, _, σ, cnl, inj, keep, other, dvr, hq, hX, σloc, σsurj, σY, σU, σC⟩ :=
    step1 s (fv D a n (RootBound₂ O s h a n)) (fun x => constantCoeff_fv_chainPoint a n _ x) T (fun w hw => (hT w hw).1) (fun w hw => (hT w hw).2.2) γ hγ det e'
      (fun w hw i => by rw [he' ⟨w, (hT w hw).1⟩ i]; exact (hM ⟨w, (hT w hw).1⟩).choose_spec.1 i)
      (fun w hw x => by simp only [he' ⟨w, (hT w hw).1⟩]; exact (hM ⟨w, (hT w hw).1⟩).choose_spec.2.2 x)
  obtain ⟨E, z, zc, hE⟩ := step2 s l (fv D a n (RootBound₂ O s h a n)) (fun x => constantCoeff_fv_chainPoint a n _ x) (fv_injective₂ a n _) T hT γ hγ cnl 𝔮 dvr inj hq hX h
    (fun c ne x y e => by_contra fun k => chr_ne a n _ k (ne x) (ne y) e) σ σC
  exact step3 s l h a n e' he' T hT hTS γ hγ cnl 𝔮 σ inj keep other hq hX σloc σsurj σY σU σC E z zc hE

end ArtinAllFieldsProofs.GrowthAtP
