import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonProperties
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.SmoothFunctionModule
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.RepresentationDerivative
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section

namespace ArtinGaloisProofs.CochainTransferAdditive
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

section lin
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ (GL (Fin D.N) D.K) V} {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
  {U : Subgroup (FiniteAdelicGL₁₁ D)}

theorem pairT_smul_add (c : ℂ) : ∀ (k : ℕ) (a b : Alt D V k) (X : Fin (k + 1) → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N),
    chevalleyEilenbergPairTerm D k (c • a + b) X x = c • chevalleyEilenbergPairTerm D k a X x + chevalleyEilenbergPairTerm D k b X x
  | 0, _, _, _, _ => by simp [chevalleyEilenbergPairTerm]
  | k + 1, a, b, X, x => by
    simp only [chevalleyEilenbergPairTerm, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · simp only [AlternatingMap.add_apply, AlternatingMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_add]
      rw [smul_comm]
    · simp

theorem diagonalChevalleyEilenbergValue_smul_add (hext : IsArchimedeanExtension D j σ ρi) (c : ℂ) {k : ℕ} (a b : Om D j ρi U k) (X : Fin (k + 1) → ComplexLieAlgebraCoordinates D)
    (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j ρi k (c • (a : Alt D V k) + (b : Alt D V k)) X ℓ x =
      c * diagonalChevalleyEilenbergValue D j ρi k (a : Alt D V k) X ℓ x + diagonalChevalleyEilenbergValue D j ρi k (b : Alt D V k) X ℓ x := by
  have hR := (ArtinGalois.HarmonicFormComparison.derivedRepBilinearBracket_holds D j σ ρi hext).1
  unfold diagonalChevalleyEilenbergValue
  rw [pairT_smul_add D c k, map_add, map_smul, smul_eq_mul, mul_add, Finset.mul_sum]
  have h : ∀ i : Fin (k + 1),
      (-1 : ℂ) ^ (i : ℕ) * (dC D j (fun y => ℓ ((c • (a : Alt D V k) + (b : Alt D V k)) (Fin.removeNth i X) y)) (X i) x +
        dRho D ρi (X i) ((c • (a : Alt D V k) + (b : Alt D V k)) (Fin.removeNth i X) x) ℓ) =
      c * ((-1 : ℂ) ^ (i : ℕ) * (dC D j (fun y => ℓ ((a : Alt D V k) (Fin.removeNth i X) y)) (X i) x +
        dRho D ρi (X i) ((a : Alt D V k) (Fin.removeNth i X) x) ℓ)) +
      (-1 : ℂ) ^ (i : ℕ) * (dC D j (fun y => ℓ ((b : Alt D V k) (Fin.removeNth i X) y)) (X i) x +
        dRho D ρi (X i) ((b : Alt D V k) (Fin.removeNth i X) x) ℓ) := by
    intro i
    obtain ⟨ℓ', hℓ'⟩ := hR (X i) ℓ
    have ha : IsSmoothAtInfinity₂ D j (fun y => ℓ ((a : Alt D V k) (Fin.removeNth i X) y)) := a.2.2.1 _ ℓ
    have hb : IsSmoothAtInfinity₂ D j (fun y => ℓ ((b : Alt D V k) (Fin.removeNth i X) y)) := b.2.2.1 _ ℓ
    have e : (fun y => ℓ ((c • (a : Alt D V k) + (b : Alt D V k)) (Fin.removeNth i X) y)) =
        c • (fun y => ℓ ((a : Alt D V k) (Fin.removeNth i X) y)) + (fun y => ℓ ((b : Alt D V k) (Fin.removeNth i X) y)) := by
      funext y; simp
    rw [e, ArtinGaloisProofs.DeRhamDifferentialSquare.complexDeriv_add_of_smooth D j (ArtinGaloisProofs.DeRhamDifferentialSquare.smooth_smul_adelic D j ha c) hb, ArtinGaloisProofs.DeRhamDifferentialSquare.complexDeriv_smul_of_smooth D j ha c, hℓ', hℓ', hℓ']
    simp only [AlternatingMap.add_apply, AlternatingMap.smul_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
      smul_eq_mul]
    ring
  simp only [h, Finset.sum_add_distrib]
  ring

theorem d_lin_zero (hext : IsArchimedeanExtension D j σ ρi) {d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)}
    (hd : IsChevalleyEilenbergOnForms D j ρi U d) (c : ℂ) {k : ℕ} (a b : Om D j ρi U k) (ha : d k a = 0) (hb : d k b = 0) :
    d k (c • a + b) = 0 := by
  apply Subtype.ext
  refine AlternatingMap.ext fun X => funext fun x => ?_
  rw [ZeroMemClass.coe_zero, AlternatingMap.zero_apply, Pi.zero_apply, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  have ha' := hd k a X x ℓ
  have hb' := hd k b X x ℓ
  rw [ha] at ha'
  rw [hb] at hb'
  simp only [ZeroMemClass.coe_zero, AlternatingMap.zero_apply, Pi.zero_apply, map_zero] at ha' hb'
  rw [hd, Submodule.coe_add, Submodule.coe_smul, diagonalChevalleyEilenbergValue_smul_add D j hext, ← ha', ← hb']
  simp

end lin

section form
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ}

omit [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] in
theorem form_lin (w : S.CoefficientSystem δ) {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {a b : AutomorphicCohomology.Frm G Gf ι δ} (c : ℂ)
    (ha : AutomorphicCohomology.Form w Γ L a) (hb : AutomorphicCohomology.Form w Γ L b) : AutomorphicCohomology.Form w Γ L (c • a + b) := by
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, ha.1.eqK k hk x, hb.1.eqK k hk x]
  · simp only [Pi.add_apply, Pi.smul_apply]
    rw [ha.1.inv γ hγ x, hb.1.inv γ hγ x]
  · simp only [Pi.add_apply, Pi.smul_apply]
    rw [ha.1.lev u x, hb.1.lev u x, smul_add, smul_comm]
  · exact UnitaryBaseChange.IsLocallySmoothRestriction.pi fun p => ((UnitaryBaseChange.smooth_const_lieGroup c).mul ((ha.2 y).app p)).add ((hb.2 y).app p)

end form

end ArtinGaloisProofs.CochainTransferAdditive

open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

set_option maxHeartbeats 800000 in
theorem ArtinGalois.HarmonicFormComparison.classAdditiveOfRepresentative_holds : ArtinGalois.HarmonicFormComparison.ClassAdditiveOfRepresentative := by
  unfold ArtinGalois.HarmonicFormComparison.ClassAdditiveOfRepresentative ArtinGalois.HarmonicFormComparison.ClassTransportAdditive
  intro hR hW B D j wt V _ _ σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP c x x'
  obtain ⟨a, ha⟩ := hR D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP x
  obtain ⟨b, hb⟩ := hR D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP x'
  obtain ⟨a', ha'⟩ := hR D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP (c • x + x')
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := Classical.epsilon_spec ⟨a, ha⟩
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := Classical.epsilon_spec ⟨b, hb⟩
  have hs := Classical.epsilon_spec ⟨a', ha'⟩
  unfold ArtinGalois.HarmonicFormComparison.HarmonicComparisonMap
  set ω : ArtinGalois.HarmonicFormComparison.Om D j ρi U i := Classical.epsilon (ArtinGalois.HarmonicFormComparison.RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl x)
  set ω' : ArtinGalois.HarmonicFormComparison.Om D j ρi U i := Classical.epsilon (ArtinGalois.HarmonicFormComparison.RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl x')
  have hW' := hW D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP
  obtain ⟨⟨hH, -, -, -, -, -, -, hch, -⟩, hcl, hd, hClF⟩ := hP
  have hdeg : ∀ w : ArtinGalois.HarmonicFormComparison.Alt D V i, AutomorphicCohomology.HasFormDegree i (ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw i w) := by
    intro w y p hp
    simp [ArtinGalois.HarmonicFormComparison.TfQ, hp]
  have hclo : ∀ w : ArtinGalois.HarmonicFormComparison.Om D j ρi U i, d i w = 0 →
      AutomorphicCohomology.dExt M.u.w (ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw i w) = 0 := by
    intro w hw
    rw [← hch d hd i w, hw, ZeroMemClass.coe_zero, map_zero]
  have hT : ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw i ((c • ω + ω' : ArtinGalois.HarmonicFormComparison.Om D j ρi U i) : ArtinGalois.HarmonicFormComparison.Alt D V i) =
      c • ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw i ω + ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw i ω' := by
    rw [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul]
  have hrep : ArtinGalois.HarmonicFormComparison.RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl (c • x + x') (c • ω + ω') := by
    refine ⟨fun γ => ?_, ArtinGaloisProofs.CochainTransferAdditive.d_lin_zero D j hH.2.2.1 hd c ω ω' ha2 hb2, fun X m t h => ?_, ?_, ?_⟩
    · rw [map_add, map_smul, ha1, hb1]
    · rw [Submodule.coe_add, Submodule.coe_smul, AlternatingMap.add_apply, AlternatingMap.smul_apply,
        ha3 X m t h, hb3 X m t h, smul_zero, add_zero]
    · rw [hT]; exact ArtinGaloisProofs.CochainTransferAdditive.form_lin M.u.w c ha4 hb4
    · exact (hClF.2.1 ω ω' c ha1 ha2 hb1 hb2).trans (congrArg₂ (fun u v => c • u + v) ha5 hb5)
  rw [hW' _ _ _ hs hrep, hT]
  exact hcl.lin _ _ c ha4 (hdeg _) (hclo ω ha2) hb4 (hdeg _) (hclo ω' hb2)
