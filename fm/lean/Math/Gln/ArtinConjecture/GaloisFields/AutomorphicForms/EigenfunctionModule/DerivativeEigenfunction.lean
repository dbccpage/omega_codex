import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.DerivativeStability
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.StableLattice
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenfunctionModule₂
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem orb_fin (v : RamanujanSelberg.Pl k) (t : GL (Fin r) (v.adicCompletion k)) :
    (MulAction.orbit (RamanujanSelberg.KO v r) (t : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r)).Finite := by
  have ho := ArtinGaloisProofs.HeckeLevelConjugation.isOpen_integralGL_adicCompletion (K := k) (v := v) (n := r)
  have hc : IsCompact (RamanujanSelberg.KO v r : Set (GL (Fin r) (v.adicCompletion k))) := by
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact
  have := QuotientGroup.discreteTopology ho
  have h : IsCompact ((fun q : GL (Fin r) (v.adicCompletion k) => ((q * t : GL (Fin r) (v.adicCompletion k)) :
      GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r)) '' (RamanujanSelberg.KO v r : Set (GL (Fin r) (v.adicCompletion k)))) :=
    hc.image (continuous_quotient_mk'.comp (continuous_mul_const t))
  refine h.finite_of_discrete.subset ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨q, q.2, rfl⟩

theorem smooth_rightTranslate_finite [IsTotallyComplex k] (c : RamanujanSelberg.G k r) (hc : ∀ i j, (c.val i j).1 = if i = j then 1 else 0)
    (φ : RamanujanSelberg.G k r → ℂ) (hφ : IsSmoothAtInfinity₃ φ) : IsSmoothAtInfinity₃ (fun a => φ (a * c)) := by
  intro l
  rw [der_tr c hc φ l]
  refine ⟨(hφ l).1.comp (continuous_mul_const c), fun a g => ?_⟩
  have e : (fun t : ℝ => der l φ (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit * c)) =
      fun t : ℝ => der l φ (g * c * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit) := by
    funext t; rw [mul_assoc, comm_of _ c (complexPlaceEmbedding_finite_entry _ _) hc, ← mul_assoc]
  simp only []
  rw [e]; exact (hφ l).2 a (g * c)

theorem smooth_zero₂ [IsTotallyComplex k] : IsSmoothAtInfinity₃ (0 : RamanujanSelberg.G k r → ℂ) := by
  intro l; rw [der_zero]; exact ⟨continuous_const, fun _ _ => differentiableAt_const _⟩

theorem smooth_sum [IsTotallyComplex k] {ι : Type} (s : Finset ι) (F : ι → RamanujanSelberg.G k r → ℂ) (hF : ∀ i, IsSmoothAtInfinity₃ (F i)) :
    IsSmoothAtInfinity₃ (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using smooth_zero₂
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact smooth_add₃ _ _ (hF a) ih

theorem der_sum [IsTotallyComplex k] {ι : Type} (s : Finset ι) (F : ι → RamanujanSelberg.G k r → ℂ) (hF : ∀ i, IsSmoothAtInfinity₃ (F i))
    (l : List (LieAlgebraBasisIndex k r)) : der l (∑ i ∈ s, F i) = ∑ i ∈ s, der l (F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using der_zero l
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, der_add _ _ (hF a) (smooth_sum s F hF), ih]

theorem hecke_eq (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) (F : RamanujanSelberg.G k r → ℂ) :
    RamanujanSelberg.hecke v y F = ∑ h ∈ (orb_fin v y).toFinset, fun g => F (g * RamanujanSelberg.finitePlaceEmbedding v h.out) := by
  funext g
  rw [Finset.sum_apply]
  exact finsum_mem_eq_finite_toFinset_sum _ (orb_fin v y)

theorem der_hecke [IsTotallyComplex k] (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) (φ : RamanujanSelberg.G k r → ℂ)
    (hφ : IsSmoothAtInfinity₃ φ) (l : List (LieAlgebraBasisIndex k r)) : der l (RamanujanSelberg.hecke v y φ) = RamanujanSelberg.hecke v y (der l φ) := by
  rw [hecke_eq, hecke_eq, der_sum _ _ (fun h => smooth_rightTranslate_finite _ (jFin_fst v _) φ hφ)]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact der_tr _ (jFin_fst v _) φ l

theorem moEigDer : ArtinGalois.AutomorphicHeckeAnalysis.Mo.EigenfunctionUnderDerivatives := by
  intro k _ _ _ r Z hr Sg x φ l hφ hX
  refine ⟨hX.1, fun v hv => ⟨(hX.2 v hv).1, fun y hy g => ?_, fun y g => ?_⟩⟩
  · have h := der_tr _ (jFin_fst v y) φ l
    have e : (fun a => φ (a * RamanujanSelberg.finitePlaceEmbedding v y)) = φ := funext fun a => (hX.2 v hv).2.1 y hy a
    rw [e] at h
    exact (congrFun h g).symm
  · rw [← der_hecke v y φ hφ.1 l]
    have e : RamanujanSelberg.hecke v y φ = evX x v y⁻¹ • φ := funext fun a => (hX.2 v hv).2.2 y a
    rw [e, der_smul _ φ hφ.1 l]
    rfl

end ArtinGaloisProofs.EigenfunctionModule₂
