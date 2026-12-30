import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.OperatorsCommute
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section deg
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (v : RamanujanSelberg.Pl k)

def DoubleCosetRepresentatives₈ (z : GL (Fin r) (v.adicCompletion k)) : Finset (GL (Fin r) (v.adicCompletion k)) :=
  (ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := r) (v := v) z).choose

theorem isReps_integralGL_Jr (z : GL (Fin r) (v.adicCompletion k)) : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup v (Fin r)) z (DoubleCosetRepresentatives₈ v z) :=
  (ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := r) (v := v) z).choose_spec

theorem isReps_KO_Jr (z : GL (Fin r) (v.adicCompletion k)) : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) z (DoubleCosetRepresentatives₈ v z) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact isReps_integralGL_Jr v z

def doubleCosetDegree (z : GL (Fin r) (v.adicCompletion k)) : ℕ := (DoubleCosetRepresentatives₈ v z).card

theorem doubleCosetDegree_ne_zero (z : GL (Fin r) (v.adicCompletion k)) : (doubleCosetDegree v z : ℂ) ≠ 0 := by
  exact_mod_cast ArtinGaloisProofs.a12_satake.card_ne (isReps_KO_Jr v z)

theorem hecke_avg (z : GL (Fin r) (v.adicCompletion k)) {F : RamanujanSelberg.G k r → ℂ}
    (hF : ∀ x ∈ RamanujanSelberg.KO v r, ∀ y, F (y * RamanujanSelberg.finitePlaceEmbedding v x) = F y) (p : RamanujanSelberg.G k r) :
    ((doubleCosetDegree v z : ℂ))⁻¹ * RamanujanSelberg.hecke v z F p = ArtinGaloisProofs.a12_satake.avg (fun u => F (p * RamanujanSelberg.finitePlaceEmbedding v u)) z := by
  rw [ArtinGaloisProofs.a12_satake.hecke_J hF (one_mem _) (one_mem _) (show z = 1 * z * 1 by group) (isReps_KO_Jr v z) p]
  have hR : ArtinGaloisProofs.a12_satake.IsRightIntegralInvariant₃ (v := v) (fun u => F (p * RamanujanSelberg.finitePlaceEmbedding v u)) := fun g kk hk => by
    rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hk; simp only [map_mul, ← mul_assoc, hF kk hk]
  rw [ArtinGaloisProofs.a12_satake.fib' hR (isReps_integralGL_Jr v z), ← mul_assoc]
  rw [show ((DoubleCosetRepresentatives₈ v z).card : ℂ) = (doubleCosetDegree v z : ℂ) from rfl, inv_mul_cancel₀ (doubleCosetDegree_ne_zero v z), one_mul]

theorem opRel_fun (y g : GL (Fin r) (v.adicCompletion k)) {F : RamanujanSelberg.G k r → ℂ}
    (hF : ∀ x ∈ RamanujanSelberg.KO v r, ∀ y, F (y * RamanujanSelberg.finitePlaceEmbedding v x) = F y) (p : RamanujanSelberg.G k r) :
    ∑ x ∈ DoubleCosetRepresentatives₈ v g, ((doubleCosetDegree v (y * x) : ℂ))⁻¹ * RamanujanSelberg.hecke v (y * x) F p =
      ((doubleCosetDegree v y : ℂ))⁻¹ * RamanujanSelberg.hecke v y (RamanujanSelberg.hecke v g F) p := by
  simp_rw [hecke_avg v _ hF p]
  rw [hecke_avg v y (hecke_right_invariant v g hF) p]
  have hR : ArtinGaloisProofs.a12_satake.IsRightIntegralInvariant₃ (v := v) (fun u => F (p * RamanujanSelberg.finitePlaceEmbedding v u)) := fun g kk hk => by
    rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hk; simp only [map_mul, ← mul_assoc, hF kk hk]
  rw [ArtinGaloisProofs.a12_satake.avg_sum hR y (DoubleCosetRepresentatives₈ v g)]
  congr 1; funext u
  rw [ArtinGaloisProofs.a12_satake.hecke_J hF (one_mem _) (one_mem _) (show g = 1 * g * 1 by group) (isReps_KO_Jr v g)]
  simp only [map_mul, mul_assoc]

end deg

section hrel
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) [Z.μ.IsMulRightInvariant]

theorem hecke_doubleCoset_invariant {v : RamanujanSelberg.Pl k} (g : GL (Fin r) (v.adicCompletion k)) {k1 k2 : GL (Fin r) (v.adicCompletion k)}
    (h1 : k1 ∈ RamanujanSelberg.KO v r) (h2 : k2 ∈ RamanujanSelberg.KO v r) {F : RamanujanSelberg.G k r → ℂ}
    (hF : ∀ x ∈ RamanujanSelberg.KO v r, ∀ y, F (y * RamanujanSelberg.finitePlaceEmbedding v x) = F y) : RamanujanSelberg.hecke v (k1 * g * k2) F = RamanujanSelberg.hecke v g F := by
  funext x
  rw [ArtinGaloisProofs.a12_satake.hecke_J hF h1 h2 rfl (isReps_KO_Jr v g) x,
    ArtinGaloisProofs.a12_satake.hecke_J hF (one_mem _) (one_mem _) (show g = 1 * g * 1 by group) (isReps_KO_Jr v g) x]

theorem heckeOperator_doubleCoset_invariant {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (g : GL (Fin r) (v.adicCompletion k)) {k1 k2 : GL (Fin r) (v.adicCompletion k)}
    (h1 : k1 ∈ RamanujanSelberg.KO v r) (h2 : k2 ∈ RamanujanSelberg.KO v r) : Top Z Sg hv (k1 * g * k2) = Top Z Sg hv g := by
  refine H_ext Z Sg fun f => ?_
  rw [Top_eq, Top_eq]
  congr 1
  have hf : Z.L2 Sg f.1 := f.2
  exact Subtype.ext (hecke_doubleCoset_invariant g h1 h2 (hf.2.2.1 v hv))

theorem hecke_one {v : RamanujanSelberg.Pl k} (F : RamanujanSelberg.G k r → ℂ)
    (hF : ∀ x ∈ RamanujanSelberg.KO v r, ∀ y, F (y * RamanujanSelberg.finitePlaceEmbedding v x) = F y) : RamanujanSelberg.hecke v (1 : GL (Fin r) (v.adicCompletion k)) F = F := by
  have hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) (1 : GL (Fin r) (v.adicCompletion k)) {1} :=
    ⟨fun j hj => ⟨1, one_mem _, 1, one_mem _, by rw [Finset.mem_singleton.1 hj]; group⟩,
      fun u hu w hw => ⟨1, ⟨Finset.mem_singleton_self _, by simpa using mul_mem hu hw⟩,
        fun j hj => Finset.mem_singleton.1 hj.1⟩⟩
  funext x
  rw [ArtinGaloisProofs.a12_satake.hecke_J hF (one_mem _) (one_mem _) (show (1 : GL (Fin r) (v.adicCompletion k)) = 1 * 1 * 1 by group) hJ x]
  simp

theorem Top_K {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) {kk : GL (Fin r) (v.adicCompletion k)} (hk : kk ∈ RamanujanSelberg.KO v r) :
    Top Z Sg hv kk = 1 := by
  rw [show kk = kk * 1 * 1 by group, heckeOperator_doubleCoset_invariant Z Sg hv 1 hk (one_mem _)]
  refine H_ext Z Sg fun f => ?_
  rw [Top_eq, ContinuousLinearMap.one_apply]
  have hf : Z.L2 Sg f.1 := f.2
  congr 1
  exact Subtype.ext (hecke_one f.1 (hf.2.2.1 v hv))

theorem Top_opRel {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (y g : GL (Fin r) (v.adicCompletion k)) :
    ∑ x ∈ DoubleCosetRepresentatives₈ v g, ((doubleCosetDegree v (y * x) : ℂ))⁻¹ • Top Z Sg hv (y * x) =
      ((doubleCosetDegree v y : ℂ))⁻¹ • (Top Z Sg hv y * Top Z Sg hv g) := by
  refine H_ext Z Sg fun f => ?_
  have hf : Z.L2 Sg f.1 := f.2
  have L : (∑ x ∈ DoubleCosetRepresentatives₈ v g, ((doubleCosetDegree v (y * x) : ℂ))⁻¹ • Top Z Sg hv (y * x)) (toH Z Sg f) =
      toH Z Sg (∑ x ∈ DoubleCosetRepresentatives₈ v g, ((doubleCosetDegree v (y * x) : ℂ))⁻¹ • HkV Z Sg hv (y * x) f) := by
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, Top_eq,
      map_sum, map_smul]
  have R : (((doubleCosetDegree v y : ℂ))⁻¹ • (Top Z Sg hv y * Top Z Sg hv g)) (toH Z Sg f) =
      toH Z Sg (((doubleCosetDegree v y : ℂ))⁻¹ • HkV Z Sg hv y (HkV Z Sg hv g f)) := by
    simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.coe_comp', Function.comp_apply, Top_eq, map_smul]
  rw [L, R]
  congr 1
  refine Subtype.ext (funext fun p => ?_)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, val_sphericalHeckeMap]
  exact opRel_fun v y g (hf.2.2.1 v hv) p

end hrel
end ArtinGaloisProofs.HeckeSpectralMeasurePair
