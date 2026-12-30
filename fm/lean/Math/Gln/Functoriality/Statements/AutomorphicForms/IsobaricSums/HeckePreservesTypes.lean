import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.Levels
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G)
namespace HeckeOperatorOnKTypes
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem int_mem {Y X : Type} [MeasurableSpace Y] (ν : Measure Y) (T : Submodule ℂ (X → ℂ))
    (fd : FiniteDimensional ℂ T) (F : Y → X → ℂ) (hF : ∀ y, F y ∈ T)
    (hi : ∀ x, Integrable (fun y => F y x) ν) : (fun x => ∫ y, F y x ∂ν) ∈ T := by
  have hs : Submodule.span ℂ (Set.range (fun t : T => (t : X → ℂ))) = T := by
    rw [Subtype.range_coe_subtype]; exact Submodule.span_eq T
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun t : T => (t : X → ℂ)))) := by
    rw [hs]; exact fd
  obtain ⟨m, t, c, h⟩ := SymplecticTransfer.E4.exists_lagrange_dual_expansion (fun t : T => (t : X → ℂ))
  have h' : ∀ y, F y = ∑ j, ((c j).sum fun x a => a * F y x) • ((t j : T) : X → ℂ) :=
    fun y => h _ (hs.symm ▸ hF y)
  have hc : ∀ j, Integrable (fun y => (c j).sum fun x a => a * F y x) ν := fun j =>
    integrable_finsetSum _ fun x _ => (hi x).const_mul _
  have e : (fun x => ∫ y, F y x ∂ν) = ∑ j, (∫ y, (c j).sum fun x a => a * F y x ∂ν) • ((t j : T) : X → ℂ) := by
    funext x
    have : ∀ y, F y x = ∑ j, ((c j).sum fun x a => a * F y x) * ((t j : T) : X → ℂ) x := fun y => by
      conv_lhs => rw [h' y]
      simp [Finset.sum_apply]
    simp_rw [this]
    rw [integral_finsetSum _ fun j _ => (hc j).mul_const _]
    simp [Finset.sum_apply, integral_mul_const]
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (t j).2
theorem cont_f {v : Pl K} {f : GL (Fin n) (AdelicSymplecticBasics.Fv K v) → ℂ} (hf : SymplecticTransfer.IsHecke v f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have ho : IsOpen ((fun x => g⁻¹ * x) ⁻¹' (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (AdelicSymplecticBasics.Fv K v)))) :=
    SymplecticTransfer.integralGLSubgroup_open.preimage (continuous_const.mul continuous_id)
  have hm : ∀ᶠ x in 𝓝 g, f x = f g := by
    filter_upwards [ho.mem_nhds (by simp [one_mem])] with x hx
    have := (hf.2 _ hx g).2
    rw [mul_inv_cancel_left] at this
    exact this
  exact continuousAt_const.congr (hm.mono fun x hx => hx.symm)
def opH (v : Pl K) (f : GL (Fin n) (AdelicSymplecticBasics.Fv K v) → ℂ) (hf : SymplecticTransfer.IsHecke v f) : Oper (G K n) where
  Z := GL (Fin n) (AdelicSymplecticBasics.Fv K v)
  ν := SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (AdelicSymplecticBasics.Fv K v)))
  sf := by
    haveI : SecondCountableTopology (GL (Fin n) (AdelicSymplecticBasics.Fv K v)) := SymplecticTransfer.glSecondCountable
    haveI : SigmaCompactSpace (GL (Fin n) (AdelicSymplecticBasics.Fv K v)) := sigmaCompactSpace_of_locallyCompact_secondCountable
    infer_instance
  a := f
  ma := (cont_f hf).measurable
  int := (cont_f hf).integrable_of_hasCompactSupport hf.1
  j := finitePlaceEmbeddingGL v
  mj := (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v).measurable
  C := finitePlaceEmbeddingGL v '' tsupport f
  cpt := hf.1.isCompact.image (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)
  supp z hz := ⟨z, subset_tsupport _ hz, rfl⟩
theorem act_eq (v : Pl K) (f : GL (Fin n) (AdelicSymplecticBasics.Fv K v) → ℂ) (hf : SymplecticTransfer.IsHecke v f) (φ : G K n → ℂ) (g : G K n) :
    (opH v f hf).act φ g = ∫ y, f y * φ (g * finitePlaceEmbeddingGL v y) ∂SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (AdelicSymplecticBasics.Fv K v))) := rfl
theorem act_K {T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ)} {v : Pl K} (sT : IsSphericalKTypeSpace T v) {f : GL (Fin n) (AdelicSymplecticBasics.Fv K v) → ℂ}
    (hf : SymplecticTransfer.IsHecke v f) {φ : G K n → ℂ} (hT : HasKTypesIn T φ) (a : G K n) (κ : StandardMaximalCompactAdelic K n) :
    (opH v f hf).act φ (a * κ.1) =
      ∫ y, f y * φ (a * finitePlaceEmbeddingGL v y * κ.1) ∂SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (AdelicSymplecticBasics.Fv K v))) := by
  rw [act_eq]
  set k := LocalHarmonicAnalysis.NumberFieldFlath.cA v κ.1 with hk
  have hkK : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := (LocalHarmonicAnalysis.NumberFieldFlath.mem_adelicCompact_iff_components.1 κ.2).2 v
  set u : G K n := κ.1 * (finitePlaceEmbeddingGL v k)⁻¹ with hu
  have huK : u ∈ StandardMaximalCompactAdelic K n := mul_mem κ.2 (inv_mem (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral hkK))
  have huc : LocalHarmonicAnalysis.NumberFieldFlath.cA v u = 1 := by simp [hu, LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_self, hk]
  have hκ : κ.1 = u * finitePlaceEmbeddingGL v k := by simp [hu]
  have hcomm : ∀ y, u * finitePlaceEmbeddingGL v y = finitePlaceEmbeddingGL v y * u := fun y =>
    (LocalHarmonicAnalysis.NumberFieldFlath.isLocalProductRight_finitePlace (n := n) v).comm ⟨u, huc⟩ y
  have e1 := integral_mul_left_eq_self (μ := SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (AdelicSymplecticBasics.Fv K v))))
    (fun y => f y * φ (a * u * finitePlaceEmbeddingGL v y)) k
  have e2 : ∀ y, f (k * y) * φ (a * u * finitePlaceEmbeddingGL v (k * y)) = f y * φ (a * κ.1 * finitePlaceEmbeddingGL v y) := fun y => by
    rw [(hf.2 k hkK y).1, map_mul, hκ]; simp only [mul_assoc]
  simp only [e2] at e1
  simp only [mul_assoc] at e1 ⊢
  rw [e1]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have := sT _ (hT (a * finitePlaceEmbeddingGL v y)) ⟨u, huK⟩ κ k hkK hκ
  simp only [mul_assoc] at this
  simp only [hcomm y, this]
end HeckeOperatorOnKTypes
theorem heckePreservesKTypes_holds : HeckeOperatorOnKTypes := by
  intro K _ _ n T v gT sT f hf
  refine ⟨HeckeOperatorOnKTypes.opH v f hf, fun φ hφ hT a => ?_, fun φ g => rfl⟩
  have e : (fun κ : StandardMaximalCompactAdelic K n => (HeckeOperatorOnKTypes.opH v f hf).act φ (a * κ.1)) = fun κ : StandardMaximalCompactAdelic K n =>
      ∫ y, f y * φ (a * finitePlaceEmbeddingGL v y * κ.1) ∂SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (AdelicSymplecticBasics.Fv K v))) :=
    funext fun κ => HeckeOperatorOnKTypes.act_K sT hf hT a κ
  rw [e]
  refine HeckeOperatorOnKTypes.int_mem _ T gT.fd (fun y κ => f y * φ (a * finitePlaceEmbeddingGL v y * κ.1)) (fun y => ?_) fun κ => ?_
  · exact T.smul_mem (f y) (hT (a * finitePlaceEmbeddingGL v y))
  · refine Continuous.integrable_of_hasCompactSupport ((HeckeOperatorOnKTypes.cont_f hf).mul ?_) hf.1.mul_right
    exact hφ.comp ((continuous_const.mul (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)).mul continuous_const)
end IsobaricSumTheory
end
