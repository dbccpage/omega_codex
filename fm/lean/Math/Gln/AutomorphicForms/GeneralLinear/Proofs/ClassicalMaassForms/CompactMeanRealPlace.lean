import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformInfinitePlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.TwistCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompactMeanRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ClassicalMaassForms

variable {k : Type} [Field k] [NumberField k]

theorem logNormDet_mul_of_det_eq_one {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k ℝ ι) (i : ι) {n : ℕ} (o : GL (Fin n) ℝ) (ho : o.val.det = 1) (g : G k n) :
    lnd (g * jA A i o) = lnd g := by
  have h1 : GeneralLinearGroup.det (jA A i o : G k n) = 1 := by
    apply Units.ext
    rw [DeterminantCharacterTwist.det_place_embedding, ho]; simp
  unfold lnd
  rw [map_mul, h1, mul_one]

theorem fixedByCompact_twist {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k ℝ ι) (i : ι) {n : ℕ} (u : ℝ) (F : G k n → ℂ) (h : SphericalVectors.FxK (jA A i) F) :
    SphericalVectors.FxK (jA A i) (ClassicalMaassForms.tw u F) := by
  intro o ho hd g
  have hdet : o.val.det = 1 := hd (by simp [dd])
  simp only [ClassicalMaassForms.tw]
  rw [logNormDet_mul_of_det_eq_one A i o hdet, h o ho hd]

theorem bz {n : ℕ} (F : G k n → ℂ) (h : IsCuspForm F) (hz : IsPositiveScalarInvariant F) : IsBoundedAutomorphicScalarFixed F :=
  ⟨h.cont, h.bdd, fun γ g _ => h.inv γ g, hz⟩

theorem back (hq : NumberFieldPlaces.St_q1) (x : Pl k) (u : ℝ) (b : Multiset ℂ) :
    ((b.map (· * (q x : ℂ) ^ (-(u * I)))).map (· * (q x : ℂ) ^ (-(((-u : ℝ) : ℂ) * I)))) = b := by
  have hq0 : (q x : ℂ) ≠ 0 := by
    have := (hq k).1 x
    exact_mod_cast (by linarith : q x ≠ 0)
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id b]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp, id]
  rw [mul_assoc, ← Complex.cpow_add _ _ hq0]
  simp

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → NumberFieldPlaces.St_q1 → ArchimedeanConverse.UnitaryHaarProbabilityExists → St_Etw → CompactMeanOfCuspForm → EigenformClassAtRealPlace := by
  intro _ _ _ hq hnu htw hmn k _ _ _ ι _ A i f T a w₁ h S b M u ⟨_, hpar, _, hMd, hLev, hZf, hZw, hip⟩ hfx
  obtain ⟨ν, hν⟩ := hnu ℝ f.n
  have t1 := htw k f.n u f.φ
  have t2 := htw k f.n u w₁
  obtain ⟨hc, hfk, hlv, hsat⟩ := hmn k ℝ ι A f.n ν i M (ClassicalMaassForms.tw u f.φ) (ClassicalMaassForms.tw u w₁) f.pos hν
    (bz _ (t1.2.2.2.1 f.cusp) hZf) (fixedByCompact_twist A i u _ hfx) (t2.2.2.2.1 h) hZw (t2.2.2.2.2.2.1 M hLev) hip
  have t3 := htw k f.n (-u) (SphericalVectors.mK ν (jA A i) (ClassicalMaassForms.tw u w₁))
  have hS : ∀ x ∉ S, Sat x (ClassicalMaassForms.tw (-u) (SphericalVectors.mK ν (jA A i) (ClassicalMaassForms.tw u w₁))) (b x) := fun x hx => by
    have := t3.2.2.2.2.2.2 x _ (hsat x _ (t2.2.2.2.2.2.2 x _ (hpar x hx)))
    rwa [back hq] at this
  refine ⟨ClassicalMaassForms.tw (-u) (SphericalVectors.mK ν (jA A i) (ClassicalMaassForms.tw u w₁)), ⟨t3.2.2.2.1 hc, ?_, M, hMd, t3.2.2.2.2.2.1 M hlv⟩,
    fixedByCompact_twist A i _ _ hfk, hS⟩
  have hco : ∀ᶠ x in cofinite, x ∉ S := S.finite_toSet.compl_mem_cofinite
  exact hco.mono fun x hx => ⟨b x, hpar x hx, hS x hx⟩

end GeneralLinearForms.Proofs₂.CompactMeanRealPlace
