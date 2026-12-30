import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.PolynomialAction
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.GeometricSums
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.HeckeCommutation
variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem inc_spec (w : Pl E) (g : GLv (Fin N) w) :
    SimpleTraceFormula.cp w (UnitaryTraceFormula.inc w g) = g ∧ ∀ u, u ≠ w → SimpleTraceFormula.cp u (UnitaryTraceFormula.inc w g) = 1 := by
  let y0 : ∀ v : Pl E, GLv (Fin N) v := Function.update (fun _ => 1) w g
  have b : y0 w = g := Function.update_self ..
  have a := SimpleTraceFormula.Soft.cp_ins_of_mem {w} (fun v => y0 v.1) ⟨w, Finset.mem_singleton_self w⟩
  have c : ∀ u, u ≠ w → SimpleTraceFormula.cp u (SimpleTraceFormula.Soft.ins {w} fun v => y0 v.1) = 1 := fun u hu =>
    SimpleTraceFormula.Soft.cp_ins_of_not_mem {w} _ (by simpa using hu)
  have h : ∃ x : SimpleTraceFormula.GF E N, SimpleTraceFormula.cp w x = g ∧ ∀ u, u ≠ w → SimpleTraceFormula.cp u x = 1 :=
    ⟨SimpleTraceFormula.Soft.ins {w} fun v => y0 v.1, a.trans b, c⟩
  exact Classical.epsilon_spec h

def localInclusionHom (w : Pl E) : GLv (Fin N) w →* SimpleTraceFormula.GF E N where
  toFun := UnitaryTraceFormula.inc w
  map_one' := SimpleTraceFormula.Soft.finiteAdelicGL_ext_component _ _ fun u => by
    by_cases h : u = w
    · subst h; simp [(inc_spec u 1).1]
    · simp [(inc_spec w 1).2 u h]
  map_mul' a b := SimpleTraceFormula.Soft.finiteAdelicGL_ext_component _ _ fun u => by
    by_cases h : u = w
    · subst h; simp [(inc_spec u _).1]
    · simp [(inc_spec w _).2 u h]
theorem localInclusionHom_apply (w : Pl E) (g : GLv (Fin N) w) : localInclusionHom w g = UnitaryTraceFormula.inc w g := rfl

theorem inc_comm {w u : Pl E} (h : w ≠ u) (g : GLv (Fin N) w) (g' : GLv (Fin N) u) :
    UnitaryTraceFormula.inc w g * UnitaryTraceFormula.inc u g' = UnitaryTraceFormula.inc u g' * UnitaryTraceFormula.inc w g := SimpleTraceFormula.Soft.finiteAdelicGL_ext_component _ _ fun v => by
  by_cases a : v = w
  · subst a; simp [(inc_spec v _).1, (inc_spec u _).2 v h]
  · by_cases b : v = u
    · subst b; simp [(inc_spec v _).1, (inc_spec w _).2 v a]
    · simp [(inc_spec w _).2 v a, (inc_spec u _).2 v b]

theorem commute_rr_incH_of_ne {w u : Pl E} (h : w ≠ u) (g : GLv (Fin N) w) (g' : GLv (Fin N) u) :
    Commute (rr (localInclusionHom (N := N) w) g) (rr (localInclusionHom (N := N) u) g') := by
  ext f x
  show f (x * UnitaryTraceFormula.inc w g * UnitaryTraceFormula.inc u g') = f (x * UnitaryTraceFormula.inc u g' * UnitaryTraceFormula.inc w g)
  rw [mul_assoc, mul_assoc, inc_comm h]

theorem finite_doubleCoset_integralGL (w : Pl E) (t : GLv (Fin N) w) : (UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) t).Finite :=
  UnitaryBaseChange.InertHeckeOperators.doubleCoset_cosets_finite SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact t

def SphericalHeckeLinearMap₂ (w : Pl E) (N k : ℕ) : Module.End ℂ (SimpleTraceFormula.GF E N → ℂ) :=
  UnitarySimilitudeShimura.hk (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (rr (localInclusionHom w)) (ind (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (UnitaryTraceFormula.tk w N k)⁻¹)

theorem hT_eq (w : Pl E) (k : ℕ) (φ : SimpleTraceFormula.GF E N → ℂ) : UnitaryTraceFormula.hT w k φ = SphericalHeckeLinearMap₂ w N k φ := by
  funext x
  rw [SphericalHeckeLinearMap₂, hecke_indicator_apply_eq_sum _ (finite_doubleCoset_integralGL w _), UnitaryTraceFormula.hT, finsum_mem_eq_finite_toFinset_sum _ (finite_doubleCoset_integralGL w _), Finset.sum_apply]
  rfl

theorem fix_iff {w : Pl E} {φ : SimpleTraceFormula.GF E N → ℂ} : φ ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (rr (localInclusionHom w)) ↔
    ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), ∀ x, φ (x * UnitaryTraceFormula.inc w k) = φ x := by
  rw [UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂]
  exact ⟨fun h k hk x => congrFun (h k hk) x, fun h k hk => funext (h k hk)⟩

theorem Tk_mem_fixK {w : Pl E} (k : ℕ) {φ : SimpleTraceFormula.GF E N → ℂ} (h : φ ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (rr (localInclusionHom w))) :
    SphericalHeckeLinearMap₂ w N k φ ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (rr (localInclusionHom w)) :=
  UnitarySimilitudeShimura.Hk.heckeOperator_mem_fixedVectors₃ (isHeckeFunction_indicator (finite_doubleCoset_integralGL w (UnitaryTraceFormula.tk w N k)⁻¹)) h

theorem Tk_comm_of_mem_fixK {w : Pl E} (k l : ℕ) {φ : SimpleTraceFormula.GF E N → ℂ} (h : φ ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (rr (localInclusionHom w))) :
    SphericalHeckeLinearMap₂ w N k (SphericalHeckeLinearMap₂ w N l φ) = SphericalHeckeLinearMap₂ w N l (SphericalHeckeLinearMap₂ w N k φ) :=
  hk_ind_comm_of_mem_fixK _ LocalHarmonicAnalysis.GelfandKazhdan.trG LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose.mul LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose.inv LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_integralGL LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_doubleCoset (finite_doubleCoset_integralGL w (UnitaryTraceFormula.tk w N k)⁻¹) (finite_doubleCoset_integralGL w (UnitaryTraceFormula.tk w N l)⁻¹) h

theorem commute_Tk_rr_of_ne {w u : Pl E} (h : w ≠ u) (k : ℕ) (g : GLv (Fin N) u) :
    Commute (SphericalHeckeLinearMap₂ w N k) (rr (localInclusionHom u) g) :=
  hecke_commute_of_commute _ (fun g' => commute_rr_incH_of_ne h g' g) (isHeckeFunction_indicator (finite_doubleCoset_integralGL w (UnitaryTraceFormula.tk w N k)⁻¹))

theorem commute_Tk_Tk_of_ne {w u : Pl E} (h : w ≠ u) (k l : ℕ) : Commute (SphericalHeckeLinearMap₂ w N k) (SphericalHeckeLinearMap₂ u N l) :=
  hecke_commute_of_commute _ (fun g => (commute_Tk_rr_of_ne h.symm l g).symm) (isHeckeFunction_indicator (finite_doubleCoset_integralGL w (UnitaryTraceFormula.tk w N k)⁻¹))
end TwistedTraceFormula.HeckeCommutation
