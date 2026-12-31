import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.SymmetricPowerFactors

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

theorem c_flat (H : Ctx L R a ε par) (F : St_factors v t ε) (P : St_parts t) : St_flat v t ε := by
  refine ⟨fun φ σ β E g j a f d => ?_, fun φ σ β E β₀ E₀ s a f f₀ => ?_⟩ <;> obtain ⟨_, γ, _, _, b, b₀, c, -, e⟩ := FlatLc.linked H.set.place F a f <;>
    obtain ⟨rfl, rfl⟩ := F.unique _ _ _ _ _ f b
  · exact e g j d
  · obtain ⟨rfl, rfl⟩ := F.unique _ _ _ _ _ f₀ b₀
    exact ⟨le_add_self, by rw [add_tsub_cancel_right, c]⟩

end GeneralLinearForms.LocalBijection
