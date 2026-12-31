import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.CentralElements
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace TransferCuspidality.CuspidalFamilyOperations
open TransferCuspidality.LocalUnitEmbedding TransferCuspidality.UnitaryCharacterForms TransferCuspidality.CentralCharacterOfForm
variable {F : Type} [Field F] [NumberField F]
theorem satake_unique (f : Form F) (v : Pl F) (a a' : Multiset ℂ) (h : Sat v f.φ a) (h' : Sat v f.φ a') : a = a' := by
  obtain ⟨π, -, hs, -⟩ := RamanujanSelberg.dnF F f
  exact (hs v a h).2.symm.trans (hs v a' h').2
theorem bar (f : Form F) {b : Fam F} (h : Par f b) : ∀ᶠ v in cofinite, (b v).map star = (b v).map (·⁻¹) := by
  obtain ⟨⟨⟨n, π⟩, hn, hu⟩, -, hs, -⟩ := RamanujanSelberg.dnF F f
  obtain ⟨S, α, hα⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π
  have key : ∀ v ∉ S, ∃ β : Fin n → ℂ, AutomorphicRepresentationsGL.HeckeM (π.loc v) β ∧ satR π v = AutomorphicRepresentationsGL.ms β := fun v hv =>
    Classical.epsilon_spec (p := fun t => ∃ β, AutomorphicRepresentationsGL.HeckeM (π.loc v) β ∧ t = AutomorphicRepresentationsGL.ms β) ⟨_, α v, hα v hv, rfl⟩
  choose! β h1 h2 using key
  filter_upwards [h, S.finite_toSet.eventually_cofinite_notMem] with v hv hS
  have hS' : v ∉ S := by simpa using hS
  have e := RankinSelbergTheory.HeckeEigenvalueBound.sat_conj hu (S := S) (α := β) h1 v hS'
  have e2 : b v = AutomorphicRepresentationsGL.ms (β v) := ((hs v _ hv).2).symm.trans (h2 v hS')
  rw [e2, Multiset.map_map, Multiset.map_map]
  exact e
end TransferCuspidality.CuspidalFamilyOperations
namespace TransferCuspidality
open TransferCuspidality.LocalUnitEmbedding TransferCuspidality.UnitaryCharacterForms TransferCuspidality.CentralCharacterOfForm TransferCuspidality.CuspidalFamilyOperations
theorem ops : FamilyOperations := fun F _ _ => by
  refine ⟨⟨trF, Eventually.of_forall sat_tr⟩, satake_unique, ?_⟩
  rintro b ⟨f, hf⟩
  refine ⟨⟨cF f, ?_⟩, ?_, ?_, ?_⟩
  · filter_upwards [hf, bar f hf] with v h1 h2
    show Sat v (cf f.φ) ((b v).map (·⁻¹))
    rw [← h2]
    exact satake_conj₂ v h1
  · obtain ⟨ω, hω, hc⟩ := ex_cc f
    refine ⟨tF trF hω, ?_⟩
    filter_upwards [hf] with v h1
    have l := cc_loc v hc f.cusp.ne h1
    have e : ({(b v).prod} : Multiset ℂ) = ({1} : Multiset ℂ).map ((b v).prod * ·) := by simp
    show Sat v (tf (trF (F := F)).φ ω) {(b v).prod}
    rw [e]
    exact satake_twist₃ v (sat_tr v) l.1 l.2
  · rintro c ⟨χ, hχ⟩
    obtain ⟨ω, hω, hc⟩ := ex_cc χ
    refine ⟨tF f hω, ?_⟩
    filter_upwards [hf, hχ] with v h1 h2
    have l := cc_loc v hc χ.cusp.ne h2
    have l2 : ∀ ϖ, Unif v ϖ → (ω (iv v ϖ) : ℂ) = c v := fun ϖ h => by simpa using l.2 ϖ h
    exact satake_twist₃ v h1 l.1 l2
  · filter_upwards [hf, bar f hf] with v h1 h2
    refine ⟨fun h0 => ?_, h2⟩
    obtain ⟨ω, -, hc⟩ := ex_cc f
    obtain ⟨ϖ, hϖ⟩ := ex_unif v
    have := (cc_loc v hc f.cusp.ne h1).2 ϖ hϖ
    rw [Multiset.prod_eq_zero h0] at this
    exact Units.ne_zero _ this
end TransferCuspidality
