import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GammaFactor.LinearityWithLevel
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalModelTranslateLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation GeneralLinearForms.Proofs₂.LocalZetaLinearCombination

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def conv {H : Type} [Group H] (e m : H →₀ ℂ) : H →₀ ℂ := e.sum fun y a => m.sum fun x b => Finsupp.single (y * x) (a * b)

theorem actConv {H H' : Type} [Group H] [Group H'] (j : H →* H') (e m : H →₀ ℂ) (F : H' → ℂ) : WhittakerRays.act ((conv e m).mapDomain j) F = WhittakerRays.act (e.mapDomain j) (WhittakerRays.act (m.mapDomain j) F) := by
  funext g
  rw [act_mapDomain_eq_linearCombination, act_mapDomain_eq_linearCombination]
  simp only [conv, Finsupp.sum, map_sum, Finsupp.linearCombination_single]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [act_mapDomain_eq_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc g]; ring

theorem mapId {H : Type} (m : H →₀ ℂ) [Group H] : m.mapDomain (MonoidHom.id H) = m := by
  have : (⇑(MonoidHom.id H) : H → H) = id := rfl
  rw [this, Finsupp.mapDomain_id]

theorem exists_ne_zero_norm_le_finset {v : Pl k} {α : Type} (s : Finset α) (t : α → v.adicCompletion k) (h : ∀ x ∈ s, t x ≠ 0) : ∃ t' : v.adicCompletion k, t' ≠ 0 ∧ ∀ x ∈ s, ‖t'‖ ≤ ‖t x‖ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun x hx => absurd hx (by simp)⟩
  | insert a s _ ih =>
    obtain ⟨t', ht', hle⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    rcases le_total ‖t'‖ ‖t a‖ with hh | hh
    · refine ⟨t', ht', fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hh
      · exact hle x hx
    · refine ⟨t a, h a (Finset.mem_insert_self a s), fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · exact hh.trans (hle x hx)

theorem exists_level_translate (hkcj : CongruenceSubgroupConjugate) {v : Pl k} (t : v.adicCompletion k) (ht : t ≠ 0) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (hF : HasLevelAlong v (MonoidHom.id _) t F) (x : GL (Fin n) (v.adicCompletion k)) :
    ∃ t' : v.adicCompletion k, t' ≠ 0 ∧ HasLevelAlong v (MonoidHom.id _) t' fun g => F (g * x) := by
  obtain ⟨t', ht', -, h⟩ := hkcj k v n t x⁻¹ ht
  refine ⟨t', ht', fun κ hκ g => ?_⟩
  have := hF (x⁻¹ * κ * x⁻¹⁻¹) (h κ hκ) (g * x)
  simp only [MonoidHom.id_apply, inv_inv] at this ⊢
  rw [← this]; congr 1; group

theorem exists_level_act (hkcj : CongruenceSubgroupConjugate) {v : Pl k} (t : v.adicCompletion k) (ht : t ≠ 0) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (hF : HasLevelAlong v (MonoidHom.id _) t F) (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) :
    ∃ t' : v.adicCompletion k, t' ≠ 0 ∧ HasLevelAlong v (MonoidHom.id _) t' (WhittakerRays.act m F) := by
  choose tx htx hLx using fun x => exists_level_translate hkcj t ht F hF x
  obtain ⟨t', ht', hle⟩ := exists_ne_zero_norm_le_finset m.support tx fun x _ => htx x
  refine ⟨t', ht', fun κ hκ g => ?_⟩
  unfold WhittakerRays.act
  refine Finset.sum_congr rfl fun x hx => ?_
  have := level_mono_of_norm_le _ (hle x hx) (hLx x) κ hκ g
  simp only at this ⊢
  rw [this]

end GeneralLinearForms.Proofs₂.LocalModelTranslateLevel
