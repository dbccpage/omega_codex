import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.Twisted (eW Outer)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry)
open Module (finrank)
open GeneralLinearForms.Main.Top

theorem s_over (Z : Scene) (k : Type) [Field k] [NumberField k] : St_over Z k := by
  intro φ γ d t c
  have wa := (Z.rules.ring k).1.ind γ ((Z.tied.rep k γ).2 ⟨φ, t⟩)
  have ci : Automorphic.IsChar (d * finrank ℚ k) (Automorphic.ind φ) := by
    have := SteinbergRankThree.Full.isChar_induced (Z.M.isOpen k) c
    rwa [Subgroup.index, Nat.card_congr (Z.P.b k), Nat.card_eq_fintype_card, Embeddings.card, mul_comm] at this
  refine ⟨wa, ((Z.M.ex k).and t.2).mono fun v ⟨⟨u, hu⟩, a⟩ => ?_, ci, ?_⟩
  · have := a u hu 0
    rw [pow_zero, c.map_one] at this
    simpa [FunctorialLifts₂.ps] using this.symm
  have all (z) : z ∈ Z.M.H ℚ := (Z.M.mem ℚ z).2 fun a => by simp
  have c' := ci.comp (Z.M.H ℚ).subtype continuous_subtype_val
  let ψ : C(Z.M.H ℚ, ℂ) := ⟨_, c'.continuous⟩
  have e : extend ψ = Automorphic.ind φ := funext fun z => dite_eq_left (all z)
  have e' : Automorphic.ind ψ = Automorphic.ind φ := funext fun z => by
    rw [FiniteCoverTheory.Join.ind_of_const (Z.M.isOpen ℚ) fun g => ⟨all _, ci.map_conj z g⟩, Subgroup.index_eq_one.2 (eq_top_iff.2 fun z _ => all z), Nat.cast_one, one_mul]
  obtain ⟨δ, tδ⟩ := Z.tied.sys ℚ ψ _ c'
  refine ⟨ψ, ((Z.liftingCondition.rules ℚ).2.2.1.congr ψ δ _ ⟨tδ.1, tδ.2, .inl GoodFieldModel.goodField_rat⟩).2 ?_, e, e'⟩
  obtain ⟨θ, fr⟩ := Z.tied.frob
  obtain ⟨pl, hp⟩ := rational_places_aux_one
  obtain ⟨_, u⟩ := (Descent.was ℚ).tm _ wa
  obtain ⟨_, u'⟩ := (Z.rules.ring ℚ).1.tm δ ((Z.tied.rep ℚ δ).2 ⟨ψ, tδ⟩)
  filter_upwards [u, u', pl.symm.injective.tendsto_cofinite.eventually ((fr k φ γ t).and (fr ℚ ψ δ tδ))] with w u u' ⟨a, b⟩
  obtain ⟨p, rfl⟩ := pl.surjective w
  rw [pl.symm_apply_apply] at a b
  have m := ((hp p).2 p).1.2 dvd_rfl
  refine vandermonde_moment_uniqueness.2 _ _ (fun h => (Multiset.mem_add.1 h).elim (fun h => by simpa using u'.2 0 h) fun h => by simpa using u.2 0 h) fun j hj => ?_
  refine (Local.Mod.sm_eq_ps_of_mem_asIdeal δ m j).symm.trans (((b ⟨j, hj⟩).symm.trans (e' ▸ a ⟨j, hj⟩)).trans ?_)
  exact ((Local.inverseRootsTwistInduction_holds k).1 γ p ⟨j, hj⟩).symm.trans (Local.Mod.sm_eq_ps_of_mem_asIdeal _ m j)

end GeneralLinearForms.OneLevel
