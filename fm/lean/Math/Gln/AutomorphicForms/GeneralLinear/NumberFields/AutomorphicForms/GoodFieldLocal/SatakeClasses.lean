import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLifts.LGroupParameter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.LocalParameterValues
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.DecompositionGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.InertiaGroupMean
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Frobenius

open NumberField Filter RamanujanSelberg
open QuaternionForms (WeilGroup)

namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top

open GeneralLinearForms.Twisted.Cls (lies_pow mem_embeddingStabilizer_comp fr_iff)

namespace GoodFieldSatakeClasses
theorem bridge {M : Model} (h : GoodFieldModelHypotheses M) : Bridge M.fam := by
  have dec := Twisted.s_dec
  intro K N _ _ _ _ _ _ D _ ok p t Q a j g G hQ good dg lies
  have key : ∀ i (x : D.X i) (k : ℕ), G.right ^ k • x = x → ∃ e₀ : ℕ, (∀ e, placeAbsNorm₂ (Q.under (𝓞 K)) ^ (j * k) = placeAbsNorm₂ (below (D.em i x) Q) ^ e ↔ e = e₀) ∧
      M.fam (t.comp (D.em i x)) (D.δ i) (g ^ k) = FunctorialLifts₂.ps e₀ (a i x) := fun i x k hx => by
    have m : g ^ k ∈ CompletionLanglandsSubgroup (t.comp (D.em i x)) := mem_embeddingStabilizer_comp (lies_pow lies k) fun y => by rw [← D.embeddingEquivariant, hx]
    let := (D.em i x).toAlgebra
    obtain ⟨pl, nw⟩ : PlaceOf (t.comp (D.em i x)) (below (D.em i x) Q) ∧ placeAbsNorm₂ (below (D.em i x) Q) = (p : ℕ) ^ primeDegreeK (below (D.em i x) Q) :=
      ⟨(dec (D.E i) N p t Q hQ).1, (dec (D.E i) N p t Q hQ).2.1⟩
    have dk : WeilGroup.deg (g ^ k).1 = (primeDegreeK (Q.under (𝓞 K)) * (j * k) : ℕ) := by
      rw [Prod.pow_fst, QuaternionForms.Local.Fields.deg_pow, dg]; push_cast; ring
    have dv := (((h.named (D.E i)).2 p _).2 _ pl).1.1 _ m
    rw [dk, Int.natCast_dvd_natCast] at dv
    obtain ⟨e₀, he⟩ := dv
    refine ⟨e₀, fun e => ?_, h.good _ _ _ (D.has i) (ok i) p _ _ _ pl (good i x) _ m e₀ (by rw [dk, he, Nat.cast_mul])⟩
    rw [nw, (dec K N p t Q hQ).2.1, ← pow_mul, ← pow_mul, he, Nat.pow_right_inj p.2.one_lt, Nat.mul_right_inj (Well.deg_pos _).ne', eq_comm]
  constructor
  · refine fun v => ⟨(fr_iff dec hQ j).2 ⟨g, dg, lies⟩, fun i x k e hx he => ?_⟩
    obtain ⟨e₀, u, f⟩ := key i x k hx
    exact (v.2 i x k hx).trans ((u e).1 he ▸ f)
  · refine fun c => ⟨lies, fun i x k hx => ?_⟩
    obtain ⟨e₀, u, f⟩ := key i x k hx
    exact (c.2 i x k e₀ hx ((u _).2 rfl)).trans f.symm
end GoodFieldSatakeClasses

theorem s_cls {M : Model} (h : GoodFieldModelHypotheses M) : Always fun D => D.Classes := by
  have wr := wreathRulesAndCycleRepresentatives_holds
  have dec := Twisted.s_dec
  have gl := s_par h
  have br := GoodFieldSatakeClasses.bridge h
  refine fun K N _ _ _ _ _ _ D gK ok => ⟨fun Q a j σ good fr => ?_, fun Q a j G G' good c c' e => ?_, fun Q a j G k c => ?_, ?_⟩
  · obtain ⟨p, t, hQ⟩ := (h.named N).1 Q
    obtain ⟨g, dg, lies⟩ := (fr_iff dec hQ j).1 fr
    obtain ⟨γ, -, -, ex⟩ := gl K N D gK ok 0 1 continuous_const
    obtain ⟨l, hl⟩ := (ex p t).1
    have v := hl ⟨g, mem_embeddingStabilizer_comp lies σ.commutes⟩
    exact ⟨_, (br K N D gK ok p t Q a j g _ hQ good dg v.1).1 v, AlgEquiv.ext fun y => t.injective ((v.1 y).trans (lies y).symm)⟩
  · obtain ⟨p, t, hQ⟩ := (h.named N).1 Q
    obtain ⟨g, dg, lies⟩ := (fr_iff dec hQ j).1 c.1
    have v := (br K N D gK ok p t Q a j g G hQ good dg lies).2 c
    have v' := (br K N D gK ok p t Q a j g G' hQ good dg (e ▸ lies)).2 c'
    exact (wr.1 _ _ _ _).conj G G' e fun i x k hx => (v.2 i x k hx).trans (v'.2 i x k (e ▸ hx)).symm
  · have r : (G ^ k).right = G.right ^ k := map_pow SemidirectProduct.rightHom G k
    refine ⟨?_, fun i x k' e hx he => ?_⟩
    · rw [r, pow_mul]
      exact (s_fr K N).pow Q _ _ k (pow_pos (Nat.pos_of_ne_zero fun z => (Q.under (𝓞 K)).ne_bot (Ideal.absNorm_eq_zero_iff.1 z)) j) c.1
    · rw [r, ← pow_mul] at hx
      rw [cycleEntryTrace, ← pow_mul]
      exact c.2 i x (k * k') e hx (by rw [← he, mul_assoc])
  · have ev : ∀ᶠ Q : Pl N in cofinite, D.Good Q fun i x => D.δ i (below (D.em i x) Q) := eventually_all.2 fun i => eventually_all.2 fun x => by
      let := (D.em i x).toAlgebra
      obtain ⟨T, hT⟩ := (numberFieldPlaces_aux_holds (D.E i) N).1 (eventually_cofinite.1 (D.has i).2).toFinset
      filter_upwards [T.eventually_cofinite_notMem] with Q hQ
      rw [hT, Set.Finite.mem_toFinset, Set.mem_ofPred, not_not] at hQ
      exact hQ
    filter_upwards [((eventually_cofinite.1 ev).image fun Q => Q.under (𝓞 K)).eventually_cofinite_notMem, (s_fr K N).unr] with v hv un Q hQ
    exact ⟨not_not.1 fun n => hv ⟨Q, n, hQ⟩, un Q hQ⟩

end GeneralLinearForms.GoodFieldModel
