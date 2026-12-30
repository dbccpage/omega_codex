import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CuspidalSumPairings
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.InducedCharacterMeans
open NumberField Filter
open RamanujanSelberg (Pl RealIsobaricSum Sat)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Descent Mem

theorem Mem.of_has {K : Type} [Field K] [NumberField K] {Y : RealIsobaricSum K} {γ : Sys K} (h : Has Y γ) : ∃ c : Fin Y.r → Sys K, (∀ i, HasSatakeSystem (Y.f i) (c i)) ∧ γ =ᶠ[cofinite] ∑ i, c i := by
  have : ∀ v, ∃ b : Fin Y.r → Multiset ℂ, Y.HasIsobaricSatakeParameters v (γ v) → (∀ i, Sat v (Y.f i).φ (b i)) ∧ γ v = ∑ i, b i := fun v => by
    by_cases s : Y.HasIsobaricSatakeParameters v (γ v)
    · exact s.imp fun b e _ => ⟨e.1, by simpa [h.1 _] using e.2⟩
    · exact ⟨0, fun n => absurd n s⟩
  choose b hb using this
  exact ⟨fun i v => b v i, fun i => h.2.mono fun v s => (hb v s).1 i, h.2.mono fun v s => (hb v s).2.trans (Finset.sum_apply v _ fun i v => b v i).symm⟩

theorem cuspidalSum_of_has : Model → ∀ (K : Type) [Field K] [NumberField K] (Y : RealIsobaricSum K) γ, Has Y γ → IsWeaklyAutomorphic γ := fun M K _ _ Y γ h => ((s_rules M K).1.sat Y γ h).1

theorem s_mem : St_mem := fun M K _ _ => by
  have T := (s_rules M K).2.2.1
  refine ⟨isCuspidalSystem_one, fun γ => ⟨⟨fun h => ⟨wa_of_cuspidal h, pairing_self_of_cuspidal h ▸ pair_pairing (wa_of_cuspidal h) (wa_of_cuspidal h)⟩, fun h => (isCuspidalSystem_iff_pairing_eq_one h.1).2 (pairing_eq_of_pair h.2)⟩, fun Y h => ?_⟩,
    fun γ δ h h' => ⟨_, pair_pairing h h', pair_symm (pair_pairing h h'), pairing_pos_iff_exists_member h h', pairing_of_cuspidal_eq_ite⟩, fun γ h => ?_, fun γ δ h h' => ?_⟩
  · obtain ⟨c, a, b⟩ := of_has h
    have := isCuspidalSystem_sum_iff_card_eq_one Finset.univ c fun i _ => ⟨_, a i⟩
    rw [Finset.card_fin] at this
    exact this.symm.trans ⟨(isCuspidalSystem_congr · b.symm), (isCuspidalSystem_congr · b)⟩
  · obtain ⟨r, c, a, b⟩ := fam h
    refine ⟨Finset.univ.val.map c, by simpa using a, b.symm, fun α => Iff.trans ⟨(member_congr · .rfl b), (member_congr · .rfl b.symm)⟩ ?_⟩
    simp [member_sum _ c fun i _ => wa_of_cuspidal (a i), member_iff_of_isCuspidalSystem (a _)]
  · obtain ⟨φ, p⟩ := (M.aut K γ).1 h
    obtain ⟨ψ, r⟩ := (M.aut K δ).1 h'
    exact ⟨(M.aut K _).2 ⟨_, T.star _ _ p⟩, (M.aut K _).2 ⟨_, T.mul _ _ _ _ p r⟩, eq_of_tr h h'⟩
end GeneralLinearForms.Cuspidal
