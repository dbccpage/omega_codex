import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.WeilMeasure
import Gln.GaussianModel.QuaternionForms.Tree.Herbrand

open Complex MeasureTheory Set
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Local.Fields

namespace GeneralLinearForms.EpsilonFactors₂

instance instLocallyCompactSpaceSubtypeProdGalPValNatPrimeMultiplicativeIntMemSubgroupWeilGroup {p : Nat.Primes} : LocallyCompactSpace (WeilGroup p) :=
  isCompact_inertia.locallyCompactSpace_of_mem_nhds_of_group ((ram_zero (p := p) ▸ (isFiltration_ram p).isOpen).mem_nhds (one_mem _))

theorem s_codim : St_codim := fun p J d F hJ hF => by
  have h := hJ.filtration
  have cl : IsClopen (J : Set (WeilGroup p)) := ⟨J.isClosed_of_isOpen hJ.1, hJ.1⟩
  have o : F 1 = d := hF.map_one
  let G := (J : Set (WeilGroup p)).indicator fun τ => F (τ, 1)
  have c : Continuous G := continuous_indicator (by simp [cl.frontier_eq]) (cl.1.closure_eq.symm ▸ continuousOn_iff_continuous_restrict.2 hF.continuous)
  have c' : Continuous fun τ => (F 1 - G τ).re := by fun_prop
  have ae : ∀ s, (fun τ => F (τ, 1)) =ᵐ[prob (up (WeilGroup.ramificationGroup p) J s)] G := fun s => (ae_prob (h.compact s)).mono fun τ m => (indicator_of_mem (up_le m) fun τ => F (τ, 1)).symm
  have nn : ∀ τ, 0 ≤ (F 1 - G τ).re := fun τ => by
    by_cases m : τ ∈ J
    · simpa [G, m, o] using (re_le_norm _).trans (hF.norm_le ⟨τ, m⟩)
    · simp [G, m, o]
  have e : codim J F = fun s => ∫ τ, (F 1 - G τ).re ∂prob (up (WeilGroup.ramificationGroup p) J s) := funext fun s => by
    have i := integrable_prob (h.compact s) c
    rw [codim, integral_congr_ae (ae s)]
    refine .symm ((integral_re ((integrable_const _).sub' i)).trans ?_)
    simp [integral_sub (integrable_const _) i]
  obtain ⟨s, s1, k⟩ : ∃ s ≥ (1 : ℝ), ∀ τ ∈ up (WeilGroup.ramificationGroup p) J s, ∀ σ ∈ J, F (σ * τ, 1) = F (σ, 1) := by
    obtain ⟨ρ, cρ, eρ⟩ := Automorphic.isChar_iff.1 hF
    obtain ⟨V, hV, sm⟩ := FiniteCoverTheory.Join.lie_unitary d
    obtain ⟨s, hs⟩ := h.exists_subset (hJ.1.isOpenMap_subtype_val.image_mem_nhds (x := (1 : J)) (cρ.continuousAt.preimage_mem_nhds (ρ.map_one ▸ hV)))
    have b := sm (((up (WeilGroup.ramificationGroup p) J s).subgroupOf J).map ρ) (by
      rintro _ ⟨τ, m, rfl⟩
      obtain ⟨x, hx, e⟩ := hs m
      exact Subtype.ext e ▸ hx)
    refine ⟨max s 1, le_max_right .., fun τ m σ n => ?_⟩
    have : ρ ⟨τ, up_le m⟩ = 1 := (Subgroup.map_eq_bot_iff _).1 b (h.anti (le_max_left ..) m)
    exact (eρ (⟨σ, n⟩ * ⟨τ, up_le m⟩)).symm.trans (by rw [map_mul, this, mul_one, eρ])
  have n : 0 ≤ codim J F := e ▸ fun s => integral_nonneg nn
  have i : IntegrableOn (codim J F) (Ioi 1) := (e ▸ (h.descends.intervalIntegrable c' 1 s).1).of_forall_diff_eq_zero measurableSet_Ioi fun r hr => by
    have l : s ≤ r := le_of_not_ge fun l => hr.2 ⟨hr.1, l⟩
    rw [codim, integral_congr_ae (g := fun _ => F 1) ((ae_prob (h.compact r)).mono fun τ m => by simpa [Prod.mk_one_one] using k τ (h.anti l m) 1 J.one_mem)]
    simp
  refine ⟨n, i, (ofReal_integral_eq_lintegral_ofReal i (.of_forall n)).trans (lintegral_congr fun r => ?_), s, s1, k⟩
  rw [e, ofReal_integral_eq_lintegral_ofReal (integrable_prob (h.compact r) c') (.of_forall nn)]
  exact lintegral_congr_ae ((ae r).mono fun τ m => by simp only [← m])

end GeneralLinearForms.EpsilonFactors₂
