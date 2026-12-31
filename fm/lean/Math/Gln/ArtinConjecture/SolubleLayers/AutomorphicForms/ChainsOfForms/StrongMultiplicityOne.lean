import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.MultiplicityOneWeights
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
namespace ArtinSoluble.X.ZV

theorem SMOUnr_holds : ArtinGalois.HidaTowerFiniteness.SMOUnr := by
  rintro K _ n φ φ' - c' s s' h w a ⟨ψ, m, k⟩
  refine ⟨ψ, Submodule.span_mono ?_ m, k⟩
  refine fun χ ⟨_, c, e⟩ => ⟨s', c, ?_⟩
  filter_upwards [s, h, e] with v ⟨b, hb⟩ h e a ha
  suffices b = a from this ▸ e b hb
  obtain rfl | pos := n.eq_zero_or_pos
  · rw [Multiset.card_eq_zero.1 ha.1, Multiset.card_eq_zero.1 hb.1]
  · exact CyclicBaseChange.PartialLFunctionPoleOrder.sat_uniq ⟨n, pos, φ', c'⟩ (h b hb) ha

theorem SMOInf_holds : ArtinGalois.StrongMultiplicityOneWeights.SMOInf := by
  rintro K _ n φ φ' - - - - h π π' ⟨_, _, _, _, k, _, e⟩ ⟨_, _, _, _, k', _, e'⟩ g
  obtain ⟨P, hP⟩ := π.exists_isCusp
  have inf := @ArtinSoluble.Z.Form.IsCusp.inf π'
  subst e e'
  have eq (σ) : k σ = k' σ := Finset.val_injective <| Multiset.map_injective (f := fun k : ℤ => (k : ℂ) - (0 : ℝ)) (fun _ _ => by simp) <|
    (hP.inf σ).symm.trans (@inf P ⟨hP.unitary, (h.and hP.sat).mono fun _ h => h.1 _ h.2⟩ σ)
  exact eq _

end ArtinSoluble.X.ZV
