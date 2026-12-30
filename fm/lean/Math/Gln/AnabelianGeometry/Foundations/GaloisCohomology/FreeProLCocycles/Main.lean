import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.PartStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Statements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FreeProLCocycles.FiniteFree
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FreeProLCocycles.ConjugationEndomorphism
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.FreeProLGroup

noncomputable section

namespace PadicSections
namespace G
namespace CocycleModuleOfFreeness

open B PadicSections.G.CurveTraceFormula PadicSections.G.TraceFormulaParts ApproximateCocycles

theorem cocyclesFiniteFree_of_galoisGroupFreeProL (hFr : PadicSections.G.TraceFormulaFiniteLevelParts.GaloisGroupFreeProL) : PadicSections.G.TraceFormulaParts.SecondPartProposition := by
  intro k L A _ _ _ _ _ l _ S O _ _ _ _ _ R _ _ _ _ Q ph ρ Φ hyp
  obtain ⟨hk, hCI, hL, hA, hAlg, hl, hS, hSne, hFr', hρ, hΦ⟩ := hyp
  obtain ⟨hPL, d, x, hx⟩ := hFr k L A l S hk hCI hL hA hAlg hl hS hSne
  have hσ : ∀ c, ∃ U : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (U : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ u ∈ U, ∀ v, dualRep ρ u v - v ∈ J O (Module.Dual O R) l c := by
    intro c
    obtain ⟨U, hU, hUρ⟩ := hρ c
    exact ⟨U, hU, fun u hu v =>
      AdicFiniteModuleBasics.dual_small l O R c (ρ u⁻¹) (hUρ u⁻¹ (U.inv_mem hu)) v⟩
  refine ⟨CocyclesFiniteFree.free_finite l O hPL hx (dualRep ρ) hσ (Z1 ρ) (fun z => Iff.rfl), ?_⟩
  have hph : ∀ a : L, ∃ b : L, ph (algebraMap L (twT k L A l S) a) =
      algebraMap L (twT k L A l S) b := hFr'.2.1
  have hint : ∀ y : twT k L A l S, IsIntegral L y := fun y =>
    (IntermediateField.isIntegral_iff).mpr ((hAlg.isAlgebraic (y : A)).isIntegral)
  let β := GaloisConjugationEndomorphism.beta ph hph
  have hβc : Continuous β := GaloisConjugationEndomorphism.beta_continuous ph hph hint
  have hconj : ∀ g', twIsConj ph (β g') g' := by
    intro g' y
    show g' y = ph (ph.symm (g' (ph (ph.symm y))))
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  let Φd : Module.Dual O R →ₗ[O] Module.Dual O R := (Φ.symm : R →ₗ[O] R).dualMap
  have hcomm : ∀ g' w, Φd (dualRep ρ (β g') w) = dualRep ρ g' (Φd w) := by
    intro g' w
    ext v
    show w (ρ (β g')⁻¹ (Φ.symm v)) = w (Φ.symm (ρ g'⁻¹ v))
    have h1 := hΦ (β g'⁻¹) g'⁻¹ (hconj g'⁻¹) (Φ.symm v)
    rw [LinearEquiv.apply_symm_apply, map_inv] at h1
    rw [← h1, LinearEquiv.symm_apply_apply]
  let T : Z1 ρ →ₗ[O] Z1 ρ :=
    { toFun := fun z => ⟨fun g' => Φd (z.1 (β g')), by
        obtain ⟨hz1, hz2⟩ := z.2
        refine ⟨fun g' h' => ?_, fun c => ?_⟩
        · show Φd (z.1 (β (g' * h'))) = Φd (z.1 (β g')) + dualRep ρ g' (Φd (z.1 (β h')))
          rw [map_mul, hz1, map_add, hcomm]
        · obtain ⟨U, hU, hzU⟩ := hz2 c
          exact ⟨U.comap β, hU.preimage hβc, fun u hu => J_map l c Φd (hzU _ hu)⟩⟩
      map_add' := fun a b => by
        apply Subtype.ext
        funext g'
        show Φd ((a.1 + b.1) (β g')) = Φd (a.1 (β g')) + Φd (b.1 (β g'))
        rw [Pi.add_apply, map_add]
      map_smul' := fun r a => by
        apply Subtype.ext
        funext g'
        show Φd ((r • a.1) (β g')) = r • Φd (a.1 (β g'))
        rw [Pi.smul_apply, map_smul] }
  refine ⟨T, fun z g g' hgg' => ?_⟩
  show Φd (z.1 (β g')) = Φd (z.1 g)
  rw [GaloisConjugationEndomorphism.beta_conj ph hph g g' hgg']

end CocycleModuleOfFreeness

theorem cocyclesFiniteFree_holds : PadicSections.G.TraceFormulaParts.SecondPartProposition :=
  CocycleModuleOfFreeness.cocyclesFiniteFree_of_galoisGroupFreeProL PadicSections.G.TraceFormulaFiniteLevelParts.galoisGroupFreeProL_holds

end G
end PadicSections
