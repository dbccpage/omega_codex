import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.Realisation
set_option autoImplicit false
open NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.ConjugateNeatLevel
open ArtinGalois.Z ArtinSoluble

theorem neatLevelConjugateIntegral_of_conjStd (hC : ArtinGalois.FundamentalChainEigenclass.ConjStd) : ArtinGalois.FundamentalChainRealization.NeatLevelConjugateIntegral := by
  intro K _ _ N U hU
  obtain ⟨a, ha⟩ := hC K N U hU.isOpen hU.compact
  let V : Subgroup (FiniteAdelicGeneralLinear₂ K N) := Subgroup.comap (MulAut.conj a).toMonoidHom U
  have hV : ∀ v, v ∈ V ↔ a * v * a⁻¹ ∈ U := fun v => by
    simp [V, MulAut.conj_apply]
  refine ⟨a⁻¹, V, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have : (V : Set (FiniteAdelicGeneralLinear₂ K N)) = (fun x => a * x * a⁻¹) ⁻¹' (U : Set (FiniteAdelicGeneralLinear₂ K N)) := by
      ext v; exact hV v
    rw [this]
    exact hU.isOpen.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  · have : (V : Set (FiniteAdelicGeneralLinear₂ K N)) = (fun x => a⁻¹ * x * a) '' (U : Set (FiniteAdelicGeneralLinear₂ K N)) := by
      ext v
      simp only [SetLike.mem_coe, Set.mem_image]
      rw [hV]
      constructor
      · intro hv; exact ⟨a * v * a⁻¹, hv, by group⟩
      · rintro ⟨u, hu, rfl⟩; convert hu using 1; group
    rw [this]
    exact hU.compact.image ((continuous_const.mul continuous_id).mul continuous_const)
  · intro γ b hb hfin
    rw [hV] at hb
    apply hU.free γ (b * a⁻¹) _ hfin
    convert hb using 1; group
  · intro v hv w
    rw [hV] at hv
    have := ha _ hv w
    convert this using 2; group
  · intro u
    rw [hV]
    constructor
    · intro hu; convert hu using 1; group
    · intro hu; convert hu using 1; group

end ArtinGaloisProofs.ConjugateNeatLevel

theorem ArtinGalois.FundamentalChainRealization.neatLevelConjugateImplication_holds : ArtinGalois.FundamentalChainRealization.NeatLevelConjugateImplication := ArtinGaloisProofs.ConjugateNeatLevel.neatLevelConjugateIntegral_of_conjStd
