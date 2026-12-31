import Gln.ArtinConjecture.GaloisFields.Families.LevelComplex.Defs
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelComplexHeckeMatrices

theorem exists_over {K : DworkFamily.St.Fld} [NumberField K] (w : RamanujanSelberg.Pl K) :
    ∃ P : Ideal DworkFamily.St.Zb, P.IsMaximal ∧ P.under (𝓞 K) = w.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 K) DworkFamily.St.Zb) := FaithfulSMul.algebraMap_injective _ _
  have : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨Q, hQm, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral w.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  exact ⟨Q, hQm, hQ⟩

theorem placesZ_holds : PlacesZ := by
  intro J D n S hpl w hw
  obtain ⟨P, hPm, hP⟩ := exists_over w
  let v : QPlace := ⟨P, hPm⟩
  have hU : Under D.K v w := hP.symm
  have hvS : v ∉ S := fun hv => hw ⟨v, hv, hU⟩
  have hx := hpl v hvS w hU
  refine ⟨fun hp => hx ?_, hx⟩
  have hpP : ((J.p : ℕ) : DworkFamily.St.Zb) ∈ P := by
    have : (J.p : 𝓞 D.K) ∈ P.under (𝓞 D.K) := hP ▸ hp
    rw [Ideal.under, Ideal.mem_comap, map_natCast] at this
    exact this
  have hprime : (P.under (𝓞 D.F)).IsPrime := Ideal.IsPrime.under _ _
  have hne : P.under (𝓞 D.F) ≠ ⊥ := by
    intro h
    have : (J.p : 𝓞 D.F) ∈ P.under (𝓞 D.F) := by
      rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact hpP
    rw [h, Ideal.mem_bot] at this
    exact (Nat.cast_ne_zero.mpr J.fp.out.ne_zero) this
  let u : RamanujanSelberg.Pl D.F := ⟨P.under (𝓞 D.F), hprime, hne⟩
  have hu : u ∈ D.S0 := D.hS0 u (by
    show (J.p : 𝓞 D.F) ∈ P.under (𝓞 D.F)
    rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact hpP)
  exact ⟨u, Or.inl (Or.inl hu), P, hPm, hP, rfl⟩

end ArtinGaloisProofs.LevelComplexHeckeMatrices
