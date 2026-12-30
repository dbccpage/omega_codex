import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.LocalContractions
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open CategoryTheory

theorem fibre_support {R : Type} [CommRing R] [IsNoetherianRing R] {Q : ArtinAllFields.OperatorCalculus.Cx R} (hQ : FinFree Q) :
    ∃ I : Ideal R, ∀ (K : Type) [Field K] (g : R →+* K),
      (∃ n : ℤ, Nontrivial (((ArtinAllFields.OperatorCalculus.tens g).cx.obj Q).homology n)) ↔ I ≤ RingHom.ker g := by
  classical
  obtain ⟨a, b, hab⟩ := hQ.bdd
  refine ⟨∏ n ∈ Finset.Icc a b, Module.annihilator R (Q.homology n), fun K _ g => ?_⟩
  let _ := g.toAlgebra
  have hP : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  rw [← not_iff_not, hP.prod_le]
  simp only [not_exists, not_nontrivial_iff_subsingleton, not_and]
  constructor
  · intro hex n _ hle
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    obtain ⟨c, hc, α, β, h⟩ := LocalContractions.contract_all hQ (RingHom.ker g) (fun i =>
      LocalContractions.kill_of_fibre_exact hQ K i ((LocalContractions.subsingleton_fibre_iff Q K g i).1 (hex _))) j
    refine hc (hle ((LocalContractions.mem_annihilator_iff Q j c).2 fun z hz => ⟨α z, ?_⟩))
    have := h z
    rwa [hz, map_zero, add_zero] at this
  · intro hI n
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    refine (LocalContractions.subsingleton_fibre_iff Q K g j).2 (LocalContractions.fibre_exact_of_contract K ?_)
    refine LocalContractions.contract_all hQ (RingHom.ker g) (fun i e c _ he _ _ => ?_) j
    by_cases hi : i + 1 ∈ Finset.Icc a b
    · obtain ⟨s, hs, hsP⟩ := SetLike.not_le_iff_exists.1 (hI _ hi)
      exact ⟨s, hsP, fun x => (LocalContractions.mem_annihilator_iff Q i s).1 hs _ (he x)⟩
    · have := hab (i + 1) (by simp only [Finset.mem_Icc] at hi; omega)
      exact ⟨1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h),
        fun x => ⟨0, Subsingleton.elim _ _⟩⟩

end ArtinAllFieldsProofs.InducedTowerSupport
