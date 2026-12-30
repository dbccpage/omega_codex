import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace DerUnitF

open Polynomial IntermediateField

theorem hind {k K : Type} [Field k] [Field K] [Algebra k K] (y th : K) (Fb : Polynomial (Polynomial k))
    (hMon : Fb.Monic) (hdeg : Fb.natDegree = Module.finrank (adjoin k {y}) K)
    (hev : (Fb.map (Polynomial.aeval y).toRingHom).eval th = 0) (htop : adjoin k {y, th} = ⊤) :
    ∀ g : (adjoin k {y})[X], g.natDegree < Fb.natDegree → aeval th g = 0 → g = 0 := by
  set L := adjoin k {y} with hL
  let yL : L := ⟨y, mem_adjoin_simple_self k y⟩
  have hFL : (Fb.map (Polynomial.aeval yL).toRingHom).map (algebraMap L K) =
      Fb.map (Polynomial.aeval y).toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    refine RingHom.ext fun c => ?_
    show algebraMap L K (aeval yL c) = aeval y c
    rw [← Polynomial.aeval_algebraMap_apply]
    rfl
  have hint : IsIntegral L th :=
    ⟨_, hMon.map _, by rw [eval₂_eq_eval_map, hFL, hev]⟩
  have htop' : adjoin L {th} = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := k), adjoin_adjoin_left, Set.singleton_union]
    exact htop
  have hfr := congrArg (fun M : IntermediateField L K => Module.finrank L M) htop'
  simp only [finrank_top'] at hfr
  rw [adjoin.finrank hint] at hfr
  intro g hg hg0
  by_contra hne
  have h1 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero (A := L) (x := th) hne hg0)
  omega

end DerUnitF
end G
end PadicSections
