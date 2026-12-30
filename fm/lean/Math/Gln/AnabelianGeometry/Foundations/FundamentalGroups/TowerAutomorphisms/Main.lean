import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerAutomorphisms.Restriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerAutomorphisms.ExtendToClosure
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

namespace PadicSections
namespace G

open B

theorem exists_place_map_mem_of_over {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (T : IntermediateField L A) (f : A ≃+* A) (g : T ≃+* T) (hfg : ∀ y : T, f y = g y)
    (S' : Set (HPlace k L))
    (hg : ∀ W : ValuationSubring T, twOverSet k L S' T W →
      twOverSet k L S' T (W.comap g.symm.toRingHom)) :
    ∀ V ∈ S', ∃ V' ∈ S', ∀ y z : L, f (algebraMap L A y) = algebraMap L A z →
      (z ∈ V'.1 ↔ y ∈ V.1) := by
  intro V hV
  letI : Algebra k T := ((algebraMap L T).comp (algebraMap k L)).toAlgebra
  haveI : IsScalarTower k L T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨Q, hQ⟩ := PadicSections.H.LPtOntoA_exists_over (E := k) (FZ := L) (FY := T) V
  obtain ⟨V', hV', heq⟩ := hg Q.1 ⟨V, hV, by
    ext a; rw [ValuationSubring.mem_comap]; exact (hQ a).symm⟩
  refine ⟨V', hV', fun y z hyz => ?_⟩
  have hgy : g (algebraMap L T y) = algebraMap L T z := by
    apply Subtype.ext
    rw [← hfg]; exact hyz
  rw [← heq, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  show g.symm (algebraMap L T z) ∈ Q.1 ↔ _
  rw [← hgy, RingEquiv.symm_apply_apply]
  exact (hQ y).symm

theorem proLTower_extension : TowerAutomorphismExtends₂ := by
  intro k L A _ _ _ _ _ l S S' hb hSS ph h1 h2 h3 h4 h5 h6
  obtain ⟨_, _, hA, hAlg, _, _⟩ := hb
  obtain ⟨ps, hps⟩ := exists_ringEquiv_extend_isAlgClosed (twT k L A l S) ph
  have hpss : ∀ y : twT k L A l S, ps.symm y = ph.symm y := fun y => by
    rw [RingEquiv.symm_apply_eq, hps, RingEquiv.apply_symm_apply]
  have hf : ∀ y : L, ∃ y' : L, ps (algebraMap L A y) = algebraMap L A y' := fun y => by
    obtain ⟨y', e⟩ := h1 y
    exact ⟨y', by
      rw [show algebraMap L A y = ((algebraMap L (twT k L A l S) y : twT k L A l S) : A) from rfl,
        hps, e]; rfl⟩
  have hfs : ∀ y : L, ∃ y' : L, ps.symm (algebraMap L A y) = algebraMap L A y' := fun y => by
    obtain ⟨y', e⟩ := h2 y
    exact ⟨y', by
      rw [show algebraMap L A y = ((algebraMap L (twT k L A l S) y : twT k L A l S) : A) from rfl,
        hpss, e]; rfl⟩
  have hk : ∀ c : k, ∃ c' : k,
      ps (algebraMap L A (algebraMap k L c)) = algebraMap L A (algebraMap k L c') := fun c => by
    obtain ⟨c', e⟩ := h3 c
    exact ⟨c', by
      rw [show algebraMap L A (algebraMap k L c) = ((algebraMap L (twT k L A l S)
        (algebraMap k L c) : twT k L A l S) : A) from rfl, hps, e]; rfl⟩
  have hks : ∀ c : k, ∃ c' : k,
      ps.symm (algebraMap L A (algebraMap k L c)) = algebraMap L A (algebraMap k L c') := fun c => by
    obtain ⟨c', e⟩ := h4 c
    exact ⟨c', by
      rw [show algebraMap L A (algebraMap k L c) = ((algebraMap L (twT k L A l S)
        (algebraMap k L c) : twT k L A l S) : A) from rfl, hpss, e]; rfl⟩
  have hP := exists_place_map_mem_of_over (twT k L A l S) ps ph hps S' h6
  have hPs := exists_place_map_mem_of_over (twT k L A l S) ps.symm ph.symm hpss S'
    (by simpa only [RingEquiv.symm_symm] using h5)
  obtain ⟨g, hg⟩ := exists_restrict_ringEquiv_proLTower l S' ps hf hfs hk hks hP hPs
  exact ⟨g, fun y y' hyy => by rw [hg, hyy, hps]⟩

end G
end PadicSections
