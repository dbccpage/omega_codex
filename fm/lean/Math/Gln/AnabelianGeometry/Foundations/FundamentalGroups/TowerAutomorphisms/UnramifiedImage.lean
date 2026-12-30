import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerAutomorphisms.GaloisImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FunctionFields.LocalDisc.PlacesOverPlace

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem equivIntermediateFieldImage_conjAutFromImage (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (F : IntermediateField L A) (g : intermediateFieldPreimage₂ f.symm hfs F ≃ₐ[L] intermediateFieldPreimage₂ f.symm hfs F) (a : F) :
    equivIntermediateFieldImage f hfs F (conjAutFromImage f hf hfs F g a) = g (equivIntermediateFieldImage f hfs F a) := by
  simp [conjAutFromImage]

theorem comap_ringEquiv_valuation_lt_one_iff₃ {E E' : Type} [Field E] [Field E'] (J : E ≃+* E') (W : ValuationSubring E')
    (x : E) : (W.comap J.toRingHom).valuation x < 1 ↔ W.valuation (J x) < 1 := by
  by_cases hx : x = 0
  · subst hx; simp only [map_zero]; exact iff_of_true zero_lt_one zero_lt_one
  · rw [PadicSections.H.LPtOntoA_lt_one_iff _ hx, PadicSections.H.LPtOntoA_lt_one_iff _ ((map_ne_zero J).2 hx),
      ValuationSubring.mem_comap]
    simp

theorem unramifiedOff_fieldImage (S : Set (HPlace k L)) (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (hk : ∀ c : k, ∃ c' : k, f (algebraMap L A (algebraMap k L c)) = algebraMap L A (algebraMap k L c'))
    (hP : ∀ V ∈ S, ∃ V' ∈ S, ∀ y z : L, f (algebraMap L A y) = algebraMap L A z →
      (z ∈ V'.1 ↔ y ∈ V.1))
    (F : IntermediateField L A) (hF : twUnramOff k L A S F) :
    twUnramOff k L A S (intermediateFieldPreimage₂ f.symm hfs F) := by
  intro W hW hWk hWS
  set J := equivIntermediateFieldImage f hfs F with hJ
  set sg := inducedBaseAut f hf hfs with hsg
  have hmem : ∀ a : F, a ∈ W.comap J.toRingHom ↔ J a ∈ W := fun a => ValuationSubring.mem_comap
  have hJa : ∀ y : L, J (algebraMap L F y) = algebraMap L _ (sg y) := equivIntermediateFieldImage_algebraMap f hf hfs F
  have hne : W.comap J.toRingHom ≠ ⊤ := by
    intro htop
    apply hW
    refine eq_top_iff.2 fun b _ => ?_
    have h1 : J.symm b ∈ W.comap J.toRingHom := htop ▸ ValuationSubring.mem_top _
    rw [hmem, RingEquiv.apply_symm_apply] at h1
    exact h1
  have hk0 : ∀ c : k, algebraMap L F (algebraMap k L c) ∈ W.comap J.toRingHom := by
    intro c
    obtain ⟨c', hc'⟩ := hk c
    rw [hmem, hJa]
    have : sg (algebraMap k L c) = algebraMap k L c' := by
      apply (algebraMap L A).injective
      rw [hsg, inducedBaseAut_spec, hc']
    rw [this]; exact hWk c'
  have hS0 : ¬ twOverSet k L S F (W.comap J.toRingHom) := by
    rintro ⟨V, hV, hVeq⟩
    obtain ⟨V', hV', hPV⟩ := hP V hV
    apply hWS
    refine ⟨V', hV', ?_⟩
    ext z
    rw [ValuationSubring.mem_comap]
    have hz : algebraMap L (intermediateFieldPreimage₂ f.symm hfs F) z = J (algebraMap L F (sg.symm z)) := by
      rw [hJa, RingEquiv.apply_symm_apply]
    have hfz : f (algebraMap L A (sg.symm z)) = algebraMap L A z := by
      rw [← inducedBaseAut_spec f hf hfs, ← hsg, RingEquiv.apply_symm_apply]
    rw [hPV _ _ hfz, ← hVeq, ValuationSubring.mem_comap]
    show algebraMap L _ z ∈ W ↔ algebraMap L F (sg.symm z) ∈ W.comap J.toRingHom
    rw [hmem, ← hz]
  have hI := hF (W.comap J.toRingHom) hne hk0 hS0
  ext g
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hg
    have hg0 : conjAutFromImage f hf hfs F g ∈ galoisInertiaSet L F (W.comap J.toRingHom) := by
      refine ⟨fun a => ?_, fun a ha => ?_⟩
      · rw [hmem, hmem, equivIntermediateFieldImage_conjAutFromImage]; exact hg.1 _
      · rw [comap_ringEquiv_valuation_lt_one_iff₃, map_sub, equivIntermediateFieldImage_conjAutFromImage]
        exact hg.2 _ ((hmem a).1 ha)
    rw [hI, Set.mem_singleton_iff] at hg0
    have := (conjAutImageEquiv f hf hfs F).right_inv g
    rw [← this]
    change conjAutToImage f hf hfs F (conjAutFromImage f hf hfs F g) = 1
    rw [hg0]
    ext x; simp [conjAutToImage]
  · rintro rfl
    refine ⟨fun a => Iff.rfl, fun a _ => ?_⟩
    simp

end G
end PadicSections
