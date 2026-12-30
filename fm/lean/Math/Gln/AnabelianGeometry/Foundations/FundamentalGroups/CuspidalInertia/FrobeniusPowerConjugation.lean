import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.FrobeniusPower

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
  {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}

theorem twIsConj_pow_map (ph : twT k L A l S ≃+* twT k L A l S)
    (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S') (al : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k' L' A' l S')
    (h3 : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (hcj : ∀ g g', twIsConj ph g g' → twIsConj ps (al g) (al g')) (n : ℕ) :
    ∀ g g', twIsConj (ph ^ n) g g' → twIsConj (ps ^ n) (al g) (al g') := by
  induction n with
  | zero =>
    intro g g' h
    have e : g' = g := AlgEquiv.ext fun x => by
      rw [h x, ringEquiv_pow_zero_apply₂]
      congr 1
    subst e
    intro x
    rw [ringEquiv_pow_zero_apply₂]
    congr 1
  | succ n ih =>
    intro g g' h
    obtain ⟨u, hu⟩ := ptCuspE_conj (ph ^ n) (pow_symm_maps_base_into_base ph h3 n) g
    have hu' : twIsConj ph u g' := by
      intro x
      rw [h x, succ_apply, succ_symm_apply, hu]
    have a1 := ih g u hu
    have a2 := hcj u g' hu'
    intro x
    rw [a2 x, a1, succ_apply, succ_symm_apply]

theorem over_g (g : towerGaloisGroup₂ k L A l S) (U : ValuationSubring (twT k L A l S)) :
    twOverSet k L S _ (U.comap g.toRingEquiv.toRingHom) ↔ twOverSet k L S _ U := by
  have e : (U.comap g.toRingEquiv.toRingHom).comap (algebraMap L (twT k L A l S)) =
      U.comap (algebraMap L (twT k L A l S)) := by
    ext x
    show g (algebraMap L _ x) ∈ U ↔ algebraMap L _ x ∈ U
    rw [AlgEquiv.commutes]
  unfold twOverSet
  rw [e]

theorem comp_frob (g : towerGaloisGroup₂ k L A l S) (f : twT k L A l S ≃+* twT k L A l S) (Q : ℕ)
    (hF : twFrob Q f) : twFrob Q (g.toRingEquiv.trans f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF
  have hit : ∀ m : ℕ, ∀ x : L, (⇑(g.toRingEquiv.trans f))^[m] (algebraMap L _ x) =
      (⇑f)^[m] (algebraMap L _ x) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      obtain ⟨y, hy⟩ := h2 x
      have e : (g.toRingEquiv.trans f) (algebraMap L _ x) = algebraMap L _ y := by
        show f (g (algebraMap L _ x)) = _
        rw [AlgEquiv.commutes, hy]
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e, ih, hy]
  refine ⟨h1, fun x => ?_, fun x => ?_, fun c => ?_, fun x => ?_, fun W => ?_⟩
  · obtain ⟨y, hy⟩ := h2 x
    exact ⟨y, by show f (g (algebraMap L _ x)) = _; rw [AlgEquiv.commutes, hy]⟩
  · obtain ⟨y, hy⟩ := h3 x
    exact ⟨y, by show g.symm (f.symm (algebraMap L _ x)) = _; rw [hy, AlgEquiv.commutes]⟩
  · show f (g (algebraMap L _ (algebraMap k L c))) = _
    rw [AlgEquiv.commutes, h4]
  · apply (h5 x).subset
    rintro y ⟨m, rfl⟩
    exact ⟨m, (hit m x).symm⟩
  · have e : W.comap (g.toRingEquiv.trans f).toRingHom =
        (W.comap f.toRingHom).comap g.toRingEquiv.toRingHom := by
      ext a; exact Iff.rfl
    rw [e, over_g]
    exact h6 W

theorem twIsConj_trans_map (g : towerGaloisGroup₂ k L A l S) (f : twT k L A l S ≃+* twT k L A l S)
    (f' : twT k' L' A' l S' ≃+* twT k' L' A' l S') (al : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k' L' A' l S')
    (hf : ∀ u v, twIsConj f u v → twIsConj f' (al u) (al v)) :
    ∀ x y, twIsConj (g.toRingEquiv.trans f) x y →
      twIsConj ((al g).toRingEquiv.trans f') (al x) (al y) := by
  intro x y hxy
  have hu : twIsConj f (g * x * g⁻¹) y := by
    intro a
    rw [hxy a]
    show f (g (x (g.symm (f.symm a)))) = _
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  have h2 := hf _ _ hu
  intro a
  rw [h2 a, map_mul, map_mul, map_inv]
  show f' ((al g * al x * (al g)⁻¹) (f'.symm a)) = f' (al g (al x ((al g).symm (f'.symm a))))
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv]

end G
end PadicSections

end
