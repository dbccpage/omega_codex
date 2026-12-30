import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.MarkingAndOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspDistributions.TorsionCuspInfiniteOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.InertiaSection

namespace AbsoluteGrothendieck.WeakMarkings.CyclotomicCharacter₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.CrossedProductTowers.CP
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem wt_exp (hp : p ≠ 2) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hP : ProP p F)
    (hM : MarkSys p α β x) (c : Fin n) {f f' : Multiplicative ℤ_[p] →* F} (h1 : Continuous f)
    (h2 : f (Multiplicative.ofAdd 1) = x c) (h3 : Continuous f') (h4 : f' (Multiplicative.ofAdd 1) = x c)
    {a b : ℤ_[p]} (ha : a ≠ 0) {t t' : F}
    (h : t * f (Multiplicative.ofAdd a) * t⁻¹ = t' * f' (Multiplicative.ofAdd b) * t'⁻¹) : a = b := by
  have hi := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution.kap_inj p hM c f h1 h2
  rw [padicInt_hom_ext_one p f' f h3 h1 (h4.trans h2.symm)] at h
  have hm : ∀ v : Multiplicative ℤ_[p], f v ∈ Cyc (x c) := fun v => h2 ▸ padicInt_hom_mem_cyc p f h1 v
  have k1 : t * f (Multiplicative.ofAdd a) * t⁻¹ ≠ 1 := fun k => ha (by
    have k2 : f (Multiplicative.ofAdd a) = f 1 := by
      rw [map_one, ← conj_eq_one_iff (a := t)]
      exact k
    exact Multiplicative.ofAdd.injective (hi k2))
  have k3 : ∀ (s : F) (v : Multiplicative ℤ_[p]), s * f v * s⁻¹ ∈ Cyc (s * x c * s⁻¹) := fun s v =>
    (mem_cyc_conj_iff_conj_mem_cyc s (x c) _).2 (by simpa [mul_assoc] using hm v)
  have k4 := (cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp hP hM c c t t' _ k1 (k3 t _) (h ▸ k3 t' _)).2
  have k5 := grp_cyc_comm k4 (hm (Multiplicative.ofAdd b))
  refine Multiplicative.ofAdd.injective (hi ?_)
  calc f (Multiplicative.ofAdd a) = t⁻¹ * (t * f (Multiplicative.ofAdd a) * t⁻¹) * t := by group
    _ = t⁻¹ * t' * f (Multiplicative.ofAdd b) * (t⁻¹ * t')⁻¹ := by rw [h]; group
    _ = f (Multiplicative.ofAdd b) := by rw [k5, mul_inv_cancel_right]

theorem wt_all (hT : WeakMarkingLocalTheorem p) : WeakMarkingCharacterEqChi p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x u hΓ hπ hs hP hM hU hI hW hN σ
  have : CompactSpace π.ker := AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have hE := (SmoothCurveNoNode.curve_group_section_holds p Γ E π g n x hΓ hπ hs (hT hp Γ E π g n α β x u hΓ hπ hs hP hM hU hI hW hN)).1
  obtain ⟨e, rfl⟩ := hs σ
  obtain ⟨f, f1, f2, f3⟩ := hU ⟨0, hM.1⟩
  obtain ⟨f', g1, g2, g3⟩ := hE ⟨0, hM.1⟩
  obtain ⟨t, ht⟩ := f3 e
  obtain ⟨t', ht'⟩ := g3 e
  exact Units.ext (wt_exp p hp hP hM _ f1 f2 g1 g2 (u (π e)).ne_zero (Subtype.ext (ht.symm.trans ht')))

end
end AbsoluteGrothendieck.WeakMarkings.CyclotomicCharacter₂
