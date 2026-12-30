import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.HeisenbergBasePoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.Generators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.ClosedCyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.FormLifting
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]

theorem dual_pairing_conj_eq_zero {n : ℕ} {x : Fin n → F} {i i' : F →* D} {t : Fin n → D} {c0 : Fin n}
    (hUP : doubleUniversalProperty p x i i' t c0) (hi : Continuous i) (hi' : Continuous i') (ht0 : t c0 = 1)
    (hit : ∀ c, i (x c) = t c * i' (x c) * (t c)⁻¹) (hPD : AbsoluteGrothendieck.SecondMomentDistributions.ProP p D)
    {W : Subgroup D} (hWo : IsOpen (W : Set D)) {U : Subgroup F} (hUo : IsOpen (U : Set F))
    {r : D →* F} (hr : Continuous r) (hri : ∀ f, r (i f) = f) (hWr : ∀ w ∈ W, r w ∈ U)
    (hiW : ∀ f, i f ∈ W ↔ f ∈ U) {g' m' : ℕ} {α β : Fin g' → U} {y : Fin (m' + 1) → U}
    (hM : MarkSys p α β y) (hC : CuspsOf x U y) {ga : ℕ} {a b : Fin ga → W}
    (hS : SurfSys p W ga a b) {d d' : F} (hd : d ∈ U) (s : D) (hd' : s * i d' * s⁻¹ ∈ W)
    (hB : ∀ lam, IsHom p U lam → (∀ e, lam (y e) = 0) →
      (∀ l, IsHom p U l → (∀ e, l (y e) = 0) → om p α β lam l = l d) →
      ∀ f, f⁻¹ * d' * f ∈ U → lam (f⁻¹ * d' * f) = 0)
    (hcusp : ∀ (s0 : D) (f0 : F), s0 * i f0 * s0⁻¹ ∈ W → ∀ m, IsHom p W m →
      (∀ L, IsHom p W L → om p a b m L = L (s0 * i f0 * s0⁻¹)) → ∀ e, m (i (y e)) = 0) :
    Orth p a b (i d) (s * i d' * s⁻¹) := by
  intro l hl hdual
  have hUc : IsClosed (U : Set F) := Subgroup.isClosed_of_isOpen U hUo
  obtain ⟨m, hm, hmd⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.exists_surfaceForm_eq_eval p hS hd'
  have hmy := hcusp s d' hd' m hm hmd
  have hcomp : ∀ L : D → ℤ_[p], IsHom p W L → IsHom p U (fun f => L (i f)) := fun L hL =>
    ⟨hL.1.comp hi.continuousOn (fun f hf => (hiW f).mpr hf), fun f hf f' hf' => by
      simp only [map_mul]; exact hL.2 _ ((hiW f).mpr hf) _ ((hiW f').mpr hf')⟩
  suffices key : m (i d) = 0 by
    rw [← hmd l hl, om_antisymm, hdual m hm, key, neg_zero]
  obtain ⟨lam, hlam, hlamy, hlamd⟩ := exists_dual_hom_vanishing_on_cusps p hM hd
  by_cases h0 : ∀ u ∈ U, lam u = 0
  · have := hlamd _ (hcomp m hm) hmy
    rw [← this]
    unfold om
    simp [h0 _ (α _).2, h0 _ (β _).2]
  push Not at h0
  obtain ⟨u0, hu0, hne⟩ := h0
  have hu0W : i u0 ∈ W := (hiW u0).mpr hu0
  obtain ⟨nn, hn, hnd⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.exists_surfaceForm_eq_eval p hS hu0W
  have hny := hcusp 1 u0 (by simpa using hu0W) nn hn (by simpa using hnd)
  set z := m (i d) with hz
  set l' : D → ℤ_[p] := fun w => z * nn w - nn (i d) * m w with hl'd
  have hl' : IsHom p W l' :=
    ⟨(continuousOn_const.mul hn.1).sub (continuousOn_const.mul hm.1), fun w hw w' hw' => by
      simp only [hl'd, hn.2 w hw w' hw', hm.2 w hw w' hw']; ring⟩
  have hl'U := hcomp l' hl'
  have hl'y : ∀ e, l' (i (y e)) = 0 := fun e => by simp only [hl'd, hmy e, hny e]; ring
  have hom0 : om p α β lam (fun f => l' (i f)) = 0 := by
    rw [hlamd _ hl'U hl'y]; simp only [hl'd]; ring
  have hk : ∀ k, PadicInt.toZModPow k (z * lam u0) = PadicInt.toZModPow k 0 := by
    intro k
    obtain ⟨Θ, hΘl, hΘa, hΘb, hΘy⟩ := exists_heisenberg_hom_of_form_eq_zero p hM hlam hl'U hlamy hl'y hom0 k
    obtain ⟨η', hη'l, hη'b, hη'i, hη'c⟩ := exists_heisenberg_hom_base_point p hUP hi hi' ht0 hit hPD hWo hr hri hWr hΘl
      (fun c f m hm => kill_lc hC hUc Θ hΘl hΘy c f m hm) hl' hΘb
      (fun c f m hm => by rw [kill_hom p hC hUc hl'U hl'y c f m hm, map_zero])
    obtain ⟨L, hL, hLe⟩ := exists_padicInt_lift_of_isLocallyConstant p hS ((heisenbergZModPowFst p k).comp η')
      (by rw [MonoidHom.coe_comp]; exact hη'l.comp _)
    have hLa : ∀ w : W, PadicInt.toZModPow k (L w) = (η' w).a := hLe
    have hrel := surfSys_heisenberg_relation p hS η'
    simp only [← hLa, hη'b, ← map_mul, ← map_sub, ← map_sum] at hrel
    rw [show (∑ j, (L (a j) * l' (b j) - L (b j) * l' (a j))) = om p a b L l' from rfl,
      show l' = fun w => z * nn w - nn (i d) * m w from rfl, om_linear_combination_right, om_antisymm p a b L nn,
      hnd L hL, om_antisymm p a b L m, hmd L hL] at hrel
    have h1 : PadicInt.toZModPow k (L (i u0)) = PadicInt.toZModPow k (lam u0) := by
      rw [hLa ⟨i u0, hu0W⟩, hη'i ⟨u0, hu0⟩ hu0W, hΘa]
    have h2 : PadicInt.toZModPow k (L (s * i d' * s⁻¹)) = 0 := by
      rw [hLa ⟨_, hd'⟩]
      rcases hη'c s d' hd' with h | ⟨f, hf, h⟩
      · exact h
      · rw [h, hΘa]
        show PadicInt.toZModPow k (lam (f⁻¹ * d' * f)) = 0
        rw [hB lam hlam hlamy hlamd f hf, map_zero]
    simp only [map_sub, map_mul, map_neg, h1, h2] at hrel
    rw [map_mul, map_zero]
    linear_combination -hrel
  have h3 : z * lam u0 = 0 := PadicInt.ext_of_toZModPow.mp hk
  exact (mul_eq_zero.mp h3).resolve_right hne
end

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
