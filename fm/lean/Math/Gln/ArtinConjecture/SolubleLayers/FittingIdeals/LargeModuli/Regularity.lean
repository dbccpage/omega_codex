import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.LocalRanks
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.HeightTwo
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
namespace ArtinSoluble.R.Setting
open Iwasawa IsLocalRing Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} {w : Place p}

variable {A k G ι : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
  [PComplete p A] [Field k] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [Fintype ι] [DecidableEq ι]

theorem IsLarge.exists_det_ne_zero (h : D.IsLarge S) (hc : D.CStable S) (π : D.GK → G) (t : G →ₜ* D.T S)
    (ht : ∀ g, t (π g) = D.toT S g) (x : Iwasawa A G →+* k) (hx : (RingHom.ker x).height ≤ 1) (W : MatRep D.GK ι k)
    (hW : ∀ g, ∃ M : Matrix ι ι A, W g = x (Iwasawa.of A (π g)) • M.map (x.comp (algebraMap A _))) (hw : w ∈ S) :
    ∃ g : D.GK, ↑g ∈ w.D ⊓ epsKer p ∧ (1 - W g).det ≠ 0 := by
  obtain ⟨g₁, g₂, h₁, h₂, hi⟩ := h.indepPair hc hw
  rw [← ht, ← ht] at hi
  obtain ⟨M₁, e₁⟩ := hW g₁
  obtain ⟨M₂, e₂⟩ := hW g₂
  rcases (hi.of_map t).det_ne_zero M₁ M₂ x hx with e | e
  exacts [⟨g₁, h₁, e₁ ▸ e⟩, ⟨g₂, h₂, e₂ ▸ e⟩]

theorem _root_.ArtinSoluble.R.Moduli.localInv_eq_bot {K : Subgroup (𝔾 p)} (A' : Type) [CommRing A'] [Algebra A' k]
    (W : MatRep K ι k) {g : K} (hg : ↑g ∈ w.D ⊓ epsKer p) (hd : (1 - W g).det ≠ 0) :
    localInv W.lin w = ⊥ ∧ localInv (W.tate A').lin w = ⊥ := by
  have key : ∀ (W : MatRep K ι k) (g : K), ↑g ∈ w.D → (1 - W g).det ≠ 0 → localInv W.lin w = ⊥ := fun W g hg hd =>
    eq_bot_iff.2 fun v hv => eq_zero_of_mulVec_eq_zero hd (by
      rw [sub_mulVec, one_mulVec, sub_eq_zero]; exact (hv g hg).symm)
  refine ⟨key W g hg.1 hd, key _ g⁻¹ (w.D.inv_mem hg.1) ?_⟩
  have : epsChar K A' k g = 1 := by
    have : eps p g = 1 := hg.2
    unfold epsChar; split_ifs <;> simp [this]
  rw [← det_transpose] at hd
  simpa [MatRep.tate, this] using hd

theorem IsLarge.regular (h : D.IsLarge S) (hc : D.CStable S) (π : D.GK → G) (t : G →ₜ* D.T S)
    (ht : ∀ g, t (π g) = D.toT S g) (x : Iwasawa A G →+* k) (hx : (RingHom.ker x).height ≤ 1) (W : MatRep D.GK ι k)
    (hW : ∀ g, ∃ M : Matrix ι ι A, W g = x (Iwasawa.of A (π g)) • M.map (x.comp (algebraMap A _)))
    (A' : Type) [CommRing A'] [Algebra A' k] (hw : w ∈ S) :
    localInv W.lin w = ⊥ ∧ localInv (W.tate A').lin w = ⊥ := by
  obtain ⟨g, hg, hd⟩ := h.exists_det_ne_zero hc π t ht x hx W hW hw
  exact Moduli.localInv_eq_bot A' W hg hd

end ArtinSoluble.R.Setting
