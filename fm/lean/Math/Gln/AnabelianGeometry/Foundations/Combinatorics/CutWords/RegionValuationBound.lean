import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.WordDecomposition
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.StreamScalar
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.PositionWords

noncomputable section

namespace PadicSections
namespace G
namespace MuOfRegions

open KummerReductionSourceData TruncatedWittModel PositionWordConcatenation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

theorem mu_of_regions (hW : WRing X om W0) (Mv : Model W0 (p : W0) (SiV X)) (hAx : Mv.IsNonemptyWordModel)
    (hTg : TgtV Mv) (k c c0 : ℕ) (j : Fin X.J) (mw : ℕ → List (SiV X)) (nn L bj blen : ℕ)
    (hLb : L ≤ bj) (hbn : bj + blen ≤ nn)
    (r : Fin X.J → ℕ) (seg : Fin X.J → List (SiV X))
    (hseg : ∀ j', j' ≠ j → (List.range L).flatMap (fun x => mw (r j' + x)) = seg j')
    (hr : ∀ j', j' ≠ j → L ≤ r j' ∧ r j' + L ≤ nn)
    (hrb : ∀ j', j' ≠ j → r j' + L ≤ bj ∨ bj + blen ≤ r j')
    (hdis : ∀ j' j'', j' ≠ j → j'' ≠ j → j' ≠ j'' → ∀ y, r j' ≤ y → y < r j' + L → r j'' ≤ y →
      y < r j'' + L → False)
    (hbg : ∀ y, L ≤ y → y < nn → ¬ (bj ≤ y ∧ y < bj + blen) →
      (∀ j', j' ≠ j → ¬ (r j' ≤ y ∧ y < r j' + L)) → ∀ a ∈ mw y, a ∈ BackgroundLetterSet X)
    (hsc : ∀ j', j' ≠ j → ∃ f' : List (SiV X), (∀ a ∈ f', a ∈ BackgroundLetterSet X) ∧ ∃ t : W0,
      ‖(p : PadicAlgCl p) ^ c0‖ ≤ ‖(t : PadicAlgCl p)‖ ∧ ∀ x ∈ Mv.L (k + 1), Mv.ModelWordOperator (k + 1) (seg j') x =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) t : PowerQuotientRing W0 (p : W0) (k + 1)) • Mv.ModelWordOperator (k + 1) f' x)
    (ev exponentialPolynomialValue gv : Mv.L (k + 1) →ₗ[PowerQuotientRing W0 (p : W0) (k + 1)] Mv.L (k + 1))
    (hev : ev * ev = ev) (hepv : exponentialPolynomialValue * ev = exponentialPolynomialValue)
    (bv : Module.Basis (Fin 1) (PowerQuotientRing W0 (p : W0) (k + 1)) (LinearMap.range ev))
    (Ej wepj f1w fj : List (SiV X))
    (hEjS : ∀ a ∈ Ej, a ∈ BackgroundLetterSet X) (hfjS : ∀ a ∈ fj, a ∈ BackgroundLetterSet X) (hf1S : ∀ a ∈ f1w, a ∈ BackgroundLetterSet X)
    (hwordNeNil : f1w ≠ [])
    (hevw : ∀ y : Mv.L (k + 1), (ev y : Mv.A (k + 1)) = Mv.ModelWordOperator (k + 1) Ej y)
    (hepw : ∀ y : Mv.L (k + 1), (exponentialPolynomialValue y : Mv.A (k + 1)) = Mv.ModelWordOperator (k + 1) wepj y)
    (hgv : ∀ y : Mv.L (k + 1), (gv y : Mv.A (k + 1)) = Mv.ModelWordOperator (k + 1) Ej (Mv.ModelWordOperator (k + 1) (ConcatPositionWords mw L nn) (exponentialPolynomialValue y)))
    (tj z : W0) (htj : ‖(p : PadicAlgCl p) ^ c0‖ ≤ ‖(tj : PadicAlgCl p)‖)
    (hz : ‖(p : PadicAlgCl p) ^ c‖ ≤ ‖(z : PadicAlgCl p)‖)
    (hwj : ∀ x ∈ Mv.L (k + 1), Mv.ModelWordOperator (k + 1) wepj x =
      (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) tj : PowerQuotientRing W0 (p : W0) (k + 1)) • Mv.ModelWordOperator (k + 1) fj x)
    (hBk : ∀ x ∈ Mv.L (k + 1), Mv.ModelWordOperator (k + 1) (ConcatPositionWords mw bj (bj + blen)) x =
      (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) z : PowerQuotientRing W0 (p : W0) (k + 1)) • Mv.ModelWordOperator (k + 1) f1w x)
    (hF1 : ∀ κ, 1 ≤ κ → κ ≤ k + 1 → ∃ v ∈ Mv.L κ,
      ∃ φ : Mv.A κ →ₗ[PowerQuotientRing W0 (p : W0) κ] PowerQuotientRing W0 (p : W0) κ,
        φ v = 1 ∧ ∀ x ∈ Mv.L κ, Mv.ModelWordOperator κ f1w x = φ x • v)
    (hFj : ∃ v ∈ Mv.L (k + 1), ∃ φ : Mv.A (k + 1) →ₗ[PowerQuotientRing W0 (p : W0) (k + 1)] PowerQuotientRing W0 (p : W0) (k + 1),
        φ v = 1 ∧ ∀ x ∈ Mv.L (k + 1), Mv.ModelWordOperator (k + 1) fj x = φ x • v) :
    ∃ t : W0, ‖(p : PadicAlgCl p) ^ (c + X.J * c0)‖ ≤ ‖(t : PadicAlgCl p)‖ ∧ ∀ x : Mv.L (k + 1),
      ev (gv (ev x)) =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) t : PowerQuotientRing W0 (p : W0) (k + 1)) • ev x := by
  classical
  have hT := hAx.2.1
  have hρ0 : (0 : ℝ) ≤ ‖(p : PadicAlgCl p) ^ c0‖ := norm_nonneg _
  obtain ⟨x1, hx1S, s1, Js1, hJs1, hs1, hA1⟩ := FlattenSplitting.exists_word_decomposition_along_positions Mv hT (k + 1) mw bj L L
    (fun j' => j' ≠ j ∧ r j' < bj) r seg _ hρ0
    (fun j' h => hseg j' h.1)
    (fun _ j' h => ⟨(hr j' h.1).1, by rcases hrb j' h.1 with h' | h' <;> omega⟩)
    (fun j' j'' h' h'' hne => hdis j' j'' h'.1 h''.1 hne)
    (fun y h1 h2 hn => hbg y h1 (by omega) (by omega) (fun j' hj' hin => by
      rcases hrb j' hj' with h' | h'
      · exact hn j' ⟨hj', by omega⟩ hin
      · omega))
    (fun j' h => hsc j' h.1) (bj - L) L rfl le_rfl hLb (fun j' h => by
      have := (hr j' h.1).1; omega)
  obtain ⟨x2, hx2S, s2, Js2, hJs2, hs2, hB1⟩ := FlattenSplitting.exists_word_decomposition_along_positions Mv hT (k + 1) mw nn (bj + blen) L
    (fun j' => j' ≠ j ∧ bj + blen ≤ r j') r seg _ hρ0
    (fun j' h => hseg j' h.1)
    (fun _ j' h => ⟨h.2, (hr j' h.1).2⟩)
    (fun j' j'' h' h'' hne => hdis j' j'' h'.1 h''.1 hne)
    (fun y h1 h2 hn => hbg y (by omega) h2 (by omega) (fun j' hj' hin => by
      rcases hrb j' hj' with h' | h'
      · omega
      · exact hn j' ⟨hj', h'⟩ hin))
    (fun j' h => hsc j' h.1) (nn - (bj + blen)) (bj + blen) rfl le_rfl hbn (fun j' h => by omega)
  have hsplit : ConcatPositionWords mw L nn = ConcatPositionWords mw L bj ++ ConcatPositionWords mw bj (bj + blen) ++ ConcatPositionWords mw (bj + blen) nn := by
    rw [gm_split mw L bj nn hLb (by omega), gm_split mw bj (bj + blen) nn (by omega) hbn,
      List.append_assoc]
  have hgv' : ∀ y : Mv.L (k + 1), (gv y : Mv.A (k + 1)) = Mv.ModelWordOperator (k + 1) Ej
      (Mv.ModelWordOperator (k + 1) (ConcatPositionWords mw (bj + blen) nn) (Mv.ModelWordOperator (k + 1) (ConcatPositionWords mw bj (bj + blen))
        (Mv.ModelWordOperator (k + 1) (ConcatPositionWords mw L bj) (exponentialPolynomialValue y)))) := by
    intro y
    rw [hgv y, hsplit, TracePowerCommute.tw_append, TracePowerCommute.tw_append, Module.End.mul_apply, Module.End.mul_apply]
  obtain ⟨lam, hlu, hfin⟩ := StreamMu.stream_mu hW Mv hAx hTg k ev exponentialPolynomialValue gv hev hepv bv Ej wepj
    (ConcatPositionWords mw L bj) (ConcatPositionWords mw bj (bj + blen)) (ConcatPositionWords mw (bj + blen) nn) x1 x2 f1w fj hEjS hx1S hx2S hfjS
    hf1S hwordNeNil hevw hepw hgv' tj s1 z s2 hwj (fun x hx => hA1 x hx) hBk (fun x hx => hB1 x hx) hF1 hFj
  refine ⟨tj * s1 * z * s2 * lam, ?_, hfin⟩
  have hlam1 := PadicUnitBallNorm.unit_norm hW lam hlu
  have hJ : 1 ≤ X.J := j.pos
  have hρ1 : ‖(p : PadicAlgCl p) ^ c0‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) PadicUnitBallNorm.norm_prime_padicAlgCl_lt_one₅.le
  have hcard : Js1.card + Js2.card ≤ X.J - 1 := by
    have hdj : Disjoint Js1 Js2 := by
      rw [Finset.disjoint_left]
      intro a ha hb
      have h1 := (hJs1 a ha).1
      have h2 := (hJs2 a hb).1
      have := hrb a h1.1
      omega
    have hsub : Js1 ∪ Js2 ⊆ Finset.univ.erase j := by
      intro a ha
      rcases Finset.mem_union.1 ha with h | h
      · exact Finset.mem_erase.2 ⟨(hJs1 a h).1.1, Finset.mem_univ _⟩
      · exact Finset.mem_erase.2 ⟨(hJs2 a h).1.1, Finset.mem_univ _⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hss : ‖(p : PadicAlgCl p) ^ c0‖ ^ (X.J - 1) ≤ ‖(s1 : PadicAlgCl p)‖ * ‖(s2 : PadicAlgCl p)‖ :=
    (pow_le_pow_of_le_one hρ0 hρ1 hcard).trans (by
      rw [pow_add]; exact mul_le_mul hs1 hs2 (pow_nonneg hρ0 _) (norm_nonneg _))
  have hnorm : ‖(p : PadicAlgCl p) ^ (c + X.J * c0)‖ =
      ‖(p : PadicAlgCl p) ^ c‖ * (‖(p : PadicAlgCl p) ^ c0‖ * ‖(p : PadicAlgCl p) ^ c0‖ ^ (X.J - 1)) := by
    rw [← pow_succ', show X.J - 1 + 1 = X.J by omega, pow_add, norm_mul, mul_comm X.J c0, pow_mul,
      norm_pow ((p : PadicAlgCl p) ^ c0)]
  rw [hnorm, Subring.coe_mul, Subring.coe_mul, Subring.coe_mul, Subring.coe_mul, norm_mul, norm_mul,
    norm_mul, norm_mul, hlam1, mul_one,
    show ‖(tj : PadicAlgCl p)‖ * ‖(s1 : PadicAlgCl p)‖ * ‖(z : PadicAlgCl p)‖ * ‖(s2 : PadicAlgCl p)‖ =
      ‖(z : PadicAlgCl p)‖ * (‖(tj : PadicAlgCl p)‖ * (‖(s1 : PadicAlgCl p)‖ * ‖(s2 : PadicAlgCl p)‖)) by ring]
  exact mul_le_mul hz (mul_le_mul htj hss (pow_nonneg hρ0 _) (norm_nonneg _))
    (mul_nonneg hρ0 (pow_nonneg hρ0 _)) (norm_nonneg _)

end MuOfRegions
end G
end PadicSections
