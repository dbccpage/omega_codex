import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Forest.Stars
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Forest.Pairs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count.Forest
open Family

variable {a b r p d e K : ℕ} [Fact p.Prime] {A : Mat a ℂ} {B : Mat b ℂ} {ι : ℂ ≃+* ℂ_[p]} {τ : ℂ ≃+* ℂ}

theorem isVarietyOver_empty (hT : TateFacts) (hTP : TranscendentalPeriods ι) (hI : IndependentOfPrime)
    (hD : DenseOfLarge) (hF : FiltrationsAreProper) (hC : ConjugatesAreLocal)
    (hK : LinksAreShorterThan ι r (d + 1) K) (hp : p ≠ 2) (hr : 2 ≤ r) (he : 2 * (K * (d + 1)) + d ≤ e)
    {S : Finset ℂ} (hd : S.card ≤ d) (hA : IsVarietyOver ∅ A) (hB : IsVarietyOver S B)
    (hgA : HasGoodReduction (ι : ℂ →+* ℂ_[p]) A) (hgB : HasGoodReduction (ι : ℂ →+* ℂ_[p]) B)
    (hτ : IsInertial ι τ) (hS : ∀ s ∈ S, IsAlgebraic ℚ_[p] (ι s) ∧ τ s = s) {W : Summand A r}
    {R : Summand B r} (hcyc : R.IsCyclotomic p) (hw : R.HasBothWeights) (hR : R.IsLocallyDense ι τ e)
    (h : IsLinked (decomposition ι) (R.rep ι) (W.rep ι)) : IsVarietyOver ∅ B := by
  by_contra hne
  have hL := hτ.1.normalises
  have hle := decomposition_le_fixing (ι := ι) (S := S) fun s hs => (hS s hs).1
  obtain ⟨V, n, _, hn, hV, hind, hwin⟩ := exists_forest (e := e) hT hI hp hr hA hτ (Set.toFinite {W})
    (by simpa using isLocallyDense_of_isLinked hτ.1 hR h) e
  obtain ⟨g, Ω, P, l, _, κ, f, M, hl, hΩ, hf, hcomp, hbound, hconst, hlarge⟩ := hTP a b r A B R τ S e n
    (W.dimension_pos (by omega)) hr (by omega) hn hA hB hne hgA hgB hτ hS hcyc hw hR
  obtain ⟨I, hmeets, hdense⟩ := hD l κ g a b r n S.card e Ω A B P M τ V (fun v => v.1.1)
    (fun v => ⟨v.1.2, hV _ v.2⟩) R hl hr hA hconst (hind l κ hl) hlarge
  obtain ⟨c, hc⟩ := hK S hdense hf hcomp hbound (by omega) (by omega)
  obtain ⟨c', hc', hidem⟩ := hC p ι b r B R hcyc c
  obtain ⟨s, hs, W', i, hW', hi⟩ := hwin W rfl (K * (d + 1)) (by omega) c c' 0
  rw [zero_add] at hW'
  have hmoving (x : Fin K) : ∃ (y : I) (δ : ℕ), y.1.val = s + δ ∧ δ < K * (d + 1) ∧ δ / (d + 1) = x := by
    have hx : (x + 1) * (d + 1) ≤ K * (d + 1) := Nat.mul_le_mul_right _ x.2
    have := add_one_mul x.val (d + 1)
    obtain ⟨y, hy, h₁, h₂⟩ := hmeets (s + x * (d + 1)) (by omega)
    exact ⟨⟨y, hy⟩, y - s, by dsimp only; omega, by omega, Nat.div_eq_of_lt_le (by omega) (by omega)⟩
  choose y δ hy hδ hdiv using hmoving
  have hleft : IsLinked (decomposition ι) (((P.left W').conj c).rep ι) ((W'.conj c).rep ι) := by
    rw [Summand.conj_push]
    exact .mono (.of_eventuallyEq (Summand.rep_push ι hT hp _ (hA.mono (by simp)) hΩ _ _ _)) hle
  have hright : IsLinked (decomposition ι) ((R.conj c').rep ι) (((P.right R).conj c).rep ι) := by
    rw [Summand.conj_push]
    exact (Summand.isLinked_of_idempotent_eq hidem ι _).trans
      (.mono (.of_eventuallyEq (Summand.rep_push ι hT hp _ hB hΩ _ _ _).symm) hle)
  obtain ⟨hfull, hconj⟩ : IsFull (decomposition ι) ((R.conj c').rep ι) ∧
      IsLinked (decomposition ι) ((W.conj c').rep ι) ((R.conj c').rep ι) := by
    rw [R.rep_conj_eq_map ι hc', W.rep_conj_eq_map ι hc']
    exact ⟨hR.1.map _, h.symm.map _⟩
  exact hc (P.left W') (P.right R) i s (fun x => .inl ⟨_, hi _ (hδ x)⟩) (fun x => .inr (y x)) δ
    (fun x x' h => Fin.ext (by rw [← hdiv, h, hdiv])) (fun _ => ⟨rfl, rfl⟩) (fun x => ⟨rfl, hy x⟩)
    (fun _ _ => Sum.inl_ne_inr)
    (fun x => hF g r n S Ω τ f _ hΩ.1 hf ((hw.push _ _ _).conj c) _ (Fin.is_le _))
    ((hL.isFull_shift s).2 (hright.isFull hfull))
    ((((hL.isLinked_shift i).2 hleft).trans (hW'.mono (decomposition_le_numberGalois ι))).trans
      ((hL.isLinked_shift s).2 (hconj.trans hright)))

end MainClauses.AnabelianReciprocity.ProP.Count.Forest
