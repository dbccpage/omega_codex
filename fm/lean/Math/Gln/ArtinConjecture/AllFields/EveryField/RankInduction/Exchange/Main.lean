import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Statement
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GaloisLoci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.CriticalPartsArc
namespace ArtinAllFields.EF.RankInduction₂.ComplexChoices
open Gal
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n : ℕ} {k b : ℕ} (𝔱 : ComplexChoices W D)
  {𝔶 : Ideal (𝒰 (OO W) D.K (k + k + 1))} (y : IsBase A 𝔶) (hb : b + 2 * D.b ≤ k)
include y hb

theorem exchange : ∀ᶠ S in high A, ∀ Z : Set ((𝔱.fr (k + k + 1) S).Ops 𝔱.𝔫), (∀ T ∈ Z, (𝔱.fr _ S).IsLetter T) →
    (𝔱.fr _ S).IsLine 𝔱.𝔫 (hecke (Cond.locus {} 𝔶 S)) → 𝔱.PureSteps Z 𝔶 b →
    (∀ b' ∈ [b, k + 1 + b], (𝔱.fr _ S).IsLine 𝔱.𝔫 (hecke ((blk D b').locus 𝔶 S)) ∧ 𝔱.NotBad _ b' S Z 𝔶 ((split D b' k).locus 𝔶 S)) →
    𝔱.Exchange Z 𝔶 b := by
  filter_upwards [y.unram, high_le y.eventually_isUnobstructed, high_le far_isLevel] with S un U lev Z hZ line pure nb
  have h : Ex.ExchangeJoin.Steps b (𝔱.fr _ S) Z A 𝔶 :=
    ⟨⟨y, lev.1, U, ⟨lev.2, hZ, line, _, (IsUnobstructed₃.nice U (Ex.ExchangeJoin.at_sheet U)).prime, (IsUnobstructed₃.nice U (Ex.ExchangeJoin.at_sheet U)).ge, rfl⟩, un⟩, pure.diag, pure.coll⟩
  exact h.exchange hb (h.leg (Ex.blk_one (by omega)) (by omega) (nb _ (.head _)) rfl)
    (h.leg (Ex.blk_last hb) (by omega) (nb _ (.tail _ (.head _))) (by rw [Ex.ExchangeJoin.pT_last]; exact IsUnobstructed₃.hecke_split U hb))

theorem ribbonAt_exchange {S} (hS : D.IsLevel A.set S) (U : IsUnobstructed₃ 𝔶 S) {Z} (h : 𝔱.Exchange (S := S) Z 𝔶 b) {I : ℕ → ℕ → Ideal _}
    (hI : I = fun b => 𝔱.family (k + k + 1) b S (hecke ((blk D b).locus 𝔶 S)))
    (f : ∀ b' ∈ [b, k + 1 + b], IsFamily (I b') 𝔶 b' S ∧ Flat (I b') ((split D b' k).locus 𝔶 S)) :
    RibbonAt (uT (OO W) _ _).w (fun m => I b m ⊔ (I (k + 1 + b) m).map (swapParameters _ D _)) (hecke ((split D b k).locus 𝔶 S)) := by
  obtain ⟨R, _, _, _, g, e, val, val', cen, ir, r, r', -⟩ := h
  obtain ⟨fam, f₁⟩ := f _ (.head _)
  obtain ⟨fam', f₂⟩ := f _ (.tail _ (.head _))
  have q : (hecke ((split D b k).locus 𝔶 S)).IsPrime := cen ▸ inferInstance
  have sw : swapParameters (OO W) D (k + k + 1) (uT _ _ _).w = (uT _ _ _).w := congrArg (·.w) (universalHeckeData_map_swap (O := OO W) (D := D) (n := k + k + 1))
  refine Ex.ExchangeJoin.ribbon_of_arc cen ir (fun m => ?_) (fun m => Ideal.mem_sup_left ?_) fun m => ?_
  · subst hI
    refine sup_le (fun x h => Ideal.mem_span_singleton.2 (r.mem m x h)) (Ideal.map_le_iff_le_comap.2 fun x h => Ideal.mem_span_singleton.2 ?_)
    rw [← sw]; exact r'.mem m x h
  · induction m with
    | zero => rw [fam.zero]; trivial
    | succ m ih => rwa [pow_succ', fam.mul]
  · have := fam.noeth 1
    rw [fam.one] at this
    refine (meet_split y hS U hb).ge.trans (LocalRingUniversalProperty.sat_sat q (sup_le (fun x h => (LocalRingUniversalProperty.sat_sup q).2 ?_) fun x h => (LocalRingUniversalProperty.sat_sup q).2 ?_))
    · obtain ⟨u, n, s, h⟩ := f₁ m x (fam.one.ge h)
      exact ⟨u, n, s, Ideal.mem_sup_left h⟩
    · obtain ⟨u, n, s, h⟩ := f₂ m _ (fam'.one.ge h)
      have := Ideal.mem_map_of_mem (swapParameters _ D _) h
      rw [map_sub, map_mul, map_mul, sw, swapHecke_involutive] at this
      exact ⟨_, fun m => n ((U.hecke_split hb).le m), _, Ideal.mem_sup_right this⟩

end ArtinAllFields.EF.RankInduction₂.ComplexChoices
