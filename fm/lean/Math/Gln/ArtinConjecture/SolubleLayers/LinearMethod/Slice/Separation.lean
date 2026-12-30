import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Domination
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.SeparationArc
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}

theorem Meas.Laws.eventually_sep (hM : M.Laws) (am : M.Ample) {L : D.Layer} (sf : L.Safe) (ab : L.Abelian) (s : L.Splits Q)
    (en : G.enough (rk D.toR D.K) ≤ Q.card) : ∀ᶠ y in big X, y.x.Anti → ∀ (η : Bool → L.Gal →* y.V.O) (k : ℕ),
    (∀ e g, η e g ^ p ^ k = 1) → η false ≠ η true → letI a e t := y.V.inc ∘ M.A t false .K y.x (ofGal L (η e)) (lnK Q)
    ¬ G.InC (rk D.toR D.K) (fun t => a t t).uncurry ∧ ∀ t, a false t ≠ a true t := by
  choose l hl using L.toGal_surjective
  filter_upwards [Filter.eventually_all.2 fun g => SliceInductiveStep.sep_at hM am sf s en (Nat.card L.Gal) (l g ^ 2)
    (D.mem_Kω.2 ⟨(l g ^ 2).2, by simp [Int.units_sq]⟩)] with y h a η k pw ne
  obtain ⟨g, n⟩ := DFunLike.ne_iff.1 ne
  refine h g (a.thru Q) η (fun e g => ?_) fun e => n ?_
  · obtain ⟨i, -, o⟩ := (Nat.dvd_prime_pow Fact.out).1 (orderOf_dvd_of_pow_eq_one (pw e g))
    rw [← orderOf_dvd_iff_pow_eq_one, o]
    exact pow_dvd_pow _ ((Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le.trans
      (o ▸ Nat.le_of_dvd Nat.card_pos ((orderOf_map_dvd _ g).trans (orderOf_dvd_natCard g))))
  · obtain ⟨m, o⟩ := (D.p_odd.pow (n := k)).add_one.two_dvd
    replace e := congrArg (· ^ m) e
    simp only [map_pow, hl, ← pow_mul, ← o] at e
    rwa [pow_succ, pow_succ, pw, pw, one_mul, one_mul] at e

end ArtinSoluble.L.SliceTheory
