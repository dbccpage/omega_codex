import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Forest.Schur
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Place
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Forest.ShortLocalLinks
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Forest.Stars
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.ConjugatesAndProducts

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Count
open ProP.Count
open ProP.Family.Varieties (prod product isVarietyOver_prod_iff tateFacts isHom_one)
open ProP.Count.Forest (eq_of_isLinked isLocallyDense_of_isLinked eventually_eq_smul)

variable {ι : ℂ ≃+* ℂ_[2]} (core : MumfordTateTateForms.CoreGen) (side : PeriodSide ι)
include core side

namespace Forest
variable {g a b r d e K : ℕ} {Ω : Mat g ℂ} {A : Mat a ℂ} {B : Mat b ℂ} {τ : ℂ ≃+* ℂ} {S : Finset ℂ}
  (hK : LocalLinksAreShorterThan ι r d K) (hr : 2 ≤ r) (hd : S.card ≤ d) (hτ : IsInertialOver ι S τ)
include hK hr hd hτ

theorem isLinked_numberGalois (he : 2 * K ≤ e) (hΩ : IsVarietyOver ∅ Ω)
    (good : GoodReduction (ι : ℂ →+* ℂ_[2]) Ω) {R W : Summand Ω r} (hw : R.HasBothWeights)
    (hR : R.IsLocallyDense ι τ e) (h : IsLinked (decomposition ι) (R.rep ι) (W.rep ι)) :
    IsLinked numberGalois (R.rep ι) (W.rep ι) := by
  by_contra hne
  have isLocal := hτ.isInertial.1
  have hN := normalises_numberGalois τ
  have hL := isLocal.normalises
  have hle := decomposition_le_numberGalois ι
  obtain ⟨V, n, _, hn, hV, hind, hwin⟩ := exists_forest (e := e) core hΩ isLocal (Set.toFinite {R, W})
    (by simpa using ⟨hR, isLocallyDense_of_isLinked isLocal hR h⟩) (4 * K)
  obtain ⟨l, _, f, M, hl, hf, hcomp, hcolumns, hconst, -⟩ :=
    side g n (Nat.card V) Ω S τ (R.dimension_pos (by omega)) (hΩ.mono (by simp)) good hτ
  obtain ⟨κ⟩ := Seeds.Place.nonempty_ringEquiv (q := l)
  obtain ⟨c, hc⟩ := hK S isLocal (denseOfConstant tateFacts l κ g r n Ω M τ V (fun v => v.1.1)
    (fun v => ⟨v.1.2, hV _ v.2⟩) hl hr hΩ (hconst g Ω 1 hΩ (isHom_one Ω)) (hind l κ)) hf hcomp hcolumns hd le_rfl
  obtain ⟨s, hs, R', j, hR', hj⟩ := hwin R (by simp) (2 * K) he c 1 0
  obtain ⟨t, ht, W', i, hW', hi⟩ := hwin W (by simp) K (by omega) c 1 s
  rw [Summand.conj_one] at hR' hW'
  rw [zero_add, ← hN.isLinked_shift_add t] at hR'
  replace hj (x : Fin K) : (R', j + t + x) ∈ V := by
    rw [add_assoc]
    exact hj _ (by omega)
  have hfull := (hL.isFull_shift (s + t)).2 hR.1
  refine hc W' R' i (j + t) (fun x => ⟨_, hi x x.2⟩) (fun x => ⟨_, hj x⟩) Fin.val Fin.val_injective
    (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (fun x y hxy => ?_) (fun x => ?_)
    ((hR'.symm.mono hle).isFull hfull)
    (((hW'.mono hle).trans ((hL.isLinked_shift _).2 h.symm)).trans (hR'.symm.mono hle))
  · obtain ⟨rfl, hij⟩ : W' = R' ∧ i + x = j + t + y := by simpa using hxy
    rw [← hN.isLinked_shift_add x, hij] at hW'
    have hRW := ((hN.isLinked_shift_add y).2 hR').symm.trans hW'
    rw [eq_of_isLinked isLocal hR ((hRW.mono hle).trans ((hL.isLinked_shift _).2 h.symm)) (by omega)
      (by omega), hN.isLinked_shift] at hRW
    exact hne hRW
  · obtain ⟨u, hu⟩ := hcomp r _ _ _ _ hr hfull (hR'.mono hle)
    obtain ⟨X, hX⟩ :=
      u.surjective.exists.1 (filtrationsAreProper g r n S Ω τ f R hΩ.1 hf hw (s + t + x) (by omega))
    exact ⟨X, mt (hu x (Nat.le_of_lt_succ (hV _ (hj x))) (by omega) X) hX⟩

theorem isVarietyOver_empty (he : 2 * (K * (d + 1)) + d ≤ e) (hA : IsVarietyOver ∅ A) (hB : IsVarietyOver S B)
    (good : GoodReduction (ι : ℂ →+* ℂ_[2]) (prod A B)) {W : Summand A r} {R : Summand B r}
    (hcyc : R.IsCyclotomic 2) (hw : R.HasBothWeights) (hR : R.IsLocallyDense ι τ e)
    (h : IsLinked (decomposition ι) (R.rep ι) (W.rep ι)) : IsVarietyOver ∅ B := by
  by_contra hne
  have isLocal := hτ.isInertial.1
  have hL := isLocal.normalises
  have hle := decomposition_le_fixing (ι := ι) (S := S) fun s hs => (hτ.fixes s hs).1
  have P := product A B
  have hΩ := (isVarietyOver_prod_iff hA.1 hB.1).2 ⟨hA.mono (Set.empty_subset _), hB⟩
  obtain ⟨V, n, _, hn, hV, hind, hwin⟩ := exists_forest (e := e) core hA isLocal (Set.toFinite {W})
    (by simpa using isLocallyDense_of_isLinked isLocal hR h) e
  obtain ⟨l, _, f, M, hl, hf, hcomp, hcolumns, hconst, hlarge⟩ :=
    side _ n (Nat.card V + (n + 1)) _ S τ ((P.left W).dimension_pos (by omega)) hΩ good hτ
  obtain ⟨κ⟩ := Seeds.Place.nonempty_ringEquiv (q := l)
  obtain ⟨I, hmeets, hdense⟩ := denseOfLarge tateFacts l κ _ a b r n S.card e _ A B P M τ V (fun v => v.1.1)
    (fun v => ⟨v.1.2, hV _ v.2⟩) R hl hr hA (hconst a A _ hA P.isHom_inl) (hind l κ)
    (hlarge a b r e A B P R κ (fun k => hne ((isVarietyOver_prod_iff hA.1 hB.1).1 k).2) hr hn hA hB hcyc hR)
  obtain ⟨c, hc⟩ := hK S isLocal hdense hf hcomp hcolumns hd (by simpa using I.card_le_univ)
  obtain ⟨c', hc', hidem⟩ := conjugatesAreLocal 2 ι b r B R hcyc c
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
    exact .mono (.of_eventuallyEq (Tate.rep_push ι _ (hA.mono (by simp)) hΩ _ _ _)) hle
  have hright : IsLinked (decomposition ι) ((R.conj c').rep ι) (((P.right R).conj c).rep ι) := by
    rw [Summand.conj_push]
    exact (Summand.isLinked_of_idempotent_eq hidem ι _).trans
      (.mono (.of_eventuallyEq (Tate.rep_push ι _ hB hΩ _ _ _).symm) hle)
  obtain ⟨hfull, hconj⟩ : IsFull (decomposition ι) ((R.conj c').rep ι) ∧
      IsLinked (decomposition ι) ((W.conj c').rep ι) ((R.conj c').rep ι) := by
    rw [R.rep_conj_eq_map ι hc', W.rep_conj_eq_map ι hc']
    exact ⟨hR.1.map _, h.symm.map _⟩
  exact hc (P.left W') (P.right R) i s (fun x => .inl ⟨_, hi _ (hδ x)⟩) (fun x => .inr (y x)) δ
    (fun x x' h => Fin.ext (by rw [← hdiv, h, hdiv])) (fun _ => ⟨rfl, rfl⟩) (fun x => ⟨rfl, hy x⟩)
    (fun _ _ => Sum.inl_ne_inr)
    (fun x => filtrationsAreProper _ r n S _ τ f _ hΩ.1 hf ((hw.push _ _ _).conj c) _ (Fin.is_le _))
    ((hL.isFull_shift s).2 (hright.isFull hfull))
    ((((hL.isLinked_shift i).2 hleft).trans (hW'.mono (decomposition_le_numberGalois ι))).trans
      ((hL.isLinked_shift s).2 (hconj.trans hright)))

end Forest

open Forest in
theorem localMapsAreGlobalAtTwo_of (columns : ColumnsAreIndependent) : LocalMapsAreGlobalAtTwo ι := by
  intro r d hr
  obtain ⟨K, hK⟩ := exists_localLinksAreShorterThan ι columns hr d
  refine ⟨2 * (K * (d + 1)) + d, fun a b A B W R τ S u hd hA hB goodA goodB hτ hcyc hw hR hu he => ?_⟩
  have hle := decomposition_le_numberGalois ι
  have hloc := IsLinked.of_isUnit hu he
  have good := goodA.prod goodB hA.1 hB.1
  replace hB := isVarietyOver_empty core side hK (by omega) hd hτ le_rfl hA hB good hcyc hw hR hloc
  have P := product A B
  have hΩ := (isVarietyOver_prod_iff hA.1 hB.1).2 ⟨hA, hB⟩
  have hleft := IsLinked.of_eventuallyEq (Tate.rep_push ι W hA hΩ P.isHom_inl P.isHom_fst P.fst_mul_inl)
  have hright := IsLinked.of_eventuallyEq (Tate.rep_push ι R hB hΩ P.isHom_inr P.isHom_snd P.snd_mul_inr)
  have huW := Tate.eventually_isUnit_rep W ι hA
  have huR := Tate.eventually_isUnit_rep R ι hB
  rw [fixing_algebraicOver_empty] at hleft hright huW huR
  have hglob := isLinked_numberGalois core side hK (by omega) hd hτ (by rw [mul_add_one]; omega) hΩ good
    (hw.push _ _ _) (isLocallyDense_of_isLinked hτ.isInertial.1 hR (hright.symm.mono hle))
    (((hright.mono hle).trans hloc).trans (hleft.symm.mono hle))
  exact ⟨hB, eventually_eq_smul hR.1 hle ((hright.symm.trans hglob).trans hleft) huR huW hu he⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Count
