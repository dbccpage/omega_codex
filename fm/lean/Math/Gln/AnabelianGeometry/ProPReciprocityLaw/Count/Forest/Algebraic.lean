import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Forest.Stars
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Forest.Pairs
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Place

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count.Forest
open Family

variable {g r p d e K : ℕ} [Fact p.Prime] {Ω : Mat g ℂ} {ι : ℂ ≃+* ℂ_[p]} {τ : ℂ ≃+* ℂ}

theorem isLinked_numberGalois (hT : TateFacts) (hAP : AlgebraicPeriods ι) (hI : IndependentOfPrime)
    (hD : DenseOfConstant) (hF : FiltrationsAreProper) (hK : LinksAreShorterThan ι r (d + 1) K)
    (hp : p ≠ 2) (hr : 2 ≤ r) (he : 2 * K ≤ e) (hΩ : IsVarietyOver ∅ Ω)
    (hgood : HasGoodReduction (ι : ℂ →+* ℂ_[p]) Ω) (hτ : IsInertial ι τ) {R W : Summand Ω r}
    (hw : R.HasBothWeights) (hR : R.IsLocallyDense ι τ e)
    (h : IsLinked (decomposition ι) (R.rep ι) (W.rep ι)) :
    IsLinked numberGalois (R.rep ι) (W.rep ι) := by
  by_contra hne
  have hN := normalises_numberGalois τ
  have hL := hτ.1.normalises
  have hle := decomposition_le_numberGalois ι
  obtain ⟨V, n, _, hn, hV, hind, hwin⟩ := exists_forest (e := e) hT hI hp hr hΩ hτ (Set.toFinite {R, W})
    (by simpa using ⟨hR, isLocallyDense_of_isLinked hτ.1 hR h⟩) (4 * K)
  obtain ⟨l, _, f, M, hl, hf, hcomp, hbound, hconst⟩ :=
    hAP g Ω τ n (R.dimension_pos (by omega)) hΩ hgood hτ
  obtain ⟨κ⟩ := Seeds.Place.nonempty_ringEquiv (q := l)
  obtain ⟨c, hc⟩ := hK ∅ (hD l κ g r n Ω M τ V (fun v => v.1.1) (fun v => ⟨v.1.2, hV _ v.2⟩) hl hr hΩ
    hconst (hind l κ hl)) (by rwa [Finset.coe_empty]) hcomp hbound (by simp) (by simp)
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
    rw [eq_of_isLinked hτ.1 hR ((hRW.mono hle).trans ((hL.isLinked_shift _).2 h.symm)) (by omega)
      (by omega), hN.isLinked_shift] at hRW
    exact hne hRW
  · obtain ⟨u, hu⟩ := hcomp r _ _ _ _ hr hfull (hR'.mono hle)
    obtain ⟨X, hX⟩ := u.surjective.exists.1 (hF g r n ∅ Ω τ f R hΩ.1 hf hw (s + t + x) (by omega))
    exact ⟨X, mt (hu x (Nat.le_of_lt_succ (hV _ (hj x))) (by omega) X) hX⟩

end MainClauses.AnabelianReciprocity.ProP.Count.Forest
