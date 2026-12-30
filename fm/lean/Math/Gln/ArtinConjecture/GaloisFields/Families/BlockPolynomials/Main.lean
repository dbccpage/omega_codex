import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.ArbitraryFrobenius
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_blocks
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open LocalCorrespondence (WD)
variable {B : Base} {D : Datum B} [CanP] {c : Coef B} {H : Type} {C : Cx D c H} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor C.loci φ0}

theorem beta_succ : ∃ m, D.β = m + 1 := by
  refine ⟨D.β - 1, (Nat.succ_pred_eq_of_pos ?_).symm⟩
  unfold Datum.β
  refine Nat.mul_pos Fintype.card_pos (Nat.div_pos ?_ two_pos)
  have h7 : 7 ≤ D.N := B.h7
  exact Nat.mul_le_mul (show 2 ≤ D.N by omega) (show 1 ≤ D.N - 1 by omega)

theorem Std.blk_ex (hs : Std 𝓕) (hA : WeightRingProperties) (h0 : UltrapowerFamilyRingProperties) (h1 : ScalarOperatorValueTheorem) (h9 : C.OperatorEigenvalueHypotheses)
    (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K) (hw : OvR D i w) (Ψ : ∀ n, (LocalCorrespondence.lf (w n)).W) (hΨ : ∀ n, LocalCorrespondence.LF.deg (Ψ n) = -1) :
    ∃ Hp Hm, 𝓕.IsBlk w Ψ Hp Hm := by
  obtain ⟨m, hm⟩ := beta_succ (D := D)
  obtain ⟨g, hz, hu, hg⟩ := hs.at_phi hA h0 h1 h9 hm i w hw Ψ hΨ
  haveI := hs.loc
  let P : Bool → 𝓕.TT[X] := fun pl => ∑ j ∈ Finset.range (top B.b pl + 1), monomial j (g pl j)
  have hP : ∀ pl j, (P pl).coeff j = g pl j := fun pl j => by
    simp only [P, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (hz pl j (by omega)).symm
  have hdeg : ∀ pl, (P pl).natDegree = top B.b pl := fun pl => by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun j hj => by rw [hP, hz pl j hj]) ?_
    exact le_natDegree_of_ne_zero (by rw [hP]; exact (hu pl).ne_zero)
  have hsm : ∀ pl j, 𝓕.IsInMaximalIdeal ((P pl - ((1 : 𝓕.TT[X]) - Polynomial.C (sgn pl) * X) ^ top B.b pl).coeff j) := fun pl j => by
    obtain ⟨χ, x, Fs, hx⟩ := hs.point
    obtain ⟨ar, ε, r, hL⟩ := hs.llc.2.2.1
    refine (hs.sm χ x _ hx.1).2.2 ?_
    have hex : ∀ n, ∃ U : Fin D.N → WD (LocalCorrespondence.lf (w n)) 1, At χ (Fs n) i n (w n) → Blocks r (Ψ n) (Fs n) U := fun n => by
      by_cases h : At χ (Fs n) i n (w n)
      · obtain ⟨U, hU⟩ := blocks_ex hs.llc hs.strongMultiplicityOneInput hL h (Ψ n) (hΨ n)
        exact ⟨U, fun _ => hU⟩
      · exact ⟨fun _ => ⟨1, 0, by simp, IsNilpotent.zero, by simp, fun w => by simp⟩, fun h' => absurd h' h⟩
    choose U hU using hex
    have ht := hg pl j χ x Fs hx ar ε r hL U ((at_ev 𝓕 hx hw).mono hU)
    have e : x ((((1 : 𝓕.TT[X]) - Polynomial.C (sgn pl) * X) ^ top B.b pl).coeff j) =
        ((((1 : (Ql B.p)[X]) - Polynomial.C (sgn pl : Ql B.p) * X) ^ top B.b pl).coeff j) := by
      rw [← coeff_map, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_X, map_C]
      cases pl <;> simp [sgn]
    rw [coeff_sub, map_sub, hP, e]
    have hcl : IsClosed (Metric.ball (0 : Ql B.p) 1) := IsUltrametricDist.isClosed_ball _ _
    have := hcl.mem_of_tendsto (ht.sub_const ((((1 - Polynomial.C (sgn pl : Ql B.p) * X) ^ top B.b pl).coeff j))) ?_
    · simpa using this
    filter_upwards [at_ev 𝓕 hx hw] with n hn
    rw [mem_ball_zero_iff]
    have he : ‖(sgn pl : Ql B.p)‖ = 1 := by cases pl <;> simp [sgn]
    have := (near_prod (fun k => B.iC.symm (weilCharacterValue (U n k) (Ψ n))) (sgn pl) he (blk D pl) (fun k hk => by
      rw [← sgn_eq pl hk]
      exact (blocks_good hs.llc hs.strongMultiplicityOneInput hL hn (hΨ n) (hU n hn) k).2.2 _ (hΨ n)) j).2
    rwa [card_blk] at this
  refine ⟨P true, P false, hdeg true, hdeg false, fun j => by simpa [sgn, top] using hsm true j,
    fun j => by simpa [sgn, top] using hsm false j, fun χ x Fs hx ar ε r hL => ⟨?_, fun U hU => ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · filter_upwards [at_ev 𝓕 hx hw] with n hn
    exact blocks_ex hs.llc hs.strongMultiplicityOneInput hL hn (Ψ n) (hΨ n)
  · intro j
    have := hg true j χ x Fs hx ar ε r hL U hU
    simpa [blk, weilCharacterValue, coeff_map, hP] using this
  · intro j
    have := hg false j χ x Fs hx ar ε r hL U hU
    simpa [blk, weilCharacterValue, coeff_map, hP] using this
  · filter_upwards [at_ev 𝓕 hx hw, hU] with n hn hn' j hj
    exact unr_of fun τ hτ => (blocks_good hs.llc hs.strongMultiplicityOneInput hL hn (hΨ n) hn' j).1 hj τ hτ
  · intro i' τ δ hw' hτ hδ j hj
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_weilCharacterValue_eq_diamond 𝓕 hs.llc hs.strongMultiplicityOneInput hx (at_ev 𝓕 hx hw') hL (hU.mono fun n h => ⟨hΨ n, h⟩) hτ hδ] with n hn
    have := hn j
    rw [if_neg (show ¬ j.val < B.b + 1 by omega)] at this
    exact this.symm

end ArtinGaloisProofs.F8_blocks

namespace ArtinGalois.Fam
open ArtinGaloisProofs.F8_blocks

theorem blockPolynomialsStatement_holds : ArtinGalois.Fam.N_F8_2a := by
  intro _ hUp hIns _ hA hF h0 h1 B D c 𝔊 φ0 𝓕
  obtain ⟨H, C, rfl, hy0, hy9⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, hF2⟩ := hF B D c H C 𝓕.can hy0
  obtain ⟨-, -, -, -, -, -, -, hloc, -, hd, hsm, -⟩ := hF2 φ0 𝓕
  have hs : Std 𝓕 := ⟨hIns.llc, hIns.smo, hloc, hd, hsm⟩
  intro i w hw Φ hΦ
  exact ⟨hs.blk_ex hA h0 h1 hy9 i w hw Φ hΦ, fun ar ε r hL τ hτ => exists_isDiamondElement c hIns.llc hL.1 i w hw τ hτ⟩

end ArtinGalois.Fam
