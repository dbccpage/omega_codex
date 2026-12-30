import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.MinimalRank.WittMatrices
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.TraceSwap
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.LimitMatrix
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.PeriodicPowers
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CharacteristicPolynomial.ConstantRankPowers
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.WittArtinianReduction
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Main

noncomputable section

namespace PadicSections
namespace G
namespace MinimalRankBoundFinite

open KummerReductionSourceData HE DigitBackgroundSet WordOperatorStatements TruncatedWittModel CornerMapPowers StreamAgreement PeriodicCornerMatrix

theorem fin_end {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Finite R]
    [Module.Finite R M] : Finite (Module.End R M) := by
  have := Module.finite_of_finite R (M := M)
  exact Finite.of_injective (fun f : Module.End R M => (f : M → M))
    (fun f g h => LinearMap.ext (congrFun h))

theorem finite_Wq_of_forall_one_le {W : Type} [CommRing W] (p : W)
    (hfl : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W p κ) ∧ IsLocalRing (PowerQuotientRing W p κ)) (κ : ℕ) : Finite (PowerQuotientRing W p κ) := by
  rcases κ with _ | κ
  · have : Subsingleton (PowerQuotientRing W p 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
    exact Finite.of_subsingleton
  · exact (hfl (κ + 1) (by omega)).1

end MinimalRankBoundFinite
end G
end PadicSections

namespace PadicSections
namespace G
namespace MinimalRankBoundFinite

open KummerReductionSourceData HE DigitBackgroundSet WordOperatorStatements TruncatedWittModel CornerMapPowers StreamAgreement PeriodicCornerMatrix

set_option maxHeartbeats 2000000 in
theorem hBMinBd_of (hc : Hzk.R1c) : MinimalRankBound := by
  intro p _ K _ X hX om hom Md h1 W0 Mv hW0 h2 c0 e ep ev exponentialPolynomialValue hMD n b rh hRh c'
  have hWk := Hzk.wittRing_finite_free Hzk.R1_holds X hX om
  obtain ⟨hcW, hflW, hnW, -⟩ := hc p K X hX om hom _ hWk
  obtain ⟨-, hfl0, hn0, -⟩ := hc p K X hX om hom W0 hW0
  obtain ⟨hp0, hp1, -⟩ := WordOperatorStatements.hNorm_holds p
  obtain ⟨Rep, hRep, hRepr⟩ := hRh.2.1
  have hid : ∀ κ, e κ * e κ = e κ := fun κ => (hMD.2.2.1 κ).1
  have hFF1 : ∀ (g : SourceLatticeEndFamily Md) (gv : TargetLatticeEndFamily X Mv), FFm Md Mv Set.univ g gv →
      IdempotentCornerMaps.IsWordEndomorphismFamily Md Set.univ g := by
    intro g gv hF κ₀
    obtain ⟨u, hu, hS, hw⟩ := hF κ₀
    exact ⟨u, hu, hS, fun κ hκ => (hw κ hκ).1⟩
  have heF : IdempotentCornerMaps.IsWordEndomorphismFamily Md Set.univ e := hFF1 _ _ (wordFamily_mono (Set.subset_univ _) hMD.1)
  have hS2 : ∀ (g' : SourceLatticeEndFamily Md) (g'v : TargetLatticeEndFamily X Mv), FFm Md Mv Set.univ g' g'v →
      ∃ R' : Matrix (Fin n) (Fin n) (WittRingOfSource X om), ∀ κ,
        LinearMap.toMatrix (b κ) (b κ) (IdempotentCornerMaps.cornerMap Md κ (e κ) (g' κ) (e κ)) =
          R'.map (Ideal.Quotient.mk _) := fun g' g'v hg' =>
    IdempotentTowerLimitMatrix.s2_holds (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X) Md h1 hflW hcW Set.univ e e g' heF heF
      (hFF1 _ _ hg') hid hid n n b b hRh.1 hRh.1
  have hBound : ∃ C, c' ≤ C ∧ ∀ (g' : SourceLatticeEndFamily Md) (g'v : TargetLatticeEndFamily X Mv), FFm Md Mv Set.univ g' g'v →
      ∀ κ, c' < κ → (∀ j, MuLe Mv ev (fun j κ => ev j κ * g'v j κ * exponentialPolynomialValue j κ) j κ c') →
      ∀ R' : Matrix (Fin n) (Fin n) (WittRingOfSource X om),
        (∀ κ, LinearMap.toMatrix (b κ) (b κ) (IdempotentCornerMaps.cornerMap Md κ (e κ) (g' κ) (e κ)) =
          R'.map (Ideal.Quotient.mk _)) →
        ‖(p : PadicAlgCl p) ^ C‖ ≤ ‖phi X om ((R' * Rep).charpoly.coeff (n - rh))‖ := by
    by_contra hne
    push Not at hne
    have hseq : ∀ N : ℕ, ∃ (g' : SourceLatticeEndFamily Md) (g'v : TargetLatticeEndFamily X Mv), FFm Md Mv Set.univ g' g'v ∧
        (∃ κ, c' < κ ∧ ∀ j, MuLe Mv ev (fun j κ => ev j κ * g'v j κ * exponentialPolynomialValue j κ) j κ c') ∧
        ∃ R' : Matrix (Fin n) (Fin n) (WittRingOfSource X om),
          (∀ κ, LinearMap.toMatrix (b κ) (b κ) (IdempotentCornerMaps.cornerMap Md κ (e κ) (g' κ) (e κ)) =
            R'.map (Ideal.Quotient.mk _)) ∧
          ‖phi X om ((R' * Rep).charpoly.coeff (n - rh))‖ < ‖(p : PadicAlgCl p) ^ (c' + N)‖ := by
      intro N
      obtain ⟨g', g'v, hg', κ, hκ, hm, R', hR', hlt⟩ := hne (c' + N) (by omega)
      exact ⟨g', g'v, hg', ⟨κ, hκ, hm⟩, R', hR', hlt⟩
    choose gs gvs hgs hks Rs hRs hlt using hseq
    have hMf : ∀ κ, Finite (Module.End (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ) (Md.L κ) ×
        (Fin X.J → Module.End (PowerQuotientRing W0 (p : W0) κ) (Mv.L κ))) := by
      intro κ
      have := finite_Wq_of_forall_one_le (p : WittRingOfSource X om) hflW κ
      have := finite_Wq_of_forall_one_le (p : W0) hfl0 κ
      have := (h1.1 κ).2.1
      have := (h2.1 κ).2.1
      have : Finite (Module.End (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ) (Md.L κ)) := fin_end
      have : Finite (Module.End (PowerQuotientRing W0 (p : W0) κ) (Mv.L κ)) := fin_end
      infer_instance
    let ph : ∀ κ, List (LetterTuple X) → Module.End (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ) (Md.L κ) ×
        (Fin X.J → Module.End (PowerQuotientRing W0 (p : W0) κ) (Mv.L κ)) := fun κ u =>
      (CutProductTraceSwap.restrictedWordOperator Md h1 κ u, fun j => CutProductTraceSwap.restrictedWordOperator Mv h2 κ (u.map (KummerReductionSourceData.prj X j)))
    have hph : ∀ κ u v, ph κ (u ++ v) = ph κ v * ph κ u := by
      intro κ u v
      refine Prod.ext (CutProductTraceSwap.restrictedWordOperator_append Md h1 κ u v) (funext fun j => ?_)
      show CutProductTraceSwap.restrictedWordOperator Mv h2 κ ((u ++ v).map (KummerReductionSourceData.prj X j)) = _
      rw [List.map_append, CutProductTraceSwap.restrictedWordOperator_append]; rfl
    obtain ⟨-, -, hcpt, -⟩ := FinitePowFactorialPeriod.idempotent_periodic_powers (LetterTuple X) (fun κ =>
      Module.End (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ) (Md.L κ) ×
        (Fin X.J → Module.End (PowerQuotientRing W0 (p : W0) κ) (Mv.L κ))) ph hph Set.univ
    obtain ⟨φ, hφ, G, hG, hev⟩ := hcpt (fun N κ => (gs N κ, fun j => gvs N j κ)) (fun N κ₀ => by
      obtain ⟨u, hu, hS, hw⟩ := hgs N κ₀
      refine ⟨u, hu, hS, fun κ hκ => Prod.ext ?_ (funext fun j => ?_)⟩
      · exact (CutProductTraceSwap.restrictedWordOperator_eq_of_coe Md h1 κ u _ (hw κ hκ).1).symm
      · exact (CutProductTraceSwap.restrictedWordOperator_eq_of_coe Mv h2 κ _ _ ((hw κ hκ).2 j)).symm)
    have hGF : FFm Md Mv Set.univ (fun κ => (G κ).1) (fun j κ => (G κ).2 j) := by
      intro κ₀
      obtain ⟨u, hu, hS, hw⟩ := hG κ₀
      refine ⟨u, hu, hS, fun κ hκ => ⟨fun x => ?_, fun j x => ?_⟩⟩
      · show (((G κ).1 x : Md.L κ) : Md.A κ) = _
        rw [hw κ hκ]; rfl
      · show (((G κ).2 j x : Mv.L κ) : Mv.A κ) = _
        rw [hw κ hκ]; rfl
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (hev (c' + 1))
    have hmuG : ∀ j, MuLe Mv ev (fun j κ => ev j κ * (G κ).2 j * exponentialPolynomialValue j κ) j (c' + 1) c' := by
      intro j
      obtain ⟨κN, hκN, hmN⟩ := hks (φ N1)
      have hF1 := family_mul₂ (family_mul₂ (wordFamily_mono (Set.subset_univ _) hMD.1) (hgs (φ N1))) hMD.2.1
      obtain ⟨t, ht, hx⟩ := muLe_move Mv h2 hfl0 hn0 ev
        (fun j κ => ev j κ * gvs (φ N1) j κ * exponentialPolynomialValue j κ) j (stream_agree_of_word_family hMD.1 j) (stream_agree_of_word_family hF1 j)
        (fun κ => (hMD.2.2.2.1 j κ).1) (hMD.2.2.2.2.1 j) c' κN (c' + 1) hκN (by omega) (hmN j)
      have hj : gvs (φ N1) j (c' + 1) = (G (c' + 1)).2 j :=
        congrFun (congrArg Prod.snd (hN1 N1 le_rfl)) j
      refine ⟨t, ht, fun x => ?_⟩
      have := hx x
      dsimp only at this ⊢
      rw [← hj]; exact this
    obtain ⟨RG, hRG⟩ := hS2 _ _ hGF
    have hrk := (perG Md Mv h1 h2 hflW hfl0 hn0 hMD b hRh Rep hRep hRepr _ _ hGF RG hRG
      (c' + 1) c' (by omega) hmuG).1
    obtain ⟨q, hq, hq0⟩ := RankAndEquidistribution.e2_holds (PadicAlgCl p) n ((RG * Rep).map (phi X om)) rh hrk
    have hcf : phi X om ((RG * Rep).charpoly.coeff (n - rh)) ≠ 0 := by
      rw [← Polynomial.coeff_map, ← Matrix.charpoly_map, hq, Polynomial.coeff_X_pow_mul',
        if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
      exact hq0
    have hγ : 0 < ‖phi X om ((RG * Rep).charpoly.coeff (n - rh))‖ := norm_pos_iff.2 hcf
    obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one hγ hp1
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 (hev K0)
    have hgK : gs (φ (max N2 K0)) K0 = (G K0).1 := congrArg Prod.fst (hN2 _ (le_max_left _ _))
    have hmat : (Rs (φ (max N2 K0)) * Rep).map (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ K0})) =
        (RG * Rep).map (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ K0})) := by
      rw [Matrix.map_mul, Matrix.map_mul, ← hRs _ K0, ← hRG K0, hgK]
    have hcoef : (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ K0}))
        ((Rs (φ (max N2 K0)) * Rep).charpoly.coeff (n - rh)) =
        (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ K0})) ((RG * Rep).charpoly.coeff (n - rh)) := by
      rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, ← Matrix.charpoly_map, ← Matrix.charpoly_map, hmat]
    have hdvd := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hcoef)
    have hle := (hnW K0 _).2 hdvd
    have hnear : ‖phi X om ((Rs (φ (max N2 K0)) * Rep).charpoly.coeff (n - rh)) -
        phi X om ((RG * Rep).charpoly.coeff (n - rh))‖ <
        ‖phi X om ((RG * Rep).charpoly.coeff (n - rh))‖ := by
      rw [← map_sub]
      refine lt_of_le_of_lt hle ?_
      rw [norm_pow]; exact hK0
    have hnn := nrm_eq hnear
    have hsm := hlt (φ (max N2 K0))
    have hφm : K0 ≤ φ (max N2 K0) := le_trans (le_max_right _ _) (hφ.id_le _)
    have hpw : ‖(p : PadicAlgCl p) ^ (c' + φ (max N2 K0))‖ ≤ ‖(p : PadicAlgCl p)‖ ^ K0 := by
      rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) hp1.le (by omega)
    rw [hnn] at hsm
    linarith
  obtain ⟨C, hCc, hCb⟩ := hBound
  refine ⟨C, hCc, ?_⟩
  intro g g' gv g'v hg' hg hgv κ hκ hmu
  obtain ⟨R', hR'⟩ := hS2 g' g'v hg'
  have hgv' : gv = fun j κ => ev j κ * g'v j κ * exponentialPolynomialValue j κ :=
    funext fun j => funext fun κ => hgv j κ
  subst hgv'
  have hP := perG Md Mv h1 h2 hflW hfl0 hn0 hMD b hRh Rep hRep hRepr g' g'v hg' R' hR' κ c' hκ hmu
  refine ⟨n, (R' * Rep).map (phi X om), fun i j => ?_, hP.1, ?_, fun κ' hκ' m' hm' => ?_⟩
  · have := (hnW 0 ((R' * Rep) i j)).2 (by simp)
    have h0 : ((R' * Rep).map (phi X om)) i j = (((R' * Rep) i j : WittRingOfSource X om) : PadicAlgCl p) := rfl
    rw [h0]; simpa using this
  · rw [Matrix.charpoly_map, Polynomial.coeff_map]
    exact hCb g' g'v hg' κ hκ hmu R' hR'
  · refine ⟨((R' * Rep) ^ m').trace, ?_, ?_⟩
    · rw [hg κ']; exact hP.2 κ' hκ' m' hm'
    · rw [← Matrix.map_pow, ← AddMonoidHom.map_trace (phi X om)]
      have h0 : phi X om ((R' * Rep) ^ m').trace = ((((R' * Rep) ^ m').trace : WittRingOfSource X om) : PadicAlgCl p) := rfl
      rw [h0, sub_self, norm_zero]
      exact norm_nonneg _

end MinimalRankBoundFinite
end G
end PadicSections
