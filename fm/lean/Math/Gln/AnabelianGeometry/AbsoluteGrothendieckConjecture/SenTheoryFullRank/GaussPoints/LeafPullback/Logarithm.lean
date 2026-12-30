import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.LogarithmicDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.OpenImageStatement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}

def openImageBasisLinearForm (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e)) : S.PS :=
  ∑ m, C (S.lin (Pi.single (Fin.cast O.hh.symm i) 1) m) * leafCoordinates Y m

theorem eq_single_iff_forall_ne_eq_zero {h : ℕ} (i : Fin h) (n : Fin h →₀ ℕ) :
    n = Finsupp.single i (n i) ↔ ∀ j, j ≠ i → n j = 0 := by
  constructor
  · intro hn j hj
    rw [hn, Finsupp.single_apply, if_neg (Ne.symm hj)]
  · intro hn
    ext j
    rw [Finsupp.single_apply]
    split_ifs with hj
    · rw [hj]
    · exact hn j (Ne.symm hj)

theorem coeff_map_log_one_add_X (O : liesOverOpenImage d e act c up S) (i : Fin (d + 1 + e))
    (n : Fin (d + 1 + e) →₀ ℕ) :
    coeff n (MvPowerSeries.map O.io (logOneAddX₂ p i)) =
      if n = Finsupp.single i (n i) ∧ 0 < n i then (-1 : Cp) ^ (n i + 1) / (n i : Cp) else 0 := by
  rw [MvPowerSeries.coeff_map]
  change O.io (logOneAddX₂ p i n) = _
  unfold logOneAddX₂
  split_ifs <;> simp [map_div₀, map_pow, map_neg, map_one, map_natCast]

theorem openImage_pderiv_log_one_add_X_of_ne (O : liesOverOpenImage d e act c up S) {i m : Fin (d + 1 + e)} (hm : m ≠ i) :
    pderiv (R := Cp) m (MvPowerSeries.map O.io (logOneAddX₂ p i)) = 0 := by
  ext n
  rw [coeff_pderiv, coeff_map_log_one_add_X, map_zero]
  rw [if_neg, zero_mul]
  rintro ⟨h1, -⟩
  have := (eq_single_iff_forall_ne_eq_zero i _).1 h1 m hm
  simp [Finsupp.add_apply] at this

theorem coeff_pderiv_map_log_one_add_X (O : liesOverOpenImage d e act c up S) (i : Fin (d + 1 + e))
    (n : Fin (d + 1 + e) →₀ ℕ) :
    coeff n (pderiv (R := Cp) i (MvPowerSeries.map O.io (logOneAddX₂ p i))) =
      if n = Finsupp.single i (n i) then (-1 : Cp) ^ (n i) else 0 := by
  rw [coeff_pderiv, coeff_map_log_one_add_X]
  have hiff : ((n + Finsupp.single i 1 : Fin (d + 1 + e) →₀ ℕ) =
      Finsupp.single i ((n + Finsupp.single i 1 : Fin (d + 1 + e) →₀ ℕ) i) ∧
      0 < (n + Finsupp.single i 1 : Fin (d + 1 + e) →₀ ℕ) i) ↔ n = Finsupp.single i (n i) := by
    rw [eq_single_iff_forall_ne_eq_zero, eq_single_iff_forall_ne_eq_zero]
    constructor
    · rintro ⟨h, -⟩ j hj
      have := h j hj
      simpa [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hj] using this
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · simp [Finsupp.add_apply, Ne.symm hj, h j hj]
      · simp [Finsupp.add_apply]
  by_cases hn : n = Finsupp.single i (n i)
  · rw [if_pos (hiff.2 hn), if_pos hn]
    have hni : (n + Finsupp.single i 1 : Fin (d + 1 + e) →₀ ℕ) i = n i + 1 := by
      simp [Finsupp.add_apply]
    rw [hni]
    have h0 : ((n i : Cp) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n i)
    push_cast
    field_simp
    ring
  · rw [if_neg (fun h => hn (hiff.1 h)), if_neg hn, zero_mul]

theorem openImage_one_add_X_mul_pderiv_log (O : liesOverOpenImage d e act c up S) (i : Fin (d + 1 + e)) :
    (1 + X i) * pderiv (R := Cp) i (MvPowerSeries.map O.io (logOneAddX₂ p i)) = 1 := by
  classical
  ext n
  rw [add_mul, one_mul, map_add, X_def, coeff_monomial_mul, coeff_pderiv_map_log_one_add_X, coeff_one]
  by_cases hn : n = Finsupp.single i (n i)
  · rw [if_pos hn]
    by_cases hk : n i = 0
    · have hn0 : n = 0 := by rw [hn, hk, Finsupp.single_zero]
      have hle : ¬ Finsupp.single i 1 ≤ n := by
        rw [hn0]; intro h; have := h i; simp at this
      rw [if_neg hle, if_pos hn0, hk, pow_zero, add_zero]
    · have hle : Finsupp.single i 1 ≤ n := by
        rw [Finsupp.single_le_iff]; omega
      have hn0 : n ≠ 0 := by intro h; apply hk; rw [h]; rfl
      rw [if_pos hle, if_neg hn0, coeff_pderiv_map_log_one_add_X]
      have hm : n - Finsupp.single i 1 =
          Finsupp.single i ((n - Finsupp.single i 1 : Fin (d + 1 + e) →₀ ℕ) i) := by
        rw [eq_single_iff_forall_ne_eq_zero]
        intro j hj
        have := (eq_single_iff_forall_ne_eq_zero i n).1 hn j hj
        simp [Finsupp.tsub_apply, this]
      rw [if_pos hm]
      have hmi : (n - Finsupp.single i 1 : Fin (d + 1 + e) →₀ ℕ) i = n i - 1 := by
        simp [Finsupp.tsub_apply]
      rw [hmi, one_mul]
      obtain ⟨k, hk'⟩ : ∃ k, n i = k + 1 := ⟨n i - 1, by omega⟩
      rw [hk', Nat.add_sub_cancel, pow_succ]
      ring
  · rw [if_neg hn]
    have hn0 : n ≠ 0 := by
      intro h; apply hn; rw [h]; simp
    rw [if_neg hn0, zero_add]
    by_cases hle : Finsupp.single i 1 ≤ n
    · rw [if_pos hle, coeff_pderiv_map_log_one_add_X]
      by_cases hm : n - Finsupp.single i 1 =
          Finsupp.single i ((n - Finsupp.single i 1 : Fin (d + 1 + e) →₀ ℕ) i)
      · exfalso
        apply hn
        rw [eq_single_iff_forall_ne_eq_zero]
        intro j hj
        have h1 := (eq_single_iff_forall_ne_eq_zero i _).1 hm j hj
        have h2 : n j = (n - Finsupp.single i 1 : Fin (d + 1 + e) →₀ ℕ) j +
            (Finsupp.single i 1 : Fin (d + 1 + e) →₀ ℕ) j := by
          rw [Finsupp.tsub_apply]; have := hle j; omega
        rw [h2, h1]; simp [Ne.symm hj]
      · rw [if_neg hm, mul_zero]
    · rw [if_neg hle]

theorem single_cast_mem_lat_zero (O : liesOverOpenImage d e act c up S) (i : Fin (d + 1 + e)) :
    (Pi.single (Fin.cast O.hh.symm i) 1 : padicRationalSpace p S.h) ∈ S.lat 0 := by
  intro k
  rcases eq_or_ne k (Fin.cast O.hh.symm i) with rfl | hk
  · simp
  · simp [hk]

theorem constantCoeff_leafCoordinates₂ (Y : leafFunctionData S L) (m : Fin S.g) :
    constantCoeff (leafCoordinates Y m) = 0 := by
  refine Fin.cases ?_ (fun l => ?_) m
  · simp [leafCoordinates, Y.leafCoord_constantCoeff]
  · simp [leafCoordinates, Y.transverseCoord_constantCoeff]

theorem openImagePadicComplexPullback_log (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e)) :
    openImagePadicComplexPullback O Y (logOneAddX₂ p i) = openImageBasisLinearForm O Y i := by
  rw [openImagePadicComplexPullback_eq_subst]
  have hz := hasSubst_openImageBasisSubOne O Y
  set F := MvPowerSeries.map O.io (logOneAddX₂ p i) with hF
  set a : padicRationalSpace p S.h := Pi.single (Fin.cast O.hh.symm i) 1 with ha_def
  have ha : a ∈ S.lat 0 := single_cast_mem_lat_zero O i
  have hzi : openImageBasisSubOne O Y i = Y.ua a - 1 := rfl
  have hs0 : subst (openImageBasisSubOne O Y) (0 : MvPowerSeries (Fin (d + 1 + e)) Cp) = 0 := by
    rw [← coe_substAlgHom hz, map_zero]
  have hs1 : subst (openImageBasisSubOne O Y) (1 : MvPowerSeries (Fin (d + 1 + e)) Cp) = 1 := by
    rw [← coe_substAlgHom hz, map_one]
  have hunit : subst (openImageBasisSubOne O Y) (pderiv (R := Cp) i F) * Y.ua a = 1 := by
    have h1 : subst (openImageBasisSubOne O Y) ((1 : MvPowerSeries (Fin (d + 1 + e)) Cp) + X i) = Y.ua a := by
      rw [subst_add hz, hs1, subst_X hz, hzi]; ring
    rw [← h1, ← subst_mul hz, mul_comm, openImage_one_add_X_mul_pderiv_log, hs1]
  have hLf : openImageBasisLinearForm O Y i = ∑ m, C (S.lin a m) * leafCoordinates Y m := rfl
  rw [← sub_eq_zero]
  apply eq_zero_of_pderiv
  · rw [map_sub, constantCoeff_subst_eq_zero hz (openImageBasisSubOne_const O Y), hLf, map_sum, zero_sub,
      neg_eq_zero]
    · refine Finset.sum_eq_zero fun m _ => ?_
      rw [map_mul, constantCoeff_leafCoordinates₂, mul_zero]
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map_log_one_add_X]
      simp
  · intro k
    rw [map_sub, pderiv_subst_mvPowerSeries_chain_rule hz, Finset.sum_eq_single i
      (fun m _ hm => by rw [openImage_pderiv_log_one_add_X_of_ne O hm, hs0, zero_mul]) (by simp),
      hzi, map_sub, pderiv_one, sub_zero, pderiv_ua_of_mem_lat Y ha k, ← hLf]
    calc subst (openImageBasisSubOne O Y) (pderiv (R := Cp) i F) * (pderiv (R := Cp) k (openImageBasisLinearForm O Y i) * Y.ua a) -
          pderiv (R := Cp) k (openImageBasisLinearForm O Y i)
        = (subst (openImageBasisSubOne O Y) (pderiv (R := Cp) i F) * Y.ua a) * pderiv (R := Cp) k (openImageBasisLinearForm O Y i) -
          pderiv (R := Cp) k (openImageBasisLinearForm O Y i) := by ring
      _ = 0 := by rw [hunit, one_mul, sub_self]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
