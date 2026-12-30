import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.TorsionPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.EigenvectorStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.OpenImageStatement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Lam

variable {h g R : ℕ} {K : Type*} [Field K]

def openImageJetTransferMap (io : ℂ_[p] →+* K) (ψ : Fin h → MvPowerSeries (Fin g) K) (k : ℕ) :
    (Fin R × multiIndexDegLe h k → ℂ_[p]) →+ (Fin R × multiIndexDegLe g k → K) where
  toFun y jK := ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree jK.2.1),
    io (extendByZeroMultiIndex y jK.1 I) * coeff jK.2.1 (∏ i, ψ i ^ (I i))
  map_zero' := by
    funext jK
    simp [extendByZeroMultiIndex]
  map_add' y y' := by
    funext jK
    simp only [Pi.add_apply, extendByZeroMultiIndex_add, map_add, add_mul, Finset.sum_add_distrib]

theorem openImageJetTransferMap_apply (io : ℂ_[p] →+* K) (ψ : Fin h → MvPowerSeries (Fin g) K) (k : ℕ)
    (y : Fin R × multiIndexDegLe h k → ℂ_[p]) (jK : Fin R × multiIndexDegLe g k) :
    openImageJetTransferMap io ψ k y jK = ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree jK.2.1),
      io (extendByZeroMultiIndex y jK.1 I) * coeff jK.2.1 (∏ i, ψ i ^ (I i)) := rfl

theorem openImageJetTransferMap_smul (io : ℂ_[p] →+* K) (ψ : Fin h → MvPowerSeries (Fin g) K) (k : ℕ) (a : ℂ_[p])
    (y : Fin R × multiIndexDegLe h k → ℂ_[p]) : openImageJetTransferMap io ψ k (a • y) = io a • openImageJetTransferMap io ψ k y := by
  funext jK
  simp only [openImageJetTransferMap_apply, Pi.smul_apply, smul_eq_mul, extendByZeroMultiIndex_smul, map_mul, Finset.mul_sum,
    mul_assoc]

end Lam

variable {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem taylorCoeffAt_C_zero₂ {h : ℕ} (z : Fin h → ℂ_[p]) (a : ℂ_[p]) : taylorCoeffAt z (C a) 0 = a := by
  rw [← monomial_zero_eq_C_apply, taylorCoeffAt_monomial]
  simp

theorem leaf_jet_condition_of_pullback_derivation (hA : torsionJetEigenvectors) (hp3 : 3 ≤ p) {d e : ℕ}
    {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)
    (hHT : isHodgeTateDatum p d e act c up) (R : ℕ) (H0 H1 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ) (c' : ℝ)
    (hGal : hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U) (hSen : isSenOperatorPowerSeries p d e act c up H0 H1 U T0 n1 c')
    (hP : ∀ th u, isLogHodgeTateDecomposition p d e c up th u → openImagePullbackDerivationFacts O Y th) :
    ∃ n2 : ℕ, L.n0 ≤ n2 ∧ ∀ n, n2 ≤ n →
      ∀ χ : AddChar (padicRationalSpace p S.h) Cp, (∀ t ∈ S.T, χ t = 1) →
      ∃ g : Matrix (Fin R) (Fin R) S.PS, IsUnit g ∧ ∃ Q : Finset (Fin R),
        g.map S.E + (T0.map (openImagePadicComplexPullback O Y)).map (fun f => taylorExpansionAtChar S χ (Y.jt n f)) * g =
          g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0) := by
  classical
  obtain ⟨th, u, hLog⟩ := hSen.2.2.2.2.1
  have hPu := hP th u hLog
  refine ⟨L.n0, le_rfl, fun n hn χ hχ => ?_⟩
  obtain ⟨m, hm⟩ := exists_le_rho_of_lt_one (p := p) (Y.rho_mem n).2.1
  have hrad : torsionPointRadius p m ∈ admissibleNormRadii ℂ_[p] p := rho_mem_admissibleNormRadii₂ m
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hrad
  have hT0r : ∀ i j, T0 i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m) := hSen.2.2.1 _ hrad
  obtain ⟨z, N, hz, hzN⟩ := exists_torsion_point_openImageTaylorOfPullback O Y hPu χ hχ hn
  set Φ := openImageTaylorOfPullback O Y χ n with hΦdef
  have hΦ : powerSeriesRingMapHyp (torsionPointRadius p m) O.io z Φ := PhiHyp_of O Y hPu χ hχ hn hm z hz
  have hlev := fun k => hA p hp3 d e act c up hHT R H0 H1 U T0 n1 c' hGal hSen th u hLog N z hzN
    m hΦ.z_le k
  let A : Matrix (Fin R) (Fin R) S.PS := (T0.map (openImagePadicComplexPullback O Y)).map (leafTaylorMap Y χ n)
  let ψ : Fin (d + 1 + e) → S.PS := fun i => Φ (X i) - C (O.io (z i))
  have hTv : ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e),
      (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m)) →
      ∀ j, (T0 *ᵥ v) j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m) := by
    intro v hv j
    show (∑ l, T0 j l * v l) ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m)
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hT0r j l) (hv l)
  have hEv : ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e),
      (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m)) →
      ∀ j, senDerivation₂ p d e c th (v j) + (T0 *ᵥ v) j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m) :=
    fun v hv j => add_mem (hPu.E_mem hr0 hr1 _ (hv j)) (hTv v hv j)
  have hTh : ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e),
      (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m)) →
      eulerPlusMatrixEnd 0 A (fun j => Φ (v j)) =
        fun j => Φ (senDerivation₂ p d e c th (v j) + (T0 *ᵥ v) j) := by
    intro v hv
    funext j
    have hΦE := openImageTaylorOfPullback_E O Y hPu χ hχ hn hm (hv j)
    rw [← hΦdef] at hΦE
    rw [eulerPlusMatrixEnd_apply, hΦ.add _ (hPu.E_mem hr0 hr1 _ (hv j)) _ (hTv v hv j), hΦE]
    congr 1
    show ∑ l, A j l * Φ (v l) = Φ (∑ l, T0 j l * v l)
    rw [leafTaylorMap_sum hΦ _ _ (fun l _ => Subring.mul_mem _ (hT0r j l) (hv l))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hΦ.mul _ (hT0r j l) _ (hv l)]
    rfl
  have htr : ∀ (k : ℕ) (v : Fin R → padicComplexPowerSeries p (d + 1 + e)),
      (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m)) →
      truncCoeffLinearMap k (fun j => Φ (v j)) = openImageJetTransferMap O.io ψ k (jetCoeffsAt z k v) := by
    intro k v hv
    funext jK
    rw [truncCoeffLinearMap_apply, coeff_map_eq_sum_taylorCoeffAt hΦ (hv jK.1) jK.2.1, openImageJetTransferMap_apply]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hIk : I ∈ multiIndicesDegreeLe (d + 1 + e) k :=
      mem_multiIndicesDegreeLe_iff.2 ((mem_multiIndicesDegreeLe_iff.1 hI).trans (mem_multiIndicesDegreeLe_iff.1 jK.2.2))
    have hext : extendByZeroMultiIndex (jetCoeffsAt z k v) jK.1 I = taylorCoeffAt z (v jK.1) I := by
      unfold extendByZeroMultiIndex
      rw [dif_pos hIk]
      rfl
    rw [hext]
  have hlevL : ∀ k, ∃ (κ : Type) (_ : Fintype κ)
      (ev : κ → (Fin R × multiIndexDegLe (d + 1 + e) k → ℂ_[p])) (wt : κ → ℕ),
      LinearIndependent ℂ_[p] ev ∧ (k = 0 → ∀ t, wt t ≤ 1) ∧
      (∀ t, eulerOperatorTrunc 0 A k (openImageJetTransferMap O.io ψ k (ev t)) =
        (wt t : Cp) • openImageJetTransferMap O.io ψ k (ev t)) ∧
      ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e),
        (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m)) →
        ∃ a : κ → ℂ_[p], jetCoeffsAt z k v = ∑ t, a t • ev t := by
    intro k
    obtain ⟨κ, instκ, ev, wt, hli, hw1, heig, hvt, hThA, hsp⟩ := hlev k
    refine ⟨κ, instκ, ev, wt, hli, hw1, fun t => ?_, hsp⟩
    obtain ⟨v, hv, hvev⟩ := hvt t
    rw [← hvev, ← htr k v hv, ← truncCoeffLinearMap_Th, hTh v hv, htr k _ (hEv v hv), hThA v hv, hvev,
      heig t, openImageJetTransferMap_smul, map_natCast, htr k v hv, hvev]
  let V : Submodule Cp (Fin R → S.PS) := Submodule.span Cp (Set.range
    fun v : {v : Fin R → padicComplexPowerSeries p (d + 1 + e) //
      ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m)} => fun j => Φ (v.1 j))
  have hV : ∀ x ∈ V, eulerPlusMatrixEnd 0 A x ∈ V := by
    have hle : V ≤ V.comap (eulerPlusMatrixEnd 0 A) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      show eulerPlusMatrixEnd 0 A (fun j => Φ (v j)) ∈ V
      rw [hTh v hv]
      exact Submodule.subset_span ⟨⟨_, hEv v hv⟩, rfl⟩
    exact fun x hx => hle hx
  have hN : ∀ k, ∃ N' : ℕ, ∀ x ∈ V, Polynomial.aeval (eulerPlusMatrixEnd 0 A)
      (∏ w ∈ Finset.range (N' + 1), (Polynomial.X - Polynomial.C (w : Cp))) x ∈
        vanishingToDegree Cp S.g R k := by
    intro k
    obtain ⟨κ, instκ, ev, wt, -, -, heig, hsp⟩ := hlevL k
    refine ⟨∑ t, wt t, ?_⟩
    have hle : V ≤ (vanishingToDegree Cp S.g R k).comap (Polynomial.aeval (eulerPlusMatrixEnd 0 A)
        (∏ w ∈ Finset.range ((∑ t, wt t) + 1), (Polynomial.X - Polynomial.C (w : Cp)))) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      show Polynomial.aeval (eulerPlusMatrixEnd 0 A) _ (fun j => Φ (v j)) ∈ vanishingToDegree Cp S.g R k
      rw [mem_vanishingToDegree_iff_truncCoeffLinearMap_eq_zero, map_aeval_end_apply_of_semiconj (truncCoeffLinearMap k) (eulerPlusMatrixEnd 0 A) (eulerOperatorTrunc 0 A k)
        (truncCoeffLinearMap_Th 0 A k)]
      obtain ⟨a, ha⟩ := hsp v hv
      rw [htr k v hv, ha, map_sum, map_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [openImageJetTransferMap_smul, map_smul, aeval_end_apply_eq_eval_smul_of_eigenvector _ (heig t), Polynomial.eval_prod]
      have h0 : ∏ w ∈ Finset.range ((∑ t, wt t) + 1),
          Polynomial.eval (wt t : Cp) (Polynomial.X - Polynomial.C (w : Cp)) = 0 := by
        refine Finset.prod_eq_zero (i := wt t) (Finset.mem_range.2 (Nat.lt_succ_of_le
          (Finset.single_le_sum (f := wt) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)))) ?_
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      rw [h0, zero_smul, smul_zero]
    exact fun x hx => hle hx
  obtain ⟨κ0, inst0, ev0, wt0, hli0, hw10, heig0, hsp0⟩ := hlevL 0
  have hz0m : (0 : Fin (d + 1 + e) →₀ ℕ) ∈ multiIndicesDegreeLe (d + 1 + e) 0 :=
    mem_multiIndicesDegreeLe_iff.2 (by simp [multiIndexTotalDegree])
  set z0 : multiIndexDegLe (d + 1 + e) 0 := ⟨0, hz0m⟩ with hz0
  have hIx0 : ∀ K : multiIndexDegLe (d + 1 + e) 0, K = z0 := by
    intro K
    apply Subtype.ext
    exact multiIndexTotalDegree_eq_zero_imp_eq_zero (Nat.le_zero.1 (mem_multiIndicesDegreeLe_iff.1 K.2))
  have hzg0m : (0 : Fin S.g →₀ ℕ) ∈ multiIndicesDegreeLe S.g 0 := mem_multiIndicesDegreeLe_iff.2 (by simp [multiIndexTotalDegree])
  set zg0 : multiIndexDegLe S.g 0 := ⟨0, hzg0m⟩ with hzg0
  set evz : (Fin R × multiIndexDegLe (d + 1 + e) 0 → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → ℂ_[p]) :=
    { toFun := fun y r => y (r, z0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } with hevz
  have hevz_inj : LinearMap.ker evz = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro y y' hyy
    funext rK
    obtain ⟨r0, K⟩ := rK
    rw [hIx0 K]
    exact congrFun hyy r0
  set col : κ0 → Fin R → ℂ_[p] := fun t => evz (ev0 t) with hcol
  have hlicol : LinearIndependent ℂ_[p] col := hli0.map' evz hevz_inj
  have hspcol : ⊤ ≤ Submodule.span ℂ_[p] (Set.range col) := by
    intro cc _
    obtain ⟨dd, hd⟩ := hsp0 (fun r => C (cc r)) (fun r => C_mem_tateAlgebraEqualRadius₅ _ (cc r))
    have h1 := congrArg evz hd
    rw [map_sum] at h1
    have h2 : evz (jetCoeffsAt z 0 (fun j => C (cc j))) = cc := by
      funext r
      show taylorCoeffAt z (C (cc r)) (0 : Fin (d + 1 + e) →₀ ℕ) = cc r
      exact taylorCoeffAt_C_zero₂ z (cc r)
    rw [h2] at h1
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨dd, ?_⟩
    rw [h1]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul]
  set bas := Module.Basis.mk hlicol hspcol with hbas
  set eqv : κ0 ≃ Fin R := bas.indexEquiv (Pi.basisFun ℂ_[p] (Fin R)) with heqv
  set g0 : Matrix (Fin R) (Fin R) ℂ_[p] := Matrix.of fun r s => col (eqv.symm s) r with hg0
  set ks : Fin R → ℕ := fun s => wt0 (eqv.symm s) with hks
  have hg0u : IsUnit g0 := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    have : g0.col = col ∘ eqv.symm := by
      funext s r
      rfl
    rw [this]
    exact hlicol.comp _ eqv.symm.injective
  set g0' : Matrix (Fin R) (Fin R) Cp := g0.map O.io with hg0'
  have hg0u' : IsUnit g0' := by
    rw [Matrix.isUnit_iff_isUnit_det] at hg0u ⊢
    have e1 : g0'.det = O.io g0.det := by
      rw [RingHom.map_det]
      rfl
    rw [e1]
    exact hg0u.map O.io
  have hΛ0 : ∀ (y : Fin R × multiIndexDegLe (d + 1 + e) 0 → ℂ_[p]) (l : Fin R),
      openImageJetTransferMap O.io ψ 0 y (l, zg0) = O.io (y (l, z0)) := by
    intro y l
    rw [openImageJetTransferMap_apply]
    have hb : multiIndicesDegreeLe (d + 1 + e) (multiIndexTotalDegree (l, zg0).2.1) = {0} := by
      ext I
      rw [Finset.mem_singleton, mem_multiIndicesDegreeLe_iff]
      show multiIndexTotalDegree I ≤ multiIndexTotalDegree (0 : Fin S.g →₀ ℕ) ↔ I = 0
      constructor
      · intro hI
        exact multiIndexTotalDegree_eq_zero_imp_eq_zero (Nat.le_zero.1 (hI.trans (by simp [multiIndexTotalDegree])))
      · rintro rfl
        simp [multiIndexTotalDegree]
    rw [hb, Finset.sum_singleton]
    have hext : extendByZeroMultiIndex y l 0 = y (l, z0) := by
      unfold extendByZeroMultiIndex
      rw [dif_pos hz0m]
    rw [hext, show ((zg0 : multiIndexDegLe S.g 0) : Fin S.g →₀ ℕ) = 0 from rfl,
      coeff_zero_eq_constantCoeff_apply]
    simp
  have hA0 : A.map constantCoeff * g0' = g0' * Matrix.diagonal (fun i => (ks i : Cp)) := by
    ext r s
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have h := congrFun (heig0 (eqv.symm s)) (r, zg0)
    simp only [eulerOperatorTrunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul] at h
    rw [hzg0] at h
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_mul, zero_add,
      Finsupp.antidiagonal_zero, Finset.sum_singleton] at h
    have hext : ∀ l, jetExtendByZero (openImageJetTransferMap O.io ψ 0 (ev0 (eqv.symm s))) l (0 : Fin S.g →₀ ℕ) =
        O.io (ev0 (eqv.symm s) (l, z0)) := by
      intro l
      unfold jetExtendByZero
      rw [dif_pos hzg0m]
      exact hΛ0 _ l
    simp only [hext] at h
    have e1 : g0' r s * (ks s : Cp) = (wt0 (eqv.symm s) : Cp) * O.io (ev0 (eqv.symm s) (r, z0)) := by
      rw [mul_comm]
      rfl
    rw [e1, ← hΛ0, ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.map_apply, coeff_zero_eq_constantCoeff_apply]
    rfl
  have hcolV : ∀ s, (fun r => C (g0' r s)) ∈ V := fun s =>
    Submodule.subset_span ⟨⟨fun r => C (g0 r s), fun r => C_mem_tateAlgebraEqualRadius₅ _ _⟩,
      funext fun r => hΦ.map_C _⟩
  obtain ⟨Gm, hGu, hGeq⟩ := exists_isUnit_matrix_lift_eigenbasis (K := Cp) (0 : Fin S.g) A V hV hN g0' ks hg0u' hA0 hcolV
  refine ⟨Gm, hGu, Finset.univ.filter (fun s => ks s = 1), ?_⟩
  have hE : Gm.map S.E = Gm.map (fun f => X 0 * pderiv (R := Cp) 0 f) := rfl
  have hAeq : (T0.map (openImagePadicComplexPullback O Y)).map (fun f => taylorExpansionAtChar S χ (Y.jt n f)) = A := rfl
  have hdiag : Matrix.diagonal (fun i => ((ks i : ℕ) : S.PS)) =
      Matrix.diagonal (fun i => if i ∈ Finset.univ.filter (fun s => ks s = 1) then 1 else 0) := by
    congr 1
    funext s
    have h1 : ks s ≤ 1 := hw10 rfl (eqv.symm s)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h0 | h1'
    · rw [h0, Nat.cast_zero, if_neg]
      simp [h0]
    · rw [h1', Nat.cast_one, if_pos]
      simp [h1']
  rw [hE, hAeq, ← hdiag]
  exact hGeq

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
