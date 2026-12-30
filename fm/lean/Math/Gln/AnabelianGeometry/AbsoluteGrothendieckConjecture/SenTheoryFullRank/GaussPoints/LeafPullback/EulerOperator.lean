import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.Logarithm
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

theorem continuous_addHom_eq_zero_of_basis {n : ℕ} (F : padicRationalSpace p n →+ ℂ_[p]) (hF : Continuous F)
    (h1 : ∀ i, F (Pi.single i 1) = 0) (a : padicRationalSpace p n) : F a = 0 := by
  have hsum : a = ∑ i, Pi.single i (a i) := (Finset.univ_sum_single a).symm
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  set Gh : ℚ_[p] →+ ℂ_[p] := F.comp (AddMonoidHom.single (fun _ : Fin n => ℚ_[p]) i) with hGh
  have hGc : Continuous Gh := by
    refine hF.comp (continuous_pi fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp only [AddMonoidHom.single_apply, Pi.single_eq_same]
      exact continuous_id
    · simp only [AddMonoidHom.single_apply, Pi.single_apply, hj, if_false]
      exact continuous_const
  have hG1 : Gh 1 = 0 := by simp [hGh, h1 i]
  have hQ : ∀ q : ℚ, Gh (q : ℚ_[p]) = 0 := by
    intro q
    have := map_ratCast_smul Gh ℚ_[p] ℂ_[p] q (1 : ℚ_[p])
    rw [smul_eq_mul, mul_one] at this
    rw [this, hG1, smul_zero]
  have hfun : (Gh : ℚ_[p] → ℂ_[p]) = fun _ => 0 :=
    (Padic.denseRange_ratCast p).equalizer hGc continuous_const (funext hQ)
  have := congrFun hfun (a i)
  simpa [hGh] using this

theorem openImage_lieCoordMatrix_injective (hHT : isHodgeTateDatum p d e act c up) (O : liesOverOpenImage d e act c up S)
    (x : Fin (d + 1) → Cp) (y : Fin e → Cp)
    (hxy : ∀ i, ∑ j, O.io (c j (Pi.single i 1)) * x j + ∑ l, O.io (up l (Pi.single i 1)) * y l = 0) :
    x = 0 ∧ y = 0 := by
  classical
  obtain ⟨-, -, hcc, hcu, -, -, -, hind⟩ := hHT
  set col : Fin (d + 1) ⊕ Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]) := Sum.elim c up with hcol
  set N : Matrix (Fin (d + 1) ⊕ Fin e) (Fin (d + 1) ⊕ Fin e) ℂ_[p] :=
    fun s t => col t (Pi.single (finSumFinEquiv s) 1) with hN
  have hdet : N.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    set F : padicRationalSpace p (d + 1 + e) →+ ℂ_[p] :=
      ∑ j, (AddMonoidHom.mulLeft (v (Sum.inl j))).comp (c j) +
        ∑ l, (AddMonoidHom.mulLeft (v (Sum.inr l))).comp (up l) with hF
    have hFa : ∀ a, F a = ∑ j, v (Sum.inl j) * c j a + ∑ l, v (Sum.inr l) * up l a := by
      intro a
      simp [hF, AddMonoidHom.finsetSum_apply]
    have hFc : Continuous F := by
      have : (F : padicRationalSpace p (d + 1 + e) → ℂ_[p]) =
          fun a => ∑ j, v (Sum.inl j) * c j a + ∑ l, v (Sum.inr l) * up l a := funext hFa
      rw [this]
      exact (continuous_finsetSum _ fun j _ => continuous_const.mul (hcc j)).add
        (continuous_finsetSum _ fun l _ => continuous_const.mul (hcu l))
    have hF1 : ∀ i, F (Pi.single i 1) = 0 := by
      intro i
      have := congrFun hv (finSumFinEquiv.symm i)
      simp only [Matrix.mulVec, dotProduct, hN, Equiv.apply_symm_apply, Pi.zero_apply,
        Fintype.sum_sum_type, hcol, Sum.elim_inl, Sum.elim_inr] at this
      rw [hFa]
      rw [← this]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hall := continuous_addHom_eq_zero_of_basis F hFc hF1
    obtain ⟨h1, h2⟩ := hind (fun j => v (Sum.inl j)) (fun l => v (Sum.inr l)) (fun a => by
      rw [← hFa]; exact hall a)
    apply hv0
    funext s
    rcases s with j | l
    · exact congrFun h1 j
    · exact congrFun h2 l
  have hdet' : (O.io.mapMatrix N).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun h => hdet (O.io.injective (by rw [h, map_zero]))
  have hw : Matrix.mulVec (O.io.mapMatrix N) (Sum.elim x y) = 0 := by
    funext s
    have := hxy (finSumFinEquiv s)
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, hN,
      Fintype.sum_sum_type, hcol, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    exact this
  by_contra hne
  apply hdet'
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨Sum.elim x y, ?_, hw⟩
  intro h0
  apply hne
  refine ⟨funext fun j => ?_, funext fun l => ?_⟩
  · exact congrFun h0 (Sum.inl j)
  · exact congrFun h0 (Sum.inr l)

theorem pi_single_comp_cast (O : liesOverOpenImage d e act c up S) (i : Fin (d + 1 + e)) :
    (Pi.single i (1 : ℚ_[p]) : padicRationalSpace p (d + 1 + e)) ∘ Fin.cast O.hh =
      (Pi.single (Fin.cast O.hh.symm i) 1 : padicRationalSpace p S.h) := by
  funext k
  simp only [Function.comp_apply, Pi.single_apply]
  exact if_congr (by simp [Fin.ext_iff]) rfl rfl

theorem openImage_be_single_eq_sum_mul_ta (O : liesOverOpenImage d e act c up S) (i : Fin (d + 1 + e)) :
    S.be (Pi.single (Fin.cast O.hh.symm i) 1) =
      ∑ j, O.io (c j (Pi.single i 1)) * S.ta (Fin.cast (congrArg (· + 1) O.hd).symm j) := by
  unfold W4Base.be
  rw [← (finCongr (congrArg (· + 1) O.hd).symm).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finCongr_apply, ← pi_single_comp_cast O i, O.c_eq]

theorem up_cast_single_eq_io (O : liesOverOpenImage d e act c up S) (i : Fin (d + 1 + e)) (l : Fin e) :
    S.up (Fin.cast O.he.symm l) (Pi.single (Fin.cast O.hh.symm i) 1) = O.io (up l (Pi.single i 1)) := by
  rw [← pi_single_comp_cast O i, O.up_eq]

theorem openImage_linearForm_single_eq_sum_sF_add_sum_uF (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e)) :
    openImageBasisLinearForm O Y i = ∑ j, C (O.io (c j (Pi.single i 1))) *
        (C (S.ta (Fin.cast (congrArg (· + 1) O.hd).symm j)) * Y.sF) +
      ∑ l, C (O.io (up l (Pi.single i 1))) * Y.uF (Fin.cast O.he.symm l) := by
  unfold openImageBasisLinearForm
  rw [Fin.sum_univ_succ]
  simp only [W4Base.lin, leafCoordinates, Fin.cons_zero, Fin.cons_succ]
  congr 1
  · rw [openImage_be_single_eq_sum_mul_ta, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_assoc]
  · rw [← (finCongr O.he.symm).sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [finCongr_apply, up_cast_single_eq_io]

theorem openImagePadicComplexPullback_lieCoords_aux (hHT : isHodgeTateDatum p d e act c up) (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)
    {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hLog : isLogHodgeTateDecomposition p d e c up th u) :
    (∀ j, openImagePadicComplexPullback O Y (th j) = C (S.ta (Fin.cast (congrArg (· + 1) O.hd).symm j)) * Y.sF) ∧
      ∀ l, openImagePadicComplexPullback O Y (u l) = Y.uF (Fin.cast O.he.symm l) := by
  set D : Fin (d + 1) → S.PS := fun j =>
    openImagePadicComplexPullback O Y (th j) - C (S.ta (Fin.cast (congrArg (· + 1) O.hd).symm j)) * Y.sF with hD
  set D' : Fin e → S.PS := fun l => openImagePadicComplexPullback O Y (u l) - Y.uF (Fin.cast O.he.symm l) with hD'
  have hrel : ∀ i, ∑ j, C (O.io (c j (Pi.single i 1))) * D j +
      ∑ l, C (O.io (up l (Pi.single i 1))) * D' l = 0 := by
    intro i
    have h1 := openImagePadicComplexPullback_log O Y i
    rw [hLog i, openImage_linearForm_single_eq_sum_sF_add_sum_uF, ← openImagePullbackRingHom_apply] at h1
    simp only [map_add, map_sum, map_mul, openImagePullbackRingHom_apply, openImagePadicComplexPullback_C] at h1
    simp only [hD, hD', mul_sub, Finset.sum_sub_distrib]
    rw [sub_add_sub_comm, h1, sub_self]
  have hco : ∀ I, (fun j => coeff I (D j)) = 0 ∧ (fun l => coeff I (D' l)) = 0 := by
    intro I
    refine openImage_lieCoordMatrix_injective hHT O _ _ fun i => ?_
    have := congrArg (coeff I) (hrel i)
    simpa only [map_add, map_sum, coeff_C_mul, map_zero] using this
  refine ⟨fun j => ?_, fun l => ?_⟩
  · have : D j = 0 := by
      ext I
      simpa using congrFun (hco I).1 j
    exact sub_eq_zero.1 this
  · have : D' l = 0 := by
      ext I
      simpa using congrFun (hco I).2 l
    exact sub_eq_zero.1 this

theorem mvPowerSeries_map_pderiv {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K') {h : ℕ}
    (i : Fin h) (f : MvPowerSeries (Fin h) K) :
    MvPowerSeries.map φ (pderiv (R := K) i f) = pderiv (R := K') i (MvPowerSeries.map φ f) := by
  ext n
  rw [coeff_map, coeff_pderiv, coeff_pderiv, coeff_map, map_mul, map_add, map_natCast, map_one]

theorem derivation_sum_apply_eq_sum {g : ℕ} {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (D : ι → Derivation R (MvPowerSeries (Fin g) R) (MvPowerSeries (Fin g) R)) (f : MvPowerSeries (Fin g) R) :
    (∑ i ∈ s, D i) f = ∑ i ∈ s, D i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem vectorFieldDerivation_eq_sum_pderiv {g : ℕ} (gc : Fin g → MvPowerSeries (Fin g) Cp) (f : MvPowerSeries (Fin g) Cp) :
    vectorFieldDerivation gc f = ∑ k, gc k * pderiv (R := Cp) k f := by
  unfold vectorFieldDerivation
  rw [derivation_sum_apply_eq_sum]
  rfl

theorem ds_subst_openImageBasisSubOne (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (F : MvPowerSeries (Fin (d + 1 + e)) Cp) :
    Y.ds (subst (openImageBasisSubOne O Y) F) =
      ∑ i, subst (openImageBasisSubOne O Y) (pderiv (R := Cp) i F) * Y.ds (openImageBasisSubOne O Y i) := by
  simp only [Y.derivationEq, vectorFieldDerivation_eq_sum_pderiv, pderiv_subst_mvPowerSeries_chain_rule (hasSubst_openImageBasisSubOne O Y), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem ds_openImageBasisSubOne (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e)) :
    Y.ds (openImageBasisSubOne O Y i) = C (S.be (Pi.single (Fin.cast O.hh.symm i) 1)) *
      Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) := by
  have hmem : (Pi.single (Fin.cast O.hh.symm i) 1 : padicRationalSpace p S.h) ∈ S.lat 0 := by
    intro k
    by_cases hk : k = Fin.cast O.hh.symm i
    · subst hk; simp
    · simp [Pi.single_apply, hk]
  unfold openImageBasisSubOne
  rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Y.leafDeriv_unit _ hmem]

theorem openImagePadicComplexPullback_eulerOperator_aux (hHT : isHodgeTateDatum p d e act c up) (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)
    {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hLog : isLogHodgeTateDecomposition p d e c up th u) (f : padicComplexPowerSeries p (d + 1 + e)) :
    openImagePadicComplexPullback O Y (senDerivation₂ p d e c th f) = Y.sF * Y.ds (openImagePadicComplexPullback O Y f) := by
  have hth := (openImagePadicComplexPullback_lieCoords_aux hHT O Y hLog).1
  have hpd : ∀ i, openImagePadicComplexPullback O Y (pderiv (R := ℂ_[p]) i f) = subst (openImageBasisSubOne O Y) (pderiv (R := Cp) i (MvPowerSeries.map O.io f)) := by
    intro i
    rw [openImagePadicComplexPullback_eq_subst, mvPowerSeries_map_pderiv]
  have hcomb : ∀ i, openImagePadicComplexPullback O Y (∑ j, C (c j (Pi.single i 1)) * th j) =
      C (S.be (Pi.single (Fin.cast O.hh.symm i) 1)) * Y.sF := by
    intro i
    rw [← openImagePullbackRingHom_apply, map_sum]
    simp only [map_mul, openImagePullbackRingHom_apply, openImagePadicComplexPullback_C, hth]
    rw [openImage_be_single_eq_sum_mul_ta, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_assoc]
  unfold senDerivation₂
  rw [openImagePadicComplexPullback_eq_subst O Y f, ds_subst_openImageBasisSubOne, ← openImagePullbackRingHom_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_add, map_one, openImagePullbackRingHom_apply, openImagePullbackRingHom_apply, openImagePullbackRingHom_apply,
    openImagePadicComplexPullback_X, hcomb, hpd, ds_openImageBasisSubOne]
  unfold openImageBasisSubOne
  ring

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
