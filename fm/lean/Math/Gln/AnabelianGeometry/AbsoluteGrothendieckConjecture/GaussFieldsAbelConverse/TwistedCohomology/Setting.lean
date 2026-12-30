import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Base
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.GaussField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedAlgebraicClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.CompletedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.G

theorem mvPolynomialGaussNorm_eq_iSup {CC : Type} [NormedField CC] {C : Subfield CC} {g : ℕ}
    (P : MvPolynomial (Fin g) C) : mvPolynomialGaussNorm P = ⨆ m, ‖P.coeff m‖ := by
  have hb := bddAbove_range_norm_coeff P
  apply le_antisymm
  · rcases P.support.eq_empty_or_nonempty with h | h
    · rw [mvPolynomialGaussNorm, h]; exact Real.iSup_nonneg fun _ => norm_nonneg _
    · obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup _ h (fun m => ‖((P.coeff m : C) : CC)‖₊)
      rw [mvPolynomialGaussNorm, hm]; exact le_ciSup hb m
  · refine ciSup_le fun m => ?_
    by_cases hm : m ∈ P.support
    · have := Finset.le_sup (f := fun m => ‖((P.coeff m : C) : CC)‖₊) hm
      exact_mod_cast this
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm, norm_zero]; exact NNReal.coe_nonneg _

theorem exists_gaussFieldSetting_of_dense (p : ℕ) [Fact p.Prime] (g : ℕ) (H CC : Type) [NontriviallyNormedField H]
    [NontriviallyNormedField CC] (iK : ℂ_[p] →+* H) (iH : H →+* CC) (ta : Fin g → H)
    (h1 : ∀ x, ‖iK x‖ = ‖x‖) (h2 : ∀ x, ‖iH x‖ = ‖x‖)
    (mono : ∀ P : MvPolynomial (Fin g) ℂ_[p], ‖MvPolynomial.eval₂ iK ta P‖ = ⨆ I, ‖P.coeff I‖)
    (dense : ∀ x : H, ∀ ε : ℝ, 0 < ε → ∃ P Q : MvPolynomial (Fin g) ℂ_[p],
      MvPolynomial.eval₂ iK ta Q ≠ 0 ∧
        ‖x - MvPolynomial.eval₂ iK ta P / MvPolynomial.eval₂ iK ta Q‖ < ε)
    (da : ∀ x : CC, ∀ ε : ℝ, 0 < ε → ∃ y : CC, IsAlgebraic iH.fieldRange y ∧ ‖x - y‖ < ε) :
    ∃ (S : gaussFieldSetting p CC) (io : ℂ_[p] →+* CC), S.g = g ∧ S.x = 0 ∧ (∀ z, ‖io z‖ = ‖z‖) ∧
      ∀ c, c ∈ S.C' ↔ ∃ z, io z = c := by
  let io : ℂ_[p] →+* CC := iH.comp iK
  have hio : ∀ z, ‖io z‖ = ‖z‖ := fun z => (h2 _).trans (h1 z)
  have hiso := AddMonoidHomClass.isometry_of_norm io hio
  let e : ℂ_[p] ≃+* io.fieldRange := io.rangeRestrictFieldEquiv
  let y : Fin g → CC := fun i => iH (ta i)
  let T : Subfield CC := Subfield.closure ((io.fieldRange : Set CC) ∪ Set.range y)
  have hev : ∀ Q : MvPolynomial (Fin g) ℂ_[p], iH (MvPolynomial.eval₂ iK ta Q) =
      MvPolynomial.eval₂ io y Q := fun Q => MvPolynomial.eval₂_comp_left iH iK ta Q
  have hT : ∀ Q : MvPolynomial (Fin g) ℂ_[p], iH (MvPolynomial.eval₂ iK ta Q) ∈ T := fun Q => by
    rw [hev, CompatibilityTheory.MvPolynomial.eval₂_eq']
    exact T.sum_mem fun m _ => T.mul_mem (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))
      (T.prod_mem fun i _ => T.pow_mem (Subfield.subset_closure (Or.inr ⟨i, rfl⟩)) _)
  have hle : iH.fieldRange ≤ Subfield.closure ((T.topologicalClosure : Set CC) ∪ {0}) := by
    rintro _ ⟨x, rfl⟩
    refine Subfield.subset_closure (Or.inl (Metric.mem_closure_iff.2 fun ε hε => ?_))
    obtain ⟨P, Q, -, h⟩ := dense x ε hε
    exact ⟨_, T.div_mem (hT P) (hT Q), by rwa [dist_eq_norm, ← map_div₀, ← map_sub, h2]⟩
  have hzc : Continuous (zc p) := (AddMonoidHomClass.isometry_of_norm (zc p)
    (fun a : ℤ_[p] => padicComplex_norm_algebraMap (a : ℚ_[p]))).continuous
  refine ⟨{ norm_p := by rw [← map_natCast io, hio, padicComplex_norm_prime₄]
            zp := io.comp (zc p)
            zp_cont := hiso.continuous.comp hzc
            g := g
            C' := io.fieldRange
            C'_closed := hiso.isClosedEmbedding.isClosed_range
            C'_algClosed := IsAlgClosed.of_ringEquiv ℂ_[p] _ e
            y := y
            gauss := fun P => ?_
            FF0 := T.topologicalClosure
            FF0_eq := rfl
            x := 0
            F := Polynomial.X
            F_monic := Polynomial.monic_X
            F_coeff := fun n => ?_
            F_root := by simp
            F_min := fun q hq _ h0 => ?_
            FF := Subfield.closure ((T.topologicalClosure : Set CC) ∪ {0})
            FF_eq := rfl
            dense := ?_ }, io, rfl, rfl, hio, fun c => Iff.rfl⟩
  · obtain ⟨Q, rfl⟩ := MvPolynomial.map_surjective e.toRingHom e.surjective P
    rw [MvPolynomial.eval₂_map, mvPolynomialGaussNorm_eq_iSup]
    refine (congrArg norm (hev Q).symm).trans ?_
    rw [h2, mono]
    exact iSup_congr fun m => by rw [CompatibilityTheory.MvPolynomial.coeff_map]; exact (hio _).symm
  · rw [Polynomial.coeff_X]
    split_ifs
    · exact ⟨one_mem _, by simp⟩
    · exact ⟨zero_mem _, by simp⟩
  · rw [Polynomial.natDegree_X]
    exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root hq h0)
  · rw [Set.eq_univ_iff_forall]
    intro x
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨z, hz, h⟩ := da x ε hε
    exact ⟨z, isAlgebraicOverSubfield_iff_isIntegral.2 (isAlgebraic_subfield_mono hle hz).isIntegral, by rwa [dist_eq_norm]⟩

theorem exists_gaussFieldSetting (p : ℕ) [Fact p.Prime] (g : ℕ) : ∃ (CC : Type) (_ : NontriviallyNormedField CC)
    (_ : IsUltrametricDist CC) (_ : CompleteSpace CC) (_ : CharZero CC) (_ : IsAlgClosed CC)
    (S : gaussFieldSetting p CC) (io : ℂ_[p] →+* CC), S.g = g ∧ S.x = 0 ∧ (∀ z, ‖io z‖ = ‖z‖) ∧
      ∀ c, c ∈ S.C' ↔ ∃ z, io z = c := by
  obtain ⟨Ga⟩ := gauss_exists ℂ_[p] g
  obtain ⟨Cl⟩ := nonempty_completedAlgClosure p Ga.H
  exact ⟨Cl.F.Cp, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    exists_gaussFieldSetting_of_dense p g Ga.H Cl.F.Cp Ga.iK Cl.iH Ga.ta Ga.baseEmbedding_norm Cl.iH_norm Ga.mono Ga.dense
      Cl.dense_alg⟩

theorem exists_isometry_gaussCompletion {CC K : Type} [NormedField CC] [CompleteSpace CC] [NontriviallyNormedField K]
    [IsUltrametricDist K] (d g : ℕ) (hg : g = d + 1) (C : Subfield CC) (y : Fin g → CC)
    (hy : ∀ P : MvPolynomial (Fin g) C, ‖MvPolynomial.eval₂ C.subtype y P‖ = mvPolynomialGaussNorm P)
    (k : K →+* CC) (hk : ∀ c, ‖k c‖ = ‖c‖) (hkC : ∀ c, k c ∈ C) :
    ∃ ι : GaussCompletion K d →+* CC, (∀ f, ‖ι f‖ = ‖f‖) ∧ (∀ c, ι (gaussCompletionConst K d c) = k c) ∧
      ∀ a, ι (gaussCompletionVar K d a) = y (Fin.cast hg.symm a) := by
  subst hg
  let E : MvPolynomial (Fin (d + 1)) K →+* CC := MvPolynomial.eval₂Hom k y
  have hE : ∀ P, ‖E P‖ = mvPolyGaussNorm K P := fun P => by
    have := hy (MvPolynomial.map (k.codRestrict C hkC) P)
    rw [MvPolynomial.eval₂_map] at this
    refine this.trans ?_
    rw [mvPolynomialGaussNorm, mvPolyGaussNorm, MvPolynomial.support_map_of_injective _ (RingHom.injective _)]
    congr 2
    funext m
    rw [MvPolynomial.coeff_map]
    exact NNReal.eq (hk _)
  have hinj : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hne
    obtain ⟨m, h1, h2⟩ := exists_mvPolyGaussNorm_eq_norm_coeff hne
    rw [← hE, hP, norm_zero] at h2
    exact h1 (norm_eq_zero.1 h2.symm)
  let ψ : MvRationalFunctionField K d →+* CC := IsFractionRing.lift hinj
  have hψ : ∀ P, ψ (algebraMap _ _ P) = E P := fun P => IsFractionRing.lift_algebraMap _ _
  have hψn : ∀ z, ‖ψ z‖ = ‖toGaussCompletion K d z‖ := fun z => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (d + 1)) K) z
    rw [norm_ι_div _ _ (nonZeroDivisors.ne_zero hb), map_div₀, hψ, hψ, norm_div, hE, hE]
  let ψ' : WithAbs (rationalGaussAbs K d) →+* CC :=
    ψ.comp (WithAbs.equiv (rationalGaussAbs K d)).toRingHom
  have hc : Continuous ψ' := (AddMonoidHomClass.isometry_of_norm ψ' fun w =>
    (hψn _).trans (norm_toGaussCompletion_eq_rationalGaussAbs _)).continuous
  let ι : GaussCompletion K d →+* CC := UniformSpace.Completion.extensionHom ψ' hc
  have hι : ∀ z, ι (toGaussCompletion K d z) = ψ z := fun z =>
    UniformSpace.Completion.extensionHom_coe ψ' hc _
  have hιc : Continuous ι := UniformSpace.Completion.continuous_extension
  refine ⟨ι, fun f => DenseRange.induction_on denseRange_ι f
    (isClosed_eq (continuous_norm.comp hιc) continuous_norm) (fun z => by rw [hι, hψn]),
    fun c => ?_, fun a => ?_⟩
  · change ι (toGaussCompletion K d (algebraMap K _ c)) = _
    rw [hι, algebraMap_eq_C_div_one, map_div₀, hψ, hψ]
    simp [E]
  · rw [gaussCompletionVar, hι, hψ]
    simp [E]

theorem exists_isometry_gaussCompletion_setting {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CompleteSpace CC]
    {S : gaussFieldSetting p CC} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ)
    (hg : S.g = d + 1) (k : K →+* CC) (hk : ∀ c, ‖k c‖ = ‖c‖) (hkC : ∀ c, k c ∈ S.C') :
    ∃ ι : GaussCompletion K d →+* CC, (∀ f, ‖ι f‖ = ‖f‖) ∧ (∀ c, ι (gaussCompletionConst K d c) = k c) ∧
      ∀ a, ι (gaussCompletionVar K d a) = S.y (Fin.cast hg.symm a) :=
  exists_isometry_gaussCompletion d S.g hg S.C' S.y S.gauss k hk hkC

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
