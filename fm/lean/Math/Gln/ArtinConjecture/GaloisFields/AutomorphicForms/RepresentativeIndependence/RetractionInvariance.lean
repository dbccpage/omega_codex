import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RepresentativeIndependence.HorizontalExact
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RepresentativeIndependence.LogNormDerivative
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RepresentativeIndependence.CompactEquivariance
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.WedgeCentralDirection
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} {U : Subgroup (FiniteAdelicGL₁₁ D)}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N} {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)}
  {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D} {tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ}

theorem sum_aV_smul_Yf (hI : IsStandardIdentification j M ι) (hY : IsBasisVectorTransport j M ι Yf) : ∑ i, ((logNormDerivative (M := M) i : ℝ) : ℂ) • Yf i = (2 : ℂ) • zV D j := by
  obtain ⟨sg, hsg⟩ := hI.inf
  have main : ∀ τ, Phi D j τ → ∑ i, ((logNormDerivative (M := M) i : ℝ) : ℂ) • Yf i τ = (2 : ℂ) • (1 : Matrix (Fin D.N) (Fin D.N) ℂ) := by
    intro τ hp
    rw [← (toLex : _ ≃ ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n).sum_comp, Fintype.sum_sigma]
    refine (Fintype.sum_eq_single (plQ (D := D) τ : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I) (fun q hq => Finset.sum_eq_zero fun b _ => by
        refine (congrArg (HSMul.hSMul _) ((Yf_apply_eq_ite_of_sign hY sg hsg q b τ hp).trans (if_neg (fun e => hq e.symm)))).trans ?_
        rw [smul_zero])).trans ?_
    refine (Finset.sum_congr rfl fun b _ => congrArg (HSMul.hSMul _)
      ((Yf_apply_eq_ite_of_sign hY sg hsg (plQ (D := D) τ) b τ hp).trans (if_pos rfl))).trans ?_
    simp only [Complex.coe_smul, ← Lp_smul, ← Lp_sum]
    rw [show (∑ b : Sy.ιP (M.n + 1), logNormDerivative (M := M) (toLex ⟨plQ (D := D) τ, b⟩) • Sy.HermitianBasisMatrix₂ b) = (2 : ℝ) • (1 : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) from ?_,
      Lp_smul, Lp_one]
    · ext a b; simp [Matrix.one_apply, Complex.real_smul]
    · rw [← sum_tr (M.n + 1), Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_smul]
      rfl
  funext τ
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply]
  by_cases hp : Phi D j τ
  · rw [main τ hp, zV, if_pos hp]
  · have hq := ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j τ hp
    have hy : ∀ l, Yf l τ = -(Yf l (cj D τ))ᴴ := fun l => by
      have h := ArtinGaloisProofs.CartanDecompositionInjectivity.conjTranspose_Yf_conj_eq_neg hY l hq
      rw [ArtinGaloisProofs.DeRhamAugmentation₂.conjEmbedding_involution] at h
      rw [← neg_eq_iff_eq_neg.2 h, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, neg_neg]
    have hm := congrArg (fun X => -(Matrix.conjTranspose X)) (main _ hq)
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one,
      ← Finset.sum_neg_distrib, ← smul_neg, map_ofNat] at hm
    simp only [← hy] at hm
    rw [hm, zV, if_neg hp]

theorem exists_orderEmbOfFin_insert_eq_insertNth {κ' : Type} [Fintype κ'] [LinearOrder κ'] {m : ℕ} {S0 : Finset κ'} {i : κ'} (hi : i ∉ S0) (hS : S0.card = m)
    (hT : (insert i S0).card = m + 1) :
    ∃ p : Fin (m + 1), (p : ℕ) = (S0.filter (· < i)).card ∧
      (fun k => (insert i S0).orderEmbOfFin hT k) = p.insertNth i (fun k => S0.orderEmbOfFin hS k) := by
  obtain ⟨p, hp⟩ : ∃ p, (insert i S0).orderEmbOfFin hT p = i := by
    have h : i ∈ Set.range ((insert i S0).orderEmbOfFin hT) := by rw [Finset.range_orderEmbOfFin]; simp
    exact h
  refine ⟨p, ?_, ?_⟩
  · rw [show S0.filter (· < i) = (Finset.Iio p).image ((insert i S0).orderEmbOfFin hT) from ?_,
      Finset.card_image_of_injective _ ((insert i S0).orderEmbOfFin hT).injective, Fin.card_Iio]
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hx, hlt⟩
      obtain ⟨q, rfl⟩ : x ∈ Set.range ((insert i S0).orderEmbOfFin hT) := by rw [Finset.range_orderEmbOfFin]; simp [hx]
      exact ⟨q, ((insert i S0).orderEmbOfFin hT).lt_iff_lt.1 (hp.symm ▸ hlt), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hlt : (insert i S0).orderEmbOfFin hT q < i := lt_of_lt_of_eq (((insert i S0).orderEmbOfFin hT).lt_iff_lt.2 hq) hp
      exact ⟨(Finset.mem_insert.1 (Finset.orderEmbOfFin_mem _ hT q)).resolve_left hlt.ne, hlt⟩
  · funext k
    induction k using Fin.succAboveCases p with
    | x => simp [hp]
    | p k =>
      rw [Fin.insertNth_apply_succAbove]
      refine congrFun (Finset.orderEmbOfFin_unique hS (f := fun k => (insert i S0).orderEmbOfFin hT (p.succAbove k)) (fun k => ?_)
        (((insert i S0).orderEmbOfFin hT).strictMono.comp (Fin.strictMono_succAbove p))) k
      refine (Finset.mem_insert.1 (Finset.orderEmbOfFin_mem _ hT _)).resolve_left fun e => ?_
      exact Fin.succAbove_ne p k (((insert i S0).orderEmbOfFin hT).injective (e.trans hp.symm))

theorem TfQ_horizontal (hI : IsStandardIdentification j M ι) (hY : IsBasisVectorTransport j M ι Yf) {k : ℕ} (ω : Alt D V k)
    (hz : ∀ (X : Fin k → ComplexLieAlgebraCoordinates D) m (c : ℂ), X m = c • zV D j → ω X = 0) (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    KroneckerMultiplication (ev1 fun i => ((logNormDerivative (M := M) i : ℝ) : ℂ))ᵀ (1 : Matrix (ArtinGalois.ArchimedeanStandardDatum.δN M.l) (ArtinGalois.ArchimedeanStandardDatum.δN M.l) ℂ) *ᵥ
      TfQ M ι ev Yf tw k ω x = 0 := by
  funext pb
  obtain ⟨S0, b⟩ := pb
  set f := TfQ M ι ev Yf tw k ω x with hf
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, KroneckerMultiplication, Matrix.kroneckerMap_apply, Matrix.transpose_apply, ev1,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  have inner : ∀ i, ∑ T, ((logNormDerivative (M := M) i : ℝ) : ℂ) * eps ℂ i T S0 * f (T, b) =
      if i ∈ S0 then 0 else ((logNormDerivative (M := M) i : ℝ) : ℂ) * (-1) ^ (S0.filter (· < i)).card * f (insert i S0, b) := by
    intro i
    by_cases hi : i ∈ S0
    · rw [if_pos hi]
      exact Finset.sum_eq_zero fun T _ => by
        rw [show eps ℂ i T S0 = 0 from if_neg fun e => e.1 hi]; simp
    · rw [if_neg hi, Finset.sum_eq_single (insert i S0) (fun T _ hT => by
        rw [show eps ℂ i T S0 = 0 from if_neg fun e => hT e.2]; simp) (fun h => absurd (Finset.mem_univ _) h)]
      rw [show eps ℂ i (insert i S0) S0 = (-1) ^ (S0.filter (· < i)).card from if_pos ⟨hi, rfl⟩]
  rw [Finset.sum_congr rfl fun i _ => inner i]
  by_cases hk : S0.card + 1 = k
  swap
  · refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · rfl
    · rw [hf, transportedForm_apply, dif_neg (by rw [Finset.card_insert_of_notMem hi]; exact hk), mul_zero]
  subst hk
  let v : Fin S0.card → ComplexLieAlgebraCoordinates D := fun m => Yf (S0.orderEmbOfFin rfl m)
  have term : ∀ i, (if i ∈ S0 then 0 else ((logNormDerivative (M := M) i : ℝ) : ℂ) * (-1) ^ (S0.filter (· < i)).card * f (insert i S0, b)) =
      ((logNormDerivative (M := M) i : ℝ) : ℂ) * (tw x * ev (ω (Matrix.vecCons (Yf i) v) (ι x)) b) := by
    intro i
    by_cases hi : i ∈ S0
    · rw [if_pos hi]
      obtain ⟨q, hq⟩ : i ∈ Set.range (S0.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
      rw [ω.map_eq_zero_of_eq (Matrix.vecCons (Yf i) v) (i := 0) (j := q.succ) (by simp [v, hq]) (Fin.succ_ne_zero q).symm]
      simp
    · have hT : (insert i S0).card = S0.card + 1 := Finset.card_insert_of_notMem hi
      obtain ⟨p, hp, he⟩ := exists_orderEmbOfFin_insert_eq_insertNth hi rfl hT
      have e : (fun m => Yf ((insert i S0).orderEmbOfFin hT m)) = p.insertNth (Yf i) v := by
        funext m
        rw [show (insert i S0).orderEmbOfFin hT m = _ from congrFun he m]
        induction m using Fin.succAboveCases p with
        | x => simp
        | p m => simp [v]
      rw [if_neg hi, hf, transportedForm_apply, dif_pos hT, e, AlternatingMap.map_insertNth, hp]
      simp only [Pi.smul_apply, map_zsmul, zsmul_eq_mul]
      push_cast
      have h1 : ((-1 : ℂ) ^ (S0.filter (· < i)).card) * (-1) ^ (S0.filter (· < i)).card = 1 := by
        rw [← mul_pow]; simp
      linear_combination ((logNormDerivative (M := M) i : ℝ) : ℂ) * tw x * ev (ω (Matrix.vecCons (Yf i) v) (ι x)) b * h1
  rw [Finset.sum_congr rfl fun i _ => term i]
  have hsum : ω (Matrix.vecCons (∑ i, ((logNormDerivative (M := M) i : ℝ) : ℂ) • Yf i) v) =
      ∑ i, ((logNormDerivative (M := M) i : ℝ) : ℂ) • ω (Matrix.vecCons (Yf i) v) := by
    have h := ω.toMultilinearMap.map_update_sum Finset.univ (0 : Fin (S0.card + 1))
      (fun i => ((logNormDerivative (M := M) i : ℝ) : ℂ) • Yf i) (Matrix.vecCons 0 v)
    simp only [AlternatingMap.coe_multilinearMap, ω.map_update_smul] at h
    simpa [Matrix.vecCons, Fin.update_cons_zero] using h
  have h0 : ω (Matrix.vecCons (∑ i, ((logNormDerivative (M := M) i : ℝ) : ℂ) • Yf i) v) = 0 :=
    hz _ 0 2 (by rw [Matrix.cons_val_zero, sum_aV_smul_Yf hI hY])
  rw [hsum] at h0
  have h2 := congrArg (fun F => tw x * ev (F (ι x)) b) h0
  simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul, Pi.zero_apply, map_zero, mul_zero, Finset.mul_sum] at h2
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h2
  ring

theorem exp_Zc_add_eq_mul (s t : ℝ) :
    (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) (s + t) = (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) s * (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) t := by
  let a : AutomorphicRepresentationsGL.CP D.K → GL (Fin (M.n + 1)) ℂ := (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) (s + t)
  let a1 : AutomorphicRepresentationsGL.CP D.K → GL (Fin (M.n + 1)) ℂ := (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) s
  let a2 : AutomorphicRepresentationsGL.CP D.K → GL (Fin (M.n + 1)) ℂ := (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) t
  show a = a1 * a2
  funext p
  show a p = a1 p * a2 p
  rw [show a p = _ from exp_centralElement_eq_scalar _ p, show a1 p = _ from exp_centralElement_eq_scalar _ p, show a2 p = _ from exp_centralElement_eq_scalar _ p, ← map_mul]
  congr 1
  refine Units.ext ?_
  simp [eT, mul_add, Real.exp_add, Complex.exp_add]

theorem transportedForm_retraction_invariant (hI : IsStandardIdentification j M ι) (hW : IsRealPowerOfAbsDet M tw) {k : ℕ} {ω : Om D j ρi U k} (hinv : ∀ γ, DifferentialFormsRep D j ρi U k γ ω = ω)
    {γ : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n} (hγ : γ ∈ M.u.Γ) (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    TfQ M ι ev Yf tw k ω (rr (CentralElement₃ M) logIdeleNormDet (∑ i, logNormDerivative (M := M) i * logNormDerivative i) (γ * x)) =
      TfQ M ι ev Yf tw k ω (rr (CentralElement₃ M) logIdeleNormDet (∑ i, logNormDerivative (M := M) i * logNormDerivative i) x) := by
  set c : ℝ := ∑ i, logNormDerivative (M := M) i * logNormDerivative i with hc
  obtain ⟨z, hz, hlat⟩ := hI.lat
  obtain ⟨γ0, m, rfl⟩ := (hlat γ).1 hγ
  have hzm : (((z ^ m, 1) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n)) ∈ M.u.Γ :=
    (hlat _).2 ⟨1, m, by rw [show ι.symm (rationalPointsToAdelic D (1 : GL (Fin D.N) D.K)) = 1 by simp [rationalPointsToAdelic], one_mul]⟩
  obtain ⟨δ, k', hk'⟩ := (ArtinGaloisProofs.cohn.mem_Γ M.u _).1 hzm
  have hδ : δ = 1 := ArtinGaloisProofs.cohn.rat_inj (by
    rw [← ArtinGaloisProofs.cohn.e0_xA δ k', ← hk']
    exact (map_one (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv).trans (map_one (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (M.n + 1))).symm)
  subst hδ
  obtain ⟨t, ht⟩ : ∃ t, z ^ m = (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) t := by
    refine ⟨(k' : ℝ) * Real.log 2 / 2, ?_⟩
    rw [show z ^ m = (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n (ArtinGaloisProofs.cohn.xA 1 k')).1 from congrArg Prod.fst hk']
    let a1 : AutomorphicRepresentationsGL.CP D.K → GL (Fin (M.n + 1)) ℂ := (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n (ArtinGaloisProofs.cohn.xA 1 k')).1
    let a2 : AutomorphicRepresentationsGL.CP D.K → GL (Fin (M.n + 1)) ℂ := (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex (CentralElement₃ M) ((k' : ℝ) * Real.log 2 / 2)
    show a1 = a2
    funext p
    rw [show a1 p = _ from ArtinGaloisProofs.cohn.adelicSplit_fst_rational_two_pow 1 k' p, show a2 p = _ from exp_centralElement_eq_scalar _ p, map_one, one_mul]
    congr 1
    refine Units.ext ?_
    simp only [ArtinGaloisProofs.cohn.t2, eT, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    rw [show (2 : ℝ) * ((k' : ℝ) * Real.log 2 / 2) = Real.log 2 * (k' : ℝ) by ring,
      ← Real.rpow_def_of_pos two_pos, Real.rpow_intCast]
    push_cast
    rfl
  set y0 := ι.symm (rationalPointsToAdelic D γ0) with hy0
  have hτ : logIdeleNormDet (y0 * (z ^ m, 1) * x) = logIdeleNormDet x + t * c := by
    rw [logIdeleNormDet_mul, logIdeleNormDet_mul, logIdeleNormDet_rationalPoint hI, zero_add, add_comm]
    congr 1
    have h := logIdeleNormDet_mul_exp_centralElement (M := M) (1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) t
    rw [Prod.fst_one, one_mul, Prod.snd_one, show logIdeleNormDet (1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) = 0 from ?_, zero_add, ← ht] at h
    · exact h
    · have h1 := logIdeleNormDet_mul (M := M) (1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) 1
      rw [one_mul] at h1
      linarith
  have e : rr (CentralElement₃ M) logIdeleNormDet c (y0 * (z ^ m, 1) * x) = y0 * rr (CentralElement₃ M) logIdeleNormDet c x := by
    refine Prod.ext ?_ ?_
    · show y0.1 * z ^ m * x.1 * _ = y0.1 * (x.1 * _)
      rw [hτ, ht, mul_assoc y0.1, exp_centralElement_comm, mul_assoc, mul_assoc, ← exp_Zc_add_eq_mul]
      congr 3
      have := c_ne (M := M)
      rw [← hc] at this
      field_simp
      ring
    · show y0.2 * 1 * x.2 = y0.2 * x.2
      rw [mul_one]
  rw [e, transportedForm_rationalPoint_mul hI hW hinv]

end ArtinGaloisProofs.WedgeCentralDirection
