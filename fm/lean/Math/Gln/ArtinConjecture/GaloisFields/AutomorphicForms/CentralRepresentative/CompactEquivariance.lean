import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.ComparisonScalar
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.AdjointActionFrame
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.StandardIdentification
import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.Minors.Coordinates
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CentralOneFormRepresentative
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArtinGaloisProofs.StandardAdelicIdentification
open scoped ArtinGalois.ArchimedeanStandardDatum Matrix.Norms.Operator Kronecker
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ}
variable (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) {V : Type} [AddCommGroup V] [Module ℂ V] {U : Subgroup (FiniteAdelicGL₁₁ D)}
  {wt : (D.K →+* ℂ) → Fin D.N → ℤ} {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
  {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)} {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D}

theorem cA_mul_comm (t : ℝ) (z : RamanujanSelberg.G D.K D.N) : cA D j t * z = z * cA D j t := by
  apply ArtinGaloisProofs.DeRhamAugmentation₂.eq_of_finitePart_twistedCoordHom D j
  · rw [map_mul, map_mul, finitePart_centralElement, one_mul, mul_one]
  · intro τ hP
    rw [map_mul, map_mul, cA, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom_ex]
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, ArtinGaloisProofs.DeRhamAugmentation₂.coe_eU_eq_exp, ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_of_mem D j _ τ hP,
      show Matrix.of ((t • Z1 D j) ⟨τ, hP⟩) = t • Matrix.of (Z1 D j ⟨τ, hP⟩) from rfl, ← ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_of_mem D j _ τ hP, rl_Z1_eq_centralDirection]
    exact (((commute_centralDirection_matrix D j τ _).smul_left t).exp_left).eq

theorem iota_mul_fin (y : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) (k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) :
    iota M (y.1 * k, y.2) = iota M y * iota M (k, 1) := by
  rw [← map_mul, Prod.mk_mul_mk, mul_one]

theorem kIsInfK (k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) :
    IsInfK D j (fun τ => twistedInfiniteCoordinate D j τ (iota M (k, 1))) (iota M (k, 1)) :=
  ⟨fun a b => by
    have h := congrArg (fun u : FiniteAdelicGL₁₁ D => u.val a b) (fin1 M k)
    exact h.trans (Matrix.one_apply), fun τ => rfl⟩

theorem detNorm_iota_eq_one_of_mem_compact (j : DworkFamily.St.Qb →+* ℂ) {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) : DeterminantAbsoluteValue M (iota M (k, 1)) = 1 := by
  rw [detNorm_eq_pow_of_finite_part_eq_one M j _ (fin1 M k) 1 fun τ hP => ?_]
  · simp
  · have h := congrArg (fun X : Matrix _ _ ℂ => ‖X.det‖) (Matrix.mem_unitaryGroup_iff'.1 (embeddingComponent_mem_maximalCompact (j := j) M hk τ).2)
    simp only [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, norm_mul, Matrix.det_one, norm_one] at h
    rw [norm_star] at h
    exact (mul_self_eq_one_iff.1 h).resolve_right fun e => by linarith [norm_nonneg (twistedInfiniteCoordinate D j τ (iota M (k, 1))).val.det]

theorem rW_eq_one_of_mem_K {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) : rW M k = 1 := by
  refine Finset.prod_eq_one fun p _ => ?_
  have h := congrArg (fun X : Matrix _ _ ℂ => ‖X.det‖) (kU M hk p)
  simp only [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, Matrix.det_one, norm_one, norm_star] at h
  rw [(mul_self_eq_one_iff.1 h).resolve_right fun e => by linarith [norm_nonneg (k p).val.det], Real.one_rpow, Complex.ofReal_one]

variable {i : ℕ} {ω : Om D j ρi U i}
  (hI : IsStandardIdentification j M (iota M)) (hY : IsBasisVectorTransport j M (iota M) Yf)
include hI hY

theorem form_maximalCompact_eq_sum_Lam {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) (T : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n))
    (hT : T.card = i) (z : RamanujanSelberg.G D.K D.N) :
    ρi (fun τ => twistedInfiniteCoordinate D j τ (iota M (k, 1))) ((ω : Alt D V i) (fun m => Yf (T.orderEmbOfFin hT m)) (z * iota M (k, 1))) =
      ∑ Q : {Q : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) // Q.card = i},
        ((UnitaryBaseChange.Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k) Q.1 T : ℝ) : ℂ) • (ω : Alt D V i) (fun m => Yf (Q.1.orderEmbOfFin Q.2 m)) z := by
  obtain ⟨-, -, -, h4⟩ := ω.2
  rw [← h4 _ (embeddingComponent_mem_maximalCompact M hk) _ (kIsInfK M k)]
  simp only [ad_iota_frame_eq_sum_adp M hI hY hk]
  let L : (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ℂ) →ₗ[ℂ] ComplexLieAlgebraCoordinates D := Fintype.linearCombination ℂ Yf
  have h := congrFun (ArtinGaloisProofs.linalgp.exp_apply ((ω : Alt D V i).compLinearMap L)
    (fun m a => (((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k a (T.orderEmbOfFin hT m) : ℝ) : ℂ))) z
  simp only [AlternatingMap.compLinearMap_apply, Finset.sum_apply, Pi.smul_apply] at h
  refine Eq.trans ?_ (h.trans (Finset.sum_congr rfl fun Q _ => ?_))
  · congr 2
  · rw [ArtinGaloisProofs.linalgp.minor_apply]
    congr 1
    · rw [UnitaryBaseChange.Lam, Matrix.of_apply, dif_pos (hT.trans Q.2.symm)]
      rw [← Complex.ofRealHom_eq_coe, RingHom.map_det]
      obtain ⟨Q, hQ⟩ := Q
      subst hQ
      rfl
    · refine congrFun (congrArg _ (funext fun m => ?_)) z
      simp [L, ArtinGaloisProofs.linalgp.bv, Fintype.linearCombination_apply_single]

omit hI hY in
theorem lam_orth {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) {n : ℕ}
    (P R : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)) (hP : P.card = n) :
    ∑ Q : {Q : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) // Q.card = n},
      ((UnitaryBaseChange.Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k) P Q.1 : ℝ) : ℂ) * ((UnitaryBaseChange.Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k) R Q.1 : ℝ) : ℂ) =
        if P = R then 1 else 0 := by
  have h := congrFun (congrFun (congrArg UnitaryBaseChange.Lam (UnitaryBaseChange.Sym.adjointP_orthogonal' (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n) hk)) P) R
  rw [UnitaryBaseChange.Lam_mul, UnitaryBaseChange.Lam_transpose, UnitaryBaseChange.Lam_one, Matrix.mul_apply, Matrix.one_apply] at h
  rw [← Finset.sum_subtype (F := Subtype.fintype _) (Finset.univ.filter fun Q => Q.card = n) (p := fun Q => Q.card = n) (by simp)
      (fun Q => ((UnitaryBaseChange.Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k) P Q : ℝ) : ℂ) * ((UnitaryBaseChange.Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k) R Q : ℝ) : ℂ)),
    Finset.sum_subset (Finset.subset_univ _) (fun Q _ hQ => by
      rw [UnitaryBaseChange.Lam, Matrix.of_apply, dif_neg (by simp at hQ; omega)]; simp)]
  simp only [Matrix.transpose_apply] at h
  rw [← Finset.sum_congr rfl fun Q _ => Complex.ofReal_mul _ _, ← Complex.ofReal_sum, h]
  split_ifs <;> simp

theorem eqK (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k))
    (hb : Function.Bijective ev) {χ : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n → ℂ}
    (hχ : ∀ g v, ev (ρi (fun ι' => twistedInfiniteCoordinate D j ι' (iota M (g, 1))) v) = χ g • (M.u.w.W g *ᵥ ev v))
    (s : ℝ) {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    ((UnitaryBaseChange.Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k)).map Complex.ofReal ⊗ₖ M.u.w.W k) *ᵥ
        TfQ M (iota M) ev Yf (ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s) i (ω : Alt D V i) (x.1 * k, x.2) =
      TfQ M (iota M) ev Yf (ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s) i (ω : Alt D V i) x := by
  funext ⟨P, b⟩
  set c := TfQ M (iota M) ev Yf (ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s) i (ω : Alt D V i)
  have e1 : (((UnitaryBaseChange.Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k)).map Complex.ofReal ⊗ₖ M.u.w.W k) *ᵥ c (x.1 * k, x.2)) (P, b) =
      ∑ Q, ((UnitaryBaseChange.Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k) P Q : ℝ) : ℂ) * (M.u.w.W k *ᵥ fun b' => c (x.1 * k, x.2) (Q, b')) b := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, Matrix.kronecker_apply, Matrix.map_apply, mul_assoc]
  rw [e1]
  by_cases hP : P.card = i
  swap
  · rw [Finset.sum_eq_zero fun Q _ => ?_]
    · show (0 : ℂ) = dite _ _ _; rw [dif_neg hP]
    · by_cases hQ : Q.card = i
      · rw [UnitaryBaseChange.Lam, Matrix.of_apply, dif_neg (by omega)]; simp
      · have : (fun b' => c (x.1 * k, x.2) (Q, b')) = 0 := funext fun b' => dif_neg hQ
        rw [this, Matrix.mulVec_zero]; simp
  have hkey : ∀ Q : {Q : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) // Q.card = i},
      (M.u.w.W k *ᵥ fun b' => c (x.1 * k, x.2) (Q.1, b')) = ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s x •
        ev (ρi (fun τ => twistedInfiniteCoordinate D j τ (iota M (k, 1))) ((ω : Alt D V i) (fun m => Yf (Q.1.orderEmbOfFin Q.2 m)) (iota M x * iota M (k, 1)))) := by
    intro Q
    have hx1 : χ k = 1 := by have := chi_eq M hwt hE ha hb hχ b k; rwa [rW_eq_one_of_mem_K M hk, mul_one] at this
    have htw : ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s (x.1 * k, x.2) = ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s x := by
      rw [twf_eq_detNorm_iota_rpow, twf_eq_detNorm_iota_rpow, iota_mul_fin, detNorm_mul, detNorm_iota_eq_one_of_mem_compact M j hk, mul_one]
    rw [hχ, hx1, one_smul, ← Matrix.mulVec_smul]
    congr 1
    funext b'
    show dite _ _ _ = _
    rw [dif_pos Q.2, htw, iota_mul_fin]
    rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun Q => Q.card = i))
    (fun Q _ hQ => by
      have : (fun b' => c (x.1 * k, x.2) (Q, b')) = 0 := funext fun b' => dif_neg (by simpa using hQ)
      rw [this, Matrix.mulVec_zero]; simp),
    Finset.sum_subtype (F := Subtype.fintype _) _ (p := fun Q => Q.card = i) (by simp)]
  simp only [hkey, form_maximalCompact_eq_sum_Lam M hI hY hk, map_sum, map_smul, Finset.smul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (⟨P, hP⟩ : {Q : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) // Q.card = i}) (fun Q _ hQ => ?_) (by simp)]
  · show _ = dite _ _ _
    rw [dif_pos hP]
    refine Eq.trans (Eq.trans (Finset.sum_congr rfl fun Q _ => ?_) (Finset.sum_mul _ _ _).symm)
      ((congrArg (· * (ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s x * ev ((ω : Alt D V i) (fun m => Yf (P.orderEmbOfFin hP m)) (iota M x)) b))
        ((lam_orth M hk P P hP).trans (if_pos rfl))).trans (one_mul _))
    ring
  · refine Eq.trans (Eq.trans (Finset.sum_congr rfl fun R _ => ?_) (Finset.sum_mul _ _ _).symm)
      ((congrArg (· * (ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s x * ev ((ω : Alt D V i) (fun m => Yf (Q.1.orderEmbOfFin Q.2 m)) (iota M x)) b))
        ((lam_orth M hk P Q.1 hP).trans (if_neg fun e => hQ (Subtype.ext e.symm)))).trans (zero_mul _))
    ring

end ArtinGaloisProofs.CentralOneFormRepresentative
