import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.ExtendedRepresentation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.UnconjugatedIdentification
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.TwistedWeights
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CoefficientsAtInfinityIso
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open AutomorphicCohomology.TensorUniformDenominator

section wt
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E]

theorem ent_iso {N n : ℕ} (h : N = n + 1) (l : ArtinGalois.RCt.WeightWithModels E N) (l2 : ArtinGalois.RCt.WeightWithModels E (n + 1))
    (ha : ∀ τ k, l2.a τ k = l.a τ (Fin.cast h.symm k)) :
    ∃ (T : Matrix l2.δ l.δ ℂ) (T' : Matrix l.δ l2.δ ℂ), T * T' = 1 ∧ T' * T = 1 ∧
      ∀ x : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ, T * Matrix.of (l.ent x) = Matrix.of (l2.ent fun i => ArtinGalois.HarmonicCochainModel.cG h ℂ (x i)) * T := by
  subst h
  have hid : ∀ g : GL (Fin (n + 1)) ℂ, ArtinGalois.HarmonicCochainModel.cG (rfl : n + 1 = n + 1) ℂ g = g :=
    fun g => Units.ext (Matrix.ext fun _ _ => rfl)
  have hae : ∀ τ, l.a τ = l2.a τ := fun τ => funext fun k => (ha τ k).symm
  choose A A' a1 a2 a3 using fun i => UnitaryBaseChange.UClH.iso_of_same_highestWeight (hae _ ▸ l.hw i) (l2.hw i)
  choose P P' b1 b2 b3 using fun i => UnitaryBaseChange.UClH.iso_of_same_highestWeight (hae _ ▸ l.hw' i) (l2.hw' i)
  refine ⟨tn fun i => A i ⊗ₖ P i, tn fun i => A' i ⊗ₖ P' i, ?_, ?_, fun x => ?_⟩
  · refine (piKronecker_mul₃ _ _).trans ?_
    simp only [← Matrix.mul_kronecker_mul, a1, b1, Matrix.one_kronecker_one]
    exact piKronecker_one₃
  · refine (piKronecker_mul₃ _ _).trans ?_
    simp only [← Matrix.mul_kronecker_mul, a2, b2, Matrix.one_kronecker_one]
    exact piKronecker_one₃
  · rw [ArtinGaloisProofs.TotallyComplexHighestWeight.weightEntries_eq_tensor_kronecker, ArtinGaloisProofs.TotallyComplexHighestWeight.weightEntries_eq_tensor_kronecker]
    refine (piKronecker_mul₃ _ _).trans (Eq.trans ?_ (piKronecker_mul₃ _ _).symm)
    congr 1
    funext i
    rw [hid, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, a3, b3]

theorem highestWeight_GL_one_eq_smul_one {d : ℕ} {a : Fin 1 → ℤ} {ξ : GL (Fin 1) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (b : GL (Fin 1) ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ ξ b = c • (1 : WeilDeligneTheory.Mat d ℂ) := by
  obtain ⟨-, ⟨-, hirr⟩, v, hv0, hv⟩ := h
  have htri : ∀ b : GL (Fin 1) ℂ, b.val.BlockTriangular id :=
    fun b i j hij => absurd (Subsingleton.elim i j) (fun e => (ne_of_gt hij) (congrArg id e))
  set c := ∏ i, b.val i i ^ a i with hc
  have hne : ∀ i, b.val i i ≠ 0 := fun i e => by
    apply ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero
    rw [Matrix.det_fin_one, Subsingleton.elim (0 : Fin 1) i, e]
  have hcomm : ∀ g : GL (Fin 1) ℂ, g * b = b * g := fun g => Units.ext (Matrix.ext fun i k => by
    simp [Matrix.mul_apply, Fin.eq_zero i, Fin.eq_zero k, mul_comm])
  refine ⟨c, Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hne i), ?_⟩
  let W : Submodule ℂ (Fin d → ℂ) := LinearMap.ker ((ξ b).mulVecLin - c • LinearMap.id)
  have hW : ∀ u, u ∈ W ↔ ξ b *ᵥ u = c • u := fun u => by simp [W, LinearMap.mem_ker, sub_eq_zero]
  rcases hirr W (fun g u hu => (hW _).2 (by
    rw [Matrix.mulVec_mulVec, ← map_mul, ← hcomm, map_mul, ← Matrix.mulVec_mulVec, (hW u).1 hu, Matrix.mulVec_smul]))
    with h | h
  · exact absurd ((Submodule.eq_bot_iff _).1 h v ((hW v).2 (hv b (htri b)))) hv0
  · refine Matrix.ext_of_mulVec_single fun k => ?_
    rw [(hW _).1 (h ▸ Submodule.mem_top), Matrix.smul_mulVec, Matrix.one_mulVec]

theorem ent_scalar (l : ArtinGalois.RCt.WeightWithModels E 1) (x : AutomorphicRepresentationsGL.CP E → GL (Fin 1) ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ Matrix.of (l.ent x) = c • (1 : Matrix l.δ l.δ ℂ) := by
  choose c hc hξ using fun i => highestWeight_GL_one_eq_smul_one (l.hw i) (x i)
  choose c' hc' hξ' using fun i => highestWeight_GL_one_eq_smul_one (l.hw' i) (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (x i))
  refine ⟨∏ i, (c i * c' i), Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (hc i) (hc' i), ?_⟩
  rw [ArtinGaloisProofs.TotallyComplexHighestWeight.weightEntries_eq_tensor_kronecker, ← piKronecker_one₃]
  refine Matrix.ext fun p q => ?_
  simp only [tn, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hξ, hξ', Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem Rl_eq_smul_one_of_rank_one (l : ArtinGalois.RCt.WeightWithModels E 1) (x : (E →+* ℂ) → GL (Fin 1) ℂ) :
    ∃ c : ℂ, ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l x = c • (1 : Matrix l.δ l.δ ℂ) := by
  choose c hc hξ using fun i => highestWeight_GL_one_eq_smul_one (l.hw i) (x (AutomorphicRepresentationsGL.coE i))
  choose c' hc' hξ' using fun i => highestWeight_GL_one_eq_smul_one (l.hw' i) (x (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)))
  refine ⟨∏ i, (c i * c' i), ?_⟩
  rw [← piKronecker_one₃]
  refine Matrix.ext fun p q => ?_
  show (∏ i, (l.ξ i (x (AutomorphicRepresentationsGL.coE i)) ⊗ₖ l.ξ' i (x (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)))) (p i) (q i)) = _
  simp only [tn, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hξ, hξ', Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem Rl_eq_smul_one_of_rank_eq_one {N : ℕ} (hN : N = 1) (l : ArtinGalois.RCt.WeightWithModels E N) (x : (E →+* ℂ) → GL (Fin N) ℂ) :
    ∃ c : ℂ, ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l x = c • (1 : Matrix l.δ l.δ ℂ) := by
  subst hN; exact Rl_eq_smul_one_of_rank_one l x
theorem ent_scalar' {N : ℕ} (hN : N = 1) (l : ArtinGalois.RCt.WeightWithModels E N) (x : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ Matrix.of (l.ent x) = c • (1 : Matrix l.δ l.δ ℂ) := by
  subst hN; exact ent_scalar l x

end wt

theorem W_eq {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) :
    ∃ r : ℂ, r ≠ 0 ∧ M.u.w.W g = r • Matrix.of (M.l.ent g) := by
  refine ⟨∏ i, ((‖(g i).val.det‖ ^ (-M.l.ex) : ℝ) : ℂ),
    Finset.prod_ne_zero_iff.2 fun i _ => Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos
      (norm_pos_iff.2 ((Matrix.isUnit_iff_isUnit_det _).1 (g i).isUnit).ne_zero) _).ne', ?_⟩
  refine Matrix.ext fun p q => ?_
  show (∏ i, (M.u.c i).W (g i) (p i) (q i)) = _
  simp only [M.u.cW]
  exact Finset.prod_mul_distrib

end ArtinGaloisProofs.CoefficientsAtInfinityIso

open ArtinGaloisProofs.CoefficientsAtInfinityIso in
theorem ArtinGalois.HarmonicFormComparison.coefficientIsoExists_holds : ArtinGalois.HarmonicFormComparison.CoefficientIsoExists := by
  unfold ArtinGalois.HarmonicFormComparison.CoefficientIsoExists
  intro B D j wt V _ _ σ ρi U Uw S f A _ hH M hwt ι hι
  obtain ⟨-, ⟨l, e, hla, he⟩, hE, -⟩ := hH
  obtain ⟨T, T', hT, hT', hTx⟩ := ent_iso M.hN l M.l (fun τ k => by rw [hwt, hla])
  let L : (l.δ → ℂ) ≃ₗ[ℂ] (M.l.δ → ℂ) := LinearEquiv.ofLinearMap T.mulVecLin T'.mulVecLin
    (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec, hT]) (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec, hT'])
  let ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ) := L.toLinearMap.comp e.toLinearMap
  have hev : ∀ v, ev v = T *ᵥ e v := fun v => rfl
  refine ⟨ev, (e.trans L).bijective, ?_⟩
  let y : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n → (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun g ι' => ArtinGaloisProofs.DeRhamAugmentation₂.rawH D ι' (ι (g, 1))
  have hy : ∀ g v, e (ρi (fun ι' => twistedInfiniteCoordinate D j ι' (ι (g, 1))) v) = ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l (y g) *ᵥ e v := fun g v => by
    rw [← rho_twT_eq_Rl_mulVec D j σ ρi hE l e he]
    rfl
  choose r hr0 hr using W_eq M
  by_cases hn : 0 < M.n
  · refine ⟨fun g => (r g)⁻¹, fun g v => ?_⟩
    have hR : ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l (y g) = Matrix.of (l.ent fun i => y g (AutomorphicRepresentationsGL.coE i)) := by
      rw [ArtinGaloisProofs.TotallyComplexHighestWeight.weightEntries_eq_tensor_kronecker]
      show AutomorphicCohomology.TensorUniformDenominator.tn _ = AutomorphicCohomology.TensorUniformDenominator.tn _
      congr 1
      funext i
      show _ ⊗ₖ l.ξ' i (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) _) = _
      rw [ArtinGaloisProofs.DeRhamAugmentation₂.rawH_cj_eq_map_conj D (AutomorphicRepresentationsGL.coE i) _ (ArtinGaloisProofs.DeRhamAugmentation₂.conjugate_eq_conjEmbedding D _).symm]
    have hgi : (fun i => ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (y g (AutomorphicRepresentationsGL.coE i))) = g := funext fun i => forced j M ι hι hn g i
    have key : (T *ᵥ (ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l (y g) *ᵥ e v) : M.l.δ → ℂ) =
        (r g)⁻¹ • ((r g • Matrix.of (M.l.ent g) : Matrix M.l.δ M.l.δ ℂ) *ᵥ (T *ᵥ e v)) := by
      rw [hR, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ (hr0 g), one_smul, Matrix.mulVec_mulVec,
        hTx, hgi, ← Matrix.mulVec_mulVec]
    rw [hev, hy, hr, hev]
    exact key
  · have h1 : D.N = 1 := by have := M.hN; omega
    choose a ha using fun g => Rl_eq_smul_one_of_rank_eq_one h1 l (y g)
    choose b hb0 hb using fun g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n => ent_scalar' (by omega) M.l g
    refine ⟨fun g => a g * (r g * b g)⁻¹, fun g v => ?_⟩
    have key : (T *ᵥ (ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l (y g) *ᵥ e v) : M.l.δ → ℂ) =
        (a g * (r g * b g)⁻¹) • ((r g • Matrix.of (M.l.ent g) : Matrix M.l.δ M.l.δ ℂ) *ᵥ (T *ᵥ e v)) := by
      rw [ha, hb, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (hr0 g) (hb0 g)), mul_one]
    rw [hev, hy, hr, hev]
    exact key
