import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.CentreLattice
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CentralOneFormRepresentative
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open ArtinGaloisProofs.StandardAdelicIdentification (iota)

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
variable (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) {j : DworkFamily.St.Qb →+* ℂ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {wt : (D.K →+* ℂ) → Fin D.N → ℤ}
  {σ : Representation ℂ (GL (Fin D.N) D.K) V} {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}

def rW : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n →* ℂ where
  toFun g := ∏ i, ((‖(g i).val.det‖ ^ (-M.l.ex) : ℝ) : ℂ)
  map_one' := by simp
  map_mul' g h := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.mul_apply, Units.val_mul, Matrix.det_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Complex.ofReal_mul]

def Ent (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) : Matrix (ArtinGalois.ArchimedeanStandardDatum.δN M.l) (ArtinGalois.ArchimedeanStandardDatum.δN M.l) ℂ := Matrix.of (M.l.ent g)

theorem W_eq_rW_smul_Ent (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) : M.u.w.W g = rW M g • Ent M g := by
  refine Matrix.ext fun p q => ?_
  show (∏ i, (M.u.c i).W (g i) (p i) (q i)) = _
  simp only [M.u.cW]
  exact Finset.prod_mul_distrib

theorem W_det (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) : (M.u.w.W g).det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det ((map_mul M.u.w.W g g⁻¹).symm.trans (by rw [mul_inv_cancel, map_one]))
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

theorem gi_eq (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (i : AutomorphicRepresentationsGL.CP D.K) :
    ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (iota M (g, 1))) = g i := by
  have hp : plQ (AutomorphicRepresentationsGL.coE i) = i := Subtype.ext (InfinitePlace.mk_embedding i.1)
  show ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (Matrix.GeneralLinearGroup.map
    ((ext D (AutomorphicRepresentationsGL.coE i)).comp ((Pi.evalRingHom _ (InfinitePlace.mk (AutomorphicRepresentationsGL.coE i))).comp (RingHom.fst _ _))) (iota M (g, 1))) = _
  rw [ArtinGaloisProofs.StandardAdelicIdentification.twc_eq_ite_map_co, if_pos (by rw [hp]), ArtinGaloisProofs.StandardAdelicIdentification.key_inf, hp]

theorem ev_model (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) :
    ∃ e0 : V ≃ₗ[ℂ] ((ArtinGalois.ArchimedeanStandardDatum.δN M.l) → ℂ), ∀ g v,
      e0 (ρi (fun ι' => twistedInfiniteCoordinate D j ι' (iota M (g, 1))) v) = Ent M g *ᵥ e0 v := by
  obtain ⟨l, e, hla, he⟩ := hwt
  obtain ⟨T, T', hT, hT', hTx⟩ := ArtinGaloisProofs.CoefficientsAtInfinityIso.ent_iso M.hN l M.l (fun τ k => by rw [ha, hla])
  let L : (l.δ → ℂ) ≃ₗ[ℂ] ((ArtinGalois.ArchimedeanStandardDatum.δN M.l) → ℂ) := LinearEquiv.ofLinearMap T.mulVecLin T'.mulVecLin
    (LinearMap.ext fun v => (Matrix.mulVec_mulVec v T T').trans ((congrArg (fun X => X *ᵥ v) hT).trans (Matrix.one_mulVec v)))
    (LinearMap.ext fun v => (Matrix.mulVec_mulVec v T' T).trans ((congrArg (fun X => X *ᵥ v) hT').trans (Matrix.one_mulVec v)))
  refine ⟨e.trans L, fun g v => ?_⟩
  let y : (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun ι' => ArtinGaloisProofs.DeRhamAugmentation₂.rawH D ι' (iota M (g, 1))
  show T *ᵥ e (ρi (fun ι' => twistedInfiniteCoordinate D j ι' (iota M (g, 1))) v) = _ *ᵥ (T *ᵥ e v)
  have hy : e (ρi (fun ι' => twistedInfiniteCoordinate D j ι' (iota M (g, 1))) v) = ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l y *ᵥ e v := by
    rw [← ArtinGaloisProofs.CoefficientsAtInfinityIso.rho_twT_eq_Rl_mulVec D j σ ρi hE l e he]; rfl
  have hR : ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l y = Matrix.of (l.ent fun i => y (AutomorphicRepresentationsGL.coE i)) := by
    rw [ArtinGaloisProofs.TotallyComplexHighestWeight.weightEntries_eq_tensor_kronecker]
    show AutomorphicCohomology.TensorUniformDenominator.tn _ = AutomorphicCohomology.TensorUniformDenominator.tn _
    congr 1
    funext i
    show _ ⊗ₖ l.ξ' i (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) _) = _
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.rawH_cj_eq_map_conj D (AutomorphicRepresentationsGL.coE i) _ (ArtinGaloisProofs.DeRhamAugmentation₂.conjugate_eq_conjEmbedding D _).symm]
  rw [hy, hR, Matrix.mulVec_mulVec, hTx, show (fun i => ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (y (AutomorphicRepresentationsGL.coE i))) = g from funext (gi_eq M g),
    ← Matrix.mulVec_mulVec]
  rfl

variable {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)}

theorem chi_eq (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k))
    (hb : Function.Bijective ev) {χ : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n → ℂ}
    (hχ : ∀ g v, ev (ρi (fun ι' => twistedInfiniteCoordinate D j ι' (iota M (g, 1))) v) = χ g • (M.u.w.W g *ᵥ ev v)) (b : ArtinGalois.ArchimedeanStandardDatum.δN M.l)
    (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) : χ g * rW M g = 1 := by
  obtain ⟨v0, hv0⟩ := hb.2 (Pi.single b 1)
  obtain ⟨e0, he0⟩ := ev_model M hwt hE ha
  have hne : ∀ g, M.u.w.W g *ᵥ ev v0 ≠ 0 := fun g h => by
    have h2 := Matrix.eq_zero_of_mulVec_eq_zero (W_det M g) h
    rw [hv0] at h2
    simpa using congrFun h2 b
  have hone : χ 1 = 1 := by
    have h := hχ 1 v0
    have e : (fun ι' => twistedInfiniteCoordinate D j ι' (iota M (1, 1))) = 1 := funext fun τ => ArtinGaloisProofs.StandardAdelicIdentification.twc_iota_one_eq_one M j 1 τ
    rw [e, map_one, Module.End.one_apply, map_one, Matrix.one_mulVec, hv0] at h
    simpa using (congrFun h b).symm
  have hmul : ∀ g h, χ (g * h) = χ g * χ h := fun g h => by
    have e : (fun ι' => twistedInfiniteCoordinate D j ι' (iota M (g * h, 1))) =
        (fun ι' => twistedInfiniteCoordinate D j ι' (iota M (g, 1))) * fun ι' => twistedInfiniteCoordinate D j ι' (iota M (h, 1)) := by
      funext τ
      rw [Pi.mul_apply, ← ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_mul, ← map_mul, Prod.mk_mul_mk, mul_one]
    have h1 := hχ (g * h) v0
    rw [e, map_mul, Module.End.mul_apply, hχ, hχ, Matrix.mulVec_smul, smul_smul, map_mul, Matrix.mulVec_mulVec] at h1
    refine (smul_left_injective ℂ (?_ : (M.u.w.W g * M.u.w.W h) *ᵥ ev v0 ≠ 0) h1).symm
    rw [← map_mul]; exact hne _
  let ε : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n →* ℂ :=
    { toFun := fun g => χ g * rW M g, map_one' := by rw [hone, map_one, one_mul]
      map_mul' := fun g h => by rw [hmul, map_mul]; ring }
  let L : ((ArtinGalois.ArchimedeanStandardDatum.δN M.l) → ℂ) →ₗ[ℂ] ((ArtinGalois.ArchimedeanStandardDatum.δN M.l) → ℂ) := ev.comp e0.symm.toLinearMap
  have hL : Function.Bijective L := hb.comp e0.symm.bijective
  have hdet : (LinearMap.toMatrix' L).det ≠ 0 := by
    rw [LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective L hL)).ne_zero
  have hroot : ∀ g, ε g ^ Fintype.card (ArtinGalois.ArchimedeanStandardDatum.δN M.l) = 1 := fun g => by
    have key : LinearMap.toMatrix' L * Ent M g = ε g • (Ent M g * LinearMap.toMatrix' L) := by
      refine Matrix.ext_of_mulVec_single fun k => ?_
      rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
        LinearMap.toMatrix'_mulVec]
      show ev (e0.symm _) = ε g • (_ *ᵥ ev (e0.symm _))
      have h := hχ g (e0.symm (Pi.single k 1))
      rw [show e0.symm (Ent M g *ᵥ Pi.single k 1) = ρi (fun ι' => twistedInfiniteCoordinate D j ι' (iota M (g, 1))) (e0.symm (Pi.single k 1))
        from e0.injective (by rw [e0.apply_symm_apply, he0, e0.apply_symm_apply]), h, W_eq_rW_smul_Ent, Matrix.smul_mulVec, smul_smul]
      rfl
    have h0 : (Ent M g).det ≠ 0 := fun h => W_det M g (by rw [W_eq_rW_smul_Ent, Matrix.det_smul, h, mul_zero])
    have h2 := congrArg Matrix.det key
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul, mul_comm (Ent M g).det] at h2
    exact (mul_right_cancel₀ (mul_ne_zero hdet h0) ((one_mul _).trans h2)).symm
  have hm : Fintype.card (ArtinGalois.ArchimedeanStandardDatum.δN M.l) ≠ 0 := (Fintype.card_pos_iff.2 ⟨b⟩).ne'
  suffices hε : ∀ (p : AutomorphicRepresentationsGL.CP D.K) (x : GL (Fin (M.n + 1)) ℂ), ε (Pi.mulSingle p x) = 1 by
    show ε g = 1
    let ε' : (AutomorphicRepresentationsGL.CP D.K → GL (Fin (M.n + 1)) ℂ) →* ℂ := ε
    show ε' g = 1
    rw [← Finset.noncommProd_mulSingle (M := fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (M.n + 1)) ℂ) g]
    refine (Finset.map_noncommProd Finset.univ (fun i => Pi.mulSingle i (g i)) _ ε').trans ?_
    exact (Finset.noncommProd_eq_pow_card _ _ _ 1 fun p _ => hε p _).trans (one_pow _)
  intro p x
  obtain ⟨y, rfl⟩ := (ArtinGaloisProofs.StandardAdelicIdentification.cE M.hN ℂ).surjective x
  let f : GL (Fin D.N) ℂ →* ℂ :=
    ε.comp ((MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (M.n + 1)) ℂ) p).comp (ArtinGaloisProofs.StandardAdelicIdentification.cE M.hN ℂ).toMonoidHom)
  show f y = 1
  induction ArtinGaloisProofs.DeRhamAugmentation₂.gen D y using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨X, rfl⟩ := hx
    have : ∀ k : ℕ, eU D ((k : ℂ) • ((Fintype.card (ArtinGalois.ArchimedeanStandardDatum.δN M.l) : ℂ)⁻¹ • X)) =
        eU D ((Fintype.card (ArtinGalois.ArchimedeanStandardDatum.δN M.l) : ℂ)⁻¹ • X) ^ k := fun k => by
      induction k with
      | zero => rw [Nat.cast_zero, zero_smul, ArtinGaloisProofs.DeRhamAugmentation₂.expUnit_zero₄, pow_zero]
      | succ k ih => rw [Nat.cast_succ, ArtinGaloisProofs.DeRhamAugmentation₂.eU_add_smul_eq_mul, ih, one_smul, pow_succ]
    have h := this (Fintype.card (ArtinGalois.ArchimedeanStandardDatum.δN M.l))
    rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)] at h
    rw [h, map_pow]
    exact hroot _
  | one => exact map_one f
  | mul a b _ _ ha hb => rw [map_mul, ha, hb, one_mul]
  | inv a _ ha =>
    have h := map_mul f a⁻¹ a
    rw [inv_mul_cancel, map_one, ha, mul_one] at h
    exact h.symm

end ArtinGaloisProofs.CentralOneFormRepresentative
