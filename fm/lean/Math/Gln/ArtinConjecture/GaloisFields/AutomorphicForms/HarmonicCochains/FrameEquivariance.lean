import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.MaximalCompactAction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.Injective
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CochainLevelInvariance
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem alt_expand {Mo N I : Type} [AddCommGroup Mo] [Module ℂ Mo] [AddCommGroup N] [Module ℂ N]
    [Fintype I] [LinearOrder I] {k : ℕ} (ω : Mo [⋀^Fin k]→ₗ[ℂ] N) (v : I → Mo) (a : Fin k → I → ℂ) :
    ω (fun m => ∑ i, a m i • v i) = ∑ T : {T : Finset I // T.card = k},
      (Matrix.of fun p q => a q (T.1.orderEmbOfFin T.2 p)).det • ω (fun m => v (T.1.orderEmbOfFin T.2 m)) := by
  let L : (I → ℂ) →ₗ[ℂ] Mo := ∑ i, (LinearMap.proj i).smulRight (v i)
  have hL : ∀ f, L f = ∑ i, f i • v i := fun f => by simp [L]
  let dt : {T : Finset I // T.card = k} → (I → ℂ) [⋀^Fin k]→ₗ[ℂ] ℂ := fun T =>
    (Matrix.detRowAlternating (R := ℂ) (n := Fin k)).compLinearMap (LinearMap.funLeft ℂ ℂ (T.1.orderEmbOfFin T.2))
  have hdt : ∀ T X, dt T X = (Matrix.of fun p q => X q (T.1.orderEmbOfFin T.2 p)).det := fun T X => by
    rw [← Matrix.det_transpose]; rfl
  let ψ : (I → ℂ) [⋀^Fin k]→ₗ[ℂ] N := ω.compLinearMap L -
    ∑ T, (LinearMap.toSpanSingleton ℂ N (ω fun m => v (T.1.orderEmbOfFin T.2 m))).compAlternatingMap (dt T)
  have hψ : ∀ X, ψ X = ω (fun m => L (X m)) - ∑ T, dt T X • ω (fun m => v (T.1.orderEmbOfFin T.2 m)) := fun X => by
    show ω (fun m => L (X m)) - (∑ T, (LinearMap.toSpanSingleton ℂ N (ω fun m => v (T.1.orderEmbOfFin T.2 m))).compAlternatingMap (dt T)) X = _
    congr 1
    exact map_sum (AddMonoidHom.mk' (fun ξ : (I → ℂ) [⋀^Fin k]→ₗ[ℂ] N => ξ X) fun _ _ => rfl) _ _
  have h0 : ψ = 0 := by
    refine ArtinGaloisProofs.CartanDecompositionInjectivity.alt_zero ψ (fun i => Pi.single i 1) (fun f => f = 0) (fun X ⟨m, hm⟩ => ψ.map_coord_zero m hm)
      (fun Z => ⟨0, Z, rfl, ?_⟩) fun P hP => ?_
    · rw [zero_add]; funext i; simp [Finset.sum_apply, Pi.single_apply]
    · rw [hψ, Finset.sum_eq_single ⟨P, hP⟩]
      · have e1 : (fun m => L (Pi.single (P.orderEmbOfFin hP m) 1)) = fun m => v (P.orderEmbOfFin hP m) := by
          funext m; rw [hL, Finset.sum_eq_single (P.orderEmbOfFin hP m)] <;> simp +contextual
        have e2 : (Matrix.of fun p q : Fin k => (Pi.single (P.orderEmbOfFin hP q) (1 : ℂ) : I → ℂ) (P.orderEmbOfFin hP p)) = 1 := by
          ext p q; simp [Pi.single_apply, Matrix.one_apply]
        rw [hdt, e2, Matrix.det_one, one_smul, e1, sub_self]
      · intro T _ hT
        obtain ⟨q, hq⟩ : ∃ q, P.orderEmbOfFin hP q ∉ T.1 := by
          by_contra h
          push Not at h
          refine hT (Subtype.ext (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [T.2, hP])).symm)
          obtain ⟨q, rfl⟩ : x ∈ Set.range (P.orderEmbOfFin hP) := by rw [Finset.range_orderEmbOfFin]; exact hx
          exact h q
        rw [hdt, Matrix.det_eq_zero_of_column_eq_zero q fun p => ?_, zero_smul]
        exact Pi.single_eq_of_ne (fun e => hq (by rw [← e]; exact Finset.orderEmbOfFin_mem _ _ _)) _
      · simp
  have := congrArg (fun ξ : (I → ℂ) [⋀^Fin k]→ₗ[ℂ] N => ξ a) h0
  simp only [hψ, hL, AlternatingMap.zero_apply, hdt] at this
  exact sub_eq_zero.1 this

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}
  {V : Type} [AddCommGroup V] [Module ℂ V] {wt : (D.K →+* ℂ) → Fin D.N → ℤ}
  {σ : Representation ℂ (GL (Fin D.N) D.K) V} {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
  {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)} {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D}
  {tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ} {U : Subgroup (GL (Fin D.N) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K))} {i : ℕ}

theorem TfQ_maximalCompact_equivariant (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (hι : IsStandardIdentification j M ι)
    (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) (hEv : IsCoefficientIntertwiner j M ρi ι ev) (hY : IsBasisVectorTransport j M ι Yf)
    (s : ℝ) (hs : ∀ x, tw x = ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s x) (ω : Om D j ρi U i)
    (k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k)) ⊗ₖ M.u.w.W k) *ᵥ TfQ M ι ev Yf tw i (ω : Alt D V i) (x.1 * k, x.2) =
      TfQ M ι ev Yf tw i (ω : Alt D V i) x := by
  have hki : k⁻¹ ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K := inv_mem hk
  have hxk : (x.1 * k, x.2) = x * ((k, 1) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) := Prod.ext rfl (mul_one x.2).symm
  have htw : tw (x.1 * k, x.2) = tw x := by rw [hs, hs, hxk, twistFactor_mul₂, twistFactor_maximalCompact s hk, mul_one]
  let u : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) → (ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) → ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ :=
    fun P y => if h : P.card = i then ev ((ω : Alt D V i) (fun m => Yf (P.orderEmbOfFin h m)) (ι y)) else 0
  have hu : ∀ y p, TfQ M ι ev Yf tw i (ω : Alt D V i) y p = tw y * u p.1 y p.2 := fun y p => by
    show (if h : p.1.card = i then _ else 0) = _
    simp only [u]
    split_ifs <;> simp
  have key : ∀ P, u P x = ∑ T, ((UnitaryBaseChange.Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k) P T : ℝ) : ℂ) • (M.u.w.W k *ᵥ u T (x.1 * k, x.2)) := by
    intro P
    by_cases hP : P.card = i
    swap
    · simp only [u, dif_neg hP]
      refine (Finset.sum_eq_zero fun T _ => ?_).symm
      by_cases hT : T.card = i
      · have : T.card ≠ P.card := fun e => hP (e.symm.trans hT)
        simp [UnitaryBaseChange.Lam, this]
      · simp [hT]
    have hinf : IsInfK D j (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k⁻¹) (ι (k⁻¹, 1)) :=
      ⟨fun a b => (congrArg (fun g : GL (Fin D.N) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) => g.val a b) (hι.fin1 k⁻¹)).trans Matrix.one_apply,
        fun _ => rfl⟩
    have e := ω.2.2.2.2 (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k⁻¹) (Gc_inUnitaryCompactSubgroup hι hki) (ι (k⁻¹, 1)) hinf
      (fun m => Yf (P.orderEmbOfFin hP m)) (ι (x.1 * k, x.2))
    rw [← map_mul, show ((x.1 * k, x.2) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) * (k⁻¹, 1) = x from
      Prod.ext (mul_inv_cancel_right _ _) (mul_one _)] at e
    rw [show (fun m => ad D (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k⁻¹) (Yf (P.orderEmbOfFin hP m))) = fun m => ∑ q,
      (((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k⁻¹ q (P.orderEmbOfFin hP m) : ℝ) : ℂ) • Yf q from
        funext fun m => ad_Gc_frame_eq_sum_adp hι hY hki _, alt_expand] at e
    have e' := congrArg ev e
    rw [chi_K hwt hE hι ha hEv hki] at e'
    have e'' := congrArg (fun z => M.u.w.W k *ᵥ z) e'
    simp only [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec] at e''
    refine Eq.trans (by simp only [u, dif_pos hP]; exact e''.symm) ?_
    rw [Finset.sum_apply, map_sum, Matrix.mulVec_sum]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun T : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) => T.card = i))
      (fun T _ hT => by simp [u, show ¬ T.card = i by simpa using hT]),
      Finset.sum_subtype _ (p := fun T : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) => T.card = i) (fun T => by simp)]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Pi.smul_apply, map_smul, Matrix.mulVec_smul]
    simp only [u, dif_pos T.2]
    congr 1
    obtain ⟨T, hT⟩ := T
    subst hP
    rw [UnitaryBaseChange.Sym.adp_inv_eq_transpose _ hk, UnitaryBaseChange.Lam, Matrix.of_apply, dif_pos hT, ← Complex.ofRealHom_eq_coe, RingHom.map_det]
    rw [← Matrix.det_transpose]
    rfl
  funext ⟨P, b⟩
  rw [hu, congrFun (key P) b, Finset.sum_apply, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, LocallySymmetricDeRham.complexify₂, Matrix.map_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, hu, htw]
  exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun b' _ => by ring

end ArtinGaloisProofs.CochainLevelInvariance
