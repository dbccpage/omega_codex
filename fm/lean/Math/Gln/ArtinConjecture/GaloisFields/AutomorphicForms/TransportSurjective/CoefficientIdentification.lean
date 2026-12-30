import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.TransportSurjective
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.CoefficientIsomorphism
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.IntertwiningDerivative
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CochainSurjectivityFrame

theorem mem_closure_powers_GL_complex {m d : ℕ} (hd : 0 < d) (a : GL (Fin m) ℂ) :
    a ∈ Subgroup.closure {x : GL (Fin m) ℂ | ∃ y, x = y ^ d} := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun A => ∀ h : GL (Fin m) ℂ, h.val = A → h ∈ Subgroup.closure {x : GL (Fin m) ℂ | ∃ y, x = y ^ d})
    a.val ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero ?_ ?_ ?_ a rfl
  · intro D hD h hh
    have hz : ∀ i, D i ≠ 0 := fun i hi => hD (by rw [Matrix.det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
    let z : Fin m → ℂ := fun i => D i ^ ((d : ℂ)⁻¹)
    have hzd : ∀ i, z i ^ d = D i := fun i => Complex.cpow_nat_inv_pow (D i) hd.ne'
    let y : GL (Fin m) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal z) (by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.2 fun i _ h0 => hz i ?_
      rw [← hzd i, h0, zero_pow hd.ne'])
    refine Subgroup.subset_closure ⟨y, Units.ext ?_⟩
    rw [hh, Units.val_pow_eq_pow_val]
    show _ = Matrix.diagonal z ^ d
    rw [Matrix.diagonal_pow]
    exact congrArg _ (funext fun i => (hzd i).symm)
  · intro t h hh
    obtain ⟨i, j, hij, c⟩ := t
    let y : GL (Fin m) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection i j (c / d)) (by
      rw [Matrix.det_transvection_of_ne i j hij]; exact one_ne_zero)
    refine Subgroup.subset_closure ⟨y, Units.ext ?_⟩
    rw [hh, Units.val_pow_eq_pow_val]
    show Matrix.transvection i j c = Matrix.transvection i j (c / d) ^ d
    have hp : ∀ k : ℕ, Matrix.transvection i j (c / d) ^ k = Matrix.transvection i j ((k : ℂ) * (c / d)) := by
      intro k
      induction k with
      | zero => simp [Matrix.transvection_zero]
      | succ k ih => rw [pow_succ, ih, Matrix.transvection_mul_transvection_same i j hij]; push_cast; ring_nf
    rw [hp, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hd.ne')]
  · intro A B hA hB ha hb h hh
    have e : h = Matrix.GeneralLinearGroup.mkOfDetNeZero A hA * Matrix.GeneralLinearGroup.mkOfDetNeZero B hB :=
      Units.ext hh
    rw [e]
    exact mul_mem (ha _ rfl) (hb _ rfl)

theorem genPi {I : Type} [Fintype I] {m d : ℕ} (hd : 0 < d) (g : I → GL (Fin m) ℂ) :
    g ∈ Subgroup.closure {x : I → GL (Fin m) ℂ | ∃ y, x = y ^ d} := by
  refine Subgroup.pi_mem_of_mulSingle_mem g fun i => ?_
  let f : GL (Fin m) ℂ →* (I → GL (Fin m) ℂ) := MonoidHom.mulSingle (fun _ : I => GL (Fin m) ℂ) i
  have h := Subgroup.mem_map_of_mem f (mem_closure_powers_GL_complex (d := d) hd (g i))
  rw [MonoidHom.map_closure] at h
  refine Subgroup.closure_mono ?_ h
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  exact ⟨f y, map_pow f y d⟩

theorem no_scalar {G : Type} [Group G] {δ : Type} [Fintype δ] [DecidableEq δ] (E : G →* Matrix δ δ ℂ)
    (P : (δ → ℂ) ≃ₗ[ℂ] (δ → ℂ)) (c : G → ℂ) (h : ∀ g v, P (E g *ᵥ v) = c g • (E g *ᵥ P v))
    (gen : ∀ d, 0 < d → ∀ g : G, g ∈ Subgroup.closure {x : G | ∃ y, x = y ^ d}) (g : G) (v : δ → ℂ) :
    P (E g *ᵥ v) = E g *ᵥ P v := by
  cases isEmpty_or_nonempty δ with
  | inl he => exact funext fun a => (he.false a).elim
  | inr hne =>
    let Q : Matrix δ δ ℂ := LinearMap.toMatrix' P.toLinearMap
    have hQ : ∀ w, Q *ᵥ w = P w := fun w => LinearMap.toMatrix'_mulVec P.toLinearMap w
    have hu : IsUnit Q := by
      refine ⟨⟨Q, LinearMap.toMatrix' P.symm.toLinearMap, ?_, ?_⟩, rfl⟩ <;>
        simp [Q, ← LinearMap.toMatrix'_comp]
    have hdQ : Q.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
    have hE : ∀ x, IsUnit (E x) := fun x => (Group.isUnit x).map E
    have hm : ∀ x, Q * E x = c x • (E x * Q) := fun x => by
      refine Matrix.ext_of_mulVec_single fun a => ?_
      rw [← Matrix.mulVec_mulVec, hQ, h, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hQ]
    have hd : ∀ x, c x ^ Fintype.card δ = 1 := fun x => by
      have h1 := congrArg Matrix.det (hm x)
      rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, mul_comm Q.det] at h1
      exact (mul_eq_right₀ (mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 (hE x)).ne_zero hdQ)).1 h1.symm
    have hne0 : ∀ x, E x * Q ≠ 0 := fun x => ((hE x).mul hu).ne_zero
    have hmul : ∀ x y, c (x * y) = c x * c y := fun x y => by
      refine smul_left_injective ℂ (hne0 (x * y)) ?_
      show c (x * y) • (E (x * y) * Q) = (c x * c y) • (E (x * y) * Q)
      rw [← hm, map_mul, ← mul_assoc, hm, Matrix.smul_mul, mul_assoc, hm, Matrix.mul_smul, smul_smul, mul_assoc]
    have h1 : c 1 = 1 := by
      refine smul_left_injective ℂ (hne0 1) ?_
      show c 1 • (E 1 * Q) = (1 : ℂ) • (E 1 * Q)
      rw [← hm, map_one, one_smul, mul_one, one_mul]
    have hc : c g = 1 := by
      refine Subgroup.closure_induction (p := fun x _ => c x = 1) ?_ h1 (fun x y _ _ hx hy => by rw [hmul, hx, hy, one_mul])
        (fun x _ hx => ?_) (gen _ (Fintype.card_pos (α := δ)) g)
      · rintro _ ⟨y, rfl⟩
        have hp : ∀ k : ℕ, c (y ^ k) = c y ^ k := by
          intro k
          induction k with
          | zero => simp [h1]
          | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
        rw [hp, hd]
      · have := hmul x x⁻¹
        rw [mul_inv_cancel, h1, hx, one_mul] at this
        exact this.symm
    rw [h, hc, one_smul]

open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} {D : Datum B} {V : Type} [AddCommGroup V] [Module ℂ V]
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
variable {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}

theorem W_K (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (hg : g ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) :
    M.u.w.W g = Matrix.of (M.l.ent g) := by
  refine Matrix.ext fun p q => ?_
  show (∏ i, (M.u.c i).W (g i) (p i) (q i)) = _
  have hu : ∀ i, ‖(g i).val.det‖ = 1 := fun i => by
    have h1 : (g i).valᴴ * (g i).val = 1 := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 ((Sym.pi_mem_K _ _ _ _).1 hg i)
    have h2 := congrArg (fun X : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ => ‖X.det‖) h1
    simp only [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, Matrix.det_one, norm_one] at h2
    nlinarith [norm_nonneg (g i).val.det]
  simp only [M.u.cW, hu, Real.one_rpow, Complex.ofReal_one, one_smul]
  rfl

theorem ev_0 {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} {wt : (D.K →+* ℂ) → Fin D.N → ℤ}
    (hW : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (hwt : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k))
    (hi : IsStandardIdentification j M ι) : ∃ e0 : V ≃ₗ[ℂ] (M.l.δ → ℂ), ∀ (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) v,
      e0 (ρi (fun ι' => twistedInfiniteCoordinate D j ι' (ι (g, 1))) v) = Matrix.of (M.l.ent g) *ᵥ e0 v := by
  obtain ⟨l, e, hla, he⟩ := hW
  have hn : 0 < M.n := by have := M.hN; have := B.h7; unfold Datum.N at *; omega
  obtain ⟨T, T', hT, hT', hTx⟩ := ArtinGaloisProofs.CoefficientsAtInfinityIso.ent_iso M.hN l M.l (fun τ k => by rw [hwt, hla])
  let L : (l.δ → ℂ) ≃ₗ[ℂ] (M.l.δ → ℂ) := LinearEquiv.ofLinearMap T.mulVecLin T'.mulVecLin
    (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec, hT]) (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec, hT'])
  let y : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n → (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun g ι' => ArtinGaloisProofs.DeRhamAugmentation₂.rawH D ι' (ι (g, 1))
  refine ⟨e.trans L, fun g v => ?_⟩
  have hy : e (ρi (fun ι' => twistedInfiniteCoordinate D j ι' (ι (g, 1))) v) = ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l (y g) *ᵥ e v := by
    rw [← ArtinGaloisProofs.CoefficientsAtInfinityIso.rho_twT_eq_Rl_mulVec D j σ ρi hE l e he]
    rfl
  have hR : ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l (y g) = Matrix.of (l.ent fun i => y g (AutomorphicRepresentationsGL.coE i)) := by
    rw [ArtinGaloisProofs.TotallyComplexHighestWeight.weightEntries_eq_tensor_kronecker]
    show AutomorphicCohomology.TensorUniformDenominator.tn _ = AutomorphicCohomology.TensorUniformDenominator.tn _
    congr 1
    funext i
    show _ ⊗ₖ l.ξ' i (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) _) = _
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.rawH_cj_eq_map_conj D (AutomorphicRepresentationsGL.coE i) _ (ArtinGaloisProofs.DeRhamAugmentation₂.conjugate_eq_conjEmbedding D _).symm]
  have hgi : (fun i => ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (y g (AutomorphicRepresentationsGL.coE i))) = g := funext fun i => ArtinGaloisProofs.CoefficientsAtInfinityIso.forced j M ι hi hn g i
  show T *ᵥ e (ρi (fun ι' => twistedInfiniteCoordinate D j ι' (ι (g, 1))) v) = Matrix.of (M.l.ent g) *ᵥ (T *ᵥ e v)
  rw [hy, hR, Matrix.mulVec_mulVec, hTx, hgi, ← Matrix.mulVec_mulVec]

theorem genGiN (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) (d : ℕ) (hd : 0 < d) (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) :
    g ∈ Subgroup.closure {x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n | ∃ y, x = y ^ d} :=
  genPi (I := (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I) (m := M.n + 1) hd g

theorem ev_K {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} {wt : (D.K →+* ℂ) → Fin D.N → ℤ}
    (hW : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (hwt : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k))
    (hi : IsStandardIdentification j M ι) {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)} (hev : IsCoefficientIntertwiner j M ρi ι ev) (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n)
    (hg : g ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) (v : V) :
    ev (ρi (fun ι' => twistedInfiniteCoordinate D j ι' (ι (g, 1))) v) = M.u.w.W g *ᵥ ev v := by
  obtain ⟨e0, h0⟩ := ev_0 hW hE hwt hi
  let F : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n →* (V →ₗ[ℂ] V) :=
    { toFun := fun g => ρi (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι g)
      map_one' := by rw [ArtinGaloisProofs.DeterminantTwistForms.Gc_one, map_one]
      map_mul' := fun g h => by rw [ArtinGaloisProofs.DeterminantTwistForms.Gc_mul, map_mul] }
  have hF : ∀ g v, e0 (F g v) = Matrix.of (M.l.ent g) *ᵥ e0 v := h0
  let E : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n →* Matrix M.l.δ M.l.δ ℂ :=
    { toFun := fun g => Matrix.of (M.l.ent g)
      map_one' := Matrix.ext_of_mulVec_single fun a => by
        have := hF 1 (e0.symm (Pi.single a 1))
        rw [map_one, Module.End.one_apply, e0.apply_symm_apply] at this
        exact this.symm.trans (Matrix.one_mulVec _).symm
      map_mul' := fun g h => Matrix.ext_of_mulVec_single fun a => by
        have := hF (g * h) (e0.symm (Pi.single a 1))
        rw [map_mul, Module.End.mul_apply, hF, hF, e0.apply_symm_apply] at this
        exact this.symm.trans (Matrix.mulVec_mulVec _ _ _) }
  have hent : ∀ g, E g = Matrix.of (M.l.ent g) := fun g => rfl
  obtain ⟨hb, χ, hχ⟩ := hev
  choose r hr0 hr using ArtinGaloisProofs.CoefficientsAtInfinityIso.W_eq M
  let P : (M.l.δ → ℂ) ≃ₗ[ℂ] (M.l.δ → ℂ) := e0.symm.trans (LinearEquiv.ofBijective ev hb)
  have hp : ∀ v, P (e0 v) = ev v := fun v => by
    show ev (e0.symm (e0 v)) = ev v
    rw [e0.symm_apply_apply]
  have hP : ∀ g w, P (E g *ᵥ w) = (χ g * r g) • (E g *ᵥ P w) := by
    intro g w
    obtain ⟨v, rfl⟩ := e0.surjective w
    rw [hent, ← hF, hp, hp]
    refine (hχ g v).trans ?_
    rw [hr, ← smul_smul]
    exact congrArg (χ g • ·) (Matrix.smul_mulVec (r g) (Matrix.of (M.l.ent g)) (ev v))
  have key := no_scalar E P (fun g => χ g * r g) hP (genGiN M) g (e0 v)
  rw [hent, ← hF, hp, hp, ← W_K g hg] at key
  exact key

end ArtinGaloisProofs.CochainSurjectivityFrame
