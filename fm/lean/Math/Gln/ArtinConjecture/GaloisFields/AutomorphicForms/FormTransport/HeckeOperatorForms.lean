import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.HeckeEquivariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeChainMap.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.TangentBasis
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.Model
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.EigenclassLemmas
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.FormTransportHeckeEquivariance
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP

section gen
variable {G G' H : Type} [Group G] [Group G'] [Group H] {N : Type} [AddCommGroup N] [Module ℂ N]

theorem transl_map (p : G' →* G) (x : MonoidAlgebra ℂ G') (f : G → N) :
    ArithmeticGroupCohomology.transl N (MonoidAlgebra.mapDomain p x) f 1 = ArithmeticGroupCohomology.transl N x (fun y => f (p y)) 1 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [MonoidAlgebra.mapDomain_add, ha, hb]
  | single h c => simp [MonoidAlgebra.mapDomain_single, ArithmeticGroupCohomology.transl_single]

theorem transl_comp {N' : Type} [AddCommGroup N'] [Module ℂ N'] (L : N →ₗ[ℂ] N') (x : MonoidAlgebra ℂ G) (f : G → N) :
    ArithmeticGroupCohomology.transl N' x (fun y => L (f y)) 1 = L (ArithmeticGroupCohomology.transl N x f 1) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]

theorem dbl_congr (j : H →* G) (K : Subgroup H) (δ : H) (hf : (MulAction.orbit K (δ : H ⧸ K)).Finite)
    (f f' : G → N) (h : ∀ r, f (j r) = f' (j r)) :
    ArithmeticGroupCohomology.transl N (ArithmeticGroupCohomology.dbl ℂ j K δ) f 1 = ArithmeticGroupCohomology.transl N (ArithmeticGroupCohomology.dbl ℂ j K δ) f' 1 := by
  rw [ArtinGaloisProofs.l1a.dbl_map j K δ hf, transl_map, transl_map]
  simp only [h]

theorem triv_pull (p : G' →* G) (q : G →* G') (hpq : ∀ x, p (q x) = x) (K : Subgroup G) (L : ArithmeticGroupCohomology.Level ℂ G)
    (hL : L = ArithmeticGroupCohomology.Level.triv ℂ K) (f : G' → N) (hf : f ∈ (LocallySymmetricDeRham.pullLev p L).sub N) (k : G) (hk : k ∈ K) (g : G) :
    f (q (g * k)) = f (q g) := by
  subst hL
  have m : q k ∈ (LocallySymmetricDeRham.pullLev p (ArithmeticGroupCohomology.Level.triv ℂ K)).K := by
    show p (q k) ∈ K
    rw [hpq]; exact hk
  rw [map_mul]
  exact (hf ⟨q k, m⟩ (q g)).trans (one_smul ℂ _)

theorem triv_sub (K : Subgroup G) (L : ArithmeticGroupCohomology.Level ℂ G) (hL : L = ArithmeticGroupCohomology.Level.triv ℂ K) (f : G → N)
    (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) : f ∈ L.sub N := by
  subst hL
  exact fun k g => (hf k.1 k.2 g).trans (one_smul ℂ _).symm
end gen

section cg
variable {E : Type} [Field E] [NumberField E]

theorem dbl_cG {N n : ℕ} (h : N = n + 1) (w : RamanujanSelberg.Pl E) (k : ℕ) :
    ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (UnitaryTraceFormula.tk w (n + 1) k) =
      MonoidAlgebra.mapDomain (ArtinGalois.HarmonicCochainModel.cG h _) (ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (UnitaryTraceFormula.tk w N k)) := by
  subst h
  rw [ArtinGaloisProofs.c1.cG_id]
  generalize ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (UnitaryTraceFormula.tk w (n + 1) k) = x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, ← ha, ← hb]
  | single g c => simp [MonoidAlgebra.mapDomain_single]

theorem cG_loc {N n : ℕ} (h : N = n + 1) (w : RamanujanSelberg.Pl E) (r : GL (Fin N) (w.adicCompletion E)) :
    ArtinGalois.HarmonicCochainModel.cG h _ (ArithmeticGroupCohomology.localToAdelicGL w r) = ArithmeticGroupCohomology.localToAdelicGL w (ArtinGalois.HarmonicCochainModel.cG h _ r) := by
  subst h
  simp [ArtinGaloisProofs.c1.cG_id]
end cg

section main
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A} {j : DworkFamily.St.Qb →+* ℂ}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}

theorem twistedComponent_one (hι : IsStandardIdentification j M ι) (ι' : D.K →+* ℂ) : twistedInfiniteCoordinate D j ι' 1 = 1 := by
  have h := hι.inf1 1 ι'
  rwa [← Prod.one_eq_mk, map_one] at h

theorem finA_mul (u v : FiniteAdelicGL₁₁ D) : adelicOfFinitePart D (u * v) = adelicOfFinitePart D u * adelicOfFinitePart D v :=
  ArtinGaloisProofs.CochainHeckeDifferential.ext_parts D (by simp only [map_mul, ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift, mul_one])
    (by simp only [map_mul, ArtinGaloisProofs.CochainHeckeDifferential.finitePart_finiteAdelicLift])

theorem iota_loc (hι : IsStandardIdentification j M ι) (w : RamanujanSelberg.Pl D.K) (t : GL (Fin D.N) (w.adicCompletion D.K)) :
    ι (1, hwQ M w t) = adelicOfFinitePart D (ArithmeticGroupCohomology.localToAdelicGL w t) := by
  have hf : adelicFinitePart D (ι (1, hwQ M w t)) = ArithmeticGroupCohomology.localToAdelicGL w t := ArtinGaloisProofs.c1.t_loc D (hι.loc w t).1 (hι.loc w t).2
  refine ArtinGaloisProofs.TangentBasisAtEmbeddings.eq_ext D j (fun a b => ?_) fun ι' _ => ?_
  · rw [← ArtinGaloisProofs.CochainHeckeDifferential.finitePart_apply_eq_snd, ← ArtinGaloisProofs.CochainHeckeDifferential.finitePart_apply_eq_snd, hf, ArtinGaloisProofs.CochainHeckeDifferential.finitePart_finiteAdelicLift]
  · rw [hι.inf1]
    have e := ArtinGaloisProofs.CochainHeckeDifferential.twistedCoord_mul_of_infinitePart_eq_one D j ι' 1 (adelicOfFinitePart D (ArithmeticGroupCohomology.localToAdelicGL w t)) (ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift D _)
    rw [one_mul] at e
    rw [e, twistedComponent_one hι]

def q0 (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) : ArithmeticGroupCohomology.GLa D.K (M.n + 1) →* AutomorphicCohomology.GfN D.K M.n :=
  (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.symm.toMonoidHom

theorem eN_q0_eq_self (g : ArithmeticGroupCohomology.GLa D.K (M.n + 1)) : AutomorphicCohomology.eN D.K M.n (q0 M g) = g :=
  (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.apply_symm_apply g

theorem finiteAdelic_leftInverse (g : AutomorphicCohomology.GfN D.K M.n) : q0 M (AutomorphicCohomology.eN D.K M.n g) = g :=
  (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.symm_apply_apply g

theorem tw_mul (s : ℝ) (tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ)
    (htw : ∀ x, tw x = (((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm x))) ^ s : ℝ) : ℂ))
    (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) (g : ArithmeticGroupCohomology.GLa D.K (M.n + 1)) :
    tw (x.1, x.2 * q0 M g) = tw x * (AutomorphicCohomology.TwistCharacterVanishing.nuH D.K (M.n + 1) s g : ℂ) := by
  have e0 : (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm (1, q0 M g) = ((1, g) : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1))) := by
    refine Prod.ext ?_ ?_
    · exact map_one (ArtinGalois.ArchimedeanStandardDatum.eI (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n) 1).symm
    · exact eN_q0_eq_self g
  have e1 : ((x.1, x.2 * q0 M g) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) = x * (1, q0 M g) :=
    Prod.ext (mul_one _).symm rfl
  rw [htw, htw, ArtinGaloisProofs.t5_a2i.nu_val, e1, map_mul, e0, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃,
    Real.mul_rpow (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le, Complex.ofReal_mul]

theorem TfQ_hecke_operator_eq_heck_TfQ {V : Type} [AddCommGroup V] [Module ℂ V] {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
    {U : Subgroup (FiniteAdelicGL₁₁ D)} (hU : U = ArithmeticGroupCohomology.prodGL Uw) (hι : IsStandardIdentification j M ι) (ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ))
    (Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D) (tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ)
    (htw : ∀ x, tw x = (((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm x))) ^ (M.l.ex / 2) : ℝ) : ℂ))
    (p : {v // v ∉ M.S0} × Fin (M.n + 1)) (hw : Uw p.1.1 = SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin D.N))
    (i : ℕ) (ω : Om D j ρi U i) {Γ : Subgroup (ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n)}
    (hF : AutomorphicCohomology.IsEquivariantForm M.u.w Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (TfQ M ι ev Yf tw i ω))
    (v : Alt D V i) (hv : IsHeckeImageCochain D U (ArithmeticGroupCohomology.localToAdelicGL p.1.1 (UnitaryTraceFormula.tk p.1.1 D.N (p.2.val + 1))) (ω : Alt D V i) v) :
    TfQ M ι ev Yf tw i v = AutomorphicCohomology.heckeActionForm (M.a'.op (MvPolynomial.X p)) (TfQ M ι ev Yf tw i ω) := by
  funext x
  set c := TfQ M ι ev Yf tw i (ω : Alt D V i) with hc
  set ν : ArithmeticGroupCohomology.GLa D.K (M.n + 1) →* ℂˣ := AutomorphicCohomology.TwistCharacterVanishing.nuH D.K (M.n + 1) (-M.l.ex / 2) with hν
  let f : ArithmeticGroupCohomology.GLa D.K (M.n + 1) → (Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ) := fun g => c (x.1, x.2 * q0 M g)
  have h1 : AutomorphicCohomology.heckeActionForm (M.a'.op (MvPolynomial.X p)) c x = ArithmeticGroupCohomology.transl _ (AutomorphicCohomology.CharacterTwistCohomology.twist ν (M.a.op (MvPolynomial.X p))) f 1 := by
    rw [← AutomorphicCohomology.GroupAlgebraIdealTwist.map_twist (AutomorphicCohomology.eN D.K M.n) (fun a b e => by rw [← finiteAdelic_leftInverse a, e, finiteAdelic_leftInverse]) (fun g => ⟨_, eN_q0_eq_self g⟩) ν
      (M.a.op (MvPolynomial.X p)) (M.a'.op (MvPolynomial.X p)) fun g => M.ha' _ g, transl_map]
    show ArithmeticGroupCohomology.transl _ _ (fun y => c (x.1, y)) x.2 = _
    simp only [f, finiteAdelic_leftInverse]
    rw [ArithmeticGroupCohomology.transl_left _ _ (fun y => c (x.1, y)) x.2 1, mul_one]
  let H : ArithmeticGroupCohomology.GLa D.K (M.n + 1) → (Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ) := fun g => (ν g : ℂ) • f g
  have h2 : ArithmeticGroupCohomology.transl _ (AutomorphicCohomology.CharacterTwistCohomology.twist ν (M.a.op (MvPolynomial.X p))) f 1 =
      ArithmeticGroupCohomology.transl _ (M.a.op (MvPolynomial.X p)) H 1 := by
    have e := AutomorphicCohomology.CharacterTwistCohomology.transl_twist ν⁻¹ (M.a.op (MvPolynomial.X p)) H 1
    rw [show ν⁻¹⁻¹ = ν from inv_inv ν, map_one, Units.val_one, one_smul] at e
    rw [← e]
    refine congrArg (fun F => ArithmeticGroupCohomology.transl _ _ F 1) (funext fun y => ?_)
    show f y = ((ν⁻¹ y : ℂˣ) : ℂ) • (ν y : ℂ) • f y
    rw [smul_smul, MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hH : H ∈ M.L.sub _ := by
    refine triv_sub _ _ M.hL H fun k hk g => ?_
    have hk' : k ∈ M.L.K := M.hL ▸ hk
    show (ν (g * k) : ℂ) • f (g * k) = (ν g : ℂ) • f g
    rw [map_mul, show ν k = 1 from ArtinGaloisProofs.t5_a2i.nu_lev M.hLev _ k hk', mul_one]
    congr 1
    show c (x.1, x.2 * q0 M (g * k)) = c (x.1, x.2 * q0 M g)
    refine triv_pull (AutomorphicCohomology.eN D.K M.n) (q0 M) eN_q0_eq_self _ M.L M.hL (fun y => c (x.1, x.2 * y)) (fun u y => ?_) k hk g
    show c (x.1, x.2 * (y * u.1)) = _
    rw [← mul_assoc]
    exact hF.lev u (x.1, x.2 * y)
  have h3 : ArithmeticGroupCohomology.transl _ (M.a.op (MvPolynomial.X p)) H 1 =
      ArithmeticGroupCohomology.transl _ (ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL p.1.1) (SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin (M.n + 1))) (UnitaryTraceFormula.tk p.1.1 (M.n + 1) (p.2.val + 1))) H 1 :=
    congrFun (ArithmeticGroupCohomology.Level.Act.congr _ (M.sph p) hH) 1
  have hfin : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin D.N)) (UnitaryTraceFormula.tk p.1.1 D.N (p.2.val + 1) : GL (Fin D.N) _ ⧸
      SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin D.N))).Finite := ArtinGaloisProofs.l1a.orb_fin _ _ (ArtinGaloisProofs.l1a.heckeElement_offDiag_eq_zero _ _)
  let Y : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l → (V →ₗ[ℂ] ℂ) := fun q =>
    tw x • (LinearMap.proj q.2).comp ev
  rw [h1, h2, h3, dbl_cG M.hN, transl_map]
  funext q
  rw [show ∀ F : FiniteAdelicGL₁₁ D → (Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ), ∀ z : MonoidAlgebra ℂ (FiniteAdelicGL₁₁ D),
    ArithmeticGroupCohomology.transl _ z F 1 q = ArithmeticGroupCohomology.transl ℂ z (fun y => F y q) 1 from
      fun F z => ((transl_comp (LinearMap.proj q) z F)).symm]
  by_cases hq : q.1.card = i
  · let Xq : Fin i → ComplexLieAlgebraCoordinates D := fun m => Yf (q.1.orderEmbOfFin hq m)
    have hinv : ∀ u ∈ U, ∀ g, (ω : Alt D V i) Xq (ι x * adelicOfFinitePart D (g * u)) = (ω : Alt D V i) Xq (ι x * adelicOfFinitePart D g) := by
      intro u hu g
      rw [finA_mul, ← mul_assoc]
      exact ω.2.2.2.1 Xq u hu _ _ (ArtinGaloisProofs.CochainHeckeDifferential.isFinPartA_finiteAdelicLift D u)
    rw [dbl_congr _ _ _ hfin _ (fun y => Y q ((ω : Alt D V i) Xq (ι x * adelicOfFinitePart D y))) fun r => ?_, transl_comp,
      ArtinGaloisProofs.l1a.sum_doubleCoset_eq_sum_orbit Uw p.1.1 hw _ hfin U (fun g => by rw [hU]) _ hinv]
    · simp only [one_mul]
      rw [← hv Xq (ι x)]
      show (if h : q.1.card = i then _ else 0) = _
      rw [dif_pos hq]
      simp [Y, Xq]
    · show (ν (ArtinGalois.HarmonicCochainModel.cG M.hN _ (ArithmeticGroupCohomology.localToAdelicGL p.1.1 r)) : ℂ) * c (x.1, x.2 * q0 M (ArtinGalois.HarmonicCochainModel.cG M.hN _ (ArithmeticGroupCohomology.localToAdelicGL p.1.1 r))) q = _
      set g := ArtinGalois.HarmonicCochainModel.cG M.hN _ (ArithmeticGroupCohomology.localToAdelicGL p.1.1 r) with hg
      have e1 : ι (x.1, x.2 * q0 M g) = ι x * adelicOfFinitePart D (ArithmeticGroupCohomology.localToAdelicGL p.1.1 r) := by
        rw [← iota_loc hι, ← map_mul, hg, cG_loc]
        exact congrArg ι (Prod.ext (mul_one _).symm rfl)
      show (ν g : ℂ) * (if h : q.1.card = i then tw (x.1, x.2 * q0 M g) *
        ev ((ω : Alt D V i) (fun m => Yf (q.1.orderEmbOfFin h m)) (ι (x.1, x.2 * q0 M g))) q.2 else 0) = _
      rw [dif_pos hq, e1, tw_mul _ tw htw]
      have e2 : (ν g : ℂ) * (AutomorphicCohomology.TwistCharacterVanishing.nuH D.K (M.n + 1) (M.l.ex / 2) g : ℂ) = 1 := by
        rw [hν, neg_div, ArtinGaloisProofs.t5_a2i.nu_neg, MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      show _ = tw x • ev ((ω : Alt D V i) Xq (ι x * adelicOfFinitePart D (ArithmeticGroupCohomology.localToAdelicGL p.1.1 r))) q.2
      rw [smul_eq_mul]
      linear_combination (tw x * ev ((ω : Alt D V i) Xq (ι x * adelicOfFinitePart D (ArithmeticGroupCohomology.localToAdelicGL p.1.1 r))) q.2) * e2
  · rw [dbl_congr _ _ _ hfin _ (fun _ => 0) fun r => ?_]
    · show (if h : q.1.card = i then _ else 0) = _
      rw [dif_neg hq]
      exact (congrFun (map_zero (ArithmeticGroupCohomology.transl ℂ _)) 1).symm
    · show (ν _ : ℂ) * (if h : q.1.card = i then _ else 0) = (0 : ℂ)
      rw [dif_neg hq, mul_zero]

end main
end ArtinGaloisProofs.FormTransportHeckeEquivariance
