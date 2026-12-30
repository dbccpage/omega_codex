import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.ZeroExponent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.InflationEigenspaces
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory groupCohomology
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
open ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.c4
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open AutomorphicCohomology (eN GfN pulledBackGeneralLinearLevel matRep standardParabolic)
open AutomorphicCohomology.CohomologyPullbackLevel (phi transl_phi)
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)

abbrev ee : GfN D.K M.n ≃* ArithmeticGroupCohomology.GLa D.K (M.n + 1) := (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv

theorem a'_op (h : M.l.ex = 0) (t : M.T) : M.a'.op t = phi (ee M) (M.a.op t) := by
  ext g
  show (M.a'.op t).coeff g = (phi (ee M) (M.a.op t)).coeff g
  rw [M.ha' t g, h, MonoidAlgebra.coeff_domCongr, neg_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, mul_one]
  rfl

def pull (h : M.l.ex = 0) :
    ArithmeticGroupCohomology.Fn M.a (M.l.δ → ℂ) →ₗ[M.T] ArithmeticGroupCohomology.Fn M.a' (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ) where
  toFun f := ⟨fun g => f.val (ee M g), fun k g => by
    have := f.2 ⟨ee M k.1, k.2⟩ (ee M g)
    show f.val (ee M (g * k.1)) = _
    rw [map_mul]
    exact this⟩
  map_add' _ _ := ArithmeticGroupCohomology.Fn.ext fun g => rfl
  map_smul' t f := ArithmeticGroupCohomology.Fn.ext fun g => by
    show ArithmeticGroupCohomology.transl _ (M.a.op t) f.val (ee M g) = ArithmeticGroupCohomology.transl _ (M.a'.op t) (fun y => f.val (ee M y)) g
    rw [a'_op M h t]
    exact (transl_phi (ee M) (M.a.op t) f.val g).symm

theorem pull_bij (h : M.l.ex = 0) : Function.Bijective (pull M h) := by
  refine ⟨fun f f' e => ArithmeticGroupCohomology.Fn.ext fun g => ?_, fun F => ?_⟩
  · have := congrArg (fun u : ArithmeticGroupCohomology.Fn M.a' (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ) => u.val ((ee M).symm g)) e
    change f.val (ee M ((ee M).symm g)) = f'.val (ee M ((ee M).symm g)) at this
    rwa [(ee M).apply_symm_apply] at this
  · refine ⟨⟨fun g => F.val ((ee M).symm g), fun k g => ?_⟩, ?_⟩
    · have hk : (ee M).symm k.1 ∈ (pulledBackGeneralLinearLevel M.L).K := by
        show ee M ((ee M).symm k.1) ∈ M.L.K
        rw [(ee M).apply_symm_apply]; exact k.2
      have := F.2 ⟨(ee M).symm k.1, hk⟩ ((ee M).symm g)
      show F.val ((ee M).symm (g * k.1)) = _
      rw [map_mul]
      refine this.trans ?_
      congr 2
      show M.L.χ _ = M.L.χ k
      congr 1
      exact Subtype.ext ((ee M).apply_symm_apply k.1)
    · refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
      show F.val ((ee M).symm (ee M g)) = F.val g
      rw [(ee M).symm_apply_apply]

theorem par_top (γ : ArithmeticGroupCohomology.GLq D.K (M.n + 1)) : γ ∈ standardParabolic D.K (M.n + 1) ∅ := by simp [standardParabolic]

def gz : ArithmeticGroupCohomology.GLq D.K (M.n + 1) × Multiplicative ℤ →* M.u.Γ :=
  ((ArtinGaloisProofs.cohn.fw (E := D.K) M.n ∅).comp
      ((MonoidHom.id (ArithmeticGroupCohomology.GLq D.K (M.n + 1))).codRestrict _ (par_top M) |>.prodMap (MonoidHom.id _))).codRestrict _
    fun q => (ArtinGaloisProofs.cohn.mem_Γ M.u _).2 ⟨q.1, Multiplicative.toAdd q.2, rfl⟩

theorem gz_bijective : Function.Bijective (gz M) := by
  refine ⟨fun a b e => ?_, fun x => ?_⟩
  · have e2 := ArtinGaloisProofs.cohn.parabolicParam_injective (E := D.K) ∅ (congrArg Subtype.val e)
    exact Prod.ext (congrArg (fun z : standardParabolic D.K (M.n + 1) ∅ × Multiplicative ℤ => z.1.1) e2)
      (congrArg (fun z : standardParabolic D.K (M.n + 1) ∅ × Multiplicative ℤ => z.2) e2)
  · obtain ⟨γ, k, e⟩ := (ArtinGaloisProofs.cohn.mem_Γ M.u _).1 x.2
    exact ⟨(γ, Multiplicative.ofAdd k), Subtype.ext e.symm⟩

def gp : M.u.Γ ≃* ArithmeticGroupCohomology.GLq D.K (M.n + 1) × Multiplicative ℤ := (MulEquiv.ofBijective (gz M) (gz_bijective M)).symm

theorem eq_archimedeanEmbedding_inflationPair (x : M.u.Γ) :
    x.1 = ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n (ArtinGaloisProofs.cohn.xA (gp M x).1 (Multiplicative.toAdd (gp M x).2)) :=
  (congrArg Subtype.val ((MulEquiv.ofBijective (gz M) (gz_bijective M)).apply_symm_apply x)).symm

def inflationPairMor (h : M.l.ex = 0) :
    EquivariantRepMap ((MonoidHom.fst (ArithmeticGroupCohomology.GLq D.K (M.n + 1)) (Multiplicative ℤ)).comp (gp M).toMonoidHom) M.cfW M.cfG :=
  ⟨pull M h, fun x f => ArithmeticGroupCohomology.Fn.ext (a := M.a') (N := ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ) fun g => by
    show M.Wl (gp M x).1 *ᵥ (show ArithmeticGroupCohomology.Fn M.a (M.l.δ → ℂ) from f).val ((ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (M.n + 1) (gp M x).1)⁻¹ * ee M g) =
      M.u.w.W x.1.1 *ᵥ (show ArithmeticGroupCohomology.Fn M.a (M.l.δ → ℂ) from f).val (ee M (x.1.2⁻¹ * g))
    have hW : M.u.w.W x.1.1 = M.Wl (gp M x).1 := by
      rw [eq_archimedeanEmbedding_inflationPair M x, ArtinGaloisProofs.cohn.W_xA M.u M.Wl M.hWl, ArtinGaloisProofs.cohn.nu_val, h, zero_div, Real.rpow_zero, Complex.ofReal_one,
        one_smul]
    have hr : ee M x.1.2 = ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (M.n + 1) (gp M x).1 :=
      (congrArg (fun z : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × GfN D.K M.n => ee M z.2) (eq_archimedeanEmbedding_inflationPair M x)).trans (ArtinGaloisProofs.cohn.e0_xA _ _)
    rw [map_mul, map_inv, hr, hW]⟩

theorem inflationPairMor_bijective (h : M.l.ex = 0) : Function.Bijective (inflationPairMor M h).l :=
  show Function.Bijective (pull M h) from pull_bij M h

def push (h : M.l.ex = 0) (ψ : M.cfW ⟶ M.cfW) : M.cfG ⟶ M.cfG :=
  let E := LinearEquiv.ofBijective (inflationPairMor M h).l (inflationPairMor_bijective M h)
  Rep.ofHom ⟨E.toLinearMap ∘ₗ ψ.hom.toLinearMap ∘ₗ E.symm.toLinearMap, fun x => LinearMap.ext fun F => by
    obtain ⟨f, rfl⟩ := E.surjective F
    show E (ψ.hom (E.symm (M.cfG.ρ x (E f)))) = M.cfG.ρ x (E (ψ.hom (E.symm (E f))))
    have e1 : M.cfG.ρ x (E f) = E (M.cfW.ρ (gp M x).1 f) := ((inflationPairMor M h).h x f).symm
    have e2 : M.cfG.ρ x (E (ψ.hom f)) = E (M.cfW.ρ (gp M x).1 (ψ.hom f)) := ((inflationPairMor M h).h x (ψ.hom f)).symm
    rw [E.symm_apply_apply, e2, e1, E.symm_apply_apply]
    exact congrArg E (congrArg (fun u => u f) (ψ.hom.isIntertwining' (gp M x).1))⟩

theorem push_spec (h : M.l.ex = 0) (ψ : M.cfW ⟶ M.cfW) (v : M.cfW) :
    (inflationPairMor M h).l (ψ.hom v) = (push M h ψ).hom ((inflationPairMor M h).l v) := by
  show _ = (inflationPairMor M h).l (ψ.hom ((LinearEquiv.ofBijective (inflationPairMor M h).l (inflationPairMor_bijective M h)).symm _))
  refine congrArg (fun u => (inflationPairMor M h).l (ψ.hom u)) ?_
  exact ((LinearEquiv.ofBijective (inflationPairMor M h).l (inflationPairMor_bijective M h)).symm_apply_apply v).symm

theorem heckeElement_eq_phi (w : RamanujanSelberg.Pl D.K) (tw : GL (Fin D.N) (w.adicCompletion D.K)) :
    ArtinGalois.HarmonicCochainModel.hkG M w tw = phi (ee M) (ArtinGalois.HarmonicCochainModel.hkR M w tw) := by
  unfold ArtinGalois.HarmonicCochainModel.hkG ArtinGalois.HarmonicCochainModel.hkR ArithmeticGroupCohomology.dbl
  refine Eq.trans ?_ (((phi (ee M)).toAddEquiv).map_finsum _).symm
  refine finsum_congr fun c => ?_
  refine Eq.trans ?_ (((phi (ee M)).toAddEquiv).map_finsum _).symm
  refine finsum_congr fun _ => ?_
  simp [MonoidAlgebra.domCongr_single]

theorem push_IsS2 (h : M.l.ex = 0) {w : RamanujanSelberg.Pl D.K} {tw : GL (Fin D.N) (w.adicCompletion D.K)} {ψ : M.cfW ⟶ M.cfW}
    (hψ : ArtinGalois.HarmonicCochainModel.IsLocalHeckeOperatorOnCoefficients M w tw ψ) : ArtinGalois.HarmonicCochainModel.IsLocalHeckeOperatorOnFunctions M w tw (push M h ψ) := by
  intro F g
  obtain ⟨f, rfl⟩ := (inflationPairMor_bijective M h).2 F
  rw [← push_spec M h ψ f, heckeElement_eq_phi M w tw]
  exact (hψ f (ee M g)).trans (transl_phi (ee M) (ArtinGalois.HarmonicCochainModel.hkR M w tw) (show ArithmeticGroupCohomology.Fn M.a (M.l.δ → ℂ) from f).val g).symm

end ArtinGaloisProofs.c4
end
