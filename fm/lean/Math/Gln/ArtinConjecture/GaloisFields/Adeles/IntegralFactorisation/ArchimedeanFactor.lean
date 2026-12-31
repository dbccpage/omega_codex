import Gln.ArtinConjecture.GaloisFields.Adeles.IntegralFactorisation.UnipotentComponents
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.IdentityOrbitFactorization
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalIntegralFactorisation
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def argumentSwapMeasurableEquiv (A B X : Type) [MeasurableSpace X] : (A → B → X) ≃ᵐ (B → A → X) where
  toEquiv := Equiv.piComm fun _ _ => X
  measurable_toFun := CompatibilityTheory.measurable_pi_lambda _ fun b => CompatibilityTheory.measurable_pi_lambda _ fun a =>
      (measurable_pi_apply b).comp (measurable_pi_apply a)
  measurable_invFun := CompatibilityTheory.measurable_pi_lambda _ fun a => CompatibilityTheory.measurable_pi_lambda _ fun b =>
      (measurable_pi_apply a).comp (measurable_pi_apply b)

theorem pi_swap {A B X : Type} [Fintype A] [Fintype B] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (argumentSwapMeasurableEquiv A B X) (Measure.pi fun _ : A => Measure.pi fun _ : B => μ)
      (Measure.pi fun _ : B => Measure.pi fun _ : A => μ) := by
  have hm : Measurable (argumentSwapMeasurableEquiv A B X) := (argumentSwapMeasurableEquiv A B X).measurable
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom (C := fun _ => Set.pi Set.univ '' Set.pi Set.univ fun _ => {s : Set X | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => μ.toFiniteSpanningSetsIn) ?_
  intro s hs
  choose t ht hts using hs
  have hmt : ∀ b a, MeasurableSet (t b a) := fun b a => ht b a (Set.mem_univ _)
  have hpre : (argumentSwapMeasurableEquiv A B X) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun a => Set.pi Set.univ fun b => t b a := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, ← hts]
    exact forall_comm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi fun b => hts b ▸ MeasurableSet.univ_pi (hmt b)), hpre,
    Measure.pi_pi]
  simp_rw [Measure.pi_pi, ← hts, Measure.pi_pi]
  exact Finset.prod_comm

variable {k : Fld} [NumberField k] [IsCMField k]

def eW (w : InfinitePlace k) : w.Completion ≃+* ℂ := ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)

def adeleComplexComponent (w : InfinitePlace k) : RamanujanSelberg.Ad k →+* ℂ :=
  (eW w).toRingHom.comp ((Pi.evalRingHom (fun v : InfinitePlace k => v.Completion) w).comp (RingHom.fst _ _))

theorem archComponent_eq_map_adeleComplexComponent (w : InfinitePlace k) {N : ℕ} (s : RamanujanSelberg.G k N) : cI w s = s.val.map (adeleComplexComponent w) := rfl

theorem adeleComplexComponent_imaginary (w : InfinitePlace k) (r : InfinitePlace k → ℝ) :
    adeleComplexComponent w (ArtinGalois.AutomorphicHeckeAnalysis.Fg.iInf r) = Complex.I * r w :=
  (eW w).apply_symm_apply _

theorem c_iInf (g : GlobalChoices k) (hc : ∀ y : InfiniteAdeleRing k, g.c (y, 0) = (fun w =>
    (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm ((starRingEnd ℂ)
      (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) (y w))), 0)) (r : InfinitePlace k → ℝ) :
    g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.iInf r) = - ArtinGalois.AutomorphicHeckeAnalysis.Fg.iInf r := by
  have h := hc (show InfiniteAdeleRing k from fun w => (eW w).symm (Complex.I * r w))
  refine h.trans (Prod.ext (funext fun w => ?_) (by show (0 : FiniteAdeleRing (𝓞 k) k) = -0; rw [neg_zero]))
  show (eW w).symm ((starRingEnd ℂ) ((eW w) ((eW w).symm (Complex.I * r w)))) = - (eW w).symm (Complex.I * r w)
  rw [RingEquiv.apply_symm_apply, ← map_neg]
  congr 1
  simp [Complex.conj_ofReal]

theorem ac_sum {A M ι : Type} [AddCommMonoid A] [CommMonoid M] (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem ac_pi {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ i, AddCommMonoid (β i)]
    (χ : AddChar ((i : ι) → β i) Circle) (b : ∀ i, β i) : (χ b : ℂ) = ∏ i, (χ (Pi.single i (b i)) : ℂ) := by
  conv_lhs => rw [← Finset.univ_sum_single b]
  rw [ac_sum]
  exact map_prod Circle.coeHom _ _

theorem psi_inf (g : GlobalChoices k) (a : RamanujanSelberg.Ad k) (ha : a.2 = 0) :
    (g.ψ a : ℂ) = ∏ w, (ArtinGalois.AutomorphicHeckeAnalysis.Fg.complexPlaceAddChar₂ g w (adeleComplexComponent w a) : ℂ) := by
  obtain ⟨a1, a2⟩ := a
  simp only at ha
  subst ha
  have key := ac_pi (β := fun w : InfinitePlace k => w.Completion)
    (g.ψ.compAddMonoidHom (AddMonoidHom.inl (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k))) a1
  refine key.trans (Finset.prod_congr rfl fun w _ => ?_)
  show _ = ((g.ψ ((Pi.single w ((eW w).symm (eW w (a1 w))) : InfiniteAdeleRing k), 0) : Circle) : ℂ)
  rw [RingEquiv.symm_apply_apply]
  rfl

def uC {N : ℕ} (t : QL.Tri N → ℝ) : Matrix (Fin N) (Fin N) ℂ := uM fun p => Complex.I * (t p : ℂ)

def ArchimedeanWhittakerIntegrand (g : GlobalChoices k) (w : InfinitePlace k) {N : ℕ} (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) (t : QL.Tri N → ℝ) : ℂ :=
  Φ ((uC t)⁻¹ * (uC t).map (starRingEnd ℂ)) *
    (starRingEnd ℂ) ((ArtinGalois.AutomorphicHeckeAnalysis.Fg.complexPlaceAddChar₂ g w (∑ i, ∑ j, if i.val + 1 = j.val then uC t i j else 0) : ℂ))

theorem archWhittakerTransform_eq_integral (g : GlobalChoices k) (w : InfinitePlace k) {N : ℕ} (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) :
    WPhiInf (ArtinGalois.AutomorphicHeckeAnalysis.Fg.complexPlaceAddChar₂ g w) Φ = ∫ t, ArchimedeanWhittakerIntegrand g w Φ t := rfl

theorem uI_eq_un_uM (N : ℕ) (r : ArtinGalois.AutomorphicHeckeAnalysis.Fg.Tr N → InfinitePlace k → ℝ) :
    ArtinGalois.AutomorphicHeckeAnalysis.Fg.uI N r = GlobalChoices.un (uM fun p => ArtinGalois.AutomorphicHeckeAnalysis.Fg.iInf (r (triangleIndexEquiv N p))) := rfl

theorem archComponent_act_one_unipotent (g : GlobalChoices k) (hc : ∀ y : InfiniteAdeleRing k, g.c (y, 0) = (fun w =>
    (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm ((starRingEnd ℂ)
      (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) (y w))), 0))
    (w : InfinitePlace k) (N : ℕ) (r : ArtinGalois.AutomorphicHeckeAnalysis.Fg.Tr N → InfinitePlace k → ℝ) :
    cI w (g.act 1 (ArtinGalois.AutomorphicHeckeAnalysis.Fg.uI N r)) =
      (uC fun p => r (triangleIndexEquiv N p) w)⁻¹ * (uC fun p => r (triangleIndexEquiv N p) w).map (starRingEnd ℂ) := by
  rw [archComponent_eq_map_adeleComplexComponent, uI_eq_un_uM, act_map]
  congr 1
  · congr 1
    simp only [adeleComplexComponent_imaginary]
    rfl
  · simp only [c_iInf g hc, map_neg, adeleComplexComponent_imaginary]
    ext i j
    simp only [uC, uM, of_apply, Matrix.map_apply]
    split_ifs <;> simp [Complex.conj_ofReal]

def adeleFinitePartHom : RamanujanSelberg.Ad k →+ FiniteAdeleRing (𝓞 k) k where
  toFun a := a.2
  map_zero' := rfl
  map_add' _ _ := rfl

theorem chi_eq (g : GlobalChoices k) (N : ℕ) (r : ArtinGalois.AutomorphicHeckeAnalysis.Fg.Tr N → InfinitePlace k → ℝ) :
    ((g.Z N).χ (ArtinGalois.AutomorphicHeckeAnalysis.Fg.uI N r)) = ∏ w, (ArtinGalois.AutomorphicHeckeAnalysis.Fg.complexPlaceAddChar₂ g w
      (∑ i, ∑ j, if i.val + 1 = j.val then uC (fun p => r (triangleIndexEquiv N p) w) i j else 0) : ℂ) := by
  unfold Fix.χ
  rw [(g.hψ.1 N), uI_eq_un_uM, val_unit_unipotentMatrix]
  have hsnd : (∑ i, ∑ j, if i.val + 1 = j.val then
      uM (fun p => ArtinGalois.AutomorphicHeckeAnalysis.Fg.iInf (r (triangleIndexEquiv N p))) i j else 0 : RamanujanSelberg.Ad k).2 = 0 := by
    show adeleFinitePartHom _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · have hij : i < j := by rw [Fin.lt_def]; omega
      have hne : i ≠ j := ne_of_lt hij
      simp only [uM, of_apply, if_neg hne, dif_pos hij]
      rfl
    · exact map_zero _
  rw [psi_inf g _ hsnd]
  refine Finset.prod_congr rfl fun w _ => ?_
  congr 2
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · simp only [uM, uC, of_apply]
    split_ifs <;> simp [adeleComplexComponent_imaginary]
  · exact map_zero _

theorem archFac_of (hL : ArtinGalois.AutomorphicHeckeAnalysis.Fg.ConjLoc) : ArtinGalois.AutomorphicHeckeAnalysis.Fg.ArchFac := by
  intro hC k _ _ g N Φa x Φw hΦa
  have hc := (hL hC k g).1
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Fg.ArchimedeanIdentityIntegral
  have hpt : ∀ r : ArtinGalois.AutomorphicHeckeAnalysis.Fg.Tr N → InfinitePlace k → ℝ,
      Φa (g.act 1 (ArtinGalois.AutomorphicHeckeAnalysis.Fg.uI N r)) * ((g.Z N).χ (ArtinGalois.AutomorphicHeckeAnalysis.Fg.uI N r))⁻¹ =
        x * ∏ w, ArchimedeanWhittakerIntegrand g w (Φw w) (fun p => r (triangleIndexEquiv N p) w) := by
    intro r
    rw [hΦa, chi_eq, ← Finset.prod_inv_distrib, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [archComponent_act_one_unipotent g hc]
    unfold ArchimedeanWhittakerIntegrand
    congr 1
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  have h1 := (volume_measurePreserving_piCongrLeft (fun _ : ArtinGalois.AutomorphicHeckeAnalysis.Fg.Tr N => InfinitePlace k → ℝ)
    (triangleIndexEquiv N)).integral_comp' (fun r => ∏ w, ArchimedeanWhittakerIntegrand g w (Φw w) (fun p => r (triangleIndexEquiv N p) w))
  have h2 := (pi_swap (A := QL.Tri N) (B := InfinitePlace k) (volume : Measure ℝ)).integral_comp'
    (fun s => ∏ w, ArchimedeanWhittakerIntegrand g w (Φw w) (s w))
  have h3 := integral_fintype_prod_eq_prod (μ := fun _ : InfinitePlace k => Measure.pi fun _ : QL.Tri N => (volume : Measure ℝ))
    (fun w (t : QL.Tri N → ℝ) => ArchimedeanWhittakerIntegrand g w (Φw w) t)
  rw [← h1]
  refine Eq.trans ?_ (h2.trans h3)
  rfl

end ArtinGaloisProofs.GlobalIntegralFactorisation
