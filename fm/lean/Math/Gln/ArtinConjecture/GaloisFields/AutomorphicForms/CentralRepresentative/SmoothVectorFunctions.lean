import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.CentralDirection
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CentralOneFormRepresentative
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)

theorem eq_of_forall_dual_eq₃ {a b : V} (h : ∀ ℓ : Module.Dual ℂ V, ℓ a = ℓ b) : a = b :=
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => by simp [h ℓ])

theorem dual_sum (ℓ : Module.Dual ℂ V) (v : V) :
    ℓ v = ∑ i, (Module.finBasis ℂ V).coord i v * ℓ (Module.finBasis ℂ V i) := by
  conv_lhs => rw [← (Module.finBasis ℂ V).sum_repr v, map_sum]
  simp [Module.Basis.coord_apply]

def SmV : Submodule ℂ (RamanujanSelberg.G D.K D.N → V) where
  carrier := {f | ∀ ℓ : Module.Dual ℂ V, IsSmoothAtInfinity₂ D j (fun x => ℓ (f x))}
  add_mem' {a b} ha hb ℓ := by simpa using ArtinGaloisProofs.drd.smooth_fun_add₂ D j (ha ℓ) (hb ℓ)
  zero_mem' ℓ := fun _ => by simpa using (contDiff_const (c := (0 : ℂ)))
  smul_mem' c a ha ℓ := by simpa using ArtinGaloisProofs.drd.smooth_const_mul_adelic D j c (ha ℓ)

def gI (f : RamanujanSelberg.G D.K D.N → V) (x : RamanujanSelberg.G D.K D.N) (ℓ : Module.Dual ℂ V) (w : ℝ) : ℂ :=
  ℓ (ρi (cK D j (-w)) (f (x * cA D j (-w))))

theorem gI_joint (hE : IsArchimedeanExtension D j σ ρi) (f : SmV D j (V := V)) (x : RamanujanSelberg.G D.K D.N) (ℓ : Module.Dual ℂ V) :
    ContDiff ℝ ArtinGaloisProofs.drd.sm (fun p : RealLieAlgebraCoordinates D j × ℝ => gI D j ρi f.1 (x * ex D j p.1) ℓ p.2) := by
  have e : (fun p : RealLieAlgebraCoordinates D j × ℝ => gI D j ρi f.1 (x * ex D j p.1) ℓ p.2) = fun p => ∑ i,
      (Module.finBasis ℂ V).coord i (f.1 (x * ex D j (p.1 + (-p.2) • Z1 D j))) *
        ℓ (ρi (cK D j (-p.2)) (Module.finBasis ℂ V i)) := by
    funext p
    rw [gI, mul_assoc, ex_mul_cA]
    conv_lhs => rw [← (Module.finBasis ℂ V).sum_repr (f.1 (x * ex D j (p.1 + (-p.2) • Z1 D j))), map_sum, map_sum]
    simp [Module.Basis.coord_apply]
  rw [e]
  exact ContDiff.sum fun i _ => ((f.2 _ x).comp (contDiff_fst.add (contDiff_snd.neg.smul contDiff_const))).mul
    ((contDiff_dual_rep_cK_neg D j hE _ ℓ).comp contDiff_snd)

theorem continuous_gI (hE : IsArchimedeanExtension D j σ ρi) (f : SmV D j (V := V)) (x : RamanujanSelberg.G D.K D.N) (ℓ : Module.Dual ℂ V) :
    Continuous (gI D j ρi f.1 x ℓ) := by
  have h := (gI_joint D j ρi hE f x ℓ).continuous.comp (Continuous.prodMk_right (0 : RealLieAlgebraCoordinates D j))
  simpa [Function.comp_def, ArtinGaloisProofs.drd.ex_zero] using h

variable (τ : RamanujanSelberg.G D.K D.N → ℝ)

def CentralFlowIntegral (f : RamanujanSelberg.G D.K D.N → V) (x : RamanujanSelberg.G D.K D.N) : V :=
  ∑ i, (∫ w in (0:ℝ)..τ x, gI D j ρi f x ((Module.finBasis ℂ V).coord i) w) • Module.finBasis ℂ V i

theorem ell_Ih (hE : IsArchimedeanExtension D j σ ρi) (f : SmV D j (V := V)) (x : RamanujanSelberg.G D.K D.N) (ℓ : Module.Dual ℂ V) :
    ℓ (CentralFlowIntegral D j ρi τ f.1 x) = ∫ w in (0:ℝ)..τ x, gI D j ρi f.1 x ℓ w := by
  have e : gI D j ρi f.1 x ℓ = fun w => ∑ i, gI D j ρi f.1 x ((Module.finBasis ℂ V).coord i) w * ℓ (Module.finBasis ℂ V i) :=
    funext fun w => dual_sum ℓ _
  have hI : ∀ i, IntervalIntegrable (fun w => gI D j ρi f.1 x ((Module.finBasis ℂ V).coord i) w * ℓ (Module.finBasis ℂ V i))
      MeasureTheory.volume 0 (τ x) := fun i => ((continuous_gI D j ρi hE f x _).mul continuous_const).intervalIntegrable _ _
  rw [e, intervalIntegral.integral_finsetSum fun i _ => hI i]
  simp [CentralFlowIntegral, map_sum, intervalIntegral.integral_mul_const]

theorem Ih_mem (hE : IsArchimedeanExtension D j σ ρi) (hτ : ∀ x, ContDiff ℝ ArtinGaloisProofs.drd.sm (fun Y : RealLieAlgebraCoordinates D j => τ (x * ex D j Y)))
    (f : SmV D j (V := V)) : CentralFlowIntegral D j ρi τ f.1 ∈ SmV D j (V := V) := by
  intro ℓ x
  simp only [ell_Ih D j ρi τ hE]
  exact contDiff_intervalIntegral_smooth_endpoint _ (gI_joint D j ρi hE f x ℓ) _ (hτ x)

def IhL (hE : IsArchimedeanExtension D j σ ρi) : SmV D j (V := V) →ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V) where
  toFun f := CentralFlowIntegral D j ρi τ f.1
  map_add' f g := by
    funext x; refine eq_of_forall_dual_eq₃ fun ℓ => ?_
    rw [Pi.add_apply, map_add, ell_Ih D j ρi τ hE, ell_Ih D j ρi τ hE, ell_Ih D j ρi τ hE, ← intervalIntegral.integral_add
      ((continuous_gI D j ρi hE f x ℓ).intervalIntegrable _ _) ((continuous_gI D j ρi hE g x ℓ).intervalIntegrable _ _)]
    simp [gI]
  map_smul' c f := by
    funext x; refine eq_of_forall_dual_eq₃ fun ℓ => ?_
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul, smul_eq_mul, ell_Ih D j ρi τ hE]
    rw [← intervalIntegral.integral_const_mul]
    simp [gI]

variable {ρi}

theorem rho_line (hE : IsArchimedeanExtension D j σ ρi) (f : SmV D j (V := V)) (x : RamanujanSelberg.G D.K D.N) (ℓ : Module.Dual ℂ V) :
    HasDerivAt (fun t : ℝ => ℓ (ρi (cK D j t) (f.1 (x * cA D j t))))
      (dC D j (fun y => ℓ (f.1 y)) (zV D j) x + dRho D ρi (zV D j) (f.1 x) ℓ) 0 := by
  let d : Module.Dual ℂ V →ₗ[ℂ] ℂ :=
    { toFun := fun ℓ' => dC D j (fun y => ℓ' (f.1 y)) (zV D j) x
      map_add' := fun a b => ArtinGaloisProofs.drd.complexDeriv_fun_add D j (f.2 a) (f.2 b) _ x
      map_smul' := fun c a => ArtinGaloisProofs.drd.complexDeriv_const_mul D j (f.2 a) c _ x }
  have h := ArtinGaloisProofs.drd.hasDerivAt_dual_rep_kap_apply D j hE (Z1 D j) (fun t => f.1 (x * cA D j t)) d (fun ℓ' => hasDerivAt_mul_cA D j (f.2 ℓ') x) ℓ
  simp only [cA_zero_eq_one, mul_one, rl_Z1_eq_centralDirection] at h
  exact h

theorem Lie_Ih (hE : IsArchimedeanExtension D j σ ρi) (hτ : ∀ x, ContDiff ℝ ArtinGaloisProofs.drd.sm (fun Y : RealLieAlgebraCoordinates D j => τ (x * ex D j Y)))
    (hτa : ∀ x t, τ (x * cA D j t) = τ x + t) (f : SmV D j (V := V)) (x : RamanujanSelberg.G D.K D.N) (ℓ : Module.Dual ℂ V) :
    dC D j (fun y => ℓ (CentralFlowIntegral D j ρi τ f.1 y)) (zV D j) x + dRho D ρi (zV D j) (CentralFlowIntegral D j ρi τ f.1 x) ℓ = ℓ (f.1 x) := by
  refine (rho_line D j hE ⟨_, Ih_mem D j ρi τ hE hτ f⟩ x ℓ).unique ?_
  have hc := continuous_gI D j ρi hE f x ℓ
  have e : (fun t : ℝ => ℓ (ρi (cK D j t) (CentralFlowIntegral D j ρi τ f.1 (x * cA D j t)))) =
      fun t => ∫ w in (-t)..τ x, gI D j ρi f.1 x ℓ w := by
    funext t
    rw [← LinearMap.comp_apply ℓ, ell_Ih D j ρi τ hE, hτa]
    have e1 : gI D j ρi f.1 (x * cA D j t) (ℓ ∘ₗ ρi (cK D j t)) = fun w => gI D j ρi f.1 x ℓ (w - t) := by
      funext w
      simp only [gI, LinearMap.comp_apply]
      rw [← Module.End.mul_apply, ← map_mul, ← cK_add_eq_mul, mul_assoc, auxiliaryMap_add, neg_sub, ← sub_eq_add_neg]
    rw [e1, intervalIntegral.integral_comp_sub_right, zero_sub, add_sub_cancel_right]
  show HasDerivAt (fun t : ℝ => ℓ (ρi (cK D j t) (CentralFlowIntegral D j ρi τ f.1 (x * cA D j t)))) _ 0
  rw [e]
  have h1 := intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable (0:ℝ) (τ x))
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h2 := h1.scomp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) (by simp)
  have h0 : gI D j ρi f.1 x ℓ 0 = ℓ (f.1 x) := by simp [gI, cK_zero_eq_one, cA_zero_eq_one]
  simpa [Function.comp_def, h0] using h2

variable (hE : IsArchimedeanExtension D j σ ρi) {U : Subgroup (FiniteAdelicGL₁₁ D)} {k : ℕ}

def centralContraction (v : Om D j ρi U (k + 1)) : AlternatingMap ℂ (ComplexLieAlgebraCoordinates D) (SmV D j (V := V)) (Fin k) :=
  ((v : Alt D V (k + 1)).curryLeft (zV D j)).codRestrict _ fun X ℓ => v.2.2.1 (Fin.cons (zV D j) X) ℓ

def eta (v : Om D j ρi U (k + 1)) : Alt D V k := (IhL D j ρi τ hE).compAlternatingMap (centralContraction D j v)

theorem eta_apply (v : Om D j ρi U (k + 1)) (X : Fin k → ComplexLieAlgebraCoordinates D) :
    eta D j τ hE v X = CentralFlowIntegral D j ρi τ ((v : Alt D V (k + 1)) (Fin.cons (zV D j) X)) := rfl

theorem eta_eq_zero_of_centralDirection (v : Om D j ρi U (k + 1)) (X : Fin k → ComplexLieAlgebraCoordinates D) (m : Fin k) (hm : X m = zV D j) :
    eta D j τ hE v X = 0 := by
  have e : centralContraction D j v X = 0 := Subtype.ext ((v : Alt D V (k + 1)).map_eq_zero_of_eq (Fin.cons (zV D j) X)
    (i := 0) (j := m.succ) (by simp [hm]) (Fin.succ_ne_zero m).symm)
  show IhL D j ρi τ hE (centralContraction D j v X) = 0
  rw [e, map_zero]

theorem eta_mem (v : Om D j ρi U (k + 1))
    (hτ : ∀ x, ContDiff ℝ ArtinGaloisProofs.drd.sm (fun Y : RealLieAlgebraCoordinates D j => τ (x * ex D j Y)))
    (hτU : ∀ u ∈ U, ∀ h x, IsFinPartA D u h → τ (x * h) = τ x)
    (hτK : ∀ κ, InUnitaryCompactSubgroup D κ → ∀ h, IsInfK D j κ h → ∀ x, τ (x * h) = τ x) :
    eta D j τ hE v ∈ Om D j ρi U k := by
  refine ⟨fun X hX => ?_, fun X ℓ => Ih_mem D j ρi τ hE hτ (centralContraction D j v X) ℓ, fun X u hu h x hh => ?_,
    fun κ hk h hh X x => ?_⟩
  · obtain ⟨m, hm⟩ := hX
    have e : centralContraction D j v X = 0 := Subtype.ext (v.2.1 (Fin.cons (zV D j) X) ⟨m.succ, by simpa using hm⟩)
    show IhL D j ρi τ hE (centralContraction D j v X) = 0
    rw [e, map_zero]
  · refine eq_of_forall_dual_eq₃ fun ℓ => ?_
    show ℓ (CentralFlowIntegral D j ρi τ (centralContraction D j v X).1 (x * h)) = ℓ (CentralFlowIntegral D j ρi τ (centralContraction D j v X).1 x)
    rw [ell_Ih D j ρi τ hE, ell_Ih D j ρi τ hE, hτU u hu h x hh]
    refine intervalIntegral.integral_congr fun w _ => ?_
    show ℓ (ρi _ ((v : Alt D V (k + 1)) (Fin.cons (zV D j) X) (x * h * cA D j (-w)))) = _
    rw [mul_assoc, show h * cA D j (-w) = cA D j (-w) * h from (ArtinGaloisProofs.drd.exp_commute_of_isFinPartA D j hh _).symm, ← mul_assoc,
      v.2.2.2.1 _ u hu h _ hh]
    rfl
  · refine eq_of_forall_dual_eq₃ fun ℓ => ?_
    rw [← LinearMap.comp_apply ℓ]
    show ℓ (CentralFlowIntegral D j ρi τ (centralContraction D j v (fun m => ad D κ (X m))).1 x) = (ℓ ∘ₗ ρi κ) (CentralFlowIntegral D j ρi τ (centralContraction D j v X).1 (x * h))
    rw [ell_Ih D j ρi τ hE, ell_Ih D j ρi τ hE, hτK κ hk h hh x]
    refine intervalIntegral.integral_congr fun w _ => ?_
    have e : (fun m => ad D κ ((Fin.cons (zV D j) X : Fin (k + 1) → ComplexLieAlgebraCoordinates D) m)) =
        (Fin.cons (zV D j) (fun m => ad D κ (X m)) : Fin (k + 1) → ComplexLieAlgebraCoordinates D) := by
      funext m; refine Fin.cases ?_ (fun i => ?_) m <;> simp [adjoint_centralVector]
    show ℓ (ρi _ ((v : Alt D V (k + 1)) (Fin.cons (zV D j) fun m => ad D κ (X m)) (x * cA D j (-w)))) =
      ℓ (ρi κ (ρi _ ((v : Alt D V (k + 1)) (Fin.cons (zV D j) X) (x * h * cA D j (-w)))))
    rw [← e, v.2.2.2.2 κ hk h hh, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, mul_cK_comm, mul_assoc,
      cA_mul_comm_of_finOne D j ((ArtinGaloisProofs.drd.finOne_iff D h).mpr hh.1), ← mul_assoc]

theorem eta_LT (v : Om D j ρi U (k + 1)) (γ : GL (Fin D.N) D.K)
    (hv : ArtinGalois.HarmonicFormComparison.RationalLeftTranslation D (V := V) (k + 1) γ (v : Alt D V (k + 1)) = v) (hτγ : ∀ γ x, τ (rationalPointsToAdelic D γ * x) = τ x) :
    ArtinGalois.HarmonicFormComparison.RationalLeftTranslation D (V := V) k γ (eta D j τ hE v) = eta D j τ hE v := by
  refine AlternatingMap.ext fun X => funext fun x => eq_of_forall_dual_eq₃ fun ℓ => ?_
  show ℓ (CentralFlowIntegral D j ρi τ (centralContraction D j v X).1 ((rationalPointsToAdelic D γ)⁻¹ * x)) = ℓ (CentralFlowIntegral D j ρi τ (centralContraction D j v X).1 x)
  rw [ell_Ih D j ρi τ hE, ell_Ih D j ρi τ hE, ← map_inv, hτγ]
  refine intervalIntegral.integral_congr fun w _ => ?_
  show ℓ (ρi _ ((v : Alt D V (k + 1)) (Fin.cons (zV D j) X) ((rationalPointsToAdelic D γ⁻¹) * x * cA D j (-w)))) = _
  conv_rhs => rw [show (centralContraction D j v X).1 = (v : Alt D V (k + 1)) (Fin.cons (zV D j) X) from rfl, ← hv]
  rw [map_inv, mul_assoc]
  rfl

end ArtinGaloisProofs.CentralOneFormRepresentative
