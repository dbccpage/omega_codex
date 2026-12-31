import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.TranslationStability
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory
open scoped Pointwise TensorProduct Topology
noncomputable section
namespace ArtinAllFieldsLemmas.CongruenceUnimodularity
open ArtinAllFieldsProofs.P3_11

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module O V] {W : Type} [AddCommGroup W] [Module ℂ W]
  {ι : O →+* ℂ} {J : Subgroup G} {σ : Representation O J V} {σℂ : Representation ℂ G W}
  {B : V →+ Module.Dual ℂ W} {μ : Measure G} {Tc : Type} [CommRing Tc] [Algebra ℂ Tc]
  {a : (⟨J, 1⟩ : ArithmeticGroupCohomology.Level ℂ G).Act Tc}

theorem fn_inv (f : ArithmeticGroupCohomology.Fn a W) (g : G) (j : G) (hj : j ∈ J) : f.val (g * j) = f.val g :=
  (f.2 ⟨j, hj⟩ g).trans (one_smul ℂ _)

variable (D : Dat ι J σ σℂ B μ)

def levelFunctionPairing (f : ArithmeticGroupCohomology.Fn a W) : SchwartzLifting.A O J σ →ₛₗ[ι] ℂ where
  toFun F := ∫ g, phi σℂ B f.val F.1 g ∂μ
  map_add' F F' := by
    rw [← integral_add (phi_int D (fn_inv f) F.2) (phi_int D (fn_inv f) F'.2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by simp [phi, v0])
  map_smul' o F := by
    rw [smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by simp [phi, v0, D.semilin])

def pairHom : ArithmeticGroupCohomology.Fn a W →+ (SchwartzLifting.A O J σ →ₛₗ[ι] ℂ) :=
  AddMonoidHom.mk' (levelFunctionPairing D) fun f f' => LinearMap.ext fun F => by
    change ∫ g, phi σℂ B (f + f').val F.1 g ∂μ = _
    refine Eq.trans ?_ (integral_add (phi_int D (fn_inv f) F.2) (phi_int D (fn_inv f') F.2))
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by
      change B _ (σℂ g⁻¹ (f.val g + f'.val g)) = _
      rw [map_add, map_add]; rfl)

theorem deltaSection_mul (g : G) (j : J) (v : V) : dlt D (g * j) v = dlt D g (σ j v) := by
  refine Subtype.ext (funext fun x => (TensorProduct.rid O V).injective ?_)
  change v0 _ x = v0 _ x
  by_cases h : g⁻¹ * x ∈ J
  · have h' : ((g * j : G))⁻¹ * x ∈ J := by
      rw [mul_inv_rev, mul_assoc]; exact J.mul_mem (J.inv_mem j.2) h
    rw [deltaSection_apply, deltaSection_apply, dif_pos h, dif_pos h', ← Module.End.mul_apply, ← map_mul]
    congr 2
    exact Subtype.ext (by simp [mul_assoc])
  · rw [deltaSection_apply, deltaSection_apply, dif_neg h, dif_neg]
    intro h'
    refine h ?_
    have := J.mul_mem j.2 h'
    simpa [mul_assoc] using this

theorem pair_bij : Function.Bijective (pairHom D (a := a)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun f h => ArithmeticGroupCohomology.Fn.ext fun g => ?_, fun φ => ?_⟩
  · have h0 : fp σℂ f.val g = 0 := sep D fun v => by
      have := LinearMap.congr_fun h (dlt D g v)
      change ∫ x, phi σℂ B f.val (dlt D g v).1 x ∂μ = 0 at this
      rw [integral_pairing_deltaSection D (fn_inv f)] at this
      exact (mul_eq_zero.1 this).resolve_left (mass_ne D)
    have := congrArg (σℂ g) h0
    rw [fp, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, map_zero] at this
    exact this
  · let r : G → V →ₛₗ[ι] ℂ := fun g =>
      { toFun := fun v => φ (dlt D g v) / mass J μ
        map_add' := fun v v' => by simp [dlt, add_div, TensorProduct.add_tmul]
        map_smul' := fun o v => by simp [dlt, LinearMap.map_smulₛₗ, mul_div_assoc, ← TensorProduct.smul_tmul'] }
    choose w hw using fun g => exists_w D (r g)
    have hwj : ∀ g, ∀ j : J, w (g * j) = σℂ (j : G)⁻¹ (w g) := fun g j => by
      refine sub_eq_zero.1 (sep D fun v => ?_)
      have e : B v (σℂ (j : G)⁻¹ (w g)) = B (σ j v) (w g) := by rw [D.contra]; rfl
      rw [map_sub, e, hw, hw]
      change φ _ / _ - φ _ / _ = 0
      rw [deltaSection_mul, sub_self]
    let f : ArithmeticGroupCohomology.Fn a W := ⟨fun g => σℂ g (w g), fun k g => by
      change σℂ (g * k.1) (w (g * k.1)) = (1 : ℂ) • σℂ g (w g)
      rw [hwj g k, one_smul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_right]⟩
    refine ⟨f, LinearMap.ext fun F => sub_eq_zero.1 ?_⟩
    refine A_ext D (((pairHom D f).toAddMonoidHom) - φ.toAddMonoidHom) (fun g v => ?_) F
    change ∫ x, phi σℂ B f.val (dlt D g v).1 x ∂μ - φ _ = 0
    rw [integral_pairing_deltaSection D (fn_inv f), fp]
    change mass J μ * B v (σℂ g⁻¹ (σℂ g (w g))) - _ = 0
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, hw]
    change mass J μ * (φ _ / mass J μ) - _ = 0
    rw [mul_div_cancel₀ _ (mass_ne D), sub_self]

def pair : ArithmeticGroupCohomology.Fn a W ≃+ (SchwartzLifting.A O J σ →ₛₗ[ι] ℂ) := AddEquiv.ofBijective (pairHom D) (pair_bij D)

theorem pair_apply (f : ArithmeticGroupCohomology.Fn a W) (F : SchwartzLifting.A O J σ) : pair D f F = ∫ g, phi σℂ B f.val F.1 g ∂μ := rfl

theorem pair_rho {Γ : Type} [Group Γ] (j : Γ →* G) (ρ : Representation ℂ Γ W) (hρ : ∀ γ, ρ γ = σℂ (j γ))
    (γ : Γ) (f : ArithmeticGroupCohomology.Fn a W) (F : SchwartzLifting.A O J σ) :
    pair D (AutomorphicCohomology.coefficientRepresentation a ρ j γ f) F = pair D f (SchwartzLifting.leftTranslationRep₄ O J σ j γ⁻¹ F) := by
  have := D.haar
  rw [pair_apply, pair_apply,
    ← integral_mul_left_eq_self (fun g => phi σℂ B f.val ((SchwartzLifting.leftTranslationRep₄ O J σ j γ⁻¹ F).1) g) (j γ)⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change B (v0 F.1 g) (σℂ g⁻¹ (ρ γ (f.val ((j γ)⁻¹ * g)))) =
    B (TensorProduct.rid O V (F.1 ((j γ⁻¹)⁻¹ * ((j γ)⁻¹ * g)))) (σℂ ((j γ)⁻¹ * g)⁻¹ (f.val ((j γ)⁻¹ * g)))
  rw [hρ, ← Module.End.mul_apply, ← map_mul]
  simp [v0]

theorem pair_alg (z : ℂ) (f : ArithmeticGroupCohomology.Fn a W) (F : SchwartzLifting.A O J σ) :
    pair D (algebraMap ℂ Tc z • f) F = z * pair D f F := by
  rw [pair_apply, pair_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [phi, fp]
  rw [ArithmeticGroupCohomology.Fn.smul_val, ArithmeticGroupCohomology.Level.Act.congr W (a.alg z) (f := f.val) f.2]
  simp [ArithmeticGroupCohomology.transl_single]

theorem pair_op (t : Tc) (x : MonoidAlgebra O G)
    (ht : a.op t - MonoidAlgebra.mapRingHom G ι (IntegralWeightHeckeData.tr x) ∈ (⟨J, 1⟩ : ArithmeticGroupCohomology.Level ℂ G).ideal)
    (hx : ∀ h ∈ x.coeff.support, σℂ h = 1) (f : ArithmeticGroupCohomology.Fn a W) (F F' : SchwartzLifting.A O J σ)
    (hF : ∀ g, F'.1 g = ArithmeticGroupCohomology.transl (V ⊗[O] O) x F.1 g) :
    pair D (t • f) F = pair D f F' := by
  rw [pair_apply, pair_apply, ArithmeticGroupCohomology.Fn.smul_val, ArithmeticGroupCohomology.Level.Act.congr W ht (f := f.val) f.2, adjoint D (fn_inv f) F.2 x hx,
    show F'.1 = _ from funext hF]

end ArtinAllFieldsLemmas.CongruenceUnimodularity
