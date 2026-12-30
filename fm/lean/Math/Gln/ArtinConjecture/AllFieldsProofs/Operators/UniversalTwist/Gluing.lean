import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.UniversalCharacter
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.CentreAction
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.ProportionalityLemma
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.ProportionalityFiniteOrder
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.BoundaryRingFlat
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.CharacterTwist
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.UnitCoordinates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.UniversalTwistGluing
open ArtinAllFields.EF.Op ArtinAllFieldsProofs.CentralActionTwist
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)

theorem smooth_of_adicCont {X B : Type} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X] [CommRing B]
    {J : Ideal B} {χ : X →* Bˣ} (h : ArtinSoluble.Iwasawa.AdicCont J χ) (e : ℕ) :
    IsLocallyConstant (Ideal.Quotient.mk (J ^ e) ∘ fun x => (χ x : B)) := by
  refine LocalMeasure.smooth_iff.2 fun x => ?_
  obtain ⟨U, hU⟩ := h e
  have hc : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    have := (continuous_const_mul x⁻¹).tendsto x
    simpa using this
  filter_upwards [hc U.mem_nhds_one] with y hy
  have e1 : (χ y : B) = χ x * χ (x⁻¹ * y) := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  rw [e1, ← mul_sub_one]
  exact Ideal.mul_mem_left _ _ (hU _ hy)

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)
variable (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

omit [Fact (7 ≤ p)] [IsFiniteZpModule p G] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] in
theorem alg_mem {a : Λ} (h : a ∈ maximalIdeal Λ) : algebraMap Λ (E.𝔸 Λ) a ∈ E.𝕀 Λ := by
  rw [IsScalarTower.algebraMap_apply Λ (ArtinSoluble.Iwasawa Λ G) (E.𝔸 Λ)]
  exact Ideal.mem_map_of_mem _ (E.algebraMap_mem_I h)

theorem adicCont_site (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) :
    ArtinSoluble.Iwasawa.AdicCont (E.𝕀 Λ) (((Units.map (algebraMap Λ (E.𝔸 Λ)).toMonoidHom).comp η).comp S.π.toMonoidHom) := by
  have h : ArtinSoluble.Iwasawa.AdicCont (E.𝕀 Λ) ((Units.map (algebraMap Λ (E.𝔸 Λ)).toMonoidHom).comp η) :=
    ArtinSoluble.Iwasawa.AdicCont.of_sub_one_mem (p := p) (ArtinSoluble.L.Rep.Shear.p_mem Λ E) fun g => by
      have := alg_mem (E := E) Λ (hη g)
      simpa using this
  exact h.comp S.π

theorem smooth_det (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (e : ℕ) :
    IsLocallyConstant (Ideal.Quotient.mk (E.𝕀 Λ ^ e) ∘
      fun g : GL (Fin N) K => algebraMap Λ (E.𝔸 Λ) (η (S.π g.det))⁻¹.val) := by
  have := (smooth_of_adicCont (adicCont_site S Λ η hη).inv e).comp_continuous
    (Matrix.GeneralLinearGroup.continuous_det (n := Fin N) (R := K))
  convert this using 1
  funext g
  simp

variable (N) in
theorem glue (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) [Module.Flat (Z2 p) (E.𝔸 Λ)]
    (prop : ∀ (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (_ : (Z' : Subgroup (Z2 p)ˣ) ≤ χ.ker)
      (f g : GL (Fin N) K → E.𝔸 Λ) (_ : IsCc f) (_ : IsCc g)
      (_ : ∀ z ∈ Z', ∀ x, f (cen N F z * x) = f x) (_ : ∀ z ∈ Z', ∀ x, g (cen N F z * x) = g x)
      (i j : Pole p (F.Idx N)),
      letI := act F N
      twSum₂ Z' χ (fun f α => mu F s S Λ (fun x => (η (S.π x.det))⁻¹.val • E.twist η hη (f x)) α) f i *
          twSum₂ Z' χ (fun f α => E.twist η hη (mu F s S Λ f α)) g j =
        twSum₂ Z' χ (fun f α => E.twist η hη (mu F s S Λ f α)) f i *
          twSum₂ Z' χ (fun f α => mu F s S Λ (fun x => (η (S.π x.det))⁻¹.val • E.twist η hη (f x)) α) g j)
    (unit : ∀ χ : (Z2 p)ˣ →* (Z2 p)ˣ, IsLocallyConstant χ → χ ^ (p ^ 2 - 1) = 1 →
      ∃ f : GL (Fin N) K → E.𝔸 Λ, IsCc f ∧ (∀ z g, f (cen N F z * g) = (χ z : Z2 p) • f g) ∧
        (∃ α, IsUnit (E.twist η hη (mu F s S Λ f α))) ∧
        ∃ α, IsUnit (mu F s S Λ (fun g => (η (S.π g.det))⁻¹.val • E.twist η hη (f g)) α)) :
    ∃ v : Set (Z2 p)ˣ → E.𝔸 Λ, IsUnitDist v ∧ ∀ U : Set (GL (Fin N) K), IsTest .univ U → ∀ α,
      E.twist η hη (mu F s S Λ (fun y => if y ∈ U then (1 : E.𝔸 Λ) else 0) α) =
        adic (E.𝕀 Λ) v fun z => mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val •
          E.twist η hη (if cen N F z * g ∈ U then (1 : E.𝔸 Λ) else 0)) α := by
  letI := act F N
  haveI : ContinuousSMul (Z2 p)ˣ (GL (Fin N) K) := act_cont F
  haveI : PComplete p (E.𝔸 Λ) := .of_mem _ (ArtinSoluble.L.Rep.Shear.p_mem Λ E)
  have d := (isMeas F s N S Λ).dist
  have cE : ∀ f : GL (Fin N) K → E.𝔸 Λ, IsCc f →
      IsCont (E.𝕀 Λ) fun g => (η (S.π g.det))⁻¹.val • E.twist η hη (f g) := by
    intro f hf
    have hc : IsCont (E.𝕀 Λ) fun g => E.twist η hη (f g) :=
      .of_cc ⟨hf.smooth.comp _, hf.compact.comp_left (map_zero _)⟩
    simpa only [Algebra.smul_def] using hc.mul_left (smooth_det S Λ η hη)
  have mu_add : ∀ f g : GL (Fin N) K → E.𝔸 Λ, IsCont (E.𝕀 Λ) f → IsCont (E.𝕀 Λ) g → ∀ α,
      mu F s S Λ (fun x => f x + g x) α = mu F s S Λ f α + mu F s S Λ g α :=
    fun f g hf hg α => adic_add (d α) hf hg
  have mu_mul : ∀ f : GL (Fin N) K → E.𝔸 Λ, IsCont (E.𝕀 Λ) f → ∀ (b : E.𝔸 Λ) α,
      mu F s S Λ (fun x => b * f x) α = b * mu F s S Λ f α :=
    fun f hf b α => adic_const_mul (d α) hf b
  have addE : ∀ f g : GL (Fin N) K → E.𝔸 Λ, IsCc f → IsCc g →
      (fun α => mu F s S Λ (fun x => (η (S.π x.det))⁻¹.val • E.twist η hη ((f + g) x)) α) =
        (fun α => mu F s S Λ (fun x => (η (S.π x.det))⁻¹.val • E.twist η hη (f x)) α) +
        (fun α => mu F s S Λ (fun x => (η (S.π x.det))⁻¹.val • E.twist η hη (g x)) α) := by
    intro f g hf hg
    funext α
    simp only [Pi.add_apply, map_add, smul_add]
    exact mu_add _ _ (cE f hf) (cE g hg) α
  have smulE : ∀ (w : Z2 p) (f : GL (Fin N) K → E.𝔸 Λ), IsCc f →
      (fun α => mu F s S Λ (fun x => (η (S.π x.det))⁻¹.val • E.twist η hη ((w • f) x)) α) =
        w • (fun α => mu F s S Λ (fun x => (η (S.π x.det))⁻¹.val • E.twist η hη (f x)) α) := by
    intro w f hf
    funext α
    have e1 : ∀ x, (η (S.π x.det))⁻¹.val • E.twist η hη ((w • f) x) =
        algebraMap (Z2 p) (E.𝔸 Λ) w * ((η (S.π x.det))⁻¹.val • E.twist η hη (f x)) := by
      intro x
      rw [Pi.smul_apply, Algebra.smul_def w, map_mul,
        show algebraMap (Z2 p) (E.𝔸 Λ) w = algebraMap Λ (E.𝔸 Λ) (algebraMap (Z2 p) Λ w) from rfl,
        ArtinSoluble.L.Rep.Shear.twist_const]
      simp only [Algebra.smul_def]
      ring
    simp only [e1]
    rw [mu_mul _ (cE f hf), Pi.smul_apply, Algebra.smul_def]
  have unitE : ∀ χ : (Z2 p)ˣ →* (Z2 p)ˣ, IsLocallyConstant χ → χ ^ (p ^ 2 - 1) = 1 →
      ∃ f : GL (Fin N) K → E.𝔸 Λ, IsCc f ∧ (∀ (z : (Z2 p)ˣ) x, f (z • x) = (χ z : Z2 p) • f x) ∧
        ∃ α, IsUnit (mu F s S Λ (fun x => (η (S.π x.det))⁻¹.val • E.twist η hη (f x)) α) := by
    intro χ hχ h2
    obtain ⟨f, hf, heq, -, hα⟩ := unit χ hχ h2
    exact ⟨f, hf, fun z x => heq z x, hα⟩
  obtain ⟨κ, ⟨hκd, -, hκ⟩, -⟩ := proportion₂ (p := p) (B := E.𝔸 Λ) (ι := Pole p (F.Idx N))
    (fun z x h => act_free F z x h)
    (fun f α => mu F s S Λ (fun x => (η (S.π x.det))⁻¹.val • E.twist η hη (f x)) α)
    (fun f α => E.twist η hη (mu F s S Λ f α))
    addE smulE prop unitE
  have hκu : IsUnitDist κ := by
    refine isUnitDist_of_tame (I := E.𝕀 Λ) (ArtinSoluble.L.Rep.Shear.p_mem Λ E) (algebraMap (Z2 p) (E.𝔸 Λ)) hκd
      fun χ hχ h2 => ?_
    obtain ⟨f, hf, heq, ⟨α, hα⟩, -⟩ := unit χ hχ h2
    have e1 := hκ f hf α
    beta_reduce at e1
    have e2 : ∀ z : (Z2 p)ˣ, mu F s S Λ (fun x => (η (S.π x.det))⁻¹.val • E.twist η hη (f (z • x))) α =
        algebraMap (Z2 p) (E.𝔸 Λ) (χ z) * mu F s S Λ (fun x => (η (S.π x.det))⁻¹.val • E.twist η hη (f x)) α := by
      intro z
      have heq' : ∀ x, f (z • x) = (χ z : Z2 p) • f x := heq z
      simp only [heq']
      rw [← Algebra.smul_def]
      exact congrFun (smulE (χ z) f hf) α
    simp only [e2] at e1
    have e3 := ArtinAllFields.Cx.Lc.integ_map hκd (LocalMeasure.isSch_of_isLocallyConstant (hχ.comp fun u => algebraMap (Z2 p) (E.𝔸 Λ) u))
      (LinearMap.mulRight (E.𝔸 Λ) (mu F s S Λ (fun x => (η (S.π x.det))⁻¹.val • E.twist η hη (f x)) α))
    simp only [LinearMap.mulRight_apply, Function.comp_apply] at e3
    rw [e3] at e1
    rw [e1] at hα
    exact isUnit_of_mul_isUnit_left hα
  have descentField1 : Continuous fun z : (Z2 p)ˣ => cen N F z := by
    refine (continuous_id.smul (continuous_const (y := (1 : GL (Fin N) K)))).congr fun z => ?_
    show cen N F z * 1 = cen N F z
    exact mul_one _
  let ψ : (Z2 p)ˣ →* (E.𝔸 Λ)ˣ := (((Units.map (algebraMap Λ (E.𝔸 Λ)).toMonoidHom).comp η).comp
    S.π.toMonoidHom).comp (Matrix.GeneralLinearGroup.det.comp (cen N F))
  have hψA : ArtinSoluble.Iwasawa.AdicCont (E.𝕀 Λ) ψ :=
    (adicCont_site S Λ η hη).comp
      ⟨Matrix.GeneralLinearGroup.det.comp (cen N F), Matrix.GeneralLinearGroup.continuous_det.comp descentField1⟩
  have hψ : IsCont (E.𝕀 Λ) fun z => (ψ z : E.𝔸 Λ) := ⟨.of_compactSpace _, smooth_of_adicCont hψA⟩
  obtain ⟨-, hvint, hvu⟩ := char_dist (E.𝕀 Λ) hκd ψ hψ
  refine ⟨_, hvu hκu, fun U hU α => ?_⟩
  have hfU : IsCc fun y : GL (Fin N) K => if y ∈ U then (1 : E.𝔸 Λ) else 0 :=
    have h := ArtinAllFields.Cx.Lc.IsSch.ite hU (1 : E.𝔸 Λ)
    ⟨h.1, h.2⟩
  have hfz : ∀ z : (Z2 p)ˣ, IsCc fun g : GL (Fin N) K => if cen N F z * g ∈ U then (1 : E.𝔸 Λ) else 0 := fun z =>
    ⟨hfU.smooth.comp_continuous (continuous_const_mul _),
      hfU.compact.comp_homeomorph (Homeomorph.mulLeft (cen N F z))⟩
  have hstab : ∀ᶠ w in 𝓝 (1 : (Z2 p)ˣ), ∀ x, (cen N F w * x ∈ U ↔ x ∈ U) := by
    have hc : Continuous fun q : (Z2 p)ˣ × GL (Fin N) K => cen N F q.1 * q.2 :=
      (descentField1.comp continuous_fst).mul continuous_snd
    have h1 : ∀ᶠ w in 𝓝 (1 : (Z2 p)ˣ), ∀ x ∈ U, cen N F w * x ∈ U :=
      hU.compact.eventually_forall_of_forall_eventually fun x hx =>
        hc.continuousAt.preimage_mem_nhds (by simpa using hU.isOpen.mem_nhds hx)
    have h2 : ∀ᶠ w in 𝓝 (1 : (Z2 p)ˣ), ∀ x ∈ U, cen N F w⁻¹ * x ∈ U := by
      have : Tendsto (fun w : (Z2 p)ˣ => w⁻¹) (𝓝 1) (𝓝 1) := by
        simpa using (continuous_inv.tendsto (1 : (Z2 p)ˣ))
      exact this.eventually h1
    filter_upwards [h1, h2] with w hw1 hw2 x
    refine ⟨fun hx => ?_, hw1 x⟩
    have := hw2 _ hx
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at this
  have hh : IsLocallyConstant fun z : (Z2 p)ˣ => mu F s S Λ (fun g => (η (S.π g.det))⁻¹.val •
      E.twist η hη (if cen N F z * g ∈ U then (1 : E.𝔸 Λ) else 0)) α := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z0 => ?_
    have ht : Tendsto (fun z => z0⁻¹ * z) (𝓝 z0) (𝓝 1) := by
      simpa using (continuous_const_mul z0⁻¹ : Continuous fun z : (Z2 p)ˣ => z0⁻¹ * z).tendsto z0
    filter_upwards [ht.eventually hstab] with z hz
    have key : ∀ g, (cen N F z * g ∈ U ↔ cen N F z0 * g ∈ U) := fun g => by
      have e : cen N F z * g = cen N F (z0⁻¹ * z) * (cen N F z0 * g) := by
        rw [← mul_assoc, ← map_mul, show z0⁻¹ * z * z0 = z by rw [mul_comm z0⁻¹ z, inv_mul_cancel_right]]
      rw [e]
      exact hz _
    simp only [key]
  have hR : ∀ z : (Z2 p)ˣ, mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val •
        E.twist η hη (if cen N F z * g ∈ U then (1 : E.𝔸 Λ) else 0)) α =
      ((ψ z)⁻¹ : (E.𝔸 Λ)ˣ).val * mu F s S Λ (fun g => (η (S.π g.det))⁻¹.val •
        E.twist η hη (if cen N F z * g ∈ U then (1 : E.𝔸 Λ) else 0)) α := by
    intro z
    rw [← mu_mul _ (cE _ (hfz z))]
    congr 1
    funext g
    simp only [ψ, map_mul, mul_inv, Units.val_mul, mul_smul, MonoidHom.coe_comp, Function.comp_apply,
      MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom, Units.coe_map_inv, MonoidHom.coe_coe,
      Algebra.smul_def]
    rw [mul_assoc]
    rfl
  have hRc : IsCont (E.𝕀 Λ) fun z => mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val •
      E.twist η hη (if cen N F z * g ∈ U then (1 : E.𝔸 Λ) else 0)) α := by
    simp only [hR]
    exact (IsCont.of_isSchwartz (LocalMeasure.isSch_of_isLocallyConstant hh)).mul_left (smooth_of_adicCont hψA.inv)
  have e1 := hκ _ hfU α
  beta_reduce at e1
  rw [e1, hvint _ hRc]
  simp only [hR, Units.mul_inv_cancel_left]
  rw [adic_eq_integ hκd (LocalMeasure.isSch_of_isLocallyConstant hh)]
  rfl

end ArtinAllFieldsProofs.UniversalTwistGluing
