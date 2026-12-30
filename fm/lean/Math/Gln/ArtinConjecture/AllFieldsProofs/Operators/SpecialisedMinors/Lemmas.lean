import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwoMaps
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.CentreAction
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.ProportionalityLemma
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.UniversalCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical TensorProduct
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.SpecialisationCommutes
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)
variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
variable {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O]
    [Algebra (Z2 p) O]

theorem le_spec (ψ : Λ →+* O) [IsLocalHom ψ] : E.𝕀 Λ ≤ (E.𝕀 O).comap (E.spec ψ) := by
  show Ideal.map _ _ ≤ _
  refine Ideal.map_le_iff_le_comap.2 fun a m => ?_
  rw [Ideal.mem_comap, Ideal.mem_comap, Edge.map_algebraMap]
  exact Ideal.mem_map_of_mem _ (E.isHom_id.I_le ψ m)

variable (N) in
theorem spec_mu (ψ : Λ →+* O) [IsLocalHom ψ] (hψ : ∀ z : Z2 p, ψ (algebraMap _ Λ z) = algebraMap _ O z)
    {f : GL (Fin N) K → E.𝔸 Λ} (hf : IsCont (E.𝕀 Λ) f) (α : Pole p (F.Idx N)) :
    E.spec ψ (mu F s S Λ f α) = mu F s S O (fun g => E.spec ψ (f g)) α := by
  unfold mu
  rw [map_adic ((isMeas F s N S Λ).dist α) hf (E.spec ψ) (le_spec ψ)]
  congr 1
  funext U
  exact meas_map F s S Λ S E.isHom_id ψ (fun _ _ => rfl) hψ (fun _ _ => rfl) α

theorem spec_twist (ψ : Λ →+* O) [IsLocalHom ψ] (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ)
    (hO : ∀ g, (((Units.map ψ.toMonoidHom).comp η g : Oˣ) : O) - 1 ∈ maximalIdeal O) (x : E.𝔸 Λ) :
    E.spec ψ (E.twist η hη x) = E.twist ((Units.map ψ.toMonoidHom).comp η) hO (E.spec ψ x) :=
  (ArtinSoluble.L.Rep.Shear.twist_map E.isHom_id ψ hη hO (fun _ => rfl) x).symm

theorem isCont_twist {η : G →* Λˣ} (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) {f : GL (Fin N) K → E.𝔸 Λ}
    (hf : IsCont (E.𝕀 Λ) f) : IsCont (E.𝕀 Λ) fun g => E.twist η hη (f g) :=
  hf.map _ fun _ m => ArtinSoluble.L.Rep.Shear.twist_mem hη m

theorem isCont_smul {η : G →* Λˣ} (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) {f : GL (Fin N) K → E.𝔸 Λ}
    (hf : IsCont (E.𝕀 Λ) f) : IsCont (E.𝕀 Λ) fun g => (η (S.π g.det))⁻¹.val • f g := by
  simp only [Algebra.smul_def]
  refine hf.mul_left fun e => LocalMeasure.smooth_iff.2 fun x => ?_
  obtain ⟨U, H⟩ := ArtinSoluble.Iwasawa.AdicCont.of_sub_one_mem (PComplete.mem_maximalIdeal p Λ) hη e
  have c : Continuous fun y : GL (Fin N) K => (S.π y.det)⁻¹ * S.π x.det := by
    have := Matrix.GeneralLinearGroup.continuous_det (n := Fin N) (R := K)
    fun_prop
  filter_upwards [(U.isOpen.preimage c).mem_nhds (x := x) (by simp)] with y m
  have h1 : ((η (S.π y.det))⁻¹.val - (η (S.π x.det))⁻¹.val : Λ) = (η (S.π x.det))⁻¹.val * ((η ((S.π y.det)⁻¹ * S.π x.det)).val - 1) := by
    rw [map_mul, map_inv]
    generalize η (S.π y.det) = a
    generalize η (S.π x.det) = b
    rw [Units.val_mul, mul_sub, mul_one, mul_left_comm, ← Units.val_mul b⁻¹ b, inv_mul_cancel, Units.val_one, mul_one]
  have h2 : ((η (S.π y.det))⁻¹.val - (η (S.π x.det))⁻¹.val : Λ) ∈ maximalIdeal Λ ^ e := by
    rw [h1]; exact Ideal.mul_mem_left _ _ (H _ m)
  have h3 := Ideal.mem_map_of_mem (algebraMap Λ (E.𝔸 Λ)) h2
  rw [Ideal.map_pow, map_sub] at h3
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 (ArtinAllFields.EF.Op.Weak.max_le Λ E)) e h3

variable (N) in
theorem specialisation_comm_firstTwistMap (ψ : Λ →+* O) [IsLocalHom ψ] (hψ : ∀ z : Z2 p, ψ (algebraMap _ Λ z) = algebraMap _ O z)
    (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ)
    (hO : ∀ g, (((Units.map ψ.toMonoidHom).comp η g : Oˣ) : O) - 1 ∈ maximalIdeal O)
    {f : GL (Fin N) K → E.𝔸 Λ} (hf : IsCont (E.𝕀 Λ) f) (α : Pole p (F.Idx N)) :
    E.spec ψ (ArtinAllFieldsProofs.CentralActionTwist.mT F s N S Λ η hη f α) =
      ArtinAllFieldsProofs.CentralActionTwist.mT F s N S O ((Units.map ψ.toMonoidHom).comp η) hO (fun g => E.spec ψ (f g)) α := by
  unfold ArtinAllFieldsProofs.CentralActionTwist.mT
  rw [spec_twist ψ η hη hO, spec_mu F s N S ψ hψ hf]

variable (N) in
theorem specialisation_comm_secondTwistMap (ψ : Λ →+* O) [IsLocalHom ψ] (hψ : ∀ z : Z2 p, ψ (algebraMap _ Λ z) = algebraMap _ O z)
    (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ)
    (hO : ∀ g, (((Units.map ψ.toMonoidHom).comp η g : Oˣ) : O) - 1 ∈ maximalIdeal O)
    {f : GL (Fin N) K → E.𝔸 Λ} (hf : IsCont (E.𝕀 Λ) f) (α : Pole p (F.Idx N)) :
    E.spec ψ (ArtinAllFieldsProofs.CentralActionTwist.mE F s N S Λ η hη f α) =
      ArtinAllFieldsProofs.CentralActionTwist.mE F s N S O ((Units.map ψ.toMonoidHom).comp η) hO (fun g => E.spec ψ (f g)) α := by
  unfold ArtinAllFieldsProofs.CentralActionTwist.mE
  rw [spec_mu F s N S ψ hψ (isCont_smul S hη (isCont_twist hη hf))]
  congr 1
  funext g
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, spec_twist ψ η hη hO, ArtinSoluble.L.Rep.Shear.map_const E.isHom_id ψ]
  congr 2

def specAlg (ψ : Λ →+* O) [IsLocalHom ψ] (hψ : ∀ z : Z2 p, ψ (algebraMap _ Λ z) = algebraMap _ O z) :
    E.𝔸 Λ →ₐ[Z2 p] E.𝔸 O :=
  { toRingHom := E.spec ψ
    commutes' := fun z => by
      show E.spec ψ (algebraMap _ _ z) = algebraMap _ _ z
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact ((ArtinAllFieldsProofs.CentralActionTwist.specLin ψ hψ (E := E)).map_smul z 1).trans (congrArg (z • ·) (map_one (E.spec ψ))) }

theorem rTensor_eq (ψ : Λ →+* O) [IsLocalHom ψ] (hψ : ∀ z : Z2 p, ψ (algebraMap _ Λ z) = algebraMap _ O z) :
    (ArtinAllFieldsProofs.CentralActionTwist.specLin ψ hψ (E := E)).rTensor ℂ_[p] =
      (Algebra.TensorProduct.map (specAlg ψ hψ) (AlgHom.id (Z2 p) ℂ_[p])).toLinearMap := by
  apply TensorProduct.ext'
  intro a b
  rfl

theorem rTensor_minor (ψ : Λ →+* O) [IsLocalHom ψ] (hψ : ∀ z : Z2 p, ψ (algebraMap _ Λ z) = algebraMap _ O z)
    (a b c d : E.𝔸 Λ ⊗[Z2 p] ℂ_[p]) :
    (ArtinAllFieldsProofs.CentralActionTwist.specLin ψ hψ (E := E)).rTensor ℂ_[p] (a * b - c * d) =
      (ArtinAllFieldsProofs.CentralActionTwist.specLin ψ hψ (E := E)).rTensor ℂ_[p] a * (ArtinAllFieldsProofs.CentralActionTwist.specLin ψ hψ (E := E)).rTensor ℂ_[p] b -
      (ArtinAllFieldsProofs.CentralActionTwist.specLin ψ hψ (E := E)).rTensor ℂ_[p] c * (ArtinAllFieldsProofs.CentralActionTwist.specLin ψ hψ (E := E)).rTensor ℂ_[p] d := by
  rw [rTensor_eq]
  simp only [AlgHom.toLinearMap_apply, map_sub, map_mul]

theorem rTensor_twSum {Z X ι B B' : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [CompactSpace Z]
    [MulAction Z X] [CommRing B] [Algebra (Z2 p) B] [CommRing B'] [Algebra (Z2 p) B'] (φ : B →ₗ[Z2 p] B')
    (Z' : OpenSubgroup Z) (χ : Z →* ℂ_[p]ˣ) (m : (X → B) → ι → B) (m' : (X → B') → ι → B') (f : X → B) (f' : X → B') (i : ι)
    (h : ∀ c : Z, φ (m (fun x => f (c • x)) i) = m' (fun x => f' (c • x)) i) :
    φ.rTensor ℂ_[p] (ArtinAllFieldsProofs.CentralActionTwist.twSum₂ Z' χ m f i) = ArtinAllFieldsProofs.CentralActionTwist.twSum₂ Z' χ m' f' i := by
  have := Subgroup.quotient_finite_of_isOpen (Z' : Subgroup Z) Z'.isOpen
  unfold ArtinAllFieldsProofs.CentralActionTwist.twSum₂
  rw [map_finsum _ (Set.toFinite _)]
  congr 1
  funext c
  rw [LinearMap.rTensor_tmul, h]

end ArtinAllFieldsProofs.SpecialisationCommutes
