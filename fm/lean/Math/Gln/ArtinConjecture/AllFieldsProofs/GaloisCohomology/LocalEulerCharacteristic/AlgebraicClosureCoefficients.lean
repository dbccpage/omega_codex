import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.RationalForm
import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.InvariantsBaseChange
import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.StableLattice
import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.H1BaseChange
import Gln.ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.LimitAndRestriction
set_option autoImplicit false

open ArtinSoluble.P PadicHodge
open ArtinGalois.TateEulerLimit

namespace ArtinGaloisProofs.LimitEulerDescent
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem descRep_holds : DescRep p := by
  intro H U _ _ ρ d bs hH hρ
  classical
  let A : Γ p → Matrix (Fin d) (Fin d) (Qp p) := fun g => LinearMap.toMatrix bs bs (ρ g)
  have hm : ∀ a ∈ H, ∀ b ∈ H, A (a * b) = A a * A b := fun a ha b hb => by
    simp only [A, hρ.mul a ha b hb, LinearMap.toMatrix_mul]
  have hc : ContinuousOn A H := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact (hρ.cont (bs.coord i) (bs j)).congr fun g _ => by simp [A, LinearMap.toMatrix_apply]
  obtain ⟨E, fd, hE⟩ := ArtinGaloisProofs.desc.def_fld_mat hH A hm hc
  exact ⟨E, fd, fun g hg i j => hE g hg i j⟩

theorem limEuler_of (hL : StableLatticeExists₃ p) (hM : LimLatE p) (hB : EulerCharacteristicBaseChange p) : ArtinGalois.TateEulerCharacteristic.LimEuler p := by
  unfold ArtinGalois.TateEulerCharacteristic.LimEuler ArtinGalois.IwasawaControlTateDuality.TateEuler
  intro hF H U _ _ _ ρ hH hρ
  obtain ⟨E, fd, hE⟩ := descRep_holds p H U ρ _ (Module.finBasis (Qp p) U) hH hρ
  refine hB (fun E' H' V _ _ _ ρ' fd' hH' hρ' => ?_) H U ρ _ (Module.finBasis (Qp p) U) E fd hH hρ hE
  obtain ⟨n, bs, hbs⟩ := hL E' H' V ρ' fd' hH' hρ'
  exact hM hF E' H' V ρ' n bs fd' hH' hρ' hbs

end

theorem descRepC_holds : DescRepC := fun q _ => descRep_holds q

theorem stableLatticeAllPrimes_holds : StableLatticeAllPrimes := fun q _ => stableLatticeExists_holds₂ (p := q)

theorem baseChangeH1AllPrimes_holds : BaseChangeH1AllPrimes := fun q _ => baseChangeContinuousH1_holds (p := q)

theorem limEulerC_of (hZ : IntegralLimitEulerAllPrimes) (hR : RestrictScalarsEulerAllPrimes) : ArtinGalois.TateEulerCharacteristic.LimEulerC := by
  unfold ArtinGalois.TateEulerCharacteristic.LimEulerC
  intro q _
  exact limEuler_of q (stableLatticeExists_holds₂ (p := q)) (limLatE_of q (hZ q) (hR q))
    (baseChangeEuler_of_inv_of_h1 (baseChangeInvariants_holds (p := q)) (baseChangeContinuousH1_holds (p := q)))

end ArtinGaloisProofs.LimitEulerDescent

theorem ArtinGalois.TateEulerLimit.limitEulerOfIntegralLimit_holds : ArtinGalois.TateEulerLimit.LimitEulerOfIntegralLimit := by
  unfold ArtinGalois.TateEulerLimit.LimitEulerOfIntegralLimit
  exact fun hZ hR => ArtinGaloisProofs.LimitEulerDescent.limEulerC_of hZ hR
