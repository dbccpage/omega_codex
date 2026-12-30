import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualSelmerBound.DescentStep
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.FiniteOrderElements
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.FrobeniusElements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.FiniteExtension
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Sel
noncomputable section
namespace ArtinGaloisProofs.DualModuleBound
open ArtinGaloisProofs.AdjointCocycleLevel (adjointAction_eq_self_of_trivial adjointAction_mul₂ twistedHom_apply_one gal_mem sqrt_fix adjointAction_tensor_of_commute)

variable {p : ℕ} [Fact p.Prime] (E : Cf p)

def cob (δ : Qb) (r₀ : Rep p (OE E)) (m : ℕ) (U : TorsionMatrixDual E m) (g : G) : TorsionMatrixDual E m :=
  (AddMonoidHom.mulLeft (epm p m g)).comp (U.comp (am E δ r₀ m g⁻¹)) - U

theorem cob_apply (δ : Qb) (r₀ : Rep p (OE E)) (m : ℕ) (U : TorsionMatrixDual E m) (g : G) (x : TorsionMatrixModule E m) :
    cob E δ r₀ m U g x = epm p m g * U (am E δ r₀ m g⁻¹ x) - U x := rfl

theorem cob_add (δ : Qb) (r₀ : Rep p (OE E)) (m : ℕ) (U V : TorsionMatrixDual E m) (g : G) (x : TorsionMatrixModule E m) :
    cob E δ r₀ m (U + V) g x = cob E δ r₀ m U g x + cob E δ r₀ m V g x := by
  simp only [cob_apply, AddMonoidHom.add_apply]; ring

theorem cob_nsmul (δ : Qb) (r₀ : Rep p (OE E)) (m c : ℕ) (U : TorsionMatrixDual E m) (g : G) (x : TorsionMatrixModule E m) :
    cob E δ r₀ m (c • U) g x = c • cob E δ r₀ m U g x := by
  simp only [cob_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]; ring

theorem cob_zero (δ : Qb) (r₀ : Rep p (OE E)) (m : ℕ) (g : G) (x : TorsionMatrixModule E m) : cob E δ r₀ m 0 g x = 0 := by
  simp [cob_apply]

section
variable {δ s : Qb} {F : Fld} (r₀ : Rep p (OE E)) (ok : Ok δ s F) (hl : IsLift δ s F r₀)
include ok hl

theorem am_mul (m : ℕ) {g h : G} (hg : g ∈ Gal F) (hh : h ∈ Gal F) (x : TorsionMatrixModule E m) :
    am E δ r₀ m (g * h) x = am E δ r₀ m g (am E δ r₀ m h x) :=
  adjointAction_mul₂ (ArtinGaloisProofs.LiftingIterationStep.push_isLift _ Ideal.Quotient.mk_surjective hl).hom (sqrt_fix ok) hg hh x

theorem coboundary_isDualCocycle (m : ℕ) (U : TorsionMatrixDual E m) : Z1d p m (Gal F) (fun g => am E δ r₀ m g) (cob E δ r₀ m U) := by
  intro g hg h hh x
  simp only [cob_apply]
  rw [mul_inv_rev, am_mul E r₀ ok hl m (inv_mem hh) (inv_mem hg), ArtinGaloisProofs.FiniteOrderAnnihilation.cyclotomicCharModPow_mul]
  ring
end

theorem dualCocycle_sub {m : ℕ} {H : Subgroup G} {a : G → TorsionMatrixModule E m → TorsionMatrixModule E m} {z w : G → TorsionMatrixDual E m}
    (hz : Z1d p m H a z) (hw : Z1d p m H a w) : Z1d p m H a (z - w) := by
  intro g hg h hh x
  simp only [Pi.sub_apply, AddMonoidHom.sub_apply]
  rw [hz g hg h hh x, hw g hg h hh x]; ring

theorem dualCocycle_nsmul {m : ℕ} {H : Subgroup G} {a : G → TorsionMatrixModule E m → TorsionMatrixModule E m} {z : G → TorsionMatrixDual E m} (c : ℕ)
    (hz : Z1d p m H a z) : Z1d p m H a (c • z) := by
  intro g hg h hh x
  simp only [Pi.smul_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
  rw [hz g hg h hh x]; ring

theorem smooth_oneCochain_sub {Y : Type} [AddCommGroup Y] {H : Subgroup G} {z w : G → Y} (hz : IsLocallyConstantOnSubgroup H z) (hw : IsLocallyConstantOnSubgroup H w) :
    IsLocallyConstantOnSubgroup H (z - w) := by
  obtain ⟨N, hN, hf⟩ := hz
  obtain ⟨N', hN', hf'⟩ := hw
  refine ⟨N ⊔ N', ArtinGaloisProofs.B3full.fin_sup hN hN', fun g hg u hu => ?_⟩
  rw [ArtinGaloisProofs.B3full.gal_sup] at hu
  simp only [Pi.sub_apply]
  rw [hf g hg u ⟨hu.1, hu.2.1⟩, hf' g hg u ⟨hu.1, hu.2.2⟩]

theorem smooth_oneCochain_nsmul {Y : Type} [AddCommGroup Y] {H : Subgroup G} {z : G → Y} (c : ℕ) (hz : IsLocallyConstantOnSubgroup H z) :
    IsLocallyConstantOnSubgroup H (c • z) := by
  obtain ⟨N, hN, hf⟩ := hz
  exact ⟨N, hN, fun g hg u hu => by simp only [Pi.smul_apply]; rw [hf g hg u hu]⟩

theorem smooth_coboundary {δ s : Qb} {F : Fld} (fd : FiniteDimensional ℚ_[p] E) (r₀ : Rep p (OE E)) (ok : Ok δ s F)
    (hl : IsLift δ s F r₀) {m : ℕ} (hm : 1 ≤ m) [Finite (IntegersModPrimePow₃ E m)] (U : TorsionMatrixDual E m) :
    IsLocallyConstantOnSubgroup (Gal F) (cob E δ r₀ m U) := by
  obtain ⟨L, hL, hkL, hL1⟩ := ArtinGaloisProofs.AdjointCocycleLevel.small ok (isComplete_integers_mod_pow E fd hm)
    (ArtinGaloisProofs.LiftingIterationStep.push_isLift _ Ideal.Quotient.mk_surjective hl) (Set.toFinite _)
  have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨L ⊔ AutomorphyLiftingStatement.cyc (p ^ m), ArtinGaloisProofs.B3full.fin_sup hL (ArtinGaloisProofs.B3full.fin_cyc _ hp), fun g hg u hu => ?_⟩
  rw [ArtinGaloisProofs.B3full.gal_sup] at hu
  obtain ⟨huF, huL, huc⟩ := hu
  ext x
  have hu' : u⁻¹ ∈ Gal L := inv_mem huL
  have hδ : u⁻¹ δ = δ := gal_mem hu' (hkL (ArtinGaloisProofs.AdjointCocycleLevel.generator_mem_adjoinField δ F))
  simp only [cob_apply]
  rw [ArtinGaloisProofs.FiniteOrderAnnihilation.cyclotomicCharModPow_mul, ArtinGaloisProofs.FiniteOrderAnnihilation.one_of_fix huc, mul_one, mul_inv_rev,
    am_mul E r₀ ok hl m (inv_mem huF) (inv_mem hg)]
  rw [show am E δ r₀ m u⁻¹ (am E δ r₀ m g⁻¹ x) = am E δ r₀ m g⁻¹ x from adjointAction_eq_self_of_trivial (hL1 _ hu') hδ _]

theorem cob_eq_zero_on_inertia {δ : Qb} {F : Fld} (r₀ : Rep p (OE E)) (hu : UnrOff δ F (fun P => (p : Zb) ∈ P) r₀) {m : ℕ}
    (U : TorsionMatrixDual E m) (P : Ideal Zb) (hP : P.IsMaximal) (hpP : (p : Zb) ∉ P) (u : G) (hu' : u ∈ Ine P ⊓ Gal F) :
    cob E δ r₀ m U u = 0 := by
  haveI := hP
  ext x
  have h1 := hu P hP hpP u⁻¹ (inv_mem hu')
  have ha : am E δ r₀ m u⁻¹ x = x := adjointAction_eq_self_of_trivial (by rw [show push (Ideal.Quotient.mk _) r₀ u⁻¹ =
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk _) (r₀ u⁻¹) from rfl, h1.1, map_one]) h1.2 x
  rw [cob_apply, ha, ArtinGaloisProofs.TamePoitouTateDuality.epm_eq_one_of_mem_inertia m hpP hu'.1, one_mul, sub_self]
  rfl

theorem cob_phi {δ s : Qb} {F : Fld} (r₀ : Rep p (OE E)) (hl : IsLift δ s F r₀) {m : ℕ} (U : TorsionMatrixDual E m) {g : G}
    (hg : g ∈ Gal (kF δ F)) (hc : g ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ m))) {e : Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ E m)}
    (he : IsProj (push (Ideal.Quotient.mk _) r₀ g) e) (x : IntegersModPrimePow₃ E m) : cob E δ r₀ m U g (x • e) = 0 := by
  have hl' := ArtinGaloisProofs.LiftingIterationStep.push_isLift (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) Ideal.Quotient.mk_surjective hl
  have hinv := ArtinGaloisProofs.LiftOfSeedRepresentation.r_inv hl' hg
  have hd : g⁻¹ δ = δ := gal_mem (inv_mem hg) (ArtinGaloisProofs.AdjointCocycleLevel.generator_mem_adjoinField δ F)
  have hcm : Commute e (push (Ideal.Quotient.mk _) r₀ g⁻¹).val := by
    rw [hinv]; exact he.2.1.units_inv_right
  have ht : x • e = tn e x := by ext a b; show x * e a b = e a b * x; exact mul_comm _ _
  rw [cob_apply, ArtinGaloisProofs.FiniteOrderAnnihilation.one_of_fix hc, one_mul, ht]
  show U (adM δ (push (Ideal.Quotient.mk _) r₀) g⁻¹ (tn e x)) - U (tn e x) = 0
  rw [adjointAction_tensor_of_commute hd hcm, sub_self]

end ArtinGaloisProofs.DualModuleBound
