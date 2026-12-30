import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualSelmerBound.TorsionDual
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Sel
noncomputable section
namespace ArtinGaloisProofs.DualModuleBound

variable {p : ℕ} [Fact p.Prime] (E : Cf p)

theorem reductionMatrix_adjointAction (δ : Qb) (r₀ : Rep p (OE E)) {k m : ℕ} (h : k ≤ m) (g : G) (x : TorsionMatrixModule E m) :
    rdX E h (am E δ r₀ m g x) = am E δ r₀ k g (rdX E h x) := by
  ext i j
  simp only [reductionMatrix_apply, am, adA, AddMonoidHom.mk'_apply, adM, map_sum, smul_eq_mul, map_mul, push,
    ArtinGaloisProofs.LiftingIterationStep.generalLinearGroup_map_val, ArtinGaloisProofs.LiftingIterationStep.generalLinearGroup_map_inv_val, Matrix.map_apply, reductionRingHom_mk]
  split_ifs <;> simp [map_neg, reductionMatrix_apply]

theorem castHom_cyclotomicCharModPow {k m : ℕ} (h : k ≤ m) (g : G) :
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k)) (epm p m g) = epm p k g := by
  simp only [epm]
  exact congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow k m h)) _

theorem dualInclusion_adjointAction (δ : Qb) (r₀ : Rep p (OE E)) {k m : ℕ} (h : k ≤ m) (f : TorsionMatrixDual E k) (g g' : G) (x : TorsionMatrixModule E m) :
    epm p m g * io E h f (am E δ r₀ m g' x) = up h (epm p k g * f (am E δ r₀ k g' (rdX E h x))) := by
  rw [dualInclusion_apply, reductionMatrix_adjointAction, ← castHom_cyclotomicCharModPow h, up_mul]

theorem up_injective {k m : ℕ} (h : k ≤ m) : Function.Injective (up (p := p) h) := fun a b e =>
  sub_eq_zero.1 (up_inj h _ (by rw [map_sub, e, sub_self]))

def down {k m : ℕ} (h : k ≤ m) (z : G → TorsionMatrixDual E m) (g : G) : TorsionMatrixDual E k :=
  if hz : ∃ f, io E h f = z g then hz.choose else 0

theorem down_spec {k m : ℕ} (h : k ≤ m) (z : G → TorsionMatrixDual E m) (hz : ∀ g x, p ^ k • z g x = 0) (g : G) :
    io E h (down E h z g) = z g := by
  have e : ∃ f, io E h f = z g := exists_dualInclusion_eq_of_pow_smul_eq_zero E h (z g) (hz g)
  simp only [down, dif_pos e]
  exact e.choose_spec

section
variable (δ : Qb) (r₀ : Rep p (OE E)) {k m : ℕ} (h : k ≤ m) (z : G → TorsionMatrixDual E m) (hz : ∀ g x, p ^ k • z g x = 0)
include hz

theorem dualCocycle_down (H : Subgroup G) (hc : Z1d p m H (fun g => am E δ r₀ m g) z) :
    Z1d p k H (fun g => am E δ r₀ k g) (down E h z) := by
  intro g hg g' hg' y
  obtain ⟨x, rfl⟩ := reductionMatrix_surjective E h y
  simp only []
  apply up_injective h
  rw [map_add, ← dualInclusion_adjointAction E δ r₀ h, ← dualInclusion_apply, ← dualInclusion_apply, down_spec E h z hz, down_spec E h z hz,
    down_spec E h z hz]
  exact hc g hg g' hg' x

theorem down_fac (H : Subgroup G) (N : Fld) (hc : FactorsThroughGalQuotient H N z) : FactorsThroughGalQuotient H N (down E h z) := by
  intro g hg u hu
  apply dualInclusion_injective E h
  rw [down_spec E h z hz, down_spec E h z hz, hc g hg u hu]

theorem unramifiedOutside_oneCochain_down (F : Fld) (S : Ideal Zb → Prop) (hc : C1S F S z) : C1S F S (down E h z) := by
  obtain ⟨N, hN, hf⟩ := hc
  exact ⟨N, hN, down_fac E h z hz _ N hf⟩

theorem down_zero (g : G) (hg : z g = 0) : down E h z g = 0 := by
  apply dualInclusion_injective E h
  rw [down_spec E h z hz, hg]
  ext x; simp [dualInclusion_apply, up]

theorem exists_torsion_dualCoboundary_eq_pow_mul (ν : ℕ) (H : Subgroup G) (hb : B1d p k (p ^ ν) H (fun g => am E δ r₀ k g) (down E h z)) :
    ∃ F : TorsionMatrixDual E m, (∀ x, p ^ k • F x = 0) ∧
      ∀ g ∈ H, ∀ x, ((p ^ ν : ℕ) : ZMod (p ^ m)) * z g x = epm p m g * F (am E δ r₀ m g⁻¹ x) - F x := by
  obtain ⟨f, hf⟩ := hb
  refine ⟨io E h f, fun x => ?_, fun g hg x => ?_⟩
  · rw [dualInclusion_apply, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  · rw [dualInclusion_adjointAction E δ r₀ h, dualInclusion_apply, ← map_sub, ← hf g hg, ← down_spec E h z hz g, dualInclusion_apply]
    have := up_mul h ((p ^ ν : ℕ) : ZMod (p ^ m)) (down E h z g (rdX E h x))
    rw [map_natCast] at this
    rw [this]
end

end ArtinGaloisProofs.DualModuleBound
