import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualSelmerBound.Coboundary
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Sel
noncomputable section
namespace ArtinGaloisProofs.DualModuleBound

variable {p : ℕ} [Fact p.Prime]

theorem r0_unr (S : NewtonLiftingData p) (x₀ : S.B.R →ₐ[OE S.E] OE S.E) (r₀ : Rep p (OE S.E))
    (hat : AtPt (Gal S.F) _ S.r' (x₀ : S.B.R →+* OE S.E) r₀) :
    UnrOff S.δ S.F (fun P => (p : Zb) ∈ P) r₀ := by
  intro P hP hpP g hg
  obtain ⟨h1, h2⟩ := S.unr P hP hpP g hg
  refine ⟨Units.ext ?_, h2⟩
  ext i j
  have := hat g hg.2 i j (if i = j then 1 else 0) (by rw [h1]; by_cases hij : i = j <;> simp [hij])
  rw [← this]
  by_cases hij : i = j <;> simp [hij]

def Gd (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (F : Fld) {ι : Type} (φ : ι → G) (m : ℕ) (z : G → TorsionMatrixDual E m) : Prop :=
  Z1d p m (Gal F) (fun g => am E δ r₀ m g) z ∧ IsLocallyConstantOnSubgroup (Gal F) z ∧
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ u ∈ Ine P ⊓ Gal F, z u = 0) ∧
  (∀ i e, IsProj (push (Ideal.Quotient.mk _) r₀ (φ i)) e → ∀ x : IntegersModPrimePow₃ E m, z (φ i) (x • e) = 0) ∧
  (∀ g, g ∉ Gal F → z g = 0)

theorem iter (PF : ProjFacts) (L71 : LemmaB7_1) (S : NewtonLiftingData p) (x₀ : S.B.R →ₐ[OE S.E] OE S.E)
    (r₀ : Rep p (OE S.E)) (hl0 : IsLift S.δ S.s S.F r₀)
    (hat : AtPt (Gal S.F) _ S.r' (x₀ : S.B.R →+* OE S.E) r₀) {ι : Type} (φ : ι → G) (hfull : S.Full φ)
    {m : ℕ} (hφc : ∀ i, φ i ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ m))) (hm : 3 * S.ν + 1 ≤ m) :
    ∀ a : ℕ, ∀ z : G → TorsionMatrixDual S.E m, Gd S.E S.δ r₀ S.F φ m z → (∀ g x, p ^ a • z g x = 0) → a + S.ν ≤ m →
      ∃ U : TorsionMatrixDual S.E m, ∀ g ∈ Gal S.F, ∀ x, ((p ^ S.ν : ℕ) : ZMod (p ^ m)) * z g x = cob S.E S.δ r₀ m U g x := by
  have hM' : Mod p (2 * S.ν + 1) S.ν S.δ S.s S.F S.W S.rb := S.mod
  haveI : Finite (IntegersModPrimePow₃ S.E m) := ArtinGaloisProofs.LiftingIterationStep.finite_integers_quotient_prime_pow S m
  have hkF : Gal (kF S.δ S.F) ≤ Gal S.F := ArtinGaloisProofs.AdjointCocycleLevel.gal_anti le_sup_left
  have hφk : ∀ i, φ i ∈ Gal (kF S.δ S.F) := fun i => by
    obtain ⟨g, hg, hu⟩ := hfull.1 i
    have hus : (g⁻¹ * φ i) S.s = S.s := ArtinGaloisProofs.AdjointCocycleLevel.gal_mem hu.1.1 ((le_sup_right : IntermediateField.adjoin ℚ {S.δ, S.s} ≤ compositumField S.δ S.s S.F)
      (IntermediateField.subset_adjoin ℚ _ (by simp)))
    have h1 : g ∈ Gal (kF S.δ S.F) := ArtinGaloisProofs.AdjointCocycleLevel.gal_anti (hM'.w.k.trans le_sup_left) hg.2.1
    have h2 : g⁻¹ * φ i ∈ Gal (kF S.δ S.F) := ArtinGaloisProofs.AdjointCocycleLevel.gal_anti (ArtinGaloisProofs.AdjointCocycleLevel.adjoinField_le_compositumField S.δ S.s S.F) hu.1.1
    have := mul_mem h1 h2
    rwa [mul_inv_cancel_left] at this
  have hunr := r0_unr S x₀ r₀ hat
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro z hz hza ham
  by_cases ha : a ≤ S.ν
  · refine ⟨0, fun g hg x => ?_⟩
    rw [cob_zero, ← nsmul_eq_mul, show p ^ S.ν = p ^ (S.ν - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel ha],
      ← smul_smul, hza, smul_zero]
  · obtain ⟨hz1, hzs, hzi, hzφ, hzo⟩ := hz
    set k := 2 * S.ν + 1 with hkdef
    set b := max a k with hbdef
    have hbm : b + S.ν ≤ m := by omega
    have hk : k ≤ m := by omega
    have hab : a ≤ b := le_max_left _ _
    have hkb : k ≤ b := le_max_right _ _
    let w : G → TorsionMatrixDual S.E m := (p ^ (b - k)) • z
    have hwk : ∀ g x, p ^ k • w g x = 0 := fun g x => by
      show p ^ k • (p ^ (b - k) • z g x) = 0
      rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hkb,
        show p ^ b = p ^ (b - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hab], ← smul_smul, hza, smul_zero]
    obtain ⟨F, hFk, hF⟩ := step PF L71 S x₀ r₀ hl0 hat φ hfull hk w (dualCocycle_nsmul S.E _ hz1) (smooth_oneCochain_nsmul _ hzs)
      (fun P hP hp u hu => by show p ^ (b - k) • z u = 0; rw [hzi P hP hp u hu, nsmul_zero]) hwk
      (fun i e he x => by show p ^ (b - k) • z (φ i) (x • e) = 0; rw [hzφ i e he x, nsmul_zero])
    set t := b - k + S.ν with htdef
    have htm : t ≤ m := by omega
    have hp : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    obtain ⟨H, hH⟩ := divide (p ^ m) (p ^ t) (torsionMatrixModule_pow_smul_eq_zero S.E m) F (fun x hx => by
      obtain ⟨y, rfl⟩ := torsion_exists_eq_pow_smul_of_pow_smul_eq_zero S.E htm x hx
      rw [map_nsmul, show m - t = (m - t - k) + k by omega, pow_add, ← smul_smul, hFk, smul_zero])
    have hHF : ∀ x, p ^ t • H x = F x := fun x => by rw [← map_nsmul, hH]
    let z₁ : G → TorsionMatrixDual S.E m := fun g => if g ∈ Gal S.F then z g - cob S.E S.δ r₀ m H g else 0
    have hz₁ : ∀ g ∈ Gal S.F, z₁ g = z g - cob S.E S.δ r₀ m H g := fun g hg => if_pos hg
    have hGd : Gd S.E S.δ r₀ S.F φ m z₁ := by
      refine ⟨fun g hg h hh x => ?_, ?_, ?_, ?_, fun g hg => if_neg hg⟩
      · rw [hz₁ _ (mul_mem hg hh), hz₁ g hg, hz₁ h hh]
        exact dualCocycle_sub S.E hz1 (coboundary_isDualCocycle S.E r₀ hM'.ok hl0 m H) g hg h hh x
      · obtain ⟨N, hN, hf⟩ := smooth_oneCochain_sub hzs (smooth_coboundary S.E S.fd r₀ hM'.ok hl0 (by omega) H)
        refine ⟨N, hN, fun g hg u hu => ?_⟩
        rw [hz₁ _ (mul_mem hg hu.1), hz₁ g hg]
        exact hf g hg u hu
      · intro P hP hp u hu
        rw [hz₁ u hu.2, hzi P hP hp u hu, cob_eq_zero_on_inertia S.E r₀ hunr H P hP hp u hu, sub_zero]
      · intro i e he x
        rw [hz₁ _ (hkF (hφk i)), AddMonoidHom.sub_apply, hzφ i e he x,
          cob_phi S.E r₀ hl0 H (hφk i) (hφc i) he x, sub_zero]
    have htor : ∀ g x, p ^ t • z₁ g x = 0 := by
      intro g x
      by_cases hg : g ∈ Gal S.F
      · rw [hz₁ g hg, AddMonoidHom.sub_apply, nsmul_sub]
        have e1 : p ^ t • z g x = ((p ^ S.ν : ℕ) : ZMod (p ^ m)) * w g x := by
          show p ^ t • z g x = ((p ^ S.ν : ℕ) : ZMod (p ^ m)) * (p ^ (b - k) • z g x)
          rw [← nsmul_eq_mul, smul_smul, ← pow_add, add_comm S.ν]
        have e2 : p ^ t • cob S.E S.δ r₀ m H g x = cob S.E S.δ r₀ m F g x := by
          rw [← cob_nsmul, show p ^ t • H = F from AddMonoidHom.ext (fun y => by rw [AddMonoidHom.nsmul_apply, hHF])]
        rw [e1, e2, hF g hg x, cob_apply, sub_self]
      · simp [z₁, hg]
    obtain ⟨U₁, hU₁⟩ := ih t (by omega) z₁ hGd htor (by omega)
    refine ⟨U₁ + p ^ S.ν • H, fun g hg x => ?_⟩
    have h1 := hU₁ g hg x
    rw [hz₁ g hg, AddMonoidHom.sub_apply] at h1
    rw [cob_add, cob_nsmul, ← h1, nsmul_eq_mul]
    ring

end ArtinGaloisProofs.DualModuleBound
