import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualSelmerBound.SelmerCocycles
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Sel
noncomputable section
namespace ArtinGaloisProofs.DualModuleBound

variable {p : ℕ} [Fact p.Prime]

theorem key (PF : ProjFacts) (L71 : LemmaB7_1) (S : NewtonLiftingData p) (x₀ : S.B.R →ₐ[OE S.E] OE S.E)
    (r₀ : Rep p (OE S.E)) (hl0 : IsLift S.δ S.s S.F r₀)
    (hat : AtPt (Gal S.F) _ S.r' (x₀ : S.B.R →+* OE S.E) r₀) {ι : Type} (φ : ι → G) (hfull : S.Full φ)
    (c : ℕ) {m : ℕ} (hφc : ∀ i, φ i ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ m))) (hm : 3 * S.ν + 1 + (c + 2 * S.ν + 1) ≤ m)
    (y : G → TorsionMatrixDual S.E m) (hy : y ∈ BoundedDualSelmerCocycles S r₀ φ c m) :
    ∃ U : TorsionMatrixDual S.E m, ∀ g ∈ Gal S.F, ∀ x, ((p ^ (c + 2 * S.ν + 1) : ℕ) : ZMod (p ^ m)) * y g x =
      cob S.E S.δ r₀ m U g x := by
  obtain ⟨hz1, hc, hcut, hcond⟩ := hy
  obtain ⟨hs, hi⟩ := smooth_and_eq_zero_on_inertia S r₀ hl0 hz1 hc
  let z₀ : G → TorsionMatrixDual S.E m := (p ^ (c + S.ν)) • y
  have hGd : Gd S.E S.δ r₀ S.F φ m z₀ := by
    refine ⟨dualCocycle_nsmul S.E _ hz1, smooth_oneCochain_nsmul _ hs, fun P hP hp u hu => ?_, fun i e he x => ?_, fun g hg => ?_⟩
    · show p ^ (c + S.ν) • y u = 0
      rw [hi P hP hp u hu, nsmul_zero]
    · show p ^ (c + S.ν) • y (φ i) (x • e) = 0
      rw [← map_nsmul]
      have : p ^ (c + S.ν) • (x • e) = ((p : IntegersModPrimePow₃ S.E m) ^ c * ((p : IntegersModPrimePow₃ S.E m) ^ S.ν * x)) • e := by
        ext a b
        simp only [Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, pow_add]
        push_cast
        ring
      rw [this, hcond i e he]
    · show p ^ (c + S.ν) • y g = 0
      rw [out_zero S hcut g hg, nsmul_zero]
  have htor : ∀ g x, p ^ (m - (c + S.ν)) • z₀ g x = 0 := by
    intro g x
    show p ^ (m - (c + S.ν)) • (p ^ (c + S.ν) • y g x) = 0
    rw [smul_smul, ← pow_add, show m - (c + S.ν) + (c + S.ν) = m by omega, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
  obtain ⟨U, hU⟩ := iter PF L71 S x₀ r₀ hl0 hat φ hfull hφc (by omega) (m - (c + S.ν)) z₀ hGd htor (by omega)
  refine ⟨p • U, fun g hg x => ?_⟩
  rw [cob_nsmul, ← hU g hg x]
  show _ = p • (((p ^ S.ν : ℕ) : ZMod (p ^ m)) * (p ^ (c + S.ν) • y g x))
  simp only [nsmul_eq_mul, Nat.cast_pow]
  ring

end ArtinGaloisProofs.DualModuleBound
