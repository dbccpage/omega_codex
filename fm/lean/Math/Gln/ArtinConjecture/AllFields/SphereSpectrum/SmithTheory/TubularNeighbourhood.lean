import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.TubeChains.Chains
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.PermutationModules.SplitCoefficients
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.BrauerQuotientChains
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory
open Ch ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K L R G Q Q' Q₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G]
  [MulSemiringAction G K] [MulSemiringAction G L] {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ : G}
  {θ₀ : Torus N K →* Equiv.Perm Q₀} {θ : Torus N L →* Equiv.Perm Q} {m : Q₀ → Q} {n : Equiv.Perm Q} {χ : Torus N L →* Rˣ} {χ₀ : Torus N K →* Rˣ}
  {B : BuildingTube N K G} {U : B.P → GA L N → Q → Prop}

theorem IsFix.exists_tube (h : IsFix X T Y S i σ θ₀ θ m n) (neat : IsNeatAction p S θ) (eqv : ∀ (τ : G) a, i (τ • a) = τ • i a) (cen : ∀ τ, Commute σ τ)
    {r} (good : B.IsGood X T r) : ∃ U, B.IsTube Y S i σ U n θ ∧ ∀ (τ : G) (ν : Equiv.Perm Q), IsOver Y S θ Y S θ (ArtinAllFields.Cx.gal L τ) ν → Commute n ν →
      ∀ x a q, U (B.gal τ x) (adelicGeneralLinearMap (ArtinAllFields.Cx.gal L τ) a) (ν q) ↔ U x a q := TubeChains.exists_tube h neat eqv cen good

namespace BuildingTube

theorem IsTube.comap (h : B.IsTube Y S i σ U n θ) {θ' : Torus N L →* Equiv.Perm Q'} {n' : Equiv.Perm Q'} (π : Q' → Q)
    (eqv : ∀ t q, π (θ' (part S ∘ t) q) = θ (part S ∘ t) (π q)) (comm : ∀ q, π (n' q) = n (π q)) :
    B.IsTube Y S i σ (fun x a q => U x a (π q)) n' θ' := TubeChains.comap h π eqv comm

theorem galoisActVertex_one (v : B.V) : B.galoisActVertex 1 v = v := TubeChains.galoisActVertex_triv (one_smul G) v
theorem galoisActVertex_mul (τ τ' : G) (v : B.V) : B.galoisActVertex (τ * τ') v = B.galoisActVertex τ (B.galoisActVertex τ' v) := 
  Vx.ext (Units.ext (Matrix.ext fun j k => mul_smul τ τ' (v.g.val j k))) (by simp [galoisActVertex, Set.image_image])
theorem galoisActVertex_actVx (τ : G) (γ) (v : B.V) : B.galoisActVertex τ (B.actVx γ v) = B.actVx (generalLinearEmbeddingMap (ArtinAllFields.Cx.gal K τ) γ) (B.galoisActVertex τ v) := by
  ext1 <;> simp [galoisActVertex, actVx, Set.image_image, B.comm]

theorem valid_core {π : Submodule R (GA K N → Q₀ → R)} : (B.core X (coef T (cong p K N) π)).Valid := (TubeChains.inside_core _ π).valid

namespace IsTube
variable (t : B.IsTube Y S i σ U n θ)
include t

theorem valid {π : Submodule R (GA L N → Q → R)} : (B.tube Y i U (coef S (cong p L N) π)).Valid := (TubeChains.inside_tube t _ π).valid

variable (h : IsFix X T Y S i σ θ₀ θ m n) (res : IsRes T S i σ χ₀ χ)
include h res

theorem projective {r} (good : B.IsGood X T r) : Module.Projective R (B.tube Y i U (inducedCoefficientModule Y S θ χ)).Ch := 
  have := h.finite
  have := projective_inducedCoefficientModule Y χ h.layer.up.toIsLev h.smooth res.smooth
  (TubeChains.inside_tube t _ _).projective (TubeChains.cutoff U) (TubeChains.cutoff_mem t h.smooth good) fun _ _ => TubeChains.cutoff_eq

theorem isMap_down : (B.tube Y i U (inducedCoefficientModule Y S θ χ)).IsMap (X.sys (inducedCoefficientModule X T θ₀ χ₀) .univ) id (fun v => .plain v.g) (pullFn 1 i m) := TubeChains.isMap_down h res

theorem isMap_up : (B.tube Y i U (inducedCoefficientModule Y S θ χ)).IsMap (Y.sys (inducedCoefficientModule Y S θ χ) .univ) (generalLinearEmbeddingMap i) (fun v => .plain (generalLinearEmbeddingMap i v.g)) id := TubeChains.isMap_up _

theorem legs (x) : B.aug X _ (B.brauerOnTube X Y i U (inducedCoefficientModule Y S θ χ) (inducedCoefficientModule X T θ₀ χ₀) m x) = B.down X Y i U _ _ m x ∧
    brauerOnChains i m _ _ (B.up Y i U _ x) = B.down X Y i U _ (inducedCoefficientModule X T θ₀ χ₀) m x := TubeChains.legs h res x

theorem isPerm (char : (p : R) = 0) (triv : ∀ a : K, σ • a = a) {r} (good : B.IsGood X T r) :
    IsPerm p (B.galTube Y i σ U (inducedCoefficientModule Y S θ χ) n) (B.brauerOnTube X Y i U _ (inducedCoefficientModule X T θ₀ χ₀) m) := 
  TubeChains.isPerm t h res triv good (PermutationModules.isSplit_coef h res char) (PermutationModules.coe_galoisCoefficientEnd h res) fun _ => rfl

end ArtinAllFields.SphereSpectrum.SmithTheory.BuildingTube.IsTube
