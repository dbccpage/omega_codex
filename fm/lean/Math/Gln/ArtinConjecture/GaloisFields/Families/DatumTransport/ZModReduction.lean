import Gln.ArtinConjecture.GaloisFields.Families.SystemOverGroundFields.TransportStatement
import Gln.ArtinConjecture.GaloisFields.Families.DatumTransport.HyperfilterReindexing
set_option autoImplicit false
open Filter NumberField
open ArtinGalois.Fam (Base Datum)
noncomputable section
namespace ArtinGaloisProofs.rks_bad

variable {B : Base}

def red (p : ℕ) {n m : ℕ} (hm : n ≤ m) : Multiplicative (ZMod (p ^ m)) →* Multiplicative (ZMod (p ^ n)) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ n))).toAddMonoidHom

theorem red_surj (p : ℕ) {n m : ℕ} (hm : n ≤ m) : Function.Surjective (red p hm) := by
  intro y
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ n))) (Multiplicative.toAdd y)
  exact ⟨Multiplicative.ofAdd x, by simp [red, hx]⟩

theorem red_self (p n : ℕ) (hm : n ≤ n) (x : Multiplicative (ZMod (p ^ n))) : red p hm x = x := by
  simp [red]

def reidx (D : Datum B) (h : ℕ → ℕ) (hle : ∀ n, n ≤ h n) (hinj : Function.Injective h) : Datum B :=
  { D with
    q := fun i n => D.q i (h n)
    hq := by
      intro x y hxy
      have h1 := @D.hq (x.1, h x.2) (y.1, h y.2) hxy
      simp only [Prod.mk.injEq] at h1
      exact Prod.ext h1.1 (hinj h1.2)
    qS := fun i n => D.qS i (h n)
    qt := fun i n => D.qt i (h n)
    hqt := fun i n => D.hqt i (h n)
    q_splitsCompletely := fun i n => D.q_splitsCompletely i (h n)
    qnorm := fun i n => by
      have h1 := congrArg (ZMod.castHom (pow_dvd_pow B.p (hle n)) (ZMod (B.p ^ n))) (D.qnorm i (h n))
      rw [map_natCast, map_one] at h1
      exact h1
    unif := fun i n => D.unif i (h n)
    hunif := fun i n => D.hunif i (h n)
    lg := fun i n => (red B.p (hle n)).comp (D.lg i (h n))
    hlg := fun i n => (red_surj B.p (hle n)).comp (D.hlg i (h n)) }

end ArtinGaloisProofs.rks_bad
