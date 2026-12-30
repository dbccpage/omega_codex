import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.BaseChangeInvariance
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.TwistedLimitPoints
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime ArtinGalois.Fam.HeckeAlgebraTwist ArtinGalois.Fam.TwistedLimitPoints
open DworkFamily.St (Fld Ql AbsGaloisRat Gal IsFrob Zb)

theorem sat_zero {K : Fld} [NumberField K] {m : ℕ} (hm : 0 < m) (w : RamanujanSelberg.Pl K) (a : Multiset ℂ) :
    ¬ SatAt w (0 : RamanujanSelberg.G K m → ℂ) a := by
  rintro ⟨ψ, hψ, hne, -⟩
  apply hne
  have hsp : ArtinGalois.Aut.SatakeSpan (0 : RamanujanSelberg.G K m → ℂ) = ⊥ := by
    unfold ArtinGalois.Aut.SatakeSpan
    rw [Submodule.span_eq_bot]
    rintro ψ ⟨-, hc, hev⟩
    exfalso
    obtain ⟨u, hu⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_place_of_eventually_cofinite hev
    have hs : ∀ x : ℂ, RamanujanSelberg.Sat u (0 : RamanujanSelberg.G K m → ℂ) (Multiset.replicate m x) := by
      intro x
      refine ⟨by simp, fun k _ g => rfl, fun ϖ _ i _ g => ?_⟩
      simp [RamanujanSelberg.hecke]
    have h01 := ArtinGaloisProofs.HeckePolysInterpolate.sat_unique u ψ hc.ne (hu _ (hs 0)) (hu _ (hs 1))
    have h0 : (0 : ℂ) ∈ Multiset.replicate m (0 : ℂ) := Multiset.mem_replicate.2 ⟨hm.ne', rfl⟩
    rw [h01, Multiset.mem_replicate] at h0
    exact zero_ne_one h0.2
  rw [hsp] at hψ
  exact (Submodule.mem_bot ℂ).1 hψ

theorem zeta_pow {B : Base} (u : ℂˣ) {r : ℕ} (h : u ^ r = 1) : B.iC.symm ((u⁻¹ : ℂˣ) : ℂ) ^ r = 1 := by
  rw [← map_pow, ← Units.val_pow_eq_pow_val, inv_pow, h, inv_one, Units.val_one, map_one]

theorem esymm_mul (a : Multiset ℂ) (z : ℂ) (i : ℕ) : (a.map (· * z)).esymm i = z ^ i * a.esymm i := by
  rw [← smul_eq_mul, Multiset.pow_smul_esymm]
  congr 2
  funext x
  rw [smul_eq_mul, mul_comm]

def arithTr {B : Base} {D : Datum B} {K1 K2 : Fld} [NumberField K1] [NumberField K2] {h1 : D.kF ≤ K1} {h1' : K1 ≤ D.K}
    {h2 : D.kF ≤ K2} {h2' : K2 ≤ D.K} (χ : Arith (D.sub K1 h1 h1')) : Arith (D.sub K2 h2 h2') :=
  ⟨χ.μ, χ.δ, χ.cμ, χ.cδ, χ.fδ, χ.χ, χ.fχ, χ.m, χ.m0, χ.eq⟩

end ArtinGaloisProofs.TwistedLimitPoints
