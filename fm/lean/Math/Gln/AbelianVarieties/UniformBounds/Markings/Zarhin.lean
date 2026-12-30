import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements
import Gln.AbelianVarieties.UniformBounds.Markings.ZarhinMatrices
import Gln.ZilberPink.Shimura.SiegelSpace.StableLatticeDenominators
import Gln.ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import Gln.ZilberPink.Siegel.WeaklySpecial.SymplecticAction

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.ZarhinTrick₂
open Matrix ShimuraZilberPink.PS
variable {a b c : Type}
theorem dvd_of {N : ℕ+} {A B : Matrix a b ℤ} (k : zc (ZMod N) A = zc (ZMod N) B) (i : a) (j : b) : ((N : ℕ) : ℤ) ∣ (A - B) i j :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun k i) j).symm
def pr (N : ℕ+) : ProfiniteIntegerRing →+* ZMod N := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N).comp ProfiniteIntegerRing.subtype
theorem reduceMod_mul_distrib [Fintype b] (N : ℕ+) (A : Matrix a b ProfiniteIntegerRing) (B : Matrix b c ProfiniteIntegerRing) : rd N (A * B) = rd N A * rd N B := Matrix.map_mul (f := pr N)
theorem reduceMod_intCast_zmod (N : ℕ+) (A : Matrix a b ℤ) : rd N (zc ProfiniteIntegerRing A) = zc (ZMod N) A := by ext i j; exact map_intCast (pr N) _
theorem lft (N : ℕ+) (A : Matrix a b ProfiniteIntegerRing) : ∃ r, zc (ZMod N) r = rd N A := ⟨(rd N A).map ZMod.cast, by ext i j; exact ZMod.intCast_zmod_cast _⟩
theorem realCast_eq_intCastMatrix (A : Matrix a b ℤ) : rc (zm A) = zc ℝ A := by ext i j; exact Rat.cast_intCast _
end AbelianUniformBounds.P.ZarhinTrick₂

open Matrix ShimuraZilberPink.PS AbelianUniformBounds.P.ZarhinTrick₂ in
theorem AbelianUniformBounds.P.zarhinTrick_holds₂ (_ : AbelianUniformBounds.CoherentResidueProperties) (a1 : SiegelZilberPink.GaloisMarkingExists) : AbelianUniformBounds.ZarhinTrick := by
  rintro k ι _ _ L ⟨h, τ, E, φ, rfl, hτ, hE, hJ, hj, hm⟩
  obtain ⟨α, sp, ⟨a, b, ba, f⟩, N₀, o, g⟩ := core rfl hE hJ
  obtain ⟨s1, s2⟩ := SiegelZilberPink.ThetaGaloisAction.ratAction_mem_siegel_and_intertwines_complexStructure SiegelZilberPink.L2_holds sp hτ
  simp only [realCast_eq_intCastMatrix] at f
  refine ⟨_, ⟨s1, fun σ fx => ?_⟩, a, b, ba, f _ _ _ hj (by rw [mul_neg, neg_mul]; exact congrArg Neg.neg s2)⟩
  obtain ⟨s, rfl⟩ : ∃ s : FixingAutomorphisms k, s.1 = σ := ⟨⟨σ, (mem_fixingSubgroup_iff _).2 fx⟩, rfl⟩
  obtain ⟨u, ⟨u', mk, hu⟩, hφ⟩ := hm s
  refine ShimuraZilberPink.PS.iso SiegelZilberPink.L1_holds SiegelZilberPink.L2_holds a1 mk sp o fun N N0 dv => ?_
  obtain ⟨N, rfl⟩ : ∃ N' : ℕ+, N' = N := ⟨⟨N, N0⟩, rfl⟩
  obtain ⟨r, hr⟩ := lft N (L.ρ s)
  obtain ⟨r', hr'⟩ := lft N (L.ρ s⁻¹)
  obtain ⟨c, -, hc⟩ := mk.mul N N0
  refine g N dv (u' N) r r' c (fun i => dvd_of ?_) hc (dvd_of ?_)
  · rw [intCastMatrix_mul₃, intCastMatrix_mul₃, hr, ← hu, ← reduceMod_intCast_zmod, ← reduceMod_mul_distrib, ← reduceMod_mul_distrib, hφ]
  · rw [intCastMatrix_mul₃, hr, hr', ← reduceMod_mul_distrib, ← map_mul, mul_inv_cancel, map_one, ← reduceMod_intCast_zmod]
    exact congrArg (rd N) (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
