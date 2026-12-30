import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.UnipotentFixedVector
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.SplitFrobeniusDensity

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.T.TwistedTraceFamily

noncomputable section
namespace DerivedPatching.W.SplitFrobeniusDensity₂
variable {F : Fld} [NumberField F] [IsCMField F]

theorem dens_in (S : Finset (Pl F)) {N : Fld} (fN : FiniteDimensional ℚ N) (le : F ≤ N)
    {A : Type} {f : G → A} (hf : LcOn (Gal F) f) (p : A → Prop)
    (h : ∀ w ∉ S, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → Dec P ≤ Gal N → p (f φ⁻¹)) :
    ∀ g ∈ Gal N, p (f g) := by
  intro g hg
  obtain ⟨Nf, fNf, nr, hNf⟩ := LocalGlobalTorsion.LocallyConstantGluing₂.lcNorm hf
  obtain ⟨B, hB⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := F) (S := (S : Set (Pl F))) S.finite_toSet
  have := fd_sup fN fNf
  obtain ⟨M, c1, c2, c3⟩ := CharactersWithLocalConditions.exists_normal (N ⊔ Nf)
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨P, p1, p2, p3, φ, p4, p5⟩ := hc ⊥ M c1 ⟨bot_le, fun a _ b hb => c3 a b hb⟩ g⁻¹ (Gal_bot _)
    (B.filter Nat.Prime) (fun p hp => (Finset.mem_filter.1 hp).2)
  have : P.IsMaximal := p1
  have := nf (⊥ : Fld)
  have hMN : Gal M ≤ Gal N := Gal_anti (le_sup_left.trans c2)
  have hMf : Gal M ≤ Gal Nf := Gal_anti (le_sup_right.trans c2)
  have hNF : Gal N ≤ Gal F := Gal_anti le
  have φN : φ ∈ Gal N := by
    have := mul_mem (hMN p5) hg
    rw [mul_assoc, inv_mul_cancel, mul_one] at this
    simpa using inv_mem this
  have dec : Dec P ≤ Gal N := dec_le fN p1 (fun x hx => hMN (p3 ⟨hx, Gal_bot x⟩)) p4 φN
  have hqq : GaloisComparison.qq F P = GaloisComparison.qq ⊥ P := by
    obtain ⟨e, -, he⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ (bot_le : ⊥ ≤ F) P
    have h1 := TotallyRealAndCMFunctoriality.fdeg_eq_one_of_splitAt bot_le p1 (fun x hx => hNF (dec hx.1))
    rw [AutomorphicRepresentationsGL.relativeResidueDegree₂, he, Nat.log_pow (WeilDeligneTheory.one_lt_residueCard₁₃ ⊥ P)] at h1
    rw [he, h1, pow_one]
  have frobF : IsFrob F P φ := ⟨hNF φN, fun x => by
    have := p4.2 x
    rwa [← GaloisComparison.qq, ← hqq] at this⟩
  have hO : TameTaylorWilesSystems.Ov (UnitarySimilitudeShimura.FromSplitPrimes.pk F P p1).v P := ⟨p1, rfl⟩
  have hS : (UnitarySimilitudeShimura.FromSplitPrimes.pk F P p1).v ∉ S := fun hs => hB P p1 (fun q hq hp => p2 q (Finset.mem_filter.2 ⟨hq, hp⟩)) hs
  have hu := nr g⁻¹ _ (hMf p5)
  have e : f φ⁻¹ = f g := by
    have hu' : g⁻¹ * (φ⁻¹ * g⁻¹) * g⁻¹⁻¹ ∈ Gal F :=
      mul_mem (mul_mem (inv_mem (hNF hg)) (hNF (hMN p5))) (inv_mem (inv_mem (hNF hg)))
    have := hNf g (hNF hg) _ hu' hu
    rwa [show g * (g⁻¹ * (φ⁻¹ * g⁻¹) * g⁻¹⁻¹) = φ⁻¹ by group] at this
  have := h _ hS (LocalGlobalTorsion.T.GeometricFrobeniusDensity.ne_of_spl hO fun x hx => hNF (dec hx.1)) P φ hO frobF dec
  rwa [e] at this
end DerivedPatching.W.SplitFrobeniusDensity₂
