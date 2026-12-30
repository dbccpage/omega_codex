import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.ReciprocityLaws

open NumberField Filter RamanujanSelberg
open scoped ComplexConjugate

namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open LocalLanglandsTheory (Qb GQ)
open WeilDeligneTheory (Pt Par)
open AutomorphicRepresentationsGL (rec')

namespace Global
theorem exists_gal {E : Type} [Field E] [CharZero E] (i j : Qb →+* E) : ∃ s : GQ, i = j.comp s := by
  let := j.toAlgebra
  exact ⟨i.toRatAlgHom.restrictNormal' Qb, RingHom.ext fun a => (i.toRatAlgHom.restrictNormal_commutes Qb a).symm⟩

theorem at_pt (x : Pt) (A : AutomorphicTensorProduct.Isob x.k) : (Copy.TemperedFin A → ∀ a ∈ Copy.recF x A, a.2 = 0) ∧ ∀ σ c, Copy.trF A x.P σ c = Copy.trP x (Copy.recF x A) σ c := by
  obtain ⟨k, fd, ⟨v, _, _⟩, P, hP, ov⟩ := x
  obtain rfl : _ = v := ov
  exact ⟨fun h => h P hP, fun _ _ => dite_eq_left hP⟩

theorem character_eq {x : Pt} {φ : Par x} (h : ∀ a ∈ φ, a.2 = 0) (σ c) : character x φ σ c = Copy.trP x φ σ c :=
  congrArg _ (Multiset.map_congr rfl fun a m => by simp [h a m, WeilDeligneTheory.nrm])
end Global
open Global

theorem s_global : St_global := by
  rintro weil comp G ⟨D, L, i₀, hi, T⟩ R hR x p i ind n π _ ⟨φ, hφ, j, c, rfl⟩
  obtain ⟨s, rfl⟩ := exists_gal i (i₀ p)
  obtain ⟨z, rfl⟩ := D.onto s
  have hP : D.prime p z = x.P := Ideal.ext fun a => (hi p (D.gal z • a)).trans (ind a).symm
  obtain ⟨τ, u, good, iso, sat⟩ := comp G.down G.hkL G.satU G.locD x.k ⟨n, π.pos, φ, hφ⟩ _ (underlyingRep π) j c
  have has := Deligne.ArtinMapAndLocalConstantLaws.has_sat (f := ⟨n, π.pos, φ, hφ⟩) (sat.mono fun _ h => ⟨_, h⟩)
  obtain ⟨ρ, att⟩ := (L x.k (Copy.inc x.k)).par _ has.1 (has.2.mono fun _ h => ⟨_, h⟩)
  obtain ⟨tem, tr⟩ := G.compatibility D L x.k {AutomorphicTensorProduct.cf τ π.pos} _ ρ ⟨fun _ m => Multiset.mem_singleton.1 m ▸ u, att.2.1, sat.mono fun v h =>
    (L x.k _).good _ ρ _ att v _ ⟨fun _ => satR τ v, fun _ => h, by simp [AutomorphicTensorProduct.satI]; rfl⟩⟩
  have e : Copy.recF x {AutomorphicTensorProduct.cf τ π.pos} = rec' x _ (underlyingRep π) :=
    (Multiset.singleton_bind _ _).trans ((LocalHarmonicAnalysis.BernsteinZelevinskyTheory.rc_of LocalCoefficients.wlf (G.recs.1 x)).reciprocity_eq_of_iso good iso)
  have zero := e ▸ (at_pt x _).1 tem
  refine ⟨zero, fun g σ o => ?_⟩
  obtain ⟨-, w, ov, -⟩ := weil x p _ ind
  have m : σ ∈ x.W := (ov (LocalBijection.toWeil g) σ).1 o ▸ (w _).2
  have fix (a : x.k) : σ (Copy.inc x.k a) = Copy.inc x.k a := RingHom.injective _ ((o _).trans (Subgroup.mem_iInf.1 (LocalBijection.toWeil g).2 a))
  rw [character_eq zero, ← e, ← (at_pt x _).2, ← hP, ← tr p z _ σ (hP ▸ m)]
  exact (T x.k _ _ ρ _ _ att has z).1 R hR p g σ fix o

end GeneralLinearForms.LocalLanglandsComparisonSteps
