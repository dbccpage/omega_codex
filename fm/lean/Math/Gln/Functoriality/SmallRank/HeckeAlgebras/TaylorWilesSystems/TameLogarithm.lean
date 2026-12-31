import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace TameLogarithmResidue
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

def res1 (x : Fv v) : ResidueField (v.adicCompletionIntegers K) :=
  if h : Valued.v x ≤ 1 then residue _ (⟨x, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 h⟩ :
    v.adicCompletionIntegers K) else 0

theorem res1_of (x : v.adicCompletionIntegers K) : res1 v (x : Fv v) = residue _ x := by
  rw [res1, dif_pos ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 x.2)]

theorem res1_mul {x y : Fv v} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    res1 v (x * y) = res1 v x * res1 v y := by
  have hxy : Valued.v (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  rw [res1, res1, res1, dif_pos hx, dif_pos hy, dif_pos hxy, ← map_mul]; rfl

theorem res1_ne {x : Fv v} (hx : Valued.v x = 1) : res1 v x ≠ 0 := by
  rw [res1, dif_pos hx.le, Ne, AutomorphyLiftingStatement.nonunit_iff]; exact not_lt.2 hx.ge

theorem finite_res : Finite (ResidueField (v.adicCompletionIntegers K)) := by
  apply Nat.finite_of_card_ne_zero
  rw [AutomorphyLiftingStatement.card_res]
  exact fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
end TameLogarithmResidue

theorem tameLog : TameLog := by
  intro K _ _ v M hM hdiv
  haveI := TameLogarithmResidue.finite_res v
  haveI := Fintype.ofFinite (ResidueField (v.adicCompletionIntegers K))
  set k := ResidueField (v.adicCompletionIntegers K)
  have hcyc : IsCyclic kˣ := inferInstance
  have hcard : Nat.card kˣ = Ideal.absNorm v.asIdeal - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, AutomorphyLiftingStatement.card_res]
  let e := zmodCyclicMulEquiv hcyc
  let f : ZMod (Nat.card kˣ) →+* ZMod M := ZMod.castHom (hcard ▸ hdiv) (ZMod M)
  let l0 : kˣ → ZMod M := fun u => f (Multiplicative.toAdd (e.symm u))
  have l0_mul : ∀ u w, l0 (u * w) = l0 u + l0 w := fun u w => by
    simp only [l0, map_mul, toAdd_mul, map_add]
  have l0_one : l0 1 = 0 := by simp [l0]
  have l0_surj : ∀ m, ∃ u, l0 u = m := fun m => by
    obtain ⟨z, hz⟩ := ZMod.ringHom_surjective f m
    exact ⟨e (Multiplicative.ofAdd z), by simp [l0, hz]⟩
  let ell : Fv v → ZMod M := fun x =>
    if h : TameLogarithmResidue.res1 v x ≠ 0 then l0 (Units.mk0 _ h) else 0
  have ell_eq : ∀ x (hx : Valued.v x = 1), ell x = l0 (Units.mk0 _ (TameLogarithmResidue.res1_ne v hx)) :=
    fun x hx => dif_pos (TameLogarithmResidue.res1_ne v hx)
  refine ⟨ell, fun x y hx hy => ?_, fun x hx => ?_, fun m => ?_⟩
  · have hxy : Valued.v (x * y) = 1 := by rw [map_mul, hx, hy, one_mul]
    rw [ell_eq _ hxy, ell_eq _ hx, ell_eq _ hy, ← l0_mul]
    congr 1; ext; simp [TameLogarithmResidue.res1_mul v hx.le hy.le]
  · have hx1 : Valued.v x = 1 := by
      have := Valuation.map_eq_of_sub_lt Valued.v (y := x) (x := 1) (by rwa [map_one])
      rwa [map_one] at this
    rw [ell_eq _ hx1]
    have : TameLogarithmResidue.res1 v x = 1 := by
      have h0 : Valued.v (x - 1) ≤ 1 := hx.le
      let r : v.adicCompletionIntegers K := ⟨x, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hx1.le⟩
      have hr : residue _ (r - 1) = 0 := by
        rw [AutomorphyLiftingStatement.nonunit_iff]; exact hx
      rw [show x = ((r : v.adicCompletionIntegers K) : Fv v) from rfl, TameLogarithmResidue.res1_of]
      rwa [map_sub, map_one, sub_eq_zero] at hr
    rw [← l0_one]; congr 1; ext; simp [this]
  · obtain ⟨u, rfl⟩ := l0_surj m
    obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (u : k)
    have hv : Valued.v (r : Fv v) = 1 := by
      refine le_antisymm ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 r.2) (not_lt.1 ?_)
      rw [← AutomorphyLiftingStatement.nonunit_iff, hr]; exact u.ne_zero
    refine ⟨r, hv, ?_⟩
    rw [ell_eq _ hv]; congr 1; ext; simp [TameLogarithmResidue.res1_of, hr]

end
end TameTaylorWilesSystems.TaylorWilesLevels
