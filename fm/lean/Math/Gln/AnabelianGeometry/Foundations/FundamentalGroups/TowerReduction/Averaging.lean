import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.RangeStatement

noncomputable section

namespace PadicSections
namespace G
namespace ResidueRangeOrbitAverage

open B SpecialisationDatum GenusZeroSpecialisation HR

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem natCast_ne (p : ℕ) (hl : l.Prime) (hu : Good p l u a) (r b : ℕ) (hr : r ∣ l ^ b) :
    (r : ClosureResidueField u) ≠ 0 := by
  obtain ⟨-, hp, hpl, hc, -, -⟩ := hu
  have := hc
  have hl0 : (l : ClosureResidueField u) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ClosureResidueField u) p]
    intro h
    rcases hl.eq_one_or_self_of_dvd p h with h1 | h1
    · exact hp.one_lt.ne' h1
    · exact hpl h1
  intro h0
  obtain ⟨c, hc'⟩ := hr
  have : ((l ^ b : ℕ) : ClosureResidueField u) = 0 := by rw [hc', Nat.cast_mul, h0, zero_mul]
  rw [Nat.cast_pow] at this
  exact hl0 (pow_eq_zero_iff'.1 this).1

theorem avg (D : Dat l a u) (p : ℕ) (hl : l.Prime) (hu : Good p l u a) (hAv : OrbitSumFixedPrimePowerCard)
    (N : Subgroup (MarkedLineGaloisGroup l a)) (hNo : IsOpen (N : Set (MarkedLineGaloisGroup l a))) (y : MarkedLineTower l (abar u a))
    (hy : ∀ σ ∈ N, D.sp σ y = y) :
    ∃ z : D.w, (∀ σ ∈ N, σ (z : MarkedLineTower l a) = z) ∧ D.j (IsLocalRing.residue D.w z) = y := by
  obtain ⟨m0, hm0⟩ := D.onto y
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective m0
  obtain ⟨r, b, σ, hrb, hσN, hfix⟩ := hAv _ _ _ l _ x N hNo
  have hr0 : (r : ClosureResidueField u) ≠ 0 := natCast_ne p hl hu r b hrb
  have h1 : (r : RatFunc (ClosureResidueField u)) ≠ 0 := by
    intro h; apply hr0; apply (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u))).injective
    rw [map_natCast, map_zero]; exact h
  have hrA : (r : AlgebraicClosure (RatFunc (ClosureResidueField u))) ≠ 0 := by
    intro h; apply h1; apply (algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))).injective
    rw [map_natCast, map_zero]; exact h
  have hsx : ∀ i, σ i x ∈ D.w := fun i => (D.keep (σ i) x).2 hx
  set s : D.w := ∑ i, ⟨σ i x, hsx i⟩ with hs
  have hs_coe : (s : MarkedLineTower l a) = ∑ i, σ i x := by
    rw [hs]; simp
  have hrw : ((r : MarkedLineTower l a)) ∈ D.w := by
    have : ((r : D.w) : MarkedLineTower l a) = (r : MarkedLineTower l a) := by simp
    rw [← this]; exact (r : D.w).2
  have hres_r : D.j (IsLocalRing.residue D.w (r : D.w)) = (r : AlgebraicClosure (RatFunc (ClosureResidueField u))) := by
    simp
  have hunit : IsUnit (r : D.w) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro h
    apply hrA
    rw [← hres_r, h, map_zero]
  obtain ⟨v, hv⟩ := hunit
  refine ⟨(↑v⁻¹ : D.w) * s, ?_, ?_⟩
  · intro τ hτ
    have hvv : ((↑v⁻¹ : D.w) : MarkedLineTower l a) * (r : MarkedLineTower l a) = 1 := by
      have : ((↑v⁻¹ : D.w) * (r : D.w) : D.w) = 1 := by rw [← hv, v.inv_mul]
      have := congrArg (fun q : D.w => (q : MarkedLineTower l a)) this
      simpa using this
    have hvfix : τ ((↑v⁻¹ : D.w) : MarkedLineTower l a) = ((↑v⁻¹ : D.w) : MarkedLineTower l a) := by
      have h2 : τ ((↑v⁻¹ : D.w) : MarkedLineTower l a) * (r : MarkedLineTower l a) = 1 := by
        rw [← map_natCast τ r, ← map_mul, hvv, map_one]
      have hr' : (r : MarkedLineTower l a) ≠ 0 := right_ne_zero_of_mul_eq_one hvv
      exact mul_right_cancel₀ hr' (h2.trans hvv.symm)
    rw [MulMemClass.coe_mul, map_mul, hvfix, hs_coe, hfix τ hτ]
  · have hterm : ∀ i, D.j (IsLocalRing.residue D.w ⟨σ i x, hsx i⟩) = (y : AlgebraicClosure (RatFunc (ClosureResidueField u))) := by
      intro i
      rw [← D.comp (σ i) x hx y hm0.symm]
      have hmem : D.sp (σ i) ∈ N.map D.sp.toMulEquiv.toMonoidHom := ⟨σ i, hσN i, rfl⟩
      exact congrArg Subtype.val (hy (σ i) (hσN i))
    have hsum : D.j (IsLocalRing.residue D.w s) = (r : AlgebraicClosure (RatFunc (ClosureResidueField u))) * y := by
      rw [hs, map_sum, map_sum]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hvr : D.j (IsLocalRing.residue D.w (↑v⁻¹ : D.w)) * (r : AlgebraicClosure (RatFunc (ClosureResidueField u))) = 1 := by
      rw [← hres_r, ← map_mul, ← map_mul, ← hv, v.inv_mul, map_one, map_one]
    rw [map_mul, map_mul, hsum, ← mul_assoc, hvr, one_mul]

end ResidueRangeOrbitAverage
end G
end PadicSections

namespace PadicSections
namespace G

open B SpecialisationDatum GenusZeroSpecialisation HR ResidueRangeOrbitAverage

theorem residueRangeLeReducedTower_of (hA : TowerElementFixedByOpenSubgroup) (hB : OpenSubgroupFixedFieldFinite) (hAv : OrbitSumFixedPrimePowerCard) (hL : ReducedFixedElementLifts) :
    ResidueRangeLeReducedTower := by
  intro K _ p l n a u hl hn ha hu D m
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective m
  obtain ⟨N, d, hNo, hxN, hNd, hd0, hNmax⟩ := hA _ _ _ l _ x
  set N' : Subgroup (MarkedLineGaloisGroup l (abar u a)) := N.map D.sp.toMulEquiv.toMonoidHom with hN'
  have hN'o : IsOpen (N' : Set (MarkedLineGaloisGroup l (abar u a))) := by
    rw [hN', Subgroup.coe_map]
    exact D.sp.toHomeomorph.isOpenMap _ hNo
  have hidx : N'.index = d := by
    rw [hN', Subgroup.index_map_of_bijective D.sp.bijective, hNd]
  obtain ⟨y, hyN, hyli⟩ := hB _ _ _ l _ N' d hN'o hidx hd0
  have hz : ∀ i, ∃ z : D.w, (∀ σ ∈ N, σ (z : MarkedLineTower l a) = z) ∧ D.j (IsLocalRing.residue D.w z) = y i :=
    fun i => avg D p hl hu hAv N hNo (y i) (fun σ hσ => hyN i _ ⟨σ, hσ, rfl⟩)
  choose z hzN hzj using hz
  by_contra hno
  let Y : Fin d → AlgebraicClosure (RatFunc (ClosureResidueField u)) := fun i => (y i : AlgebraicClosure (RatFunc (ClosureResidueField u)))
  have hYli : LinearIndependent (RatFunc (ClosureResidueField u)) Y :=
    hyli.map' (MarkedLineTower l (abar u a)).val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hnot : D.j (IsLocalRing.residue D.w ⟨x, hx⟩) ∉ Submodule.span (RatFunc (ClosureResidueField u)) (Set.range Y) := by
    intro hmem
    apply hno
    have hle : Submodule.span (RatFunc (ClosureResidueField u)) (Set.range Y) ≤ Subalgebra.toSubmodule (MarkedLineTower l (abar u a)).toSubalgebra := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (y i).2
    exact ⟨⟨_, hle hmem⟩, rfl⟩
  let s : Fin (d + 1) → D.w := Fin.cons ⟨x, hx⟩ z
  have hsj : (fun i => D.j (IsLocalRing.residue D.w (s i))) = Fin.cons (D.j (IsLocalRing.residue D.w ⟨x, hx⟩)) Y := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [s]
    · simp [s, Y, hzj i]
  have hli := hL K p l n a u hl hn ha hu D (d + 1) s (by rw [hsj]; exact linearIndependent_finCons.2 ⟨hYli, hnot⟩)
  refine hNmax (fun i => (s i : MarkedLineTower l a)) (fun i => ?_) hli
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [s] using hxN
  · simpa [s] using hzN i

end G
end PadicSections
