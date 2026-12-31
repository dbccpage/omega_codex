import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.GaussComparison
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.RootInImage
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.AlgebraicResidueField
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.AlgebraicNumbers.PadicEmbeddingValuationRing

noncomputable section

namespace PadicSections
namespace G
namespace HR

open Polynomial

theorem exists_const_valuation_sub_lt_one {k1 : Type} [Field k1] [IsAlgClosed k1] {l n : ℕ} (a : Fin n → Option k1)
    (O : ValuationSubring k1) (x : Option (IsLocalRing.ResidueField O))
    (w : ValuationSubring (MarkedLineTower l a))
    (hw : ∀ h : RatFunc k1, algebraMap _ (MarkedLineTower l a) h ∈ w ↔ h ∈ gaussCompositeValuationSet O x)
    (z : MarkedLineTower l a) (hz : z ∈ w) : ∃ o ∈ O, w.valuation (z - cM l a o) < 1 := by
  obtain ⟨G, hG, e, he, -, hx⟩ := gaussSetIsValuationRingAll_holds k1 O
  obtain ⟨V, hV, ⟨e', he'⟩, -⟩ := hx x
  have hVV : w.comap (algebraMap (RatFunc k1) (MarkedLineTower l a)) = V := by
    ext h
    rw [ValuationSubring.mem_comap, hw, mem_gaussCompositeValuationSet_iff O G hG e he x h]
    exact (Set.ext_iff.1 hV h).symm
  subst hVV
  have halg : Algebra.IsAlgebraic (RatFunc k1) (MarkedLineTower l a) := inferInstance
  obtain ⟨p, hpm, hpv⟩ := PadicSections.V.exists_monic_valuation_eval_lt_one halg w ⟨z, hz⟩
  set incl : (w.comap (algebraMap (RatFunc k1) (MarkedLineTower l a))) →+* w := (algebraMap (RatFunc k1) (MarkedLineTower l a)).restrict (w.comap (algebraMap (RatFunc k1) (MarkedLineTower l a))) w (fun v hv => hv)
  have hloc : IsLocalHom incl := by
    constructor
    intro v hv
    obtain ⟨u, hu⟩ := hv
    have hv0 : (v : RatFunc k1) ≠ 0 := by
      intro h0
      have : (incl v : MarkedLineTower l a) = 0 := by
        show algebraMap (RatFunc k1) (MarkedLineTower l a) (v : RatFunc k1) = 0
        rw [h0, map_zero]
      have h1 := u.isUnit.ne_zero
      rw [hu] at h1; exact h1 (Subtype.ext this)
    have hinv : ((v : RatFunc k1))⁻¹ ∈ (w.comap (algebraMap (RatFunc k1) (MarkedLineTower l a))) := by
      rw [ValuationSubring.mem_comap, map_inv₀]
      have : ((u⁻¹ : wˣ) : w) * incl v = 1 := by rw [← hu]; simp
      have h2 : ((((u⁻¹ : wˣ) : w) : MarkedLineTower l a)) = ((incl v : MarkedLineTower l a))⁻¹ := by
        exact eq_inv_of_mul_eq_one_left (congrArg Subtype.val this)
      rw [show (algebraMap (RatFunc k1) (MarkedLineTower l a) v) = (incl v : MarkedLineTower l a) from rfl, ← h2]
      exact (((u⁻¹ : wˣ) : w)).2
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [hv0])⟩
  set ψ0 := IsLocalRing.ResidueField.map incl
  have : IsAlgClosed (IsLocalRing.ResidueField O) := PadicSections.K.isAlgClosed_residueField_valuationSubring₈ O
  have : IsAlgClosed (IsLocalRing.ResidueField (w.comap (algebraMap (RatFunc k1) (MarkedLineTower l a)))) := IsAlgClosed.of_ringEquiv _ _ e'.symm
  set zw : w := ⟨z, hz⟩
  have hP : ((Polynomial.eval₂ incl zw p : w) : MarkedLineTower l a) = p.eval₂
      ((algebraMap (RatFunc k1) (MarkedLineTower l a)).comp (algebraMap (w.comap (algebraMap (RatFunc k1) (MarkedLineTower l a))) (RatFunc k1))) z := by
    exact Polynomial.hom_eval₂ p incl w.subtype zw
  have hroot : ((p.map (IsLocalRing.residue (w.comap (algebraMap (RatFunc k1) (MarkedLineTower l a))))).map ψ0).eval (IsLocalRing.residue w zw) = 0 := by
    rw [Polynomial.map_map, Polynomial.eval_map]
    have hc : ψ0.comp (IsLocalRing.residue (w.comap (algebraMap (RatFunc k1) (MarkedLineTower l a)))) = (IsLocalRing.residue w).comp incl := by
      ext v; simp [ψ0]
    rw [hc, ← Polynomial.hom_eval₂, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff, hP]
    exact hpv
  obtain ⟨r, hr⟩ := exists_map_eq_of_monic_eval_map_eq_zero ψ0 _ (hpm.map _) _ hroot
  obtain ⟨o, ho⟩ := IsLocalRing.residue_surjective (e' r)
  have hc : algebraMap k1 (RatFunc k1) (o : k1) ∈ (w.comap (algebraMap (RatFunc k1) (MarkedLineTower l a))) := by
    rw [ValuationSubring.mem_comap, hw]; exact algebraMap_mem_gaussCompositeValuationSet O x o
  have hr' : r = IsLocalRing.residue (w.comap (algebraMap (RatFunc k1) (MarkedLineTower l a))) ⟨_, hc⟩ := e'.injective (by rw [he' o hc, ho])
  refine ⟨o, o.2, ?_⟩
  have hcw : cM l a (o : k1) ∈ w := hc
  have h4 : IsLocalRing.residue w zw = IsLocalRing.residue w ⟨_, hcw⟩ := by
    rw [← hr, hr']; simp [ψ0]; rfl
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff] at h4
  exact h4

end HR
end G
end PadicSections
