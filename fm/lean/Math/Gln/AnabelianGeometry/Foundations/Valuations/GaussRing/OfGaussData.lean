import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Existence

noncomputable section

namespace PadicSections
namespace G
namespace GaussDataRingMembership

open SpecialisationDatum SpecialisationGaussData GenusZeroSpecialisation HR

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem c_mem (D : Pre l a u) (c : HE.Cl K) (hc : c ∈ u) : cM l a c ∈ D.w := by
  have h : algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (Polynomial.C c) ∈ D.Ot :=
    (D.gauss _).2 (fun m => by
      rw [Polynomial.coeff_C]; split
      · exact hc
      · exact u.zero_mem)
  rw [RatFunc.algebraMap_C, ← D.wOver] at h
  exact h

theorem t_mem (D : Pre l a u) : tM l a ∈ D.w := by
  have h : algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) Polynomial.X ∈ D.Ot :=
    (D.gauss _).2 (fun m => by
      rw [Polynomial.coeff_X]; split
      · exact u.one_mem
      · exact u.zero_mem)
  rw [RatFunc.algebraMap_X, ← D.wOver] at h
  exact h

def cw (D : Pre l a u) : u →+* D.w :=
  ((algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)).comp ((algebraMap (HE.Cl K) (RatFunc (HE.Cl K))).comp
    u.subtype)).codRestrict D.w.toSubring (fun c => c_mem D c.1 c.2)

def phi (D : Pre l a u) : Polynomial u →+* D.w :=
  Polynomial.eval₂RingHom (cw D) ⟨tM l a, t_mem D⟩

theorem phi_coe (D : Pre l a u) (f : Polynomial u) :
    ((phi D f : D.w) : MarkedLineTower l a) = algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)
      (algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (f.map u.subtype)) := by
  have h := Polynomial.ringHom_ext (f := D.w.subtype.comp (phi D))
    (g := (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)).comp ((algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K))).comp
      (Polynomial.mapRingHom u.subtype)))
    (fun c => by
      simp [phi, cw, RatFunc.algebraMap_C])
    (by simp [phi, RatFunc.algebraMap_X, tM])
  exact congrArg (fun φ => φ f) h

end GaussDataRingMembership
end G
end PadicSections

namespace PadicSections
namespace G
namespace GaussDataRingMembership

open SpecialisationDatum SpecialisationGaussData GenusZeroSpecialisation HR

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem j_phi (D : Pre l a u) (f : Polynomial u) :
    D.j (IsLocalRing.residue D.w (phi D f)) = algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))
      (algebraMap (Polynomial (ClosureResidueField u)) (RatFunc (ClosureResidueField u)) (f.map (IsLocalRing.residue u))) := by
  have h := Polynomial.ringHom_ext (f := D.j.comp ((IsLocalRing.residue D.w).comp (phi D)))
    (g := (algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))).comp
      ((algebraMap (Polynomial (ClosureResidueField u)) (RatFunc (ClosureResidueField u))).comp (Polynomial.mapRingHom (IsLocalRing.residue u))))
    (fun c => by
      have h1 : phi D (Polynomial.C c) = ⟨cM l a c.1, c_mem D c.1 c.2⟩ := by
        simp [phi, cw]; rfl
      simp only [RingHom.comp_apply, h1, D.jC c.1 c.2 (c_mem D c.1 c.2), Polynomial.coe_mapRingHom,
        Polynomial.map_C, RatFunc.algebraMap_C]
      rfl)
    (by
      have h1 : phi D Polynomial.X = ⟨tM l a, t_mem D⟩ := by simp [phi]
      simp only [RingHom.comp_apply, h1, D.jT (t_mem D), Polynomial.coe_mapRingHom,
        Polynomial.map_X, RatFunc.algebraMap_X])
  exact congrArg (fun φ => φ f) h

end GaussDataRingMembership
end G
end PadicSections

namespace PadicSections
namespace G
namespace GaussDataRingMembership

open SpecialisationDatum SpecialisationGaussData GenusZeroSpecialisation HR

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem phi_unit (D : Pre l a u) (f : Polynomial u) (hf : ∃ i, IsUnit (f.coeff i)) : IsUnit (phi D f) := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  intro h0
  have h := j_phi D f
  rw [h0, map_zero] at h
  obtain ⟨i, hi⟩ := hf
  have hne : f.map (IsLocalRing.residue u) ≠ 0 := by
    intro h2
    have := congrArg (fun q => q.coeff i) h2
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hi this
  apply hne
  have h3 := h.symm
  rw [map_eq_zero_iff _ (algebraMap (RatFunc (ClosureResidueField u)) _).injective,
    map_eq_zero_iff _ (RatFunc.algebraMap_injective (ClosureResidueField u))] at h3
  exact h3

theorem lift (f : Polynomial (HE.Cl K)) (hf : ∀ m, f.coeff m ∈ u) : ∃ fu : Polynomial u, fu.map u.subtype = f := by
  have : f ∈ Polynomial.lifts u.subtype :=
    (Polynomial.lifts_iff_coeff_lifts f).2 (fun m => ⟨⟨_, hf m⟩, rfl⟩)
  exact (Polynomial.mem_lifts f).1 this

theorem mem_gaussRing_of_algebraMap_mem (D : Pre l a u) (x : RatFunc (HE.Cl K)) (hx : algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) x ∈ D.w) :
    x ∈ D.Ot := by
  have : x ∈ D.w.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) := hx
  rwa [D.wOver] at this

theorem algebraMap_mem_of_mem_gaussRing (D : Pre l a u) (x : RatFunc (HE.Cl K)) (hx : x ∈ D.Ot) :
    algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) x ∈ D.w := by
  have : x ∈ D.w.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) := by rw [D.wOver]; exact hx
  exact this

theorem prim_unit (D : Pre l a u) (g : Polynomial u) (hg : ∃ i, IsUnit (g.coeff i)) :
    algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (g.map u.subtype) ∈ D.Ot ∧
    algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (g.map u.subtype) ≠ 0 ∧
    (algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (g.map u.subtype))⁻¹ ∈ D.Ot := by
  obtain ⟨v, hv⟩ := phi_unit D g hg
  have hc := phi_coe D g
  have h1 : ((phi D g : D.w) : MarkedLineTower l a) * ((↑v⁻¹ : D.w) : MarkedLineTower l a) = 1 := by
    rw [← hv, ← D.w.coe_mul, v.mul_inv]; rfl
  rw [hc] at h1
  have hne : algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)
      (algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (g.map u.subtype)) ≠ 0 :=
    left_ne_zero_of_mul_eq_one h1
  refine ⟨mem_gaussRing_of_algebraMap_mem D _ (hc ▸ (phi D g).2), fun h => hne (by rw [h, map_zero]), ?_⟩
  apply mem_gaussRing_of_algebraMap_mem D
  rw [map_inv₀, ← eq_inv_of_mul_eq_one_right h1]
  exact (↑v⁻¹ : D.w).2

end GaussDataRingMembership
end G
end PadicSections

namespace PadicSections
namespace G
namespace GaussDataRingMembership

open SpecialisationDatum SpecialisationGaussData GenusZeroSpecialisation HR

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem coeff_mem (D : Pre l a u) (f : Polynomial u) :
    algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (f.map u.subtype) ∈ D.Ot :=
  (D.gauss _).2 (fun m => by rw [Polynomial.coeff_map]; exact (f.coeff m).2)

theorem mem_iff (D : Pre l a u) (c : RatFunc (HE.Cl K)) :
    c ∈ D.Ot ↔ ∃ F G : Polynomial u, (∃ i, IsUnit (G.coeff i)) ∧
      c = algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (F.map u.subtype) /
        algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (G.map u.subtype) := by
  constructor
  · intro hc
    have hQ : c.denom ≠ 0 := c.denom_ne_zero
    obtain ⟨i0, hi0, hmax⟩ := c.denom.support.exists_max_image (fun i => u.valuation (c.denom.coeff i))
      (Polynomial.nonempty_support_iff.2 hQ)
    have hγ : c.denom.coeff i0 ≠ 0 := Polynomial.mem_support_iff.1 hi0
    set γ := c.denom.coeff i0 with hγdef
    have hQc : ∀ m, (Polynomial.C γ⁻¹ * c.denom).coeff m ∈ u := by
      intro m
      rw [Polynomial.coeff_C_mul]
      by_cases hm : c.denom.coeff m = 0
      · rw [hm, mul_zero]; exact u.zero_mem
      · rw [← u.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀]
        · exact hmax m (Polynomial.mem_support_iff.2 hm)
        · exact (Valuation.pos_iff _).2 hγ
    obtain ⟨Gu, hGu⟩ := lift _ hQc
    have hGi : IsUnit (Gu.coeff i0) := by
      have h1 : (Gu.coeff i0 : HE.Cl K) = 1 := by
        have := congrArg (fun q => q.coeff i0) hGu
        simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at this
        rw [show (u.subtype (Gu.coeff i0)) = (Gu.coeff i0 : HE.Cl K) from rfl] at this
        rw [this, inv_mul_cancel₀ hγ]
      have h2 : Gu.coeff i0 = 1 := Subtype.ext h1
      rw [h2]; exact isUnit_one
    obtain ⟨hGo, hG0, hGi'⟩ := prim_unit D Gu ⟨i0, hGi⟩
    rw [hGu] at hGo hG0 hGi'
    have hC0 : algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (Polynomial.C γ⁻¹) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _), Polynomial.C_eq_zero]
      exact inv_ne_zero hγ
    have hcq : c = algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (Polynomial.C γ⁻¹ * c.num) /
        algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (Polynomial.C γ⁻¹ * c.denom) := by
      rw [map_mul, map_mul, mul_div_mul_left _ _ hC0, RatFunc.num_div_denom]
    have hPo : algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (Polynomial.C γ⁻¹ * c.num) ∈ D.Ot := by
      have : algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (Polynomial.C γ⁻¹ * c.num) =
          c * algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (Polynomial.C γ⁻¹ * c.denom) :=
        ((eq_div_iff hG0).1 hcq).symm
      rw [this]; exact mul_mem hc hGo
    obtain ⟨Fu, hFu⟩ := lift _ ((D.gauss _).1 hPo)
    exact ⟨Fu, Gu, ⟨i0, hGi⟩, by rw [hFu, hGu]; exact hcq⟩
  · rintro ⟨F, G, hG, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (coeff_mem D F) (prim_unit D G hG).2.2

end GaussDataRingMembership
end G
end PadicSections

namespace PadicSections
namespace G
namespace GaussDataRingMembership

open SpecialisationDatum SpecialisationGaussData GenusZeroSpecialisation HR

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem jOt (D : Pre l a u) (c : RatFunc (HE.Cl K)) (h : algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) c ∈ D.w) :
    ∃ r : RatFunc (ClosureResidueField u), D.j (IsLocalRing.residue D.w ⟨_, h⟩) =
      algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) r := by
  obtain ⟨F, G, hG, hcF⟩ := (mem_iff D c).1 (mem_gaussRing_of_algebraMap_mem D c h)
  obtain ⟨-, hG0, -⟩ := prim_unit D G hG
  have hy := phi_unit D G hG
  have hprod : (⟨_, h⟩ : D.w) * phi D G = phi D F := by
    apply Subtype.ext
    rw [D.w.coe_mul, phi_coe, phi_coe, ← map_mul, hcF, div_mul_cancel₀ _ hG0]
  have hj := congrArg (fun z => D.j (IsLocalRing.residue D.w z)) hprod
  simp only [map_mul, j_phi] at hj
  have hne : algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))
      (algebraMap (Polynomial (ClosureResidueField u)) (RatFunc (ClosureResidueField u)) (G.map (IsLocalRing.residue u))) ≠ 0 := by
    rw [← j_phi]
    intro h0
    rw [map_eq_zero_iff _ D.j.injective] at h0
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hy h0
  refine ⟨algebraMap (Polynomial (ClosureResidueField u)) (RatFunc (ClosureResidueField u)) (F.map (IsLocalRing.residue u)) /
    algebraMap (Polynomial (ClosureResidueField u)) (RatFunc (ClosureResidueField u)) (G.map (IsLocalRing.residue u)), ?_⟩
  rw [map_div₀, eq_div_iff hne]
  exact hj

end GaussDataRingMembership
end G
end PadicSections
