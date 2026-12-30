import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Existence

noncomputable section

namespace PadicSections
namespace G
namespace GaussResidueInRatFunc

open GenusZeroSpecialisation HR SpecialisationDatum SpecialisationGaussData Polynomial

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem mem_w_iff (P : Pre l a u) (f : RatFunc (HE.Cl K)) :
    algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f ∈ P.w ↔ f ∈ P.Ot := by
  rw [← P.wOver]; rfl

theorem cM_mem (P : Pre l a u) (c : u) : cM l a (c : HE.Cl K) ∈ P.w := by
  rw [cM, mem_w_iff, IsScalarTower.algebraMap_apply (HE.Cl K) (HE.Cl K)[X] (RatFunc (HE.Cl K))]
  refine (P.gauss _).2 fun m => ?_
  rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_C]
  split_ifs
  · exact c.2
  · exact u.zero_mem

theorem tM_mem_valuationSubring (P : Pre l a u) : tM l a ∈ P.w := by
  rw [tM, mem_w_iff, ← RatFunc.algebraMap_X]
  refine (P.gauss _).2 fun m => ?_
  rw [coeff_X]
  split_ifs
  · exact u.one_mem
  · exact u.zero_mem

def cu (P : Pre l a u) : u →+* P.w :=
  ((algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)).comp
    ((algebraMap (HE.Cl K) (RatFunc (HE.Cl K))).comp u.subtype)).codRestrict P.w
    (fun c => cM_mem P c)

def phi (P : Pre l a u) : u[X] →+* P.w :=
  eval₂RingHom (cu P) ⟨tM l a, tM_mem_valuationSubring P⟩

theorem phi_coe (P : Pre l a u) (q : u[X]) :
    ((phi P q : P.w) : MarkedLineTower l a) = algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)
      (algebraMap (HE.Cl K)[X] (RatFunc (HE.Cl K)) (q.map u.subtype)) := by
  have h : (P.w.subtype).comp (phi P) = (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)).comp
      ((algebraMap (HE.Cl K)[X] (RatFunc (HE.Cl K))).comp (mapRingHom u.subtype)) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [phi, cu, RatFunc.algebraMap_C]
    · simp [phi, tM, RatFunc.algebraMap_X]
  exact RingHom.congr_fun h q

theorem j_phi (P : Pre l a u) (q : u[X]) :
    P.j (IsLocalRing.residue P.w (phi P q)) = algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))
      (algebraMap (ClosureResidueField u)[X] (RatFunc (ClosureResidueField u)) (q.map (IsLocalRing.residue u))) := by
  have h : (P.j.comp (IsLocalRing.residue P.w)).comp (phi P) =
      (algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))).comp
      ((algebraMap (ClosureResidueField u)[X] (RatFunc (ClosureResidueField u))).comp (mapRingHom (IsLocalRing.residue u))) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · have := P.jC (c : HE.Cl K) c.2 (cM_mem P c)
      simp only [RingHom.comp_apply, phi, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C,
        RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      exact this
    · have := P.jT (tM_mem_valuationSubring P)
      simp only [RingHom.comp_apply, phi, coe_eval₂RingHom, eval₂_X, coe_mapRingHom, Polynomial.map_X, RatFunc.algebraMap_X]
      exact this
  exact RingHom.congr_fun h q

theorem exists_scale (p q : (HE.Cl K)[X]) (hq : q ≠ 0) :
    ∃ c : HE.Cl K, c ≠ 0 ∧ (∀ m, c⁻¹ * p.coeff m ∈ u ∧ c⁻¹ * q.coeff m ∈ u) ∧
      ∃ m, p.coeff m = c ∨ q.coeff m = c := by
  classical
  set S : Finset (HE.Cl K) := p.support.image p.coeff ∪ q.support.image q.coeff with hS
  have hne : S.Nonempty := ⟨q.leadingCoeff, Finset.mem_union_right _
    (Finset.mem_image.2 ⟨q.natDegree, natDegree_mem_support_of_nonzero hq, rfl⟩)⟩
  obtain ⟨c, hc, hmax⟩ := S.exists_max_image (fun x => u.valuation x) hne
  have hc0 : c ≠ 0 := by
    rcases Finset.mem_union.1 hc with h | h <;> obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h <;>
      exact mem_support_iff.1 hm
  have key : ∀ x ∈ S, c⁻¹ * x ∈ u := by
    intro x hx
    rw [← u.valuation_le_one_iff, map_mul, map_inv₀]
    have hv : u.valuation c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
    calc (u.valuation c)⁻¹ * u.valuation x ≤ (u.valuation c)⁻¹ * u.valuation c := by
          gcongr; exact hmax x hx
      _ = 1 := inv_mul_cancel₀ hv
  have gen : ∀ (r : (HE.Cl K)[X]), (∀ m, r.coeff m ≠ 0 → r.coeff m ∈ S) → ∀ m, c⁻¹ * r.coeff m ∈ u := by
    intro r hr m
    by_cases h : r.coeff m = 0
    · rw [h, mul_zero]; exact u.zero_mem
    · exact key _ (hr m h)
  refine ⟨c, hc0, fun m => ⟨gen p (fun m h => Finset.mem_union_left _
      (Finset.mem_image.2 ⟨m, mem_support_iff.2 h, rfl⟩)) m,
    gen q (fun m h => Finset.mem_union_right _ (Finset.mem_image.2 ⟨m, mem_support_iff.2 h, rfl⟩)) m⟩, ?_⟩
  rcases Finset.mem_union.1 hc with h | h <;> obtain ⟨m, -, hm⟩ := Finset.mem_image.1 h
  · exact ⟨m, Or.inl hm⟩
  · exact ⟨m, Or.inr hm⟩

theorem lift_u (r : (HE.Cl K)[X]) (h : ∀ m, r.coeff m ∈ u) : ∃ q : u[X], q.map u.subtype = r := by
  have : r ∈ Polynomial.lifts u.subtype := (lifts_iff_coeff_lifts r).2 fun m => ⟨⟨_, h m⟩, rfl⟩
  exact (mem_lifts r).1 this

end GaussResidueInRatFunc

open GenusZeroSpecialisation HR SpecialisationDatum SpecialisationGaussData Polynomial GaussResidueInRatFunc

theorem exists_ratFunc_eq_j_residue {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    {u : ValuationSubring (HE.Cl K)} (P : Pre l a u) (f : RatFunc (HE.Cl K)) (hf : f ∈ P.Ot) :
    ∃ g : RatFunc (ClosureResidueField u), P.j (IsLocalRing.residue P.w ⟨algebraMap _ (MarkedLineTower l a) f, (mem_w_iff P f).2 hf⟩) =
      algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) g := by
  classical
  obtain ⟨c, hc0, hc, m0, hm0⟩ := exists_scale (u := u) f.num f.denom f.denom_ne_zero
  obtain ⟨qp, hqp⟩ := lift_u (u := u) (C c⁻¹ * f.num) (fun m => by rw [coeff_C_mul]; exact (hc m).1)
  obtain ⟨qq, hqq⟩ := lift_u (u := u) (C c⁻¹ * f.denom) (fun m => by rw [coeff_C_mul]; exact (hc m).2)
  set A : (ClosureResidueField u)[X] →+* AlgebraicClosure (RatFunc (ClosureResidueField u)) :=
    (algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))).comp
      (algebraMap (ClosureResidueField u)[X] (RatFunc (ClosureResidueField u))) with hA
  have hAinj : Function.Injective A :=
    (algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))).injective.comp
      (IsFractionRing.injective _ _)
  have hrel : f * algebraMap _ (RatFunc (HE.Cl K)) (C c⁻¹ * f.denom) =
      algebraMap _ (RatFunc (HE.Cl K)) (C c⁻¹ * f.num) := by
    have hd : algebraMap (HE.Cl K)[X] (RatFunc (HE.Cl K)) f.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero f.denom_ne_zero
    have h1 := (eq_div_iff hd).1 (RatFunc.num_div_denom f).symm
    rw [map_mul, map_mul, mul_left_comm, h1]
  set F : P.w := ⟨algebraMap _ (MarkedLineTower l a) f, (mem_w_iff P f).2 hf⟩
  have hw : F * phi P qq = phi P qp := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, phi_coe, phi_coe, hqq, hqp, ← map_mul, hrel]
  have hJ : P.j (IsLocalRing.residue P.w F) * A (qq.map (IsLocalRing.residue u)) =
      A (qp.map (IsLocalRing.residue u)) := by
    simp only [hA, RingHom.comp_apply]
    rw [← j_phi, ← j_phi, ← map_mul, ← map_mul, hw]
  have hone : ∀ (r : u[X]) (s : (HE.Cl K)[X]), r.map u.subtype = C c⁻¹ * s → s.coeff m0 = c →
      (r.map (IsLocalRing.residue u)).coeff m0 ≠ 0 := by
    intro r s hr hs
    have h1 : r.coeff m0 = 1 := by
      apply Subtype.ext
      have := congrArg (fun z => z.coeff m0) hr
      simp only [coeff_map, coeff_C_mul, hs] at this
      rw [show ((r.coeff m0 : u) : HE.Cl K) = u.subtype (r.coeff m0) from rfl, this, inv_mul_cancel₀ hc0]
      rfl
    rw [coeff_map, h1, map_one]; exact one_ne_zero
  have hqq0 : A (qq.map (IsLocalRing.residue u)) ≠ 0 := by
    intro h0
    have h1 : qq.map (IsLocalRing.residue u) = 0 := hAinj (h0.trans (map_zero A).symm)
    rcases hm0 with h | h
    · have h2 : qp.map (IsLocalRing.residue u) = 0 := hAinj (by rw [← hJ, h0, mul_zero, map_zero])
      exact hone qp _ hqp h (by rw [h2, coeff_zero])
    · exact hone qq _ hqq h (by rw [h1, coeff_zero])
  refine ⟨algebraMap _ (RatFunc (ClosureResidueField u)) (qp.map (IsLocalRing.residue u)) /
    algebraMap _ (RatFunc (ClosureResidueField u)) (qq.map (IsLocalRing.residue u)), ?_⟩
  rw [map_div₀]
  exact eq_div_of_mul_eq hqq0 hJ

end G
end PadicSections
