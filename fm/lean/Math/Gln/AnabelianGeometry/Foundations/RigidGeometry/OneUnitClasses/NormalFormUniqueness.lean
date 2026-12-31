import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.ClassMap
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.NormalForm
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section
variable {K : Type} [NormedCommRing K] (C : Ce K)
include C

theorem isUnit_of_oneUnit {u : K} (hu : U1 u) : IsUnit u := by
  obtain ⟨v, hv, -⟩ := exists_oneUnit_inverse_norm_sub_one_le C hu
  exact IsUnit.of_mul_eq_one v hv

theorem oneUnit_one_add {z : K} (hz : ‖z‖ < 1) : U1 (1 + z) := by
  show ‖1 + z - 1‖ < 1; rwa [add_sub_cancel_left]

theorem unitClass_one : C.cl 1 = 0 := by
  have := (unitClass_mul_and_eq_iff C 1 1 isUnit_one isUnit_one).1
  rw [mul_one] at this
  simpa using this

theorem unitClass_eq_neg_of_mul_eq_one {u v : K} (hu : U1 u) (hv : U1 v) (e : u * v = 1) : C.cl v = -C.cl u := by
  have := (unitClass_mul_and_eq_iff C u v (isUnit_of_oneUnit C hu) (isUnit_of_oneUnit C hv)).1
  rw [e, unitClass_one] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem exists_unitClass_eq_normalForm {u : K} (hu : U1 u) : ∃ z, C.h z = z ∧ ‖z‖ ≤ ‖u - 1‖ ∧ C.cl u = C.cl (1 + z) := by
  obtain ⟨z, hz, hzn, α, hα, β, hβ, uα, uβ, e⟩ := exists_oneUnit_normalForm C hu
  have hz1 : ‖z‖ < 1 := hzn.trans_lt hu
  refine ⟨z, hz, hzn, ?_⟩
  exact ((unitClass_mul_and_eq_iff C u (1 + z) (isUnit_of_oneUnit C hu) (isUnit_of_oneUnit C (oneUnit_one_add C hz1))).2).2
    ⟨α, hα, β, hβ, uα, uβ, e⟩

theorem mem_filtration_iff_normalForm (ρ : ℝ) (hρ : 0 ≤ ρ) (g : C.Q) :
    g ∈ C.G ρ ↔ ∃ z, C.h z = z ∧ ‖z‖ < 1 ∧ ‖z‖ ≤ ρ ∧ g = C.cl (1 + z) := by
  let P : AddSubgroup C.Q :=
    { carrier := {g | ∃ z, C.h z = z ∧ ‖z‖ < 1 ∧ ‖z‖ ≤ ρ ∧ g = C.cl (1 + z)}
      add_mem' := by
        rintro g g' ⟨z, hz, hz1, hzr, rfl⟩ ⟨z', hz', hz1', hzr', rfl⟩
        have u1 := oneUnit_one_add C hz1
        have u2 := oneUnit_one_add C hz1'
        have hm := norm_mul_oneUnit_sub_one_le_max C (x := 1 + z) u2
        simp only [add_sub_cancel_left] at hm
        have u3 : U1 ((1 + z) * (1 + z')) := lt_of_le_of_lt hm (max_lt hz1 hz1')
        obtain ⟨y, hy, hyn, hcl⟩ := exists_unitClass_eq_normalForm C u3
        refine ⟨y, hy, hyn.trans_lt u3, hyn.trans (hm.trans (max_le hzr hzr')), ?_⟩
        rw [← hcl, (unitClass_mul_and_eq_iff C _ _ (isUnit_of_oneUnit C u1) (isUnit_of_oneUnit C u2)).1]
      zero_mem' := ⟨0, map_zero _, by simp, by simpa using hρ, by rw [add_zero, unitClass_one]⟩
      neg_mem' := by
        rintro g ⟨z, hz, hz1, hzr, rfl⟩
        have u1 := oneUnit_one_add C hz1
        obtain ⟨v, hv, hvn⟩ := exists_oneUnit_inverse_norm_sub_one_le C u1
        rw [add_sub_cancel_left] at hvn
        have uv : U1 v := hvn.trans_lt hz1
        obtain ⟨y, hy, hyn, hcl⟩ := exists_unitClass_eq_normalForm C uv
        refine ⟨y, hy, hyn.trans_lt uv, hyn.trans (hvn.trans hzr), ?_⟩
        rw [← hcl, unitClass_eq_neg_of_mul_eq_one C u1 uv hv] }
  have hPG : C.G ρ ≤ P := by
    rw [Ce.G, AddSubgroup.closure_le]
    rintro g ⟨u, ⟨hu, hur⟩, rfl⟩
    obtain ⟨y, hy, hyn, hcl⟩ := exists_unitClass_eq_normalForm C hu
    exact ⟨y, hy, hyn.trans_lt hu, hyn.trans hur, hcl⟩
  constructor
  · intro hg; exact hPG hg
  · rintro ⟨z, hz, hz1, hzr, rfl⟩
    apply AddSubgroup.subset_closure
    refine ⟨1 + z, ⟨oneUnit_one_add C hz1, ?_⟩, rfl⟩
    rw [add_sub_cancel_left]; exact hzr

theorem norm_sub_normalForm_le {z z' w x y : K} (hz : C.h z = z) (hz' : C.h z' = z') (hz1 : ‖z‖ < 1)
    (hz1' : ‖z'‖ < 1) (hw1 : ‖w‖ < 1) (hx : x ∈ C.A) (hy : y ∈ C.B) (ux : U1 x) (uy : U1 y)
    (e : 1 + z = (1 + z') * (1 + w) * (x * y)) : ‖z - z'‖ ≤ ‖w‖ := by
  by_contra hc
  push_neg at hc
  have hδ : 0 < ‖z - z'‖ := lt_of_le_of_lt (norm_nonneg _) hc
  have uy' : ‖y - 1‖ < 1 := uy
  have hy0 : y - 1 ∈ C.B := C.B.sub_mem hy C.B.one_mem
  have hc1 : ‖C.a (y - 1)‖ < 1 := ((C.sp _).2.1).trans_lt uy'
  have ucc : U1 (1 + C.a (y - 1)) := oneUnit_one_add C hc1
  have hcA : 1 + C.a (y - 1) ∈ C.A := C.A.add_mem C.A.one_mem (projA_mem C _)
  have hcB : 1 + C.a (y - 1) ∈ C.B := C.B.add_mem C.B.one_mem (projA_mem_B_of_mem_B C hy0)
  obtain ⟨c', hc'B, ecc, hcn⟩ := exists_oneUnit_inverse_mem_closed_subring C C.B C.um.2.2.2 ucc hcB
  rw [add_sub_cancel_left] at hcn
  set X := x * (1 + C.a (y - 1)) - 1 with hXd
  set Y := y * c' - 1 with hYd
  have hXA : X ∈ C.A := C.A.sub_mem (C.A.mul_mem hx hcA) C.A.one_mem
  have hXn : ‖X‖ < 1 := lt_of_le_of_lt (norm_mul_oneUnit_sub_one_le_max C ucc) (by
    rw [add_sub_cancel_left]; exact max_lt ux hc1)
  have hYe : Y = c' * C.b (y - 1) := by
    have hh : C.h (y - 1) = 0 := projH_eq_zero_of_mem_B C hy0
    have hs := (C.sp (y - 1)).1
    rw [hh, add_zero] at hs
    rw [hYd]; linear_combination (-c') * hs + ecc
  have hbY : C.b Y = Y := by rw [hYe]; exact (C.sp (y - 1)).2.2.2.2.2.2.2.2 c' hc'B
  have haY : C.a Y = 0 := by have := (C.sp Y).2.2.2.2.2.2.1; rwa [hbY] at this
  have hhY : C.h Y = 0 := by have := projH_projB C Y; rwa [hbY] at this
  have hYn : ‖Y‖ < 1 := by
    rw [hYe]
    calc ‖c' * C.b (y - 1)‖ ≤ ‖c'‖ * ‖C.b (y - 1)‖ := norm_mul_le _ _
    _ ≤ 1 * ‖y - 1‖ :=
        mul_le_mul (norm_le_one_of_norm_sub_one_le_one₂ C (hcn.trans hc1.le)) ((C.sp _).2.2.1) (norm_nonneg _) zero_le_one
    _ < 1 := by rw [one_mul]; exact uy'
  have hxy : x * y = (1 + X) * (1 + Y) := by
    rw [hXd, hYd]; linear_combination (-(x * y)) * ecc
  obtain ⟨i, ei, hin⟩ := exists_oneUnit_inverse_norm_sub_one_le C (oneUnit_one_add C hz1')
  obtain ⟨j, ej, hjn⟩ := exists_oneUnit_inverse_norm_sub_one_le C (oneUnit_one_add C hw1)
  rw [add_sub_cancel_left] at hin hjn
  have uj : U1 j := hjn.trans_lt hw1
  have hij : ‖i * j - 1‖ < 1 := lt_of_le_of_lt (norm_mul_oneUnit_sub_one_le_max C uj) (max_lt (hin.trans_lt hz1') uj)
  have key : X + Y + X * Y = (z - z') + ((j - 1) + (z - z') * (i * j - 1)) := by
    have h1 : X + Y + X * Y = x * y - 1 := by rw [hxy]; ring
    rw [h1]
    linear_combination (-(i * j)) * e + (j - x * y * (1 + w) * j) * ei + (-(x * y)) * ej
  have hεn : ‖(j - 1) + (z - z') * (i * j - 1)‖ < ‖z - z'‖ := by
    refine lt_of_le_of_lt (ultrametric_norm_add_le_max₃ C _ _) (max_lt (hjn.trans_lt hc) ?_)
    exact lt_of_le_of_lt (norm_mul_le _ _) (mul_lt_of_lt_one_right hδ hij)
  generalize (j - 1) + (z - z') * (i * j - 1) = ε at key hεn
  have haz : C.a z = 0 := by have := projA_projH C z; rwa [hz] at this
  have haz' : C.a z' = 0 := by have := projA_projH C z'; rwa [hz'] at this
  have hbz : C.b z = 0 := by have := projB_projH C z; rwa [hz] at this
  have hbz' : C.b z' = 0 := by have := projB_projH C z'; rwa [hz'] at this
  obtain ⟨haX, hbX, hhX⟩ := projections_of_mem_A C hXA
  have eA := congrArg C.a key
  simp only [map_add, map_sub, haX, haY, haz, haz', add_zero, sub_self, zero_add] at eA
  have eB := congrArg C.b key
  simp only [map_add, map_sub, hbX, hbY, hbz, hbz', add_zero, sub_self, zero_add] at eB
  have eH := congrArg C.h key
  simp only [map_add, map_sub, hhX, hhY, hz, hz', zero_add] at eH
  have hXb : ‖X‖ ≤ max ‖ε‖ ‖X * Y‖ := by
    have : X = C.a ε - C.a (X * Y) := by rw [← eA]; ring
    have hn := congrArg norm this
    rw [hn]
    exact (ultrametric_norm_sub_le_max₉ C _ _).trans (max_le_max ((C.sp _).2.1) ((C.sp _).2.1))
  have hYb : ‖Y‖ ≤ max ‖ε‖ ‖X * Y‖ := by
    have : Y = C.b ε - C.b (X * Y) := by rw [← eB]; ring
    have hn := congrArg norm this
    rw [hn]
    exact (ultrametric_norm_sub_le_max₉ C _ _).trans (max_le_max ((C.sp _).2.2.1) ((C.sp _).2.2.1))
  have m0 : 0 ≤ max ‖X‖ ‖Y‖ := (norm_nonneg _).trans (le_max_left _ _)
  have hm1 : max ‖X‖ ‖Y‖ < 1 := max_lt hXn hYn
  have hXY : ‖X * Y‖ ≤ max ‖X‖ ‖Y‖ * max ‖X‖ ‖Y‖ :=
    (norm_mul_le _ _).trans (mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) m0)
  have hmm : max ‖X‖ ‖Y‖ * max ‖X‖ ‖Y‖ ≤ max ‖X‖ ‖Y‖ := mul_le_of_le_one_right m0 hm1.le
  have hmδ : max ‖X‖ ‖Y‖ < ‖z - z'‖ := by
    have hle : max ‖X‖ ‖Y‖ ≤ max ‖ε‖ (max ‖X‖ ‖Y‖ * max ‖X‖ ‖Y‖) :=
      max_le (hXb.trans (max_le_max le_rfl hXY)) (hYb.trans (max_le_max le_rfl hXY))
    rcases le_max_iff.mp hle with h | h
    · exact h.trans_lt hεn
    · by_contra hn
      push_neg at hn
      have hpos : 0 < max ‖X‖ ‖Y‖ := lt_of_lt_of_le hδ hn
      have := mul_lt_mul_of_pos_left hm1 hpos
      linarith
  have hd : z - z' = C.h (X * Y) - C.h ε := by rw [eH]; ring
  have : ‖z - z'‖ < ‖z - z'‖ := by
    calc ‖z - z'‖ = ‖C.h (X * Y) - C.h ε‖ := by rw [← hd]
    _ ≤ max ‖C.h (X * Y)‖ ‖C.h ε‖ := ultrametric_norm_sub_le_max₉ C _ _
    _ < ‖z - z'‖ := max_lt (lt_of_le_of_lt ((norm_projH_le C _).trans (hXY.trans hmm)) hmδ)
        (lt_of_le_of_lt (norm_projH_le C _) hεn)
  exact lt_irrefl _ this

end

theorem oneUnitNormalForm_holds : N1 := by
  intro K _ C
  refine ⟨?_, unitClass_mul_and_eq_iff C, fun ρ hρ => ⟨mem_filtration_iff_normalForm C ρ hρ, ?_⟩⟩
  · intro u hu
    obtain ⟨v, hv, hvn⟩ := exists_oneUnit_inverse_norm_sub_one_le C hu
    have uq : ∀ v', u * v' = 1 → v = v' := fun v' hv' => by
      calc v = v * (u * v') := by rw [hv', mul_one]
      _ = v' := by rw [← mul_assoc, mul_comm v u, hv, one_mul]
    refine ⟨v, hvn, hv, fun hA => ?_, fun hB => ?_⟩
    · obtain ⟨v', hv'S, hv', -⟩ := exists_oneUnit_inverse_mem_closed_subring C C.A (isClosed_subring_A C) hu hA
      rw [uq v' hv']; exact hv'S
    · obtain ⟨v', hv'S, hv', -⟩ := exists_oneUnit_inverse_mem_closed_subring C C.B C.um.2.2.2 hu hB
      rw [uq v' hv']; exact hv'S
  · intro z z' hz hz' hz1 hz1'
    have u1 := oneUnit_one_add C hz1
    have u2 := oneUnit_one_add C hz1'
    obtain ⟨v', ev', hv'n⟩ := exists_oneUnit_inverse_norm_sub_one_le C u2
    rw [add_sub_cancel_left] at hv'n
    have uv' : U1 v' := hv'n.trans_lt hz1'
    have hdiff : C.cl (1 + z) - C.cl (1 + z') = C.cl ((1 + z) * v') := by
      rw [(unitClass_mul_and_eq_iff C _ _ (isUnit_of_oneUnit C u1) (isUnit_of_oneUnit C uv')).1, unitClass_eq_neg_of_mul_eq_one C u2 uv' ev',
        sub_eq_add_neg]
    constructor
    · intro hg
      obtain ⟨w, -, hw1, hwr, hwe⟩ := (mem_filtration_iff_normalForm C ρ hρ _).1 hg
      have uw := oneUnit_one_add C hw1
      have h1 : C.cl (1 + z) = C.cl ((1 + z') * (1 + w)) := by
        rw [(unitClass_mul_and_eq_iff C _ _ (isUnit_of_oneUnit C u2) (isUnit_of_oneUnit C uw)).1, ← hwe]; abel
      have huw : IsUnit ((1 + z') * (1 + w)) := (isUnit_of_oneUnit C u2).mul (isUnit_of_oneUnit C uw)
      obtain ⟨x, hx, y, hy, ux, uy, e⟩ := ((unitClass_mul_and_eq_iff C _ _ (isUnit_of_oneUnit C u1) huw).2).1 h1
      exact (norm_sub_normalForm_le C hz hz' hz1 hz1' hw1 hx hy ux uy (e.trans (by ring))).trans hwr
    · intro hd
      have e2 : (1 + z) * v' - 1 = (z - z') * v' := by linear_combination ev'
      have hb : ‖(1 + z) * v' - 1‖ ≤ ‖z - z'‖ := by
        rw [e2]
        exact (norm_mul_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_norm_sub_one_le_one₂ C (hv'n.trans hz1'.le)))
      rw [hdiff, Ce.G]
      apply AddSubgroup.subset_closure
      exact ⟨(1 + z) * v', ⟨lt_of_le_of_lt hb (lt_of_le_of_lt (ultrametric_norm_sub_le_max₉ C z z') (max_lt hz1 hz1')),
        hb.trans hd⟩, rfl⟩

end PadicSections.G.LocalCurveModels
