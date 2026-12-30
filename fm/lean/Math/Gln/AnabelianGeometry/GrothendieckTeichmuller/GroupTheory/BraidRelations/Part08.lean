import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

section
variable {G : Type} [Group G]

private theorem om_three_eq (σ : ℕ → G) :
    om σ 3 = σ 0 * σ 0 * (σ 1 * (σ 0 * σ 0) * σ 1) := by simp [om, yy]

private theorem five_cen {s t : G} (h : s * t * s = t * s * t) :
    Commute s (s * s * (t * (s * s) * t)) ∧ Commute t (s * s * (t * (s * s) * t)) := by
  have e : s * s * (t * (s * s) * t) = (s * t * s) * (s * t * s) := by
    calc s * s * (t * (s * s) * t) = s * (s * t * s) * s * t := by simp only [mul_assoc]
      _ = s * (t * s * t) * s * t := by rw [h]
      _ = (s * t * s) * (t * s * t) := by simp only [mul_assoc]
      _ = _ := by rw [← h]
  have a : SemiconjBy (s * t * s) t s := by
    unfold SemiconjBy
    conv_rhs => rw [h]
    simp only [mul_assoc]
  have b : SemiconjBy (s * t * s) s t := by
    unfold SemiconjBy
    conv_lhs => rw [h]
    simp only [mul_assoc]
  rw [e]
  exact ⟨Commute.symm (a.mul_left b), Commute.symm (b.mul_left a)⟩

private theorem five_alg {φ : G → G → G} {μ : G → G} (O : IsAssociatorOperation φ μ) {a b c v w : G}
    (hab : a * b * a = b * a * b) (hbc : b * c * b = c * b * c) (hac : Commute a c)
    (hv : v = a * a * (b * (a * a) * b)) (hw : w = b * b * (c * (b * b) * c))
    (h : φ (c ^ 2) v * φ w (a ^ 2) * φ (b ^ 2) (c ^ 2) * φ v w * φ (a ^ 2) (b ^ 2) = 1) :
    φ (a ^ 2) (b ^ 2 * (c * b ^ 2 * c⁻¹)) * φ (b * a ^ 2 * b⁻¹ * b ^ 2) (c ^ 2) =
      φ (b ^ 2) (c ^ 2) * φ (a ^ 2 * (b * a ^ 2 * b⁻¹)) (c * b ^ 2 * c⁻¹ * c ^ 2) *
        φ (a ^ 2) (b ^ 2) := by
  obtain ⟨av, bv⟩ := five_cen hab
  obtain ⟨bw, cw⟩ := five_cen hbc
  rw [← hv] at av bv
  rw [← hw] at bw cw
  have av' := (av.pow_left 2).inv_left
  have bv' := (bv.pow_left 2).inv_left
  have bw' := (bw.pow_left 2).inv_left
  have cw' := (cw.pow_left 2).inv_left
  have e1 : b ^ 2 * (c * b ^ 2 * c⁻¹) = w * (c ^ 2)⁻¹ := by rw [hw]; simp [pow_two, mul_assoc]
  have e2 : b * a ^ 2 * b⁻¹ * b ^ 2 = v * (a ^ 2)⁻¹ := by
    rw [← av'.eq, hv]; simp [pow_two, mul_assoc]
  have e3 : a ^ 2 * (b * a ^ 2 * b⁻¹) = v * (b ^ 2)⁻¹ := by rw [hv]; simp [pow_two, mul_assoc]
  have e4 : c * b ^ 2 * c⁻¹ * c ^ 2 = w * (b ^ 2)⁻¹ := by
    rw [← bw'.eq, hw]; simp [pow_two, mul_assoc]
  have d1 := O.drop (a ^ 2) w 1 (c ^ 2)⁻¹ (Commute.one_left _) (Commute.one_left _)
    (hac.symm.pow_pow 2 2).inv_left cw' (Commute.one_left _)
  have d2 := O.drop v (c ^ 2) (a ^ 2)⁻¹ 1 av' (hac.pow_pow 2 2).inv_left (Commute.one_left _)
    (Commute.one_left _) (Commute.one_right _)
  have d3 := O.drop v w (b ^ 2)⁻¹ (b ^ 2)⁻¹ bv' bw' bv' bw' (Commute.refl _)
  rw [mul_one] at d1 d2
  rw [e1, e2, e3, e4, d1, d2, d3]
  rw [eq_inv_of_mul_eq_one_right (O.two v (c ^ 2)),
    eq_inv_of_mul_eq_one_right (O.two (a ^ 2) w)] at h
  rw [← mul_inv_rev, mul_assoc, mul_assoc, inv_mul_eq_one] at h
  rw [h, mul_assoc]
end

private theorem sg_braid_relation (i j : Fin 3) (h : i.1 + 1 = j.1) :
    sg i * sg j * sg i = sg j * sg i * sg j := by
  unfold sg
  simp only [← map_mul]
  congr 1
  have := PresentedGroup.one_of_mem (rels := artinBraidRelations 3) (⟨i, j, Or.inl ⟨h, rfl⟩⟩ : _ ∈ artinBraidRelations 3)
  rw [map_mul, map_inv, mul_inv_eq_one] at this
  exact this

private theorem five_cm : Commute (sg 0) (sg 2) := by
  show _ = _
  unfold sg
  simp only [← map_mul]
  congr 1
  have := PresentedGroup.one_of_mem (rels := artinBraidRelations 3)
    (⟨0, 2, Or.inr ⟨by decide, rfl⟩⟩ : _ ∈ artinBraidRelations 3)
  rw [map_mul, map_inv, mul_inv_eq_one] at this
  exact this

private def five_len : Hat (Br 3) →ₜ* ProfiniteInt₃ :=
  Hat.lift (PresentedGroup.toGroup (f := fun _ => o) (by
    rintro r ⟨i, j, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> simp))

private theorem five_length_braidGenerator (i : Fin 3) : five_len (sg i) = o := by
  simp [five_len, sg, Hat.lift_of]

private theorem five_pow (n : ℕ) (k : ProfiniteInt₃) : zp (o ^ n) k = k ^ n := by
  induction n with
  | zero => simp [one_profinitePow]
  | succ n ih => rw [pow_succ, mul_profinitePow_of_commute (profiniteInt_commute _ _), ih, generator_profinitePow, pow_succ]

theorem fiveOf_holds : FiveOf := by
  intro _ cen ker op m f hx ih
  have s0 : sb 3 0 = sg 0 := rfl
  have s1 : sb 3 1 = sg 1 := rfl
  have s2 : sb 3 2 = sg 2 := rfl
  refine ⟨hx.der, hx.two, hx.three, ?_, hx.bij⟩
  refine five_alg (op m f hx (Hat (Br 3))) (sg_braid_relation 0 1 rfl) (sg_braid_relation 1 2 rfl) five_cm rfl rfl ?_
  simp only [ph]
  generalize hP : _ * _ * _ * _ * ev (sg 0 ^ 2) (sg 1 ^ 2) f = P
  have h1 : qq 3 P = 1 := by
    unfold IharaCondition at ih
    simp only [om_three_eq, sq, s0, s1, s2, Nat.reduceAdd] at ih
    rw [← hP]
    simpa only [map_mul, ev_map, map_pow] using ih
  have h2 : five_len P = 1 := by
    rw [← hP]
    simp only [map_mul, ev_map, ev_der (profiniteInt_commute _ _) hx.der, mul_one]
  obtain ⟨k, hk⟩ := ((ker 3).2.1 P).1 h1
  have h3 : five_len (om (sb 3) (3 + 1)) = o ^ 12 := by
    simp only [om, yy, s0, s1, s2, map_mul, map_one, five_length_braidGenerator]
    simp only [pow_succ, pow_zero, mul_assoc, one_mul, mul_one]
  rw [← hk, map_profinitePow, h3, five_pow] at h2
  have h4 : k = 1 := cen.2 k 1 12 (by decide) (by rw [h2, one_pow])
  rw [← hk, h4, profinitePow_one]

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
