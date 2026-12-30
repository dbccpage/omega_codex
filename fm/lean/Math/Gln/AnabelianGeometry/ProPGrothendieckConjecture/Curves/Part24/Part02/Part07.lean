import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.X.E
open ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative Subgroup
open scoped Classical
theorem padicInt_addSubgroup_approx_mod_pow {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (A : AddSubgroup (ι → ℤ_[p])) (h : ∀ q, ∃ a ∈ A, ∀ r, (p : ℤ_[p]) ∣ a r ↔ r ≠ q) (m : ℕ) : ∀ v : ι → ℤ_[p], ∃ a ∈ A, ∀ r, (p : ℤ_[p]) ^ m ∣ v r - a r := by
  choose x xA hx using h
  induction m with
  | zero => exact fun v => ⟨0, zero_mem _, by simp⟩
  | succ m ih =>
    intro v
    have u : ∀ q, ∃ n : ℕ, (p : ℤ_[p]) ∣ v q - n * x q q := fun q => by
      have h := (hx q q).not.2 (by simp)
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.notMem_maximalIdeal] at h
      obtain ⟨w, e⟩ := h.exists_left_inv
      refine ⟨(v q * w).appr 1, ?_⟩
      convert (pow_one (p : ℤ_[p]) ▸ Ideal.mem_span_singleton.1 ((v q * w).appr_spec 1)).mul_right (x q q) using 1
      rw [sub_mul, mul_assoc, e, mul_one]
    choose n hn using u
    choose w hw using fun r => show (p : ℤ_[p]) ∣ v r - (∑ q, n q • x q) r by
      rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), ← sub_sub]
      exact dvd_sub (by simpa using hn r) (Finset.dvd_sum fun q o => by simpa using ((hx q r).2 (Finset.ne_of_mem_erase o).symm).mul_left _)
    obtain ⟨a, b, c⟩ := ih w
    exact ⟨_, add_mem (sum_mem fun q _ => nsmul_mem (xA q) (n q)) (nsmul_mem b p), fun r => by
      rw [Pi.add_apply, ← sub_sub, hw, Pi.smul_apply, nsmul_eq_mul, ← mul_sub, pow_succ']; exact mul_dvd_mul_left _ (c r)⟩
theorem r2_holds : R2 := by
  intro p _ Y P O le J l m cl id
  let N := O.toSubgroup.subgroupOf P.toSubgroup
  have : O.toSubgroup.FiniteIndex := finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (P.toSubgroup ⧸ N)
  let c : P.toSubgroup → P.toSubgroup ⧸ N → O.toSubgroup := fun g q => ⟨(((g : _ ⧸ N) * q).out⁻¹ * g * q.out :), show ((g : _ ⧸ N) * q).out⁻¹ * g * q.out ∈ N by rw [mul_assoc, ← QuotientGroup.eq]; simp⟩
  have cm : ∀ x y q, c (x * y) q = c x (y * q) * c y q := fun x y q => Subtype.ext (by simp [c, mul_assoc])
  have co : ∀ (y : O.toSubgroup) q, c ⟨y, le y.2⟩ q = MulAut.conjNormal q.out.1⁻¹ y := fun y q => Subtype.ext (by simp [c, (QuotientGroup.eq_one_iff (N := N) ⟨y, le y.2⟩).2 y.2])
  have c1 : ∀ q, c 1 q = 1 := fun q => (co 1 q).trans (map_one _)
  let S : Subgroup P.toSubgroup := ⟨⟨⟨{g | ∀ q, (p : ℤ_[p]) ^ m ∣ (l (c g q)).toAdd}, fun a b q => by rw [cm, l.map_mul]; exact dvd_add (a _) (b _)⟩, fun q => by simp [c1]⟩, fun {g} a q => by
    have := cm g g⁻¹ q
    rw [mul_inv_cancel, c1] at this
    rw [eq_inv_of_mul_eq_one_right this.symm, map_inv]; exact (a _).neg_right⟩
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Y.Q) (O.isOpen.isOpenMap_subtype_val _ ((IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (zpow_ne_zero (-m : ℤ) (NeZero.ne (p : ℝ)))).preimage (continuous_toAdd.comp cl))) ⟨1, by simp, rfl⟩
  refine ⟨⟨S.map P.toSubgroup.subtype, isOpen_mono (H₁ := W.toSubgroup) (fun w o => ?_) W.isOpen⟩, map_subtype_le _, fun u o => ?_, fun y ⟨g, o, e⟩ => ?_⟩
  · obtain ⟨y, -, rfl⟩ := hW o
    refine ⟨⟨y, le y.2⟩, fun q => ?_, rfl⟩
    obtain ⟨z, a, b⟩ := hW (W.isNormal'.conj_mem _ o q.out.1⁻¹)
    rw [co, show MulAut.conjNormal q.out.1⁻¹ y = z from Subtype.ext b.symm]
    exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).1 (mem_closedBall_zero_iff.1 a))
  · obtain ⟨_, ⟨d, dJ, rfl⟩, h⟩ := padicInt_addSubgroup_approx_mod_pow ⟨⟨⟨{a | ∃ d : O.toSubgroup, d.1 ∈ J ∧ a = fun q : P.toSubgroup ⧸ N => (l (MulAut.conjNormal q.out.1⁻¹ d)).toAdd}, by
      rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩; exact ⟨a * a', mul_mem b b', funext fun q => by rw [map_mul, map_mul]; rfl⟩⟩, 1, one_mem J, funext fun q => by rw [map_one, map_one]; rfl⟩, by
      rintro _ ⟨a, b, rfl⟩; exact ⟨a⁻¹, inv_mem b, funext fun q => by rw [map_inv _ a, map_inv l]; rfl⟩⟩ (fun q => by
      obtain ⟨x, a, b⟩ := id _ (inv_mem q.out.2)
      exact ⟨_, ⟨x, a, rfl⟩, fun r => (b _ (inv_mem r.out.2)).trans (not_congr (by rw [inv_inv, ← Quotient.out_equiv_out]; exact (QuotientGroup.leftRel_apply (s := N)).symm))⟩) m fun q => (l (c ⟨u, o⟩ q)).toAdd
    refine ⟨d, dJ, ⟨u, o⟩ * ⟨d⁻¹, le d⁻¹.2⟩, fun q => ?_, rfl⟩
    rw [cm, (QuotientGroup.eq_one_iff (N := N) _).2 d⁻¹.2, one_mul, show c ⟨d.1⁻¹, le d⁻¹.2⟩ q = _ from co d⁻¹ q, l.map_mul, map_inv _ d, map_inv l]
    exact (h q).trans (dvd_of_eq (sub_eq_add_neg _ _))
  obtain rfl : g = ⟨y, le y.2⟩ := Subtype.ext e
  have s : (1 : P.toSubgroup ⧸ N).out ∈ N := by rw [← QuotientGroup.eq_one_iff]; simp
  have := o 1
  rwa [co, show MulAut.conjNormal (1 : P.toSubgroup ⧸ N).out.1⁻¹ y = ⟨_, s⟩⁻¹ * y * ⟨_, s⟩⁻¹⁻¹ from rfl, l.map_mul, l.map_mul, l.map_inv (_⁻¹), mul_inv_cancel_comm] at this
end ProPGrothendieck.CurveTowers.X.E
