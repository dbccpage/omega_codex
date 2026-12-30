import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.NearIdentityAutomorphisms

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial Classical

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

def fixedSubfieldWithin (Lb : Subfield CC) (G : Set (CC ≃+* CC)) : Subfield CC where
  carrier := {z | z ∈ Lb ∧ ∀ τ ∈ G, τ z = z}
  mul_mem' := fun ha hb =>
    ⟨Lb.mul_mem ha.1 hb.1, fun τ hτ => by rw [map_mul, ha.2 τ hτ, hb.2 τ hτ]⟩
  one_mem' := ⟨Lb.one_mem, fun τ _ => map_one τ⟩
  add_mem' := fun ha hb =>
    ⟨Lb.add_mem ha.1 hb.1, fun τ hτ => by rw [map_add, ha.2 τ hτ, hb.2 τ hτ]⟩
  zero_mem' := ⟨Lb.zero_mem, fun τ _ => map_zero τ⟩
  neg_mem' := fun ha => ⟨Lb.neg_mem ha.1, fun τ hτ => by rw [map_neg, ha.2 τ hτ]⟩
  inv_mem' := fun x ha => ⟨Lb.inv_mem ha.1, fun τ hτ => by rw [map_inv₀, ha.2 τ hτ]⟩

theorem L1_closed (Lb : Subfield CC) (hLb : IsClosed (Lb : Set CC)) (G : Set (CC ≃+* CC))
    (hG : ∀ τ ∈ G, Continuous τ) : IsClosed (fixedSubfieldWithin Lb G : Set CC) := by
  have h : (fixedSubfieldWithin Lb G : Set CC) = (Lb : Set CC) ∩ ⋂ τ ∈ G, {z | τ z = z} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact Iff.rfl
  rw [h]
  exact hLb.inter (isClosed_biInter fun τ hτ => isClosed_eq (hG τ hτ) continuous_id)

theorem fixes_generator_of_mem_nearIdentityAuts {L0 : Subfield CC} {x0 : CC} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : (p : ℝ) ^ 2 * ε ≤ (p : ℝ)⁻¹) (f : Polynomial CC) (hf0 : f ≠ 0)
    (hfc : ∀ n, f.coeff n ∈ L0) (hfx : f.eval x0 = 0) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹)
    (hd : closure {s : CC | isAlgebraicOverSubfield L0 s} = Set.univ) (σ : CC ≃+* CC)
    (hσ : σ ∈ nearIdentityAuts L0 x0 ε) : σ x0 = x0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpne : (p : CC) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set L1 := fixedSubfieldWithin (closedSimpleExtension L0 x0) (nearIdentityAuts L0 x0 ε) with hL1
  have hL0L1 : L0 ≤ L1 := fun a ha => ⟨L0_le L0 x0 ha, fun τ hτ => hτ.2.1 a ha⟩
  have hL1c : IsClosed (L1 : Set CC) :=
    L1_closed _ (Subfield.isClosed_topologicalClosure _) _ (fun τ hτ => continuous_ringEquiv_of_norm_eq τ hτ.1)
  have hPc : ∀ n, (nearIdentityOrbitPoly L0 x0 ε f).coeff n ∈ L1 := fun n =>
    ⟨P_coeff_mem hε0 hf0 hfc hp hd n, fun τ hτ => P_coeff_fix hf0 hfc hτ n⟩
  have hx0O : (nearIdentityOrbitPoly L0 x0 ε f).eval x0 = 0 := by
    rw [nearIdentityOrbitPoly, eval_prod]
    apply Finset.prod_eq_zero (i := x0)
    · rw [mem_nearIdentityRootOrbit hf0]
      exact ⟨hfx, RingEquiv.refl CC, G_of_fix hε0 _ (fun _ => rfl) (fun _ _ => rfl), rfl⟩
    · simp
  have hax : ∀ a ∈ closedSimpleExtension L0 x0, ‖a‖ ≤ 1 → ∀ τ : CC ≃+* CC, (∀ c, ‖τ c‖ = ‖c‖) →
      (∀ b ∈ L1, τ b = b) → ‖τ a - a‖ ≤ ε := by
    intro a ha ha1 τ hτn hτ
    have hr := eval_ringEquiv_root_eq_zero τ (nearIdentityOrbitPoly L0 x0 ε f) (fun n => hτ _ (hPc n)) x0 hx0O
    obtain ⟨g, hg, hgx⟩ := exists_aut_of_nearIdentityOrbitPoly_eval_eq_zero (τ x0) hr
    rw [agree_cl L0 x0 τ g hτn hg.1 (fun b hb => hτ b (hL0L1 hb)) hg.2.1 hgx.symm a ha]
    exact hg.2.2 a ha ha1
  have hdense := dense_isAlgebraic_of_le L0 L1 hL0L1 hd
  have happ : ∀ a ∈ closedSimpleExtension L0 x0, ‖a‖ ≤ 1 → ∃ b ∈ L1, ‖a - b‖ ≤ (p : ℝ)⁻¹ := by
    intro a ha ha1
    obtain ⟨b, hb, hab⟩ := ax_lemma_of_dense_algebraic L1 hL1c hp hdense a ε (hax a ha ha1)
    exact ⟨b, hb, hab.trans hε⟩
  have hiter : ∀ m : ℕ, ∀ a ∈ closedSimpleExtension L0 x0, ‖a‖ ≤ 1 →
      ∃ b ∈ L1, ‖a - b‖ ≤ ((p : ℝ)⁻¹) ^ m := by
    intro m
    induction m with
    | zero => intro a _ ha1; exact ⟨0, L1.zero_mem, by simpa using ha1⟩
    | succ m ih =>
      intro a ha ha1
      obtain ⟨b1, hb1, hab1⟩ := happ a ha ha1
      have ha1' : (a - b1) / p ∈ closedSimpleExtension L0 x0 :=
        (closedSimpleExtension L0 x0).div_mem ((closedSimpleExtension L0 x0).sub_mem ha hb1.1) (natCast_mem _ p)
      have hn1 : ‖(a - b1) / p‖ ≤ 1 := by
        rw [norm_div, hp, div_inv_eq_mul]
        calc ‖a - b1‖ * p ≤ (p : ℝ)⁻¹ * p := by gcongr
          _ = 1 := inv_mul_cancel₀ (by positivity)
      obtain ⟨b2, hb2, hab2⟩ := ih _ ha1' hn1
      refine ⟨b1 + p * b2, L1.add_mem hb1 (L1.mul_mem (natCast_mem L1 p) hb2), ?_⟩
      have heq : a - (b1 + p * b2) = p * ((a - b1) / p - b2) := by
        rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hpne]; ring
      rw [heq, norm_mul, hp, pow_succ']
      exact mul_le_mul_of_nonneg_left hab2 (by positivity)
  have hin : ∀ a ∈ closedSimpleExtension L0 x0, ‖a‖ ≤ 1 → a ∈ L1 := by
    intro a ha ha1
    show a ∈ (L1 : Set CC)
    rw [← hL1c.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ hp1)
    obtain ⟨b, hb, hab⟩ := hiter m a ha ha1
    exact ⟨b, hb, by rw [dist_eq_norm]; exact lt_of_le_of_lt hab hm⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖x0‖ hp1
  have hyL : x0 * (p : CC) ^ m ∈ closedSimpleExtension L0 x0 :=
    (closedSimpleExtension L0 x0).mul_mem (mem_closedSimpleExtension_self L0 x0) ((closedSimpleExtension L0 x0).pow_mem (natCast_mem _ p) m)
  have hyn : ‖x0 * (p : CC) ^ m‖ ≤ 1 := by
    rw [norm_mul, norm_pow, hp, inv_pow]
    have hpm : (0 : ℝ) < (p : ℝ) ^ m := by positivity
    rw [mul_inv_le_iff₀ hpm, one_mul]
    exact hm.le
  have hx0L1 : x0 ∈ L1 := by
    have h1 := hin _ hyL hyn
    have h2 : x0 = x0 * (p : CC) ^ m / (p : CC) ^ m := by
      rw [mul_div_assoc, div_self (pow_ne_zero _ hpne), mul_one]
    rw [h2]
    exact L1.div_mem h1 (L1.pow_mem (natCast_mem L1 p) m)
  exact hx0L1.2 σ hσ

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end
