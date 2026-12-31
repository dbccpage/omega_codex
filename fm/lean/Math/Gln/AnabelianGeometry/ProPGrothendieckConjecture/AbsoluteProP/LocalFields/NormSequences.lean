import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Multiplicative
variable {p : ℕ} [Fact p.Prime]

theorem s1_ex {H : Subgroup (G0 p)} (c : IsClosed (H : Set (G0 p))) {w : G0 p} (n : w ∉ H) : ∃ z, IsFixedBySubgroup₅ H z ∧ w z ≠ z ∧ ‖z‖ ≤ 1 := by
  have h := InfiniteGalois.fixingSubgroup_fixedField (k := ℚ_[p]) (K := Qb p) ⟨H, c⟩
  obtain ⟨z, m, o⟩ : ∃ z, IsFixedBySubgroup₅ H z ∧ w z ≠ z := by
    by_contra! o
    exact n (h.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z m => o z ((IntermediateField.mem_fixedField_iff _ _).1 m)))
  rcases le_total ‖z‖ 1 with l | l
  · exact ⟨z, m, o, l⟩
  · exact ⟨z⁻¹, fun g k => by rw [map_inv₀, m g k], fun e => o (inv_injective (by rw [← map_inv₀, e])), by rw [norm_inv]; exact inv_le_one_of_one_le₀ l⟩

theorem norm_galois_div_self_eq_one {G : Subgroup (G0 p)} (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (w : G) {a : Qb p} (a0 : a ≠ 0) (f : IsFixedBySubgroup₅ (N.map G.subtype) a) : nm (N.map G.subtype) G (w.1 a / a) = 1 := by
  have e : (N.map G.subtype).subgroupOf G = N := comap_map_eq_self_of_injective (subtype_injective _) _
  rw [nm, e]
  have := Fintype.ofFinite (G ⧸ N)
  have k : ∀ c : G ⧸ N, c.out.1 (w.1 a) = (c * (w : G ⧸ N)).out.1 a := fun c => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul N (c.out * w)
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at hu
    rw [hu, coe_mul, coe_mul, AlgEquiv.mul_apply, f u.1.1 ⟨u.1, u.2, rfl⟩, AlgEquiv.mul_apply]
  simp only [finprod_eq_prod_of_fintype, map_div₀, Finset.prod_div_distrib, k]
  rw [Fintype.prod_equiv (Equiv.mulRight (w : G ⧸ N)) (fun c => (c * (w : G ⧸ N)).out.1 a) (fun c => c.out.1 a) fun _ => rfl]
  exact div_self (Finset.prod_ne_zero_iff.2 fun c _ => (map_ne_zero _).2 a0)

theorem s1_of : S0 → S1 := by
  intro s0 p hp G o l _ θ l1 lc sj
  obtain ⟨w, hw⟩ := sj (ofAdd 1)
  have : Nontrivial (ZMod l) := ZMod.nontrivial_iff.2 l1
  have : Finite (G ⧸ θ.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective θ)
  obtain ⟨z, z1, z2, z3⟩ := s1_ex (H := θ.ker.map G.subtype) (w := w) (isClosed_of_isOpen _ (o.isOpenMap_subtype_val _ (lc {1}))) fun m =>
    one_ne_zero (α := ZMod l) (ofAdd.injective (hw.symm.trans ((mem_map_iff_mem (subtype_injective _)).1 m)))
  have iso : ∀ (g : G0 p) x, ‖g x‖ = ‖x‖ := fun g x => (spectralNorm_eq_of_equiv g x).symm
  have p1 : ‖(p : Qb p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have p0 : (p : Qb p) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have b : ∀ x : Qb p, ‖x‖ ≤ 1 → ‖(p : Qb p) ^ 2 * x‖ ≤ ‖(p : Qb p)‖ ^ 2 := fun x h => by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) h
  have a1 : ‖1 + (p : Qb p) ^ 2 * z‖ = 1 := by
    have := (b z z3).trans_lt (pow_lt_one₀ (norm_nonneg _) p1 two_ne_zero)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact this.ne'), norm_one, max_eq_left this.le]
  have a0 : 1 + (p : Qb p) ^ 2 * z ≠ 0 := norm_ne_zero_iff.1 (a1 ▸ one_ne_zero)
  have ga : ∀ g : G0 p, g (1 + (p : Qb p) ^ 2 * z) = 1 + (p : Qb p) ^ 2 * g z := fun g => by simp
  have fa : IsFixedBySubgroup₅ (θ.ker.map G.subtype) (1 + (p : Qb p) ^ 2 * z) := fun g m => by rw [ga, z1 g m]
  refine (s0 p G o l θ _ lc sj ?_ (norm_galois_div_self_eq_one θ.ker w a0 fa) ?_ ?_).imp fun _ => And.left
  · rintro _ ⟨g, m, rfl⟩
    have := congrArg w.1 (fa _ ⟨_, (inferInstance : θ.ker.Normal).conj_mem' g m w, rfl⟩)
    rw [← AlgEquiv.mul_apply, subtype_apply, ← coe_mul, ← mul_assoc, mul_inv_cancel_left, coe_mul, AlgEquiv.mul_apply] at this
    rw [map_div₀, fa _ ⟨g, m, rfl⟩, subtype_apply, this]
  · intro e
    rw [div_eq_one_iff_eq a0, ga, add_right_inj, mul_right_inj' p0] at e
    exact z2 e
  · rw [div_sub_one a0, norm_div, a1, div_one, ga, add_sub_add_left_eq_sub, ← mul_sub]
    refine b _ ?_
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [iso]) (by rwa [norm_neg]))
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
