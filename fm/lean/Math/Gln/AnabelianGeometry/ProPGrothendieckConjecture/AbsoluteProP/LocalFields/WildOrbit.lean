import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
variable {p : ℕ} [hp : Fact p.Prime]
theorem l4_fix (h : ∀ g, g ∈ WildInertia₂ p ↔ ∀ z ≠ 0, ‖g z - z‖ < ‖z‖) {g : G0 p} (w : g ∈ WildInertia₂ p) {m : ℕ} (o : ¬ p ∣ m) {y : Qb p} (e : (g ^ m) y = y) : g y = y := by
  by_contra n
  replace n := sub_ne_zero.2 n
  have k : ∀ i : ℕ, ‖(g ^ i) y - y - i * (g y - y)‖ < ‖g y - y‖ := fun i => by
    induction i with
    | zero => simpa using n
    | succ i u =>
      rw [show (g ^ (i + 1)) y - y - (i + 1 : ℕ) * (g y - y) = ((g ^ i) y - y - i * (g y - y)) + ((g ^ i) (g y - y) - (g y - y)) by
        rw [pow_succ, AlgEquiv.mul_apply, map_sub]; push_cast; ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt u ((h _).1 (pow_mem w i) _ n))
  have := k m
  rw [e, sub_self, zero_sub, norm_neg, norm_mul, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 o), one_mul] at this
  exact this.ne rfl
omit hp in
theorem l4_of (l1 : L1) : L4 := by
  intro p hp
  obtain ⟨-, -, h, -, c⟩ := l1 p
  have : CompactSpace (WildInertia₂ p) := isCompact_iff_compactSpace.1 (c _ (by simp)).2.isCompact
  refine eq_bot_iff.2 ?_
  rintro _ ⟨s, m, rfl⟩
  refine AlgEquiv.ext fun y => ?_
  let H := (MulAction.stabilizer (G0 p) y).comap (WildInertia₂ p).subtype
  have ho : IsOpen (H : Set (WildInertia₂ p)) := (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) y).preimage continuous_subtype_val
  have := H.quotient_finite_of_isOpen ho
  have := Subgroup.finiteIndex_of_finite_quotient (H := H)
  obtain ⟨a, d, o, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Subgroup.FiniteIndex.index_ne_zero (H := H.normalCore)) p hp.out.one_lt.ne'
  refine H.normalCore_le (Subgroup.mem_sInf.1 m _ ⟨inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen ho)),
    IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun x => ⟨a, ?_⟩)⟩)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  intro g
  have := H.normalCore_le (H.normalCore.pow_index_mem (g * x * g⁻¹))
  rw [e, pow_mul, conj_pow] at this
  exact l4_fix h (Subtype.prop _) o this
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
