import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.Conjugation

namespace AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
omit [IsTopologicalGroup F] in
theorem proPResidual_mono {N N' : Subgroup F} (h : N' ≤ N) : Op p N' ≤ Op p N := by
  intro a ha
  obtain ⟨h1, hV⟩ := mem_proPResidual_iff.1 ha
  refine mem_proPResidual_iff.2 ⟨h h1, fun V h2 h3 ⟨b, hb⟩ => ?_⟩
  have hc : Continuous (Subgroup.inclusion h) := continuous_subtype_val.subtype_mk _
  refine hV (V.comap (Subgroup.inclusion h)) (h2.comap _) (h3.preimage hc) ?_
  have hd : (V.comap (Subgroup.inclusion h)).index ∣ p ^ b := by
    rw [Subgroup.index_comap, ← hb]; exact Subgroup.relIndex_dvd_index_of_normal _ _
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow Fact.out).1 hd
  exact ⟨c, hc⟩
omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem mem_of_pow_mem_of_index_eq_prime_pow {V : Subgroup F} [V.Normal] {b m : ℕ} (hb : V.index = p ^ b) (hm : Nat.Coprime p m) {t : F}
    (ht : t ^ m ∈ V) : t ∈ V := by
  have h1 : (QuotientGroup.mk' V t) ^ m = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 ht
  have h2 : (QuotientGroup.mk' V t) ^ p ^ b = 1 := by
    rw [← map_pow, ← hb]; exact (QuotientGroup.eq_one_iff _).2 (V.pow_index_mem t)
  have h3 := pow_gcd_eq_one.2 ⟨h2, h1⟩
  rw [(hm.pow_left b : Nat.gcd _ _ = 1), pow_one] at h3
  exact (QuotientGroup.eq_one_iff _).1 h3
omit [IsTopologicalGroup F] in
theorem mem_proPResidual_of_coprime_pow_mem {N : Subgroup F} {m : ℕ} (hm : Nat.Coprime p m) {t : F} (hN : t ∈ N) (ht : t ^ m ∈ Op p N) :
    t ∈ Op p N := by
  obtain ⟨h1, hV⟩ := mem_proPResidual_iff.1 ht
  exact mem_proPResidual_iff.2 ⟨hN, fun V h2 h3 ⟨b, hb⟩ => mem_of_pow_mem_of_index_eq_prime_pow hb hm (hV V h2 h3 ⟨b, hb⟩)⟩
theorem sq_eq_one_of_odd_order_inverts {Q : Type} [Group Q] {s c : Q} {k : ℕ} (hk : Odd k) (hs : s ^ k = 1) (h : s * c * s⁻¹ * c = 1) :
    c ^ 2 = 1 := by
  have h1 : s * c * s⁻¹ = c⁻¹ := eq_inv_of_mul_eq_one_left h
  have h2 : s ^ 2 * c = c * s ^ 2 := by
    have : s * c⁻¹ * s⁻¹ = c := by
      have h0 := congrArg (·⁻¹) h1
      simpa [mul_assoc] using h0
    calc s ^ 2 * c = s * (s * c * s⁻¹) * s⁻¹ * s ^ 2 := by simp [sq, mul_assoc]
      _ = c * s ^ 2 := by rw [h1, this]
  obtain ⟨j, rfl⟩ := hk
  have h3 : Commute ((s ^ 2) ^ j) c := Commute.pow_left h2 j
  have h4 : s = ((s ^ 2) ^ j)⁻¹ := by rw [← pow_mul]; exact eq_inv_of_mul_eq_one_right (by rw [← pow_succ, hs])
  have h5 : Commute s c := h4 ▸ h3.inv_left
  rw [h5.eq, mul_inv_cancel_right] at h
  rw [sq, h]
omit [IsTopologicalGroup F] in
theorem mem_proPResidual_of_conj_mul_mem (hp : p ≠ 2) {N : Subgroup F} {s c : F} (hs : s ∈ N) (hc : c ∈ N) (h : s * c * s⁻¹ * c ∈ Op p N) :
    c ∈ Op p N := by
  obtain ⟨h1, hV⟩ := mem_proPResidual_iff.1 h
  refine mem_proPResidual_iff.2 ⟨hc, fun V h2 h3 ⟨b, hb⟩ => mem_of_pow_mem_of_index_eq_prime_pow hb (m := 2) ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp) ?_⟩
  refine (QuotientGroup.eq_one_iff _).1 ?_
  have ho : Odd (p ^ b) := ((Fact.out : p.Prime).odd_of_ne_two hp).pow
  refine sq_eq_one_of_odd_order_inverts (s := QuotientGroup.mk' V ⟨s, hs⟩) (c := QuotientGroup.mk' V ⟨c, hc⟩) ho ?_ ?_
  · rw [← map_pow, ← hb]; exact (QuotientGroup.eq_one_iff _).2 (V.pow_index_mem _)
  · rw [← map_inv, ← map_mul, ← map_mul, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).2 (hV V h2 h3 ⟨b, hb⟩)
theorem torsion_mem_proPResidual_of_pow_mem {N : Subgroup F} (hK : ∀ (s : F) (m : ℕ), s ∈ nz N → s ^ p ^ m ∈ Op p N → s ∈ Op p N) {t : F} {m : ℕ}
    (hm : m ≠ 0) (hN : t ∈ N) (ht : t ^ m ∈ Op p N) : t ∈ Op p N := by
  obtain ⟨k, m', h1, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p (Fact.out : p.Prime).ne_one
  rw [mul_comm, pow_mul] at ht
  exact mem_proPResidual_of_coprime_pow_mem ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h1) hN
    (hK _ k (Subgroup.le_normalizer (N.pow_mem hN _)) ht)
theorem exists_pow_mem_of_isOpen₃ [CompactSpace F] {N' : Subgroup F} (ho : IsOpen (N' : Set F)) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ t : F, t ^ m ∈ N' := by
  have := N'.quotient_finite_of_isOpen ho
  have : N'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨N'.normalCore.index, Subgroup.FiniteIndex.index_ne_zero, fun t => N'.normalCore_le (N'.normalCore.pow_index_mem t)⟩
end
end
end AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
