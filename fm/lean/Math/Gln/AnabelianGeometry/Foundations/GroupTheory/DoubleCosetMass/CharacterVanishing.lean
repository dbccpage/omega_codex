import Gln.AnabelianGeometry.Foundations.Statements.TraceWeights.EventuallyPeriodicSeries
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.DoubleCosetMass
variable {G : Type} [Group G] {Om : Type} [Field Om]

theorem exists_doubleCoset_out_eq_mul_mul (Γ J : Subgroup G) (g : G) :
    ∃ γ ∈ Γ, ∃ h ∈ J, Quot.out (Quot.mk _ g : DoubleCosetQuotient₃ Γ J) = γ * g * h := by
  have e : Equivalence fun g g' : G => ∃ γ ∈ Γ, ∃ h ∈ J, g' = γ * g * h := by
    refine ⟨fun x => ⟨1, one_mem _, 1, one_mem _, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨a, ha, b, hb, rfl⟩
      exact ⟨a⁻¹, inv_mem ha, b⁻¹, inv_mem hb, by group⟩
    · rintro x y z ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
      exact ⟨c * a, mul_mem hc ha, b * d, mul_mem hb hd, by group⟩
  exact e.eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq (Quot.mk _ g : DoubleCosetQuotient₃ Γ J)).symm)

theorem mass_indicator_ne_zero [CharZero Om] (Γ J : Subgroup G) (e : G → Om) (he : HasFiniteDoubleCosetSupport Γ J e) (h01 : ∀ g, e g = 0 ∨ e g = 1)
    (g : G) (hg : e g ≠ 0) : ms Γ J e ≠ 0 := by
  unfold ms
  rw [finsum_eq_sum_of_support_subset (s := he.2.1.toFinset)]
  · have : ∑ c ∈ he.2.1.toFinset, e (Quot.out c) / (Nat.card (DoubleCosetStabilizer Γ J (Quot.out c)) : Om) =
        ((∑ c ∈ he.2.1.toFinset, 1 / (Nat.card (DoubleCosetStabilizer Γ J (Quot.out c)) : ℚ) : ℚ) : Om) := by
      push_cast
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [(h01 _).resolve_left (by simpa using hc)]
    rw [this, Rat.cast_ne_zero]
    refine ne_of_gt (Finset.sum_pos (fun c hc => ?_) ⟨Quot.mk _ g, ?_⟩)
    · have := he.2.2 _ (by simpa using hc)
      have : Nonempty (DoubleCosetStabilizer Γ J (Quot.out c)) := ⟨⟨1, by simp⟩⟩
      have : 0 < Nat.card (DoubleCosetStabilizer Γ J (Quot.out c)) := Nat.card_pos
      positivity
    · obtain ⟨a, ha, b, hb, h⟩ := exists_doubleCoset_out_eq_mul_mul Γ J g
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      rwa [h, he.1 g a ha b hb]
  · intro c hc
    simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]
    intro h
    simp [h] at hc

theorem mass_eq_zero_of_sum_characters [CharZero Om] (m0 : M0) (lv : MassLevelChange) (Γ U : Subgroup G) (hU : ∀ g, ∃ γ ∈ Γ, ∃ u ∈ U, g = γ * u)
    {ι : Type} (χ : ι → G → Om) (s : Finset ι) : (∀ i ∈ s, (∀ u ∈ U, ∀ v ∈ U, χ i (u * v) = χ i u * χ i v) ∧ ∃ x ∈ U, χ i x ≠ 1) →
    ∀ (J : Subgroup G) (f : G → Om) (c : ι → Om), HasFiniteDoubleCosetSupport Γ J (1 : G → Om) → (∀ x : G, (MulAut.conj x • J).relIndex J ≠ 0) → IsBiInvariant₂ Γ J f →
      (∀ u ∈ U, f u = ∑ i ∈ s, c i * χ i u) → ms Γ J f = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ J f c _ _ hf h
    have : f = 0 := by
      funext g
      obtain ⟨a, ha, u, hu, rfl⟩ := hU g
      have := hf u a ha 1 (one_mem _)
      rw [mul_one] at this
      rw [this, h u hu]; simp
    simp [this, ms]
  | insert i s hi ih =>
    intro hχ J f c h1 hc hf h
    obtain ⟨hm, x, hx, hx1⟩ := hχ i (Finset.mem_insert_self _ _)
    set J' := J ⊓ MulAut.conj x • J with hJ'
    have r1 : J'.relIndex J ≠ 0 := by rw [hJ', Subgroup.inf_relIndex_left]; exact hc x
    have r2 : J'.relIndex (MulAut.conj x • J) ≠ 0 := by
      rw [hJ', Subgroup.inf_relIndex_right]
      have := hc x⁻¹
      rwa [← Subgroup.relIndex_pointwise_smul (MulAut.conj x), smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at this
    have key : ∀ f : G → Om, IsBiInvariant₂ Γ J f → (HasFiniteDoubleCosetSupport Γ J' f ∧ ms Γ J' f = J'.relIndex J * ms Γ J f) ∧
        HasFiniteDoubleCosetSupport Γ J' (fun g => f (g * x)) ∧ ms Γ J' (fun g => f (g * x)) = J'.relIndex (MulAut.conj x • J) * ms Γ J f := by
      intro f hf
      have hF : HasFiniteDoubleCosetSupport Γ J f := by simpa using (m0 G Om Γ J 1 f h1).2.1 hf
      refine ⟨(lv G Om Γ J J' inf_le_left r1 f).1 hF, ?_⟩
      have := (m0 G Om Γ J f f hF).2.2.2 1 x
      simp only [map_one, one_smul, inv_one, one_mul] at this
      rw [← this.2]
      exact (lv G Om Γ _ J' inf_le_right r2 _).1 this.1
    have k1 := key 1 h1.1
    have hm1 := mass_indicator_ne_zero Γ J 1 h1 (fun _ => Or.inr rfl) 1 one_ne_zero
    have hii : (J'.relIndex (MulAut.conj x • J) : Om) = J'.relIndex J :=
      mul_right_cancel₀ hm1 (k1.2.2.symm.trans k1.1.2)
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := key f hf
    have f5 : HasFiniteDoubleCosetSupport Γ J' ((-χ i x) • f) := by
      have := (m0 G Om Γ J' f (fun _ => -χ i x) f1).2.1 (fun _ _ _ _ _ => rfl)
      convert this using 1
      funext g; simp [mul_comm]
    obtain ⟨f6, f7⟩ := (m0 G Om Γ J' _ _ f3).1 f5
    have := ih (fun j hj => hχ j (Finset.mem_insert_of_mem hj)) J' _ (fun j => c j * (χ j x - χ i x)) k1.1.1 ?_ f6.1 ?_
    · rw [f7, f4, (m0 G Om Γ J' f f f1).2.2.1, f2, hii] at this
      have h2 : (1 - χ i x) * (J'.relIndex J * ms Γ J f) = 0 := by linear_combination this
      simpa [sub_eq_zero, hx1.symm, r1] using h2
    · intro y h0
      rw [hJ', Subgroup.smul_inf, smul_smul, ← map_mul] at h0
      exact Subgroup.relIndex_inf_ne_zero (hc y) (hc (y * x)) (Subgroup.relIndex_eq_zero_of_le_right inf_le_left h0)
    · intro u hu
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [h u hu, h _ (mul_mem hu hx), Finset.sum_insert hi, Finset.sum_insert hi, hm u hu x hx, mul_add, Finset.mul_sum, add_add_add_comm, ← Finset.sum_add_distrib]
      rw [show c i * (χ i u * χ i x) + -χ i x * (c i * χ i u) = 0 by ring, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(hχ j (Finset.mem_insert_of_mem hj)).1 u hu x hx]; ring
end PadicSections.G.FunctionFieldLanglands.DoubleCosetMass
