import Gln.AnabelianGeometry.Foundations.Statements.TraceWeights.EventuallyPeriodicSeries
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open DoubleCosetMass
variable {G : Type} [Group G] {Om : Type} [Field Om] {Γ J : Subgroup G}

def WeightedCosetSum (J : Subgroup G) (w f : G → Om) (g : G) : Om := ∑ᶠ c : G ⧸ J, w c.out * f (g * c.out)

theorem ms_linear_combination {I : Type} (T : Finset I) (a : I → Om) (F : I → G → Om) (f : G → Om)
    (h : ∀ v ∈ T, {c : DoubleCosetQuotient₃ Γ J | F v (Quot.out c) ≠ 0}.Finite) (e : ∀ g, f g = ∑ v ∈ T, a v * F v g) :
    ms Γ J f = ∑ v ∈ T, a v * ms Γ J (F v) := by
  simp only [ms, e, Finset.sum_div, mul_finsum, mul_div_assoc]
  refine finsum_sum_comm _ _ fun v hv => (h v hv).subset fun c hc e => hc ?_
  simp [e]

theorem weightedCosetSum_eq_sum_levelSets (w : G → Om) (T : Finset Om) (hT : ∀ y, w y ≠ 0 → w y ∈ T) (h0 : 0 ∉ T)
    (hf : {c : G ⧸ J | w c.out ≠ 0}.Finite) (f : G → Om) (g : G) :
    WeightedCosetSum J w f g = ∑ v ∈ T, v * hk J {y | w y = v} f g := by
  simp only [hk, WeightedCosetSum, mul_finsum, finsum_eq_if]
  rw [← finsum_sum_comm]
  · refine finsum_congr fun c => ?_
    by_cases h : w c.out = 0
    · rw [Finset.sum_eq_zero, h, zero_mul]
      intro v hv
      rw [if_neg, mul_zero]
      intro e
      exact h0 (h.symm.trans e ▸ hv)
    · rw [Finset.sum_eq_single_of_mem _ (hT _ h)]
      · rw [if_pos]; rfl
      · intro v _ hv
        rw [if_neg, mul_zero]
        exact fun e => hv e.symm
  · refine fun v hv => hf.subset fun c hc e => hc ?_
    show v * _ = 0
    rw [if_neg, mul_zero]
    intro e'
    exact h0 (e.symm.trans e' ▸ hv)

theorem weightedCosetSum_adjoint [CharZero Om] (hA : MassHeckeAdjoint) (w : G → Om) (hw : ∀ y, ∀ h ∈ J, w (h * y) = w y ∧ w (y * h) = w y)
    (h1 : {c : G ⧸ J | w c.out ≠ 0}.Finite) (h2 : {c : G ⧸ J | w c.out⁻¹ ≠ 0}.Finite) (f f' : G → Om) (hf : HasFiniteDoubleCosetSupport Γ J f) (hf' : IsBiInvariant₂ Γ J f') :
    HasFiniteDoubleCosetSupport Γ J (WeightedCosetSum J (fun y => w y⁻¹) f) ∧ ms Γ J (f * WeightedCosetSum J w f') = ms Γ J (WeightedCosetSum J (fun y => w y⁻¹) f * f') := by
  let T := h1.toFinset.image fun c => w c.out
  have hT : ∀ y, w y ≠ 0 → w y ∈ T := fun y hy => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul J y
    have : w (y : G ⧸ J).out = w y := e ▸ (hw y h h.2).2
    exact Finset.mem_image.2 ⟨y, by simpa [this] using hy, this⟩
  have h0 : 0 ∉ T := by simp [T]
  have k := fun v (hv : v ∈ T) => hA G Om Γ J {y | w y = v} f f'
    (fun y hy h hh => ⟨(hw y h hh).1.trans hy, (hw y h hh).2.trans hy⟩)
    ((h1.union h2).subset fun c hc => hc.imp (fun (e : _ = v) e' => h0 (e'.symm.trans e ▸ hv)) fun (e : _ = v) e' => h0 (e'.symm.trans e ▸ hv)) hf hf'
  have e1 := weightedCosetSum_eq_sum_levelSets w T hT h0 h1 f'
  have e2 : ∀ g, _ = ∑ v ∈ T, v * hk J {y | w y = v}⁻¹ f g := weightedCosetSum_eq_sum_levelSets (fun y => w y⁻¹) T (fun y => hT _) h0 h2 f
  have e3 : ∀ g, WeightedCosetSum J (fun y => w y⁻¹) f g ≠ 0 → ∃ v ∈ T, hk J {y | w y = v}⁻¹ f g ≠ 0 := fun g hg => by
    rw [e2] at hg
    obtain ⟨v, hv, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    exact ⟨v, hv, right_ne_zero_of_mul e⟩
  refine ⟨⟨fun g γ hγ h hh => ?_, ?_, fun g hg => ?_⟩, ?_⟩
  · rw [e2, e2]
    exact Finset.sum_congr rfl fun v hv => by rw [(k v hv).1.1 g γ hγ h hh]
  · refine (T.finite_toSet.biUnion fun v hv => (k v hv).1.2.1).subset fun c hc => ?_
    obtain ⟨v, hv, e⟩ := e3 _ hc
    exact Set.mem_biUnion hv e
  · obtain ⟨v, hv, e⟩ := e3 _ hg
    exact (k v hv).1.2.2 g e
  · rw [ms_linear_combination T id (fun v => f * hk J {y | w y = v} f'), ms_linear_combination T id (fun v => hk J {y | w y = v}⁻¹ f * f')]
    · exact Finset.sum_congr rfl fun v hv => by rw [(k v hv).2]
    · exact fun v hv => (k v hv).1.2.1.subset fun c hc => left_ne_zero_of_mul hc
    · intro g; simp only [Pi.mul_apply, e2, Finset.sum_mul, id, mul_assoc]
    · exact fun v hv => hf.2.1.subset fun c hc => left_ne_zero_of_mul hc
    · intro g; simp only [Pi.mul_apply, e1, Finset.mul_sum, id, mul_left_comm]

omit [Field Om] in
theorem invariant_apply_doubleCoset_out {f : G → Om} (hf : IsBiInvariant₂ Γ J f) (g : G) : f (Quot.out (Quot.mk _ g : DoubleCosetQuotient₃ Γ J)) = f g := by
  let F : DoubleCosetQuotient₃ Γ J → Om := Quot.lift f (by rintro a _ ⟨γ, hγ, h, hh, rfl⟩; exact (hf a γ hγ h hh).symm)
  exact congrArg F (Quot.out_eq (Quot.mk _ g : DoubleCosetQuotient₃ Γ J))

theorem eq_zero_of_forall_mass_mul_eq_zero [CharZero Om] {f : G → Om} (hf : HasFiniteDoubleCosetSupport Γ J f)
    (h : ∀ l : Om →ₗ[ℚ] ℚ, ms Γ J (f * fun g => (l (f g) : Om)) = 0) (g : G) : f g = 0 := by
  by_contra hg
  refine hg ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => ?_)
  have := h l
  rw [ms, finsum_eq_sum_of_support_subset (s := hf.2.1.toFinset)] at this
  · have := congrArg l this
    rw [map_sum, map_zero, Finset.sum_congr rfl (g := fun c => l (f (Quot.out c)) ^ 2 / Nat.card (DoubleCosetStabilizer Γ J (Quot.out c))),
      Finset.sum_eq_zero_iff_of_nonneg fun c _ => by positivity] at this
    · rw [← invariant_apply_doubleCoset_out hf.1] at hg ⊢
      have h2 := this (Quot.mk _ g) (by simpa using hg)
      have := hf.2.2 _ hg
      have : Nonempty (DoubleCosetStabilizer Γ J (Quot.out (Quot.mk _ g : DoubleCosetQuotient₃ Γ J))) := ⟨⟨1, by simp⟩⟩
      simpa [Nat.card_pos.ne'] using h2
    · intro c _
      have : (f * fun g => (l (f g) : Om)) (Quot.out c) / (Nat.card (DoubleCosetStabilizer Γ J (Quot.out c)) : Om) =
          (l (f (Quot.out c)) / Nat.card (DoubleCosetStabilizer Γ J (Quot.out c)) : ℚ) • f (Quot.out c) := by
        rw [Rat.smul_def]; push_cast; simp only [Pi.mul_apply]; ring
      rw [this, map_smul, smul_eq_mul]; ring
  · intro c hc
    simp only [Set.Finite.coe_toFinset]
    intro e; apply hc; simp [e]

theorem weightedCosetSum_inv_eq_zero [CharZero Om] (hA : MassHeckeAdjoint) (w : G → Om) (hw : ∀ y, ∀ h ∈ J, w (h * y) = w y ∧ w (y * h) = w y)
    (h1 : {c : G ⧸ J | w c.out ≠ 0}.Finite) (h2 : {c : G ⧸ J | w c.out⁻¹ ≠ 0}.Finite) (Q : G → Prop) (hQ : ∀ g, Q g → Finite (DoubleCosetStabilizer Γ J g))
    (H : ∀ f, IsBiInvariant₂ Γ J f → ∀ (l : Om →ₗ[ℚ] ℚ) (χ : G → Om), χ = (fun g => (l (WeightedCosetSum J (fun y => w y⁻¹) f g) : Om)) → IsBiInvariant₂ Γ J χ → ∀ g, Q g → WeightedCosetSum J w χ g = 0)
    (f : G → Om) (hf : IsBiInvariant₂ Γ J f) (hs : ∀ g, f g ≠ 0 → Q g) (g₀ : G) : WeightedCosetSum J (fun y => w y⁻¹) f g₀ = 0 := by
  let S : Set (DoubleCosetQuotient₃ Γ J) := (fun c : G ⧸ J => Quot.mk _ (g₀ * c.out)) '' {c | w c.out⁻¹ ≠ 0}
  let f₀ : G → Om := fun g => if Quot.mk _ g ∈ S then f g else 0
  have h3 : ∀ g, f₀ g ≠ 0 → Quot.mk _ g ∈ S ∧ f g ≠ 0 := fun g hg => by simpa [f₀] using hg
  have h4 : HasFiniteDoubleCosetSupport Γ J f₀ := ⟨fun g γ hγ h hh => by
      have : (Quot.mk _ g : DoubleCosetQuotient₃ Γ J) = Quot.mk _ (γ * g * h) := Quot.sound ⟨γ, hγ, h, hh, rfl⟩
      simp only [f₀, ← this, hf g γ hγ h hh],
    (h2.image _).subset fun c hc => (show c ∈ S by simpa using (h3 _ hc).1), fun g hg => hQ g (hs g (h3 g hg).2)⟩
  have h5 := (weightedCosetSum_adjoint hA w hw h1 h2 f₀ f₀ h4 h4.1).1
  rw [← eq_zero_of_forall_mass_mul_eq_zero h5 (fun l => ?_) g₀]
  · refine finsum_congr fun c => ?_
    by_cases e : w c.out⁻¹ = 0
    · simp [e]
    · rw [show f₀ _ = f _ from if_pos ⟨c, e, rfl⟩]
  · have h6 : IsBiInvariant₂ Γ J fun g => (l (WeightedCosetSum J (fun y => w y⁻¹) f₀ g) : Om) := fun g γ hγ h hh => by
      simp only [h5.1 g γ hγ h hh]
    rw [← (weightedCosetSum_adjoint hA w hw h1 h2 f₀ _ h4 h6).2, ms, finsum_eq_zero_of_forall_eq_zero]
    intro c
    by_cases e : f₀ (Quot.out c) = 0
    · simp [e]
    · simp [H f₀ h4.1 l _ rfl h6 _ (hs _ (h3 _ e).2)]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
