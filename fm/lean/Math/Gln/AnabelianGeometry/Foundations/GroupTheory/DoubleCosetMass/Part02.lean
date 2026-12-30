import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.GroupTheory.DoubleCosetMass.Part06
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass
section
variable {G : Type} [Group G] {Om : Type} [Field Om] {Γ J : Subgroup G} {Y : Set G}

theorem exists_out_smul_eq_mul_out_mul (g : G) (c : G ⧸ J) : ∃ h ∈ J, (g • c).out = g * c.out * h := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul J (g * c.out)
  refine ⟨h, h.2, ?_⟩
  rw [← hh]
  congr 1
  exact (MulAction.Quotient.mk_smul_out J g c).symm

theorem mul_mem_iff_of_biInvariant_set (hY : ∀ y ∈ Y, ∀ h ∈ J, h * y ∈ Y ∧ y * h ∈ Y) (y : G) {h : G} (hh : h ∈ J) :
    (y * h ∈ Y ↔ y ∈ Y) ∧ (h * y ∈ Y ↔ y ∈ Y) :=
  ⟨⟨fun H => by simpa using (hY _ H _ (inv_mem hh)).2, fun H => (hY _ H _ hh).2⟩,
    ⟨fun H => by simpa using (hY _ H _ (inv_mem hh)).1, fun H => (hY _ H _ hh).1⟩⟩

theorem finite_cosets_inv_mul_out_mem (hY : ∀ y ∈ Y, ∀ h ∈ J, h * y ∈ Y ∧ y * h ∈ Y)
    (hF : {c : G ⧸ J | c.out ∈ Y}.Finite) (g : G) : {x : G ⧸ J | g⁻¹ * x.out ∈ Y}.Finite := by
  refine (hF.preimage (MulAction.injective g⁻¹).injOn).subset fun x hx => ?_
  obtain ⟨h, hh, e⟩ := exists_out_smul_eq_mul_out_mul g⁻¹ x
  show (g⁻¹ • x).out ∈ Y
  rw [e]; exact (hY _ hx _ hh).2

theorem hk_eq_finsum_ite (hY : ∀ y ∈ Y, ∀ h ∈ J, h * y ∈ Y ∧ y * h ∈ Y) {f : G → Om} (hf : IsBiInvariant₂ Γ J f) (g : G) :
    hk J Y f g = ∑ᶠ x : G ⧸ J, if g⁻¹ * x.out ∈ Y then f x.out else 0 := by
  refine finsum_eq_of_bijective (g • ·) (MulAction.bijective g) fun c => ?_
  obtain ⟨h, hh, e⟩ := exists_out_smul_eq_mul_out_mul g c
  have h1 := hf (g * c.out) 1 (one_mem _) h hh
  rw [one_mul] at h1
  have h2 : g⁻¹ * (g * c.out * h) = c.out * h := by group
  simp only [finsum_eq_if, e, h1, h2, (mul_mem_iff_of_biInvariant_set hY _ hh).1]

theorem iv_hk (hY : ∀ y ∈ Y, ∀ h ∈ J, h * y ∈ Y ∧ y * h ∈ Y) {f : G → Om} (hf : IsBiInvariant₂ Γ J f) :
    IsBiInvariant₂ Γ J (hk J Y f) := by
  intro g γ hγ h hh
  have h1 : hk J Y f (γ * g) = hk J Y f g := by
    have : ∀ x, f (γ * g * x) = f (g * x) := fun x => by
      simpa [mul_assoc] using hf (g * x) γ hγ 1 (one_mem _)
    simp only [hk, this]
  rw [← h1, hk_eq_finsum_ite hY hf, hk_eq_finsum_ite hY hf]
  simp only [mul_inv_rev (γ * g) h, mul_assoc h⁻¹, (mul_mem_iff_of_biInvariant_set hY _ (inv_mem hh)).2]

theorem exists_ne_zero_of_hecke_ne_zero {f : G → Om} {g : G} (h : hk J Y f g ≠ 0) : ∃ y ∈ Y, f (g * y) ≠ 0 := by
  by_contra H
  push Not at H
  refine h (finsum_eq_zero_of_forall_eq_zero fun c => ?_)
  rw [finsum_eq_if]
  split_ifs with hc
  exacts [H _ hc, rfl]

theorem finite_stabilizer_of_finite_stabilizer_mul (hY : ∀ y ∈ Y, ∀ h ∈ J, h * y ∈ Y ∧ y * h ∈ Y)
    (hF : {c : G ⧸ J | c.out ∈ Y}.Finite) {g y : G} (hy : y ∈ Y) (hs : Finite (DoubleCosetStabilizer Γ J (g * y))) :
    Finite (DoubleCosetStabilizer Γ J g) := by
  rw [← Set.finite_univ_iff]
  refine Set.Finite.of_finite_fibers (fun s : DoubleCosetStabilizer Γ J g => ((g⁻¹ * s.1.1 * g * y : G) : G ⧸ J))
    (hF.subset ?_) ?_
  · rintro _ ⟨s, -, rfl⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul J (g⁻¹ * s.1.1 * g * y)
    show Quotient.out _ ∈ Y
    rw [hh]
    exact (hY _ (hY _ hy _ s.2).1 _ h.2).2
  · rintro _ ⟨s, -, rfl⟩
    have h0 : {γ : Γ | (g * y)⁻¹ * γ * (g * y) ∈ J}.Finite := hs
    have hi : Function.Injective fun t : DoubleCosetStabilizer Γ J g => s.1⁻¹ * t.1 := fun a b e =>
      Subtype.ext (mul_left_cancel e)
    refine (h0.preimage hi.injOn).subset fun t ht => ?_
    have := QuotientGroup.eq.1 (Eq.symm ht.2)
    show (g * y)⁻¹ * (s.1.1⁻¹ * t.1.1) * (g * y) ∈ J
    convert this using 1
    group

theorem bijective_coset_to_doubleCoset_bot : Function.Bijective fun x : G ⧸ J => (Quot.mk _ x.out : DoubleCosetQuotient₃ ⊥ J) := by
  constructor
  · intro a b e
    obtain ⟨γ, hγ, h, hh, e⟩ := (doubleCoset_mk_eq_iff _ _ _ _).1 e
    rw [Subgroup.mem_bot.1 hγ, one_mul] at e
    rw [← a.out_eq', ← b.out_eq', e]
    exact QuotientGroup.eq.2 (by simpa using hh)
  · rintro ⟨g⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul J g
    exact ⟨QuotientGroup.mk g, (Quot.sound ⟨1, one_mem _, h, h.2, by rw [hh, one_mul]⟩).symm⟩

theorem card_doubleCoset_stabilizer_bot (g : G) : Nat.card (DoubleCosetStabilizer ⊥ J g) = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨1, by simp⟩⟩⟩

theorem ms_bot_eq_finsum {f : G → Om} (hf : IsBiInvariant₂ ⊥ J f) : ms ⊥ J f = ∑ᶠ x : G ⧸ J, f x.out := by
  refine (finsum_eq_of_bijective _ bijective_coset_to_doubleCoset_bot fun x => ?_).symm
  rw [card_doubleCoset_stabilizer_bot, Nat.cast_one, div_one]
  exact eq_of_doubleCoset_mk_eq_of_iv hf (Quot.out_eq _).symm

theorem finiteSupport_bot_iff_finite_cosets {f : G → Om} (hf : IsBiInvariant₂ ⊥ J f) : HasFiniteDoubleCosetSupport ⊥ J f ↔ {x : G ⧸ J | f x.out ≠ 0}.Finite := by
  have e : {x : G ⧸ J | f x.out ≠ 0} = (fun x : G ⧸ J => (Quot.mk _ x.out : DoubleCosetQuotient₃ ⊥ J)) ⁻¹'
      {c : DoubleCosetQuotient₃ ⊥ J | f (Quot.out c) ≠ 0} := by
    ext x
    show _ ↔ f (Quot.out (Quot.mk _ x.out : DoubleCosetQuotient₃ ⊥ J)) ≠ 0
    rw [eq_of_doubleCoset_mk_eq_of_iv hf (Quot.out_eq _)]; rfl
  rw [e]
  exact ⟨fun h => h.2.1.preimage bijective_coset_to_doubleCoset_bot.1.injOn, fun h => ⟨hf, h.of_preimage bijective_coset_to_doubleCoset_bot.2,
    fun g _ => (finite_stabilizer_iff_card_ne_zero _ _ _).2 (by rw [card_doubleCoset_stabilizer_bot]; exact one_ne_zero)⟩⟩

theorem mass_poincare_bot_mul_eq_finsum [CharZero Om] {f f' : G → Om} (hf : HasFiniteDoubleCosetSupport ⊥ J f) (hs : ∀ g, f g ≠ 0 → Finite (DoubleCosetStabilizer Γ J g))
    (h' : IsBiInvariant₂ Γ J f') : ms Γ J (po Γ ⊥ f * f') = ∑ᶠ x : G ⧸ J, f x.out * f' x.out := by
  have hi : IsBiInvariant₂ ⊥ J (f * f') := fun g γ hγ h hh => by
    simp only [Pi.mul_apply, hf.1 g γ hγ h hh, h' g γ (bot_le (a := Γ) hγ) h hh]
  have e : po Γ ⊥ f * f' = po Γ ⊥ (f * f') := by
    ext g
    simp only [Pi.mul_apply, po, finsum_mul]
    refine finsum_congr fun c => ?_
    congr 1
    simpa using (h' g _ (c.out⁻¹).2 1 (one_mem _)).symm
  rw [e, (mass_poincare_series_eq (f := f * f') bot_le (fun g hg => hs g (left_ne_zero_of_mul hg))
    ((finiteSupport_bot_iff_finite_cosets hi).2 (((finiteSupport_bot_iff_finite_cosets hf.1).1 hf).subset fun x hx => left_ne_zero_of_mul hx))).2,
    ms_bot_eq_finsum hi]
  rfl
end

theorem hecke_adjoint_holds : DoubleCosetMass.MassHeckeAdjoint := by
  intro G Om _ _ _ Γ J Y f f' hY hF hf h'
  have hF1 : {c : G ⧸ J | c.out ∈ Y}.Finite := hF.subset fun _ h => Or.inl h
  have hF2 : {c : G ⧸ J | c.out ∈ Y⁻¹}.Finite := hF.subset fun _ h => Or.inr h
  have hZ : ∀ y ∈ Y⁻¹, ∀ h ∈ J, h * y ∈ Y⁻¹ ∧ y * h ∈ Y⁻¹ := fun y hy h hh => by
    simp only [Set.mem_inv, mul_inv_rev]
    exact (hY _ hy _ (inv_mem hh)).symm
  obtain ⟨u, hu, rfl, hn⟩ := exists_finiteSupport_poincare_eq (Δ := ⊥) bot_le hf
  have hs : ∀ g, u g ≠ 0 → Finite (DoubleCosetStabilizer Γ J g) := fun g hg => hf.2.2 g (hn g hg)
  have hA := (finiteSupport_bot_iff_finite_cosets hu.1).1 hu
  have hk1 : ∀ g, hk J Y⁻¹ u g = ∑ x ∈ hA.toFinset, if x.out⁻¹ * g ∈ Y then u x.out else 0 := fun g => by
    rw [hk_eq_finsum_ite hZ hu.1, finsum_eq_sum_of_support_subset_of_finite _ _ hA]
    · simp
    · intro x hx h0
      exact hx (by simp [h0])
  have hv : HasFiniteDoubleCosetSupport ⊥ J (hk J Y⁻¹ u) := by
    refine (finiteSupport_bot_iff_finite_cosets (iv_hk hZ hu.1)).2 ((hA.biUnion fun x _ => finite_cosets_inv_mul_out_mem hY hF1 x.out).subset ?_)
    intro z hz
    rw [Set.mem_ofPred_eq, hk1] at hz
    obtain ⟨x, hx, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    refine Set.mem_biUnion (hA.mem_toFinset.1 hx) ?_
    by_contra H
    exact h0 (if_neg H)
  have hs' : ∀ g, hk J Y⁻¹ u g ≠ 0 → Finite (DoubleCosetStabilizer Γ J g) := fun g hg => by
    obtain ⟨y, hy, h0⟩ := exists_ne_zero_of_hecke_ne_zero hg
    exact finite_stabilizer_of_finite_stabilizer_mul hZ hF2 hy (hs _ h0)
  have e : hk J Y⁻¹ (po Γ ⊥ u) = po Γ ⊥ (hk J Y⁻¹ u) := by
    have h1 : ∀ (v : G → Om) g, hk J Y⁻¹ v g = ∑ c ∈ hF2.toFinset, v (g * c.out) := fun v g =>
      finsum_mem_eq_finite_toFinset_sum (fun c : G ⧸ J => v (g * c.out)) hF2
    ext g
    simp only [h1, po, mul_assoc]
    exact sum_finsum_comm _ _ fun c _ => ((finite_support_iff_of_le bot_le hu.1 hs).1 hu).2 _
  rw [e]
  refine ⟨(mass_poincare_series_eq bot_le hs' hv).1, ?_⟩
  rw [mass_poincare_bot_mul_eq_finsum hu hs (iv_hk hY h'), mass_poincare_bot_mul_eq_finsum hv hs' h',
    finsum_eq_sum_of_support_subset_of_finite (fun x : G ⧸ J => u x.out * hk J Y f' x.out)
      (fun x hx => left_ne_zero_of_mul hx) hA]
  simp only [hk1, hk_eq_finsum_ite hY h', mul_finsum, Finset.sum_mul, ite_mul, mul_ite, mul_zero, zero_mul]
  refine sum_finsum_comm _ _ fun x _ => (finite_cosets_inv_mul_out_mem hY hF1 x.out).subset fun z hz => ?_
  by_contra H
  exact hz (if_neg H)
end PadicSections.G.FunctionFieldLanglands.B2
