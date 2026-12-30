import Gln.AnabelianGeometry.Foundations.GroupTheory.DoubleCosetMass.CharacterVanishing
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.DoubleCosetMass
variable {G : Type} [Group G] {Om : Type} [Field Om]

abbrev ConjSubgroupOf (J H : Subgroup G) (g : G) : Subgroup H := (MulAut.conj g • J).subgroupOf H

theorem mem_conjSubgroupOf_iff {J H : Subgroup G} {g : G} {n : H} : n ∈ ConjSubgroupOf J H g ↔ g⁻¹ * n * g ∈ J := by
  simp [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]

theorem exists_pos_rat_mass_one_eq [CharZero Om] (Γ J : Subgroup G) (he : HasFiniteDoubleCosetSupport Γ J (1 : G → Om)) :
    ∃ c : ℚ, 0 < c ∧ ms Γ J (1 : G → Om) = c := by
  have hf : Finite (DoubleCosetQuotient₃ Γ J) := Set.finite_univ_iff.1 (by simpa using he.2.1)
  have := Fintype.ofFinite (DoubleCosetQuotient₃ Γ J)
  refine ⟨∑ c : DoubleCosetQuotient₃ Γ J, 1 / (Nat.card (DoubleCosetStabilizer Γ J (Quot.out c)) : ℚ), ?_, ?_⟩
  · refine Finset.sum_pos (fun c _ => ?_) ⟨Quot.mk _ 1, Finset.mem_univ _⟩
    have := he.2.2 (Quot.out c) one_ne_zero
    have : Nonempty (DoubleCosetStabilizer Γ J (Quot.out c)) := ⟨⟨1, by simp⟩⟩
    have : 0 < Nat.card (DoubleCosetStabilizer Γ J (Quot.out c)) := Nat.card_pos
    positivity
  · unfold ms
    rw [finsum_eq_sum_of_fintype]
    push_cast
    rfl

theorem hasFiniteDoubleCosetSupport_one_subgroupOf (Γ J H : Subgroup G) (g : G) (h1 : Finite (DoubleCosetQuotient₃ (Γ.subgroupOf H) (ConjSubgroupOf J H g)))
    (h2 : ∀ n ∈ H, Finite (DoubleCosetStabilizer Γ J (n * g))) : HasFiniteDoubleCosetSupport (Γ.subgroupOf H) (ConjSubgroupOf J H g) (1 : H → Om) := by
  refine ⟨fun _ _ _ _ _ => rfl, Set.toFinite _, fun n _ => ?_⟩
  have := h2 n n.2
  refine Finite.of_injective (β := DoubleCosetStabilizer Γ J (n * g)) (fun x => ⟨⟨x.1.1.1, x.1.2⟩, ?_⟩) ?_
  · have := mem_conjSubgroupOf_iff.1 x.2
    simpa [mul_assoc] using this
  · intro x y h
    exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : DoubleCosetStabilizer Γ J (n * g) => z.1.1) h)))

theorem relIndex_eq_index_comap {A : Type} [Group A] (φ : A →* G) (J' J : Subgroup G) (h1 : ∀ a, φ a ∈ J)
    (h2 : ∀ n ∈ J, ∃ a, φ a * n ∈ J') : J'.relIndex J = (J'.comap φ).index := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (Quotient.map' (fun a => (⟨φ a, h1 a⟩ : J)) ?_) ⟨?_, ?_⟩)
  · intro a b h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [Subgroup.mem_subgroupOf] using h
  · intro a b
    refine Quotient.inductionOn₂' a b fun a b h => ?_
    rw [Quotient.map'_mk'', Quotient.map'_mk'', Quotient.eq'', QuotientGroup.leftRel_apply] at h
    rw [Quotient.eq'', QuotientGroup.leftRel_apply]
    simpa [Subgroup.mem_subgroupOf] using h
  · intro n
    refine Quotient.inductionOn' n fun n => ?_
    obtain ⟨a, ha⟩ := h2 n n.2
    refine ⟨Quotient.mk'' a⁻¹, ?_⟩
    rw [Quotient.map'_mk'', Quotient.eq'', QuotientGroup.leftRel_apply]
    simpa [Subgroup.mem_subgroupOf] using ha

theorem hasFiniteDoubleCosetSupport_iff_finite [CharZero Om] (lv : MassLevelChange) {ι : Type} (Γ H J' J : Subgroup G) (hΓ : Γ ≤ H) (hJ : J' ≤ J)
    (hi : J'.relIndex J ≠ 0) (t : ι → G) (ht : ∀ a b, ∀ n ∈ H, ∀ h ∈ J, t b = n * t a * h → a = b)
    (h1 : ∀ a, Finite (DoubleCosetQuotient₃ (Γ.subgroupOf H) (ConjSubgroupOf J H (t a))))
    (h2 : ∀ a, ∀ n ∈ H, ∀ h ∈ J, Finite (DoubleCosetStabilizer Γ J (n * t a * h)))
    (f : G → Om) (hf : IsBiInvariant₂ H J' f) (hs : ∀ g, f g ≠ 0 → ∃ a, ∃ n ∈ H, ∃ h ∈ J, g = n * t a * h) :
    HasFiniteDoubleCosetSupport Γ J' f ↔ {a | ∃ h ∈ J, f (t a * h) ≠ 0}.Finite := by
  constructor
  · intro F
    have : ∀ a, ∃ h ∈ J, (∃ h ∈ J, f (t a * h) ≠ 0) → f (t a * h) ≠ 0 := fun a => by
      by_cases h : ∃ h ∈ J, f (t a * h) ≠ 0
      · obtain ⟨x, hx, h⟩ := h
        exact ⟨x, hx, fun _ => h⟩
      · exact ⟨1, one_mem _, fun h' => (h h').elim⟩
    choose x hx hx' using this
    refine Set.Finite.of_injOn (f := fun a => (Quot.mk _ (t a * x a) : DoubleCosetQuotient₃ Γ J')) (fun a ha => ?_) (fun a _ b _ h => ?_) F.2.1
    · obtain ⟨u, hu, v, hv, h⟩ := exists_doubleCoset_out_eq_mul_mul Γ J' (t a * x a)
      simp only [Set.mem_setOf_eq]
      rw [h, F.1 _ u hu v hv]
      exact hx' a ha
    · obtain ⟨u, hu, v, hv, e⟩ := exists_doubleCoset_out_eq_mul_mul Γ J' (t a * x a)
      obtain ⟨u', hu', v', hv', e'⟩ := exists_doubleCoset_out_eq_mul_mul Γ J' (t b * x b)
      simp only at h
      rw [h, e'] at e
      refine ht a b (u'⁻¹ * u) (hΓ (mul_mem (inv_mem hu') hu)) (x a * v * v'⁻¹ * (x b)⁻¹)
        (mul_mem (mul_mem (mul_mem (hx a) (hJ hv)) (inv_mem (hJ hv'))) (inv_mem (hx b))) ?_
      calc t b = u'⁻¹ * (u' * (t b * x b) * v') * v'⁻¹ * (x b)⁻¹ := by group
        _ = _ := by rw [e]; group
  · intro hS
    set S := {a | ∃ h ∈ J, f (t a * h) ≠ 0}
    let p : G → Prop := fun g => ∃ a ∈ S, ∃ n ∈ H, ∃ h ∈ J, g = n * t a * h
    have hp : ∀ g, ∀ γ ∈ Γ, ∀ h ∈ J, p g → p (γ * g * h) := by
      rintro g γ hγ h hh ⟨a, ha, n, hn, h', hh', rfl⟩
      exact ⟨a, ha, γ * n, mul_mem (hΓ hγ) hn, h' * h, mul_mem hh' hh, by group⟩
    have he : HasFiniteDoubleCosetSupport Γ J (fun g => if p g then (1 : Om) else 0) := by
      refine ⟨fun g γ hγ h hh => if_congr ⟨fun q => ?_, hp g γ hγ h hh⟩ rfl rfl, ?_, fun g hg => ?_⟩
      · simpa [mul_assoc] using hp _ _ (inv_mem hγ) _ (inv_mem hh) q
      · refine (hS.biUnion fun a _ => Set.finite_range fun c : DoubleCosetQuotient₃ (Γ.subgroupOf H) (ConjSubgroupOf J H (t a)) =>
          (Quot.mk _ ((Quot.out c).1 * t a) : DoubleCosetQuotient₃ Γ J)).subset fun c hc => ?_
        obtain ⟨a, ha, n, hn, h, hh, e⟩ : p (Quot.out c) := by
          by_contra q
          exact hc (if_neg q)
        refine Set.mem_biUnion ha ⟨Quot.mk _ ⟨n, hn⟩, ?_⟩
        obtain ⟨u, hu, v, hv, e'⟩ := exists_doubleCoset_out_eq_mul_mul (Γ.subgroupOf H) (ConjSubgroupOf J H (t a)) ⟨n, hn⟩
        simp only
        rw [e', ← Quot.out_eq c, e]
        refine (Quot.sound ⟨u, hu, _, mul_mem (inv_mem hh) (mem_conjSubgroupOf_iff.1 hv), ?_⟩).symm
        simp [mul_assoc]
      · obtain ⟨a, ha, n, hn, h, hh, rfl⟩ : p g := by
          by_contra q
          exact hg (if_neg q)
        exact h2 a n hn h hh
    have he' := ((lv G Om Γ J J' hJ hi _).1 he).1
    have hfe : ∀ g, f g ≠ 0 → (if p g then (1 : Om) else 0) ≠ 0 := fun g hg => by
      obtain ⟨a, n, hn, h, hh, rfl⟩ := hs g hg
      have : f (t a * h) ≠ 0 := by rwa [← hf _ n hn 1 (one_mem _), mul_one, ← mul_assoc]
      rw [if_pos ⟨a, ⟨h, hh, this⟩, n, hn, h, hh, rfl⟩]
      exact one_ne_zero
    exact ⟨fun g γ hγ => hf g γ (hΓ hγ), he'.2.1.subset fun c hc => hfe _ hc, fun g hg => he'.2.2 g (hfe g hg)⟩

theorem ms_eq_finsum_ms_subgroupOf_mul_hk [CharZero Om] (m0 : M0) (ob : MassOrbitDecomposition) (lv : MassLevelChange) {ι : Type} (Γ H J' J : Subgroup G) (hΓ : Γ ≤ H) (hJ : J' ≤ J)
    (hi : J'.relIndex J ≠ 0) (t : ι → G) (ht : ∀ a b, ∀ n ∈ H, ∀ h ∈ J, t b = n * t a * h → a = b)
    (h1 : ∀ a, HasFiniteDoubleCosetSupport (Γ.subgroupOf H) (ConjSubgroupOf J H (t a)) (1 : H → Om))
    (f : G → Om) (hf : IsBiInvariant₂ H J' f) (hs : ∀ g, f g ≠ 0 → ∃ a, ∃ n ∈ H, ∃ h ∈ J, g = n * t a * h) (F : HasFiniteDoubleCosetSupport Γ J' f) :
    ms Γ J' f = ∑ᶠ a, ms (Γ.subgroupOf H) (ConjSubgroupOf J H (t a)) (1 : H → Om) * hk J' J f (t a) := by
  obtain ⟨F0, e0⟩ := (lv G Om Γ J J' hJ hi f).2 F
  have hl : ∀ n ∈ H, ∀ g, hk J' J f (n * g) = hk J' J f g := fun n hn g => by
    unfold hk
    refine finsum_congr fun c => finsum_congr fun _ => ?_
    rw [← hf (g * _) n hn 1 (one_mem _), mul_one, mul_assoc]
  have inj : Function.Injective fun a => (Quot.mk _ (t a) : DoubleCosetQuotient₃ H J) := fun a b h => by
    obtain ⟨u, hu, v, hv, e⟩ := exists_doubleCoset_out_eq_mul_mul H J (t a)
    obtain ⟨u', hu', v', hv', e'⟩ := exists_doubleCoset_out_eq_mul_mul H J (t b)
    simp only at h
    rw [h, e'] at e
    refine ht a b (u'⁻¹ * u) (mul_mem (inv_mem hu') hu) (v * v'⁻¹) (mul_mem hv (inv_mem hv')) ?_
    calc t b = u'⁻¹ * (u' * t b * v') * v'⁻¹ := by group
      _ = _ := by rw [e]; group
  rw [← e0, ob G Om Γ J H hΓ _ F0, ← finsum_mem_univ,
    finsum_mem_inter_support_eq' _ _ (Set.range fun a => (Quot.mk _ (t a) : DoubleCosetQuotient₃ H J)), finsum_mem_range inj]
  · refine finsum_congr fun a => ?_
    obtain ⟨u, hu, v, hv, e⟩ := exists_doubleCoset_out_eq_mul_mul H J (t a)
    have k := (m0 H Om _ _ 1 1 (h1 a)).2.2.2 1 ⟨u, hu⟩
    have e1 : MulAut.conj (⟨u, hu⟩ : H) • ConjSubgroupOf J H (t a) = ConjSubgroupOf J H (u * t a * v) := by
      ext n
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mem_conjSubgroupOf_iff, mem_conjSubgroupOf_iff,
        ← J.mul_mem_cancel_left (inv_mem hv), ← J.mul_mem_cancel_right hv]
      simp [mul_assoc]
    rw [map_one, one_smul, e1] at k
    rw [e, mul_comm, ← k.2]
    refine Eq.trans ?_ ((m0 H Om _ _ _ 1 k.1).2.2.1 _)
    congr 1
    funext n
    have := F0.1 (t a) 1 (one_mem _) v hv
    rw [one_mul] at this
    rw [hl _ n.2, mul_assoc, hl _ hu, this]
    simp
  · intro c hc
    refine iff_of_true trivial ?_
    by_contra q
    refine hc ?_
    have : hk J' J f (Quot.out c) = 0 := by
      unfold hk
      refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
      rw [finsum_eq_if, ite_eq_right_iff]
      intro hy
      by_contra q'
      obtain ⟨a, n, hn, h, hh, e⟩ := hs _ q'
      refine q ⟨a, ?_⟩
      rw [← Quot.out_eq c]
      exact Quot.sound ⟨n, hn, _, mul_mem hh (inv_mem hy), by rw [← mul_assoc, ← e]; simp⟩
    simp [ms, fun n : H => hl _ n.2, this]
end PadicSections.G.FunctionFieldLanglands.DoubleCosetMass
