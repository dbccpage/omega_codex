import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass
section
variable {G : Type} [Group G] {Om : Type} [Field Om]

theorem doubleCoset_mk_eq_iff (Γ J : Subgroup G) (g g' : G) :
    (Quot.mk _ g : DoubleCosetQuotient₃ Γ J) = Quot.mk _ g' ↔ ∃ γ ∈ Γ, ∃ h ∈ J, g' = γ * g * h := by
  refine Equivalence.quot_mk_eq_iff ⟨fun x => ⟨1, one_mem _, 1, one_mem _, by simp⟩, ?_, ?_⟩ g g'
  · rintro x y ⟨a, ha, b, hb, rfl⟩
    exact ⟨a⁻¹, inv_mem ha, b⁻¹, inv_mem hb, by group⟩
  · rintro x y z ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨c * a, mul_mem hc ha, b * d, mul_mem hb hd, by group⟩

theorem card_stabilizer_eq_of_doubleCoset_eq (Γ J : Subgroup G) {g g' : G} (e : (Quot.mk _ g : DoubleCosetQuotient₃ Γ J) = Quot.mk _ g') :
    Nat.card (DoubleCosetStabilizer Γ J g) = Nat.card (DoubleCosetStabilizer Γ J g') := by
  obtain ⟨a, ha, b, hb, rfl⟩ := (doubleCoset_mk_eq_iff Γ J g g').1 e
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj (⟨a, ha⟩ : Γ)).toEquiv fun s => ?_)
  have : (a * g * b)⁻¹ * ((MulAut.conj (⟨a, ha⟩ : Γ)).toEquiv s : Γ) * (a * g * b)
      = b⁻¹ * (g⁻¹ * s * g) * b := by
    simp [MulAut.conj_apply]; group
  rw [this, mul_mem_cancel_right hb, mul_mem_cancel_left (inv_mem hb)]

theorem finite_stabilizer_iff_card_ne_zero (Γ J : Subgroup G) (g : G) : Finite (DoubleCosetStabilizer Γ J g) ↔ Nat.card (DoubleCosetStabilizer Γ J g) ≠ 0 := by
  have : Nonempty (DoubleCosetStabilizer Γ J g) := ⟨⟨1, by simp⟩⟩
  rw [Nat.card_ne_zero]; tauto

omit [Field Om] in
theorem eq_of_doubleCoset_mk_eq_of_iv {Γ J : Subgroup G} {f : G → Om} (hf : IsBiInvariant₂ Γ J f) {g g' : G}
    (e : (Quot.mk _ g : DoubleCosetQuotient₃ Γ J) = Quot.mk _ g') : f g = f g' := by
  obtain ⟨a, ha, b, hb, rfl⟩ := (doubleCoset_mk_eq_iff Γ J g g').1 e
  exact (hf g a ha b hb).symm

theorem doubleCoset_mk_eq_of_le {Γ Δ : Subgroup G} (hle : Δ ≤ Γ) (J : Subgroup G) {g g' : G}
    (e : (Quot.mk _ g : DoubleCosetQuotient₃ Δ J) = Quot.mk _ g') : (Quot.mk _ g : DoubleCosetQuotient₃ Γ J) = Quot.mk _ g' := by
  obtain ⟨a, ha, b, hb, rfl⟩ := (doubleCoset_mk_eq_iff Δ J g g').1 e
  exact Quot.sound ⟨a, hle ha, b, hb, rfl⟩

theorem finite_stabilizer_of_le {Γ Δ : Subgroup G} (hle : Δ ≤ Γ) (J : Subgroup G) (g : G)
    (h : Finite (DoubleCosetStabilizer Γ J g)) : Finite (DoubleCosetStabilizer Δ J g) :=
  @Finite.of_injective _ (DoubleCosetStabilizer Γ J g) h (fun s : DoubleCosetStabilizer Δ J g => (⟨⟨s.1.1, hle s.1.2⟩, s.2⟩ : DoubleCosetStabilizer Γ J g)) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun s : DoubleCosetStabilizer Γ J g => s.1.1) e))

def CosetToDoubleCoset (Γ Δ J : Subgroup G) (g : G) (c : Γ ⧸ Δ.subgroupOf Γ) : DoubleCosetQuotient₃ Δ J :=
  Quot.mk _ (((Quotient.out c)⁻¹ : Γ) * g)

theorem cosetToDoubleCoset_mk (Γ Δ J : Subgroup G) (g : G) (a : Γ) :
    CosetToDoubleCoset Γ Δ J g (QuotientGroup.mk a) = Quot.mk _ ((a : G)⁻¹ * g) := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Δ.subgroupOf Γ) a
  unfold CosetToDoubleCoset
  rw [hh]
  exact Quot.sound ⟨h.1.1, h.2, 1, one_mem _, by simp [mul_assoc]⟩

theorem doubleCoset_out_eq_iff_mem_range {Γ Δ : Subgroup G} (hle : Δ ≤ Γ) (J : Subgroup G) (g : G) (d : DoubleCosetQuotient₃ Δ J) :
    (Quot.mk _ d.out : DoubleCosetQuotient₃ Γ J) = Quot.mk _ g ↔ ∃ c, CosetToDoubleCoset Γ Δ J g c = d := by
  constructor
  · intro e
    obtain ⟨a, ha, b, hb, rfl⟩ := (doubleCoset_mk_eq_iff Γ J _ _).1 e
    refine ⟨QuotientGroup.mk ⟨a, ha⟩, ?_⟩
    rw [cosetToDoubleCoset_mk]
    exact ((Quot.out_eq d).symm.trans (Quot.sound ⟨1, one_mem _, b, hb, by simp [mul_assoc]⟩)).symm
  · rintro ⟨c, rfl⟩
    exact (doubleCoset_mk_eq_of_le hle J (Quot.out_eq _)).trans
      (Quot.sound ⟨c.out.1, c.out.2, 1, one_mem _, by simp⟩)

theorem card_fiber_mul_card_stabilizer {Γ Δ : Subgroup G} (hle : Δ ≤ Γ) (J : Subgroup G) (g : G) (d : DoubleCosetQuotient₃ Δ J)
    (e : (Quot.mk _ d.out : DoubleCosetQuotient₃ Γ J) = Quot.mk _ g) :
    Nat.card {c // CosetToDoubleCoset Γ Δ J g c = d} * Nat.card (DoubleCosetStabilizer Δ J d.out) = Nat.card (DoubleCosetStabilizer Γ J d.out) := by
  obtain ⟨c, rfl⟩ := (doubleCoset_out_eq_iff_mem_range hle J g d).1 e
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  rw [card_stabilizer_eq_of_doubleCoset_eq Γ J e, cosetToDoubleCoset_mk, card_stabilizer_eq_of_doubleCoset_eq Δ J (Quot.out_eq _)]
  let S : Subgroup Γ := (J.comap (MulAut.conj g⁻¹).toMonoidHom).subgroupOf Γ
  have hS : ∀ s : Γ, s ∈ S ↔ g⁻¹ * s * g ∈ J := fun s => by
    simp [S, Subgroup.mem_subgroupOf]
  have h0 : Nat.card S = Nat.card (DoubleCosetStabilizer Γ J g) := Nat.card_congr (Equiv.subtypeEquivRight hS)
  have hsm : ∀ s : S, s • (QuotientGroup.mk a : Γ ⧸ Δ.subgroupOf Γ) = QuotientGroup.mk (s.1 * a) :=
    fun s => rfl
  rw [← h0, ← Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup S
    (QuotientGroup.mk a : Γ ⧸ Δ.subgroupOf Γ)), Nat.card_prod]
  congr 1
  · refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective c
    rw [cosetToDoubleCoset_mk, doubleCoset_mk_eq_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨x, hx, y, hy, h⟩
      refine ⟨⟨b * (⟨x, hle hx⟩ : Γ)⁻¹ * a⁻¹, (hS _).2 ?_⟩, ?_⟩
      · have : g⁻¹ * ((b * (⟨x, hle hx⟩ : Γ)⁻¹ * a⁻¹ : Γ) : G) * g
            = g⁻¹ * b * x⁻¹ * ((a : G)⁻¹ * g) := by simp [mul_assoc]
        rw [this, h]
        simpa [mul_assoc] using hy
      · rw [hsm, QuotientGroup.eq]
        simpa [Subgroup.mem_subgroupOf] using hx
    · rintro ⟨s, hs⟩
      rw [hsm, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hs
      exact ⟨_, hs, _, (hS _).1 s.2, by simp [mul_assoc]⟩
  · have hst : ∀ s : S, s ∈ MulAction.stabilizer S (QuotientGroup.mk a : Γ ⧸ Δ.subgroupOf Γ) ↔
        (a : G)⁻¹ * s.1.1 * a ∈ Δ := fun s => by
      rw [MulAction.mem_stabilizer_iff, hsm, eq_comm, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      simp [mul_assoc]
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun s => ⟨⟨_, (hst s.1).1 s.2⟩, ?_⟩) ⟨?_, ?_⟩)
    · simpa [mul_assoc] using (hS _).1 s.1.2
    · intro s t h
      have h' : (a : G)⁻¹ * s.1.1.1 * a = (a : G)⁻¹ * t.1.1.1 * a :=
        congrArg (fun s : DoubleCosetStabilizer Δ J ((a : G)⁻¹ * g) => s.1.1) h
      exact Subtype.ext (Subtype.ext (Subtype.ext (by simpa using h')))
    · rintro ⟨⟨x, hx⟩, h⟩
      refine ⟨⟨⟨a * ⟨x, hle hx⟩ * a⁻¹, (hS _).2 ?_⟩, (hst _).2 ?_⟩, ?_⟩
      · simpa [mul_assoc] using h
      · simpa [mul_assoc] using hx
      · exact Subtype.ext (Subtype.ext (by simp [mul_assoc]))

theorem finite_fiber_cosetToDoubleCoset {Γ Δ : Subgroup G} (hle : Δ ≤ Γ) (J : Subgroup G) (g : G) (d : DoubleCosetQuotient₃ Δ J)
    (h : Finite (DoubleCosetStabilizer Γ J d.out)) : {c | CosetToDoubleCoset Γ Δ J g c = d}.Finite := by
  by_cases e : (Quot.mk _ d.out : DoubleCosetQuotient₃ Γ J) = Quot.mk _ g
  · have := (finite_stabilizer_iff_card_ne_zero _ _ _).1 h
    rw [← card_fiber_mul_card_stabilizer hle J g d e] at this
    exact Nat.finite_of_card_ne_zero (left_ne_zero_of_mul this)
  · rw [doubleCoset_out_eq_iff_mem_range hle] at e
    exact Set.finite_empty.subset fun c hc => e ⟨c, hc⟩

theorem finsum_comp_eq_sum_card_fiber_mul {Q D : Type} (p : Q → D) (F : D → Om) (A : Finset D) (hA : ∀ d, F d ≠ 0 → d ∈ A)
    (hp : ∀ d, F d ≠ 0 → {c | p c = d}.Finite) :
    ∑ᶠ c, F (p c) = ∑ d ∈ A, Nat.card {c // p c = d} * F d := by
  have h1 : ∀ c, F (p c) = ∑ d ∈ A, if p c = d then F d else 0 := fun c => by
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra h'; exact h (hA _ h')
  rw [finsum_congr h1, finsum_sum_comm]
  · refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : F d = 0
    · simp [h]
    · rw [finsum_eq_sum_of_support_subset (s := (hp d h).toFinset)]
      · rw [Finset.sum_congr rfl (g := fun _ => F d) (fun c hc => if_pos (by simpa using hc)),
          Finset.sum_const, nsmul_eq_mul, ← Nat.card_eq_card_finite_toFinset]
        rfl
      · intro c hc
        by_contra h'
        exact hc (if_neg (by simpa using h'))
  · intro d _
    by_cases h : F d = 0
    · exact Set.finite_empty.subset fun c hc => hc (by simp [h])
    · refine (hp d h).subset fun c hc => ?_
      by_contra h'
      exact hc (if_neg h')

theorem eq_sum_ite_doubleCoset_card_st_mul_div [CharZero Om] {Γ Δ J : Subgroup G} (hle : Δ ≤ Γ) {f : G → Om} (hf : IsBiInvariant₂ Δ J f)
    (hs : ∀ g, f g ≠ 0 → Finite (DoubleCosetStabilizer Γ J g)) (A : Finset (DoubleCosetQuotient₃ Δ J)) (hA : ∀ d : DoubleCosetQuotient₃ Δ J, f d.out ≠ 0 → d ∈ A)
    (g : G) : po Γ Δ f g = ∑ d ∈ A, if (Quot.mk _ d.out : DoubleCosetQuotient₃ Γ J) = Quot.mk _ g then
      (Nat.card (DoubleCosetStabilizer Γ J d.out) : Om) * (f d.out / Nat.card (DoubleCosetStabilizer Δ J d.out)) else 0 := by
  have : po Γ Δ f g = ∑ᶠ c, f (CosetToDoubleCoset Γ Δ J g c).out :=
    finsum_congr fun c => eq_of_doubleCoset_mk_eq_of_iv hf (Quot.out_eq (CosetToDoubleCoset Γ Δ J g c)).symm
  rw [this, finsum_comp_eq_sum_card_fiber_mul (CosetToDoubleCoset Γ Δ J g) (fun d => f d.out) A hA
    fun d h => finite_fiber_cosetToDoubleCoset hle J g d (hs _ h)]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : f d.out = 0
  · simp [h]
  split_ifs with e
  · have h1 : (Nat.card (DoubleCosetStabilizer Δ J d.out) : Om) ≠ 0 :=
      Nat.cast_ne_zero.2 ((finite_stabilizer_iff_card_ne_zero _ _ _).1 (finite_stabilizer_of_le hle J _ (hs _ h)))
    rw [← card_fiber_mul_card_stabilizer hle J g d e, Nat.cast_mul]
    field_simp
  · rw [doubleCoset_out_eq_iff_mem_range hle] at e
    have : IsEmpty {c // CosetToDoubleCoset Γ Δ J g c = d} := ⟨fun c => e ⟨c.1, c.2⟩⟩
    simp

theorem finite_support_iff_of_le {Γ Δ J : Subgroup G} (hle : Δ ≤ Γ) {f : G → Om} (hf : IsBiInvariant₂ Δ J f)
    (hs : ∀ g, f g ≠ 0 → Finite (DoubleCosetStabilizer Γ J g)) :
    HasFiniteDoubleCosetSupport Δ J f ↔ {c : DoubleCosetQuotient₃ Γ J | ∃ γ ∈ Γ, f (γ * Quot.out c) ≠ 0}.Finite ∧
      ∀ g, {c : Γ ⧸ Δ.subgroupOf Γ | f (((Quotient.out c)⁻¹ : Γ) * g) ≠ 0}.Finite := by
  constructor
  · rintro ⟨-, h, -⟩
    refine ⟨(h.image fun d => (Quot.mk _ d.out : DoubleCosetQuotient₃ Γ J)).subset ?_, fun g =>
      (h.biUnion fun d hd => finite_fiber_cosetToDoubleCoset hle J g d (hs _ hd)).subset fun c hc => ?_⟩
    · rintro c ⟨a, ha, hc⟩
      refine ⟨Quot.mk _ (a * c.out), fun h0 => hc ((eq_of_doubleCoset_mk_eq_of_iv hf (Quot.out_eq _)).symm.trans h0), ?_⟩
      exact (doubleCoset_mk_eq_of_le hle J (Quot.out_eq _)).trans
        ((Quot.sound ⟨a, ha, 1, one_mem _, by simp⟩).symm.trans (Quot.out_eq c))
    · exact Set.mem_biUnion (x := CosetToDoubleCoset Γ Δ J g c)
        (fun h0 => hc ((eq_of_doubleCoset_mk_eq_of_iv hf (Quot.out_eq (CosetToDoubleCoset Γ Δ J g c))).symm.trans h0)) rfl
  · rintro ⟨h1, h2⟩
    refine ⟨hf, (h1.biUnion fun c _ => (h2 c.out).image (CosetToDoubleCoset Γ Δ J c.out)).subset fun d hd => ?_,
      fun g hg => finite_stabilizer_of_le hle J g (hs g hg)⟩
    obtain ⟨c, hc⟩ := (doubleCoset_out_eq_iff_mem_range hle J _ d).1 (Quot.out_eq (Quot.mk _ d.out : DoubleCosetQuotient₃ Γ J)).symm
    have : f (((Quotient.out c)⁻¹ : Γ) * (Quot.mk _ d.out : DoubleCosetQuotient₃ Γ J).out) ≠ 0 := fun h0 =>
      hd ((eq_of_doubleCoset_mk_eq_of_iv hf (hc.trans (Quot.out_eq d).symm)).symm.trans h0)
    exact Set.mem_biUnion (x := Quot.mk _ d.out) ⟨_, (c.out⁻¹).2, this⟩ ⟨c, this, hc⟩

theorem mass_poincare_series_eq [CharZero Om] {Γ Δ J : Subgroup G} (hle : Δ ≤ Γ) {f : G → Om}
    (hs : ∀ g, f g ≠ 0 → Finite (DoubleCosetStabilizer Γ J g)) (hf : HasFiniteDoubleCosetSupport Δ J f) :
    HasFiniteDoubleCosetSupport Γ J (po Γ Δ f) ∧ ms Γ J (po Γ Δ f) = ms Δ J f := by
  obtain ⟨hf, h, -⟩ := hf
  have hp := eq_sum_ite_doubleCoset_card_st_mul_div hle hf hs h.toFinset (fun d hd => by simpa using hd)
  have hex : ∀ g, po Γ Δ f g ≠ 0 → ∃ d : DoubleCosetQuotient₃ Δ J, f d.out ≠ 0 ∧
      (Quot.mk _ d.out : DoubleCosetQuotient₃ Γ J) = Quot.mk _ g := fun g hg => by
    rw [hp] at hg
    obtain ⟨d, hd, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    exact ⟨d, by simpa using hd, by by_contra e; exact h' (if_neg e)⟩
  refine ⟨⟨fun g a ha b hb => ?_, (h.image fun d => (Quot.mk _ d.out : DoubleCosetQuotient₃ Γ J)).subset fun c hc => ?_,
    fun g hg => ?_⟩, ?_⟩
  · rw [hp, hp, (doubleCoset_mk_eq_iff Γ J g _).2 ⟨a, ha, b, hb, rfl⟩]
  · obtain ⟨d, hd, e⟩ := hex _ hc
    exact ⟨d, hd, e.trans (Quot.out_eq c)⟩
  · obtain ⟨d, hd, e⟩ := hex _ hg
    rw [finite_stabilizer_iff_card_ne_zero, ← card_stabilizer_eq_of_doubleCoset_eq Γ J e, ← finite_stabilizer_iff_card_ne_zero]
    exact hs _ hd
  · have h1 : ∀ c : DoubleCosetQuotient₃ Γ J, po Γ Δ f c.out / (Nat.card (DoubleCosetStabilizer Γ J c.out) : Om) = ∑ d ∈ h.toFinset,
        if (Quot.mk _ d.out : DoubleCosetQuotient₃ Γ J) = c then f d.out / (Nat.card (DoubleCosetStabilizer Δ J d.out) : Om) else 0 := by
      intro c
      rw [hp, Finset.sum_div, Quot.out_eq]
      refine Finset.sum_congr rfl fun d hd => ?_
      split_ifs with e
      · have h2 : (Nat.card (DoubleCosetStabilizer Γ J d.out) : Om) ≠ 0 :=
          Nat.cast_ne_zero.2 ((finite_stabilizer_iff_card_ne_zero _ _ _).1 (hs _ (by simpa using hd)))
        rw [← card_stabilizer_eq_of_doubleCoset_eq Γ J (e.trans (Quot.out_eq c).symm), mul_div_cancel_left₀ _ h2]
      · simp
    unfold ms
    rw [finsum_congr h1, finsum_sum_comm, finsum_eq_sum_of_support_subset (s := h.toFinset)]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [finsum_eq_single _ (Quot.mk _ d.out) fun c hc => if_neg hc.symm, if_pos rfl]
    · intro d hd
      have : f d.out ≠ 0 := fun h0 => hd (by simp [h0])
      simpa using this
    · intro d _
      refine (Set.finite_singleton (Quot.mk _ d.out)).subset fun c hc => ?_
      by_contra h'
      exact hc (if_neg fun e => h' e.symm)

theorem exists_finiteSupport_poincare_eq [CharZero Om] {Γ Δ J : Subgroup G} (hle : Δ ≤ Γ) {f : G → Om}
    (hf : HasFiniteDoubleCosetSupport Γ J f) : ∃ f₀, HasFiniteDoubleCosetSupport Δ J f₀ ∧ po Γ Δ f₀ = f ∧ ∀ g, f₀ g ≠ 0 → f g ≠ 0 := by
  obtain ⟨hf, h, hs⟩ := hf
  let σ : DoubleCosetQuotient₃ Γ J → DoubleCosetQuotient₃ Δ J := fun c => Quot.mk _ c.out
  have hσ : ∀ c, (Quot.mk _ (σ c).out : DoubleCosetQuotient₃ Γ J) = c := fun c =>
    (doubleCoset_mk_eq_of_le hle J (Quot.out_eq _)).trans (Quot.out_eq c)
  obtain ⟨f₀, h0⟩ : ∃ f₀ : G → Om, ∀ x, f₀ x = if σ (Quot.mk _ x) = Quot.mk _ x then
    f x * Nat.card (DoubleCosetStabilizer Δ J x) / Nat.card (DoubleCosetStabilizer Γ J x) else 0 := ⟨_, fun _ => rfl⟩
  have h1 : ∀ g, f₀ g ≠ 0 → f g ≠ 0 := fun g hg e => hg (by simp [h0, e])
  have h2 : IsBiInvariant₂ Δ J f₀ := fun g a ha b hb => by
    have e := (doubleCoset_mk_eq_iff Δ J g _).2 ⟨a, ha, b, hb, rfl⟩
    have e' := doubleCoset_mk_eq_of_le hle J e
    rw [h0, h0, ← e, ← e', card_stabilizer_eq_of_doubleCoset_eq Δ J e, card_stabilizer_eq_of_doubleCoset_eq Γ J e', eq_of_doubleCoset_mk_eq_of_iv hf e']
  have h3 : {d : DoubleCosetQuotient₃ Δ J | f₀ d.out ≠ 0}.Finite := by
    refine (h.image σ).subset fun d hd => ⟨Quot.mk _ d.out,
      fun e => h1 _ hd ((eq_of_doubleCoset_mk_eq_of_iv hf (Quot.out_eq _)).symm.trans e), ?_⟩
    by_contra e
    exact hd (by rw [h0, Quot.out_eq d, if_neg e])
  refine ⟨f₀, ⟨h2, h3, fun g hg => finite_stabilizer_of_le hle J g (hs g (h1 g hg))⟩, funext fun g => ?_, h1⟩
  rw [eq_sum_ite_doubleCoset_card_st_mul_div hle h2 (fun g hg => hs g (h1 g hg)) (insert (σ (Quot.mk _ g)) h3.toFinset)
    (fun d hd => Finset.mem_insert_of_mem (by simpa using hd)),
    Finset.sum_eq_single_of_mem (σ (Quot.mk _ g)) (Finset.mem_insert_self _ _)]
  · rw [if_pos (hσ _), h0, hσ, Quot.out_eq, if_pos rfl, ← eq_of_doubleCoset_mk_eq_of_iv hf (hσ (Quot.mk _ g))]
    by_cases e : f (σ (Quot.mk _ g)).out = 0
    · simp [e]
    · have a1 : (Nat.card (DoubleCosetStabilizer Γ J (σ (Quot.mk _ g)).out) : Om) ≠ 0 :=
        Nat.cast_ne_zero.2 ((finite_stabilizer_iff_card_ne_zero _ _ _).1 (hs _ e))
      have a2 : (Nat.card (DoubleCosetStabilizer Δ J (σ (Quot.mk _ g)).out) : Om) ≠ 0 :=
        Nat.cast_ne_zero.2 ((finite_stabilizer_iff_card_ne_zero _ _ _).1 (finite_stabilizer_of_le hle J _ (hs _ e)))
      field_simp
  · intro d _ hd
    split_ifs with e
    · rw [h0, e, Quot.out_eq, if_neg hd.symm]; simp
    · rfl
end

theorem mass_unfolding_holds : DoubleCosetMass.MassUnfolding := fun _ _ _ _ _ _ _ _ hle _ hf hs =>
  ⟨finite_support_iff_of_le hle hf hs, mass_poincare_series_eq hle hs, exists_finiteSupport_poincare_eq hle⟩
end PadicSections.G.FunctionFieldLanglands.B2
