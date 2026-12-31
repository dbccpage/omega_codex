import Gln.AnabelianGeometry.SectionConjecture.Places.OrderFunction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Classical
open Filter Module

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem deg_eq (D : Place k F →₀ ℤ) : D.sum (fun _ n => n) = Finsupp.degree D := rfl

theorem isIntegral_iff_places (t y : F) : IsIntegral (Algebra.adjoin k {t}) y ↔ ∀ w : Place k F, t ∈ w.1 → y ∈ w.1 := by
  have h := iInf_valuationSubring_superset (s := ((Algebra.adjoin k {t}).toSubring : Set F))
  rw [Subring.closure_eq] at h
  have h2 : IsIntegral (Algebra.adjoin k {t}) y ↔ y ∈ (integralClosure (Algebra.adjoin k {t}).toSubring F).toSubring := Iff.rfl
  rw [h2, ← h, Subring.mem_iInf]
  constructor
  · intro H w ht
    refine H ⟨w.1, fun x hx => ?_⟩
    replace hx : x ∈ Algebra.adjoin k {t} := hx
    show x ∈ w.1
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hx ▸ ht
    | algebraMap a => exact w.2.mem a
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · rintro H ⟨V, hV⟩
    show y ∈ V
    rcases eq_or_ne V ⊤ with rfl | h
    · trivial
    · exact H ⟨V, h, fun a => hV (Subalgebra.algebraMap_mem _ a)⟩ (hV (Algebra.self_mem_adjoin_singleton k t))

theorem mem_V (hF : RiemannRochForCurve k F) {t : F} (ht : t ≠ 0) (m : ℕ) (y : F) :
    y ∈ V k t m ↔ y = 0 ∨ ∀ w : Place k F, m * min 0 (ord w.1 t) ≤ ord w.1 y := by
  refine mem_span_ord hF _ (fun f hf => ?_) y
  show _ ∧ _ ↔ _
  rw [isIntegral_iff_places, isIntegral_iff_places, ← forall_and]
  refine forall_congr' fun w => ?_
  simp only [mem_iff_ord (hF.isDiscreteValuationRingPlace w), ord_inv, ord_div hf (pow_ne_zero m ht), ord_pow]
  rcases lt_trichotomy (ord w.1 t) 0 with h | h | h
  · rw [min_eq_right h.le]; omega
  · simp [h]
  · rw [min_eq_left h.le]; omega

theorem dimV (hF : RiemannRochForCurve k F) {t : F} {g : ℕ} (ht : Transcendental k t) (hg : genus k F = g) :
    (∀ m, FiniteDimensional k (V k t m)) ∧ (∀ᶠ m in atTop, finrank k (V k t m) + g = m * finrank k⟮t⟯ F + 1) := by
  obtain ⟨hfin, D, hD, hd⟩ := hF.poles t ht
  obtain ⟨g', hg', H⟩ := hF.riemannRoch
  obtain rfl : g' = g := by exact_mod_cast hg'.symm.trans hg
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have e (m : ℕ) : V k t m = LSpace (m • D) := by
    ext y
    rw [mem_V hF ht0, mem_LSpace hF]
    refine or_congr_right (forall_congr' fun w => ?_)
    have : min 0 (ord w.1 t) = -D w := by rw [hD]; omega
    simp [this]
  refine ⟨fun m => e m ▸ (H _).1, eventually_atTop.2 ⟨2 * g', fun m hm => ?_⟩⟩
  have hN : 0 < finrank k⟮t⟯ F := finrank_pos
  have := (H (m • D)).2
  rw [deg_eq] at this hd
  rw [map_nsmul, hd, nsmul_eq_mul, ← e] at this
  have h1 : m ≤ m * finrank k⟮t⟯ F := Nat.le_mul_of_pos_right _ hN
  have := this (by zify at h1 hm; omega)
  zify; omega

theorem exists_section [Infinite k] (hF : RiemannRochForCurve k F) : ∃ N : ℤ, ∀ D : Place k F →₀ ℤ, N ≤ Finsupp.degree D →
    ∀ S : Set (Place k F), S.Finite → S.Nonempty → ∃ f : F, f ≠ 0 ∧ (∀ w, -D w ≤ ord w.1 f) ∧ ∀ w ∈ S, ord w.1 f = -D w := by
  obtain ⟨g, -, H⟩ := hF.riemannRoch
  refine ⟨2 * g, fun D hD S hS hne => ?_⟩
  have := hS.to_subtype
  obtain ⟨⟨f, hf⟩, h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun w : S => (LSpace (D - Finsupp.single w.1 1)).comap (LSpace D).subtype) fun w hw => by
      rw [Submodule.comap_subtype_eq_top] at hw
      have := (H (D - Finsupp.single w.1 1)).1
      have h1 := Submodule.finrank_mono hw
      have h2 := (H (D - Finsupp.single w.1 1)).2
      have h3 := (H D).2
      rw [deg_eq] at h2 h3
      rw [map_sub, Finsupp.degree_single] at h2
      omega
  simp only [Submodule.mem_comap, Submodule.subtype_apply, mem_LSpace hF, not_or, not_forall, not_le] at h
  have h0 : f ≠ 0 := (h ⟨_, hne.some_mem⟩).1
  have hf := ((mem_LSpace hF D f).1 hf).resolve_left h0
  refine ⟨f, h0, hf, fun w hw => ?_⟩
  obtain ⟨v, hv⟩ := (h ⟨w, hw⟩).2
  have := hf v
  rcases eq_or_ne w v with rfl | hvw
  · simp at hv; omega
  · simp [Finsupp.single_eq_of_ne hvw.symm] at hv; omega

theorem exists_pole (hF : RiemannRochForCurve k F) {t : F} (ht : Transcendental k t) : ∃ w : Place k F, ord w.1 t < 0 := by
  obtain ⟨hfin, D, hD, hd⟩ := hF.poles t ht
  by_contra h
  push Not at h
  have : D = 0 := by ext w; have := h w; rw [hD]; simp; omega
  have hN : 0 < finrank k⟮t⟯ F := finrank_pos
  simp [this] at hd
  omega

theorem infinite_place [Infinite k] (hc : IsCurve k F) (hF : RiemannRochForCurve k F) : Infinite (Place k F) := by
  obtain ⟨t, ht, -⟩ := hc.finite
  have h (a : k) : ∃ w : Place k F, t - algebraMap k F a ∈ w.1.nonunits := by
    obtain ⟨w, hw⟩ := exists_pole hF (t := (t - algebraMap k F a)⁻¹) fun h => ht (by
      obtain ⟨b, hb⟩ := hc.const _ h
      have : t = algebraMap k F (b⁻¹ + a) := by simp [hb]
      exact this ▸ isAlgebraic_algebraMap _)
    exact ⟨w, (mem_nonunits_iff_ord (hF.isDiscreteValuationRingPlace w)).2 (.inr (by simpa using hw))⟩
  choose p hp using h
  exact .of_injective p fun a b e => value_unique (p a) (hp a) (e ▸ hp b)

theorem onePole [Infinite k] (hF : RiemannRochForCurve k F) (w : Place k F) :
    ∀ᶠ n : ℕ in atTop, ∃ f : F, ord w.1 f = -n ∧ ∀ v : Place k F, v ≠ w → f ∈ v.1 := by
  obtain ⟨N, H⟩ := exists_section hF
  refine eventually_atTop.2 ⟨N.toNat, fun n hn => ?_⟩
  obtain ⟨f, -, h1, h2⟩ := H (Finsupp.single w n) (by rw [Finsupp.degree_single]; omega) {w} (by simp) (by simp)
  refine ⟨f, by simpa using h2 w rfl, fun v hv => (mem_iff_ord (hF.isDiscreteValuationRingPlace v)).2 ?_⟩
  simpa [Finsupp.single_eq_of_ne hv] using h1 v

end SectionsAndComplements.FunctionField₂
