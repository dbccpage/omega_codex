import Gln.AnabelianGeometry.ReciprocityLaw.LObject.CuspCharacter
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.BranchCycle
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroupComparison

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
open Multiplicative Layers.Cusps
open scoped Pointwise

namespace BranchCycle
variable {K Q : Type} [Field K] [Group Q] {X : Extension K} {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_integer_exponents {φ : X.Δ →* Q} (hφ : IsLocallyConstant φ) {e : X.E} {x z w : X.Δ}
    {u : ℤ_[ℓ]} (hx : x.1 ∈ (Subgroup.zpowers z.1).topologicalClosure)
    (he : Cusp.IsPower (e * z * e⁻¹) w.1 u) (m : ℕ) :
    ∃ a b : ℤ, φ x = φ z ^ a ∧ φ (MulAut.conjNormal e x) = (φ w ^ b) ^ a ∧ u.toZModPow m = b := by
  have hconj : Continuous fun y : X.Δ => MulAut.conjNormal e y :=
    ((IsTopologicalGroup.continuous_conj e).comp continuous_subtype_val).subtype_mk _
  obtain ⟨U, hU, fiber⟩ := (hφ.prodMk (hφ.comp_continuous hconj)).isOpen_fiber
    (φ x, φ (MulAut.conjNormal e x))
  obtain ⟨_, ha, a, rfl⟩ := mem_closure_iff.1 hx U hU ((Set.ext_iff.1 fiber x).2 rfl)
  obtain ⟨ha, ha'⟩ := Prod.mk.inj ((Set.ext_iff.1 fiber (z ^ a)).1 ha)
  obtain ⟨U, hU, fiber⟩ := hφ.isOpen_fiber (φ (MulAut.conjNormal e z))
  obtain ⟨_, ⟨hb, hu⟩, b, rfl⟩ := mem_closure_iff_nhds.1 he _
    (prod_mem_nhds (hU.mem_nhds ((Set.ext_iff.1 fiber (MulAut.conjNormal e z)).2 rfl))
      (Metric.closedBall_mem_nhds u (zpow_pos (Nat.cast_pos.2 (NeZero.pos ℓ)) (-m))))
  have hb : φ (w ^ b) = _ := (Set.ext_iff.1 fiber (w ^ b)).1 hb
  refine ⟨a, b, by rw [← ha, map_zpow], by simp [← ha', ← hb], ?_⟩
  rwa [mem_closedBall_iff_norm', PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.sub_mem_ker_iff, map_intCast] at hu

theorem apply_mul_apply_eq_one (p : Presentation X) {A : Type} [CommGroup A] (χ : X.Δ →* A)
    {i j : Fin p.n} (h : ∀ l, l ≠ i ∧ l ≠ j → χ (p.c l) = 1) : χ (p.c i) * χ (p.c j) = 1 := by
  have relation : ∏ l, χ (p.c l) = 1 := by
    simpa [surfaceWord, map_list_prod, List.prod_ofFn] using congrArg χ p.isPresentation.1
  obtain rfl | hij := eq_or_ne i j
  · rw [← Fintype.prod_eq_single i fun l hl => h l ⟨hl, hl⟩, relation, one_mul]
  · rwa [Fintype.prod_eq_mul i j hij h] at relation

variable [NumberField K] (M : X.Model K) {V : ValuationSubring M.C.Ω}
  {s : M.C.Ω ≃ₐ[M.C.F] M.C.Ω}

variable (ℓ) in
theorem exists_cuspCharacter (hV : V ∈ M.C.places)
    (cusp : V.comap (algebraMap M.C.F M.C.Ω) ∈ M.C.cusps)
    (hs : ∀ d : M.C.geometric, d.1 • s • V ≠ V) (m : ℕ) :
    ∃ χ : X.Δ →* Multiplicative (ZMod (ℓ ^ m)), IsLocallyConstant χ ∧
      (∀ y : X.Δ, y.1 ∈ X.cuspidal → χ y ≠ 1 → ∃ x : X.Δ, x.1 ∈ M.f '' M.C.inertia V ∧
        (IsConj x y ∨ IsConj (MulAut.conjNormal (M.f s) x) y)) ∧
      ∃ x : X.Δ, x.1 ∈ M.f '' M.C.inertia V ∧ χ x = ofAdd 1 ∧ χ (MulAut.conjNormal (M.f s) x) =
        ofAdd (-(cyclotomicCharacter M.C.Ω ℓ s.toRingEquiv).val.toZModPow m) := by
  obtain ⟨χ, hχ, ramified, t, ht, h₁, h₂⟩ := exists_character ℓ M.C hV hs m
  obtain ⟨h, hh⟩ : ∃ h : M.C.geometric →* X.Δ, ∀ t, (h t).1 = M.f t :=
    ⟨(M.f.comp M.C.geometric.subtype).codRestrict _ fun t => M.map.le ⟨t, t.2, rfl⟩, fun _ => rfl⟩
  have onto : Function.Surjective h := fun x =>
    have ⟨t, ht, e⟩ := M.map.ge x.2
    ⟨⟨t, ht⟩, Subtype.ext ((hh _).trans e)⟩
  have continuous : Continuous h :=
    continuous_induced_rng.2 ((M.continuous.comp continuous_subtype_val).congr fun t => (hh t).symm)
  have kernel : M.C.kernel ≤ χ.ker.map M.C.geometric.subtype := by
    refine Layers.Library.kernel_le M.C
      (M.C.isClosed_geometric.isClosedMap_subtype_val _ (hχ.isClosed_fiber 1))
      fun W hW point t ht => ⟨⟨t, M.C.inertia_subset_geometric hW ht⟩, by_contra fun e => ?_, rfl⟩
    obtain ⟨d, rfl | rfl⟩ := ramified W hW _ ht e <;> simp only [M.C.comap_smul, cusp, not_true] at point
  obtain ⟨χ, rfl⟩ : ∃ χ' : X.Δ →* _, χ'.comp h = χ :=
    ⟨h.liftOfSurjective onto ⟨χ, fun t ht => (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1
      (kernel (M.ker.le ⟨(hh t).symm.trans (congrArg Subtype.val ht), t.2⟩))⟩,
      MonoidHom.liftOfRightInverse_comp ..⟩
  have : CompactSpace M.C.geometric := isCompact_iff_compactSpace.1 M.C.isClosed_geometric.isCompact
  refine ⟨χ, fun S => (continuous.isClosedMap.isQuotientMap continuous onto).isOpen_preimage.1 (hχ S),
    ?_, h t, ⟨t, ht, (hh t).symm⟩, h₁, .trans (congrArg χ (Subtype.ext (by simp [hh]))) h₂⟩
  rintro y ⟨I, hI, hy⟩ hχy
  obtain ⟨W, hW, -, hI⟩ := M.cuspGroups.subset hI
  obtain ⟨t, ht, hy⟩ := hI.subset hy
  lift t to M.C.geometric using M.C.inertia_subset_geometric hW ht
  obtain rfl : h t = y := Subtype.ext ((hh t).trans hy)
  obtain ⟨d, rfl | rfl⟩ := ramified W hW t ht hχy
  all_goals
    simp only [M.C.mem_inertia_smul] at ht
    refine ⟨h ⟨_, M.C.inertia_subset_geometric hV ht⟩, ⟨_, ht, (hh ⟨_, _⟩).symm⟩, ?_⟩
  · exact .inl (isConj_iff.2 ⟨h d, Subtype.ext (by simp [hh, mul_assoc])⟩)
  · exact .inr (isConj_iff.2 ⟨h d, Subtype.ext (by simp [hh, mul_assoc])⟩)

theorem exponent_of_moves (p : Presentation X) {i j : Fin p.n} {d : X.Δ} {u : ℤ_[ℓ]}
    (hV : V ∈ M.C.places) (cusp : V.comap (algebraMap M.C.F M.C.Ω) ∈ M.C.cusps)
    (hi : M.f '' M.C.inertia V ⊆ (Subgroup.zpowers (p.c i).1).topologicalClosure)
    (hs : ∀ d : M.C.geometric, d.1 • s • V ≠ V)
    (hu : Cusp.IsPower (M.f s * p.c i * (M.f s)⁻¹) (d * p.c j * d⁻¹).1 u) :
    u = cyclotomicCharacter M.C.Ω ℓ s.toRingEquiv := by
  refine PadicInt.ext_of_toZModPow.1 fun m => ?_
  obtain ⟨χ, hχ, ramified, x, hx, h₁, h₂⟩ := exists_cuspCharacter ℓ M hV cusp hs m
  have opposite : χ (p.c i) * χ (p.c j) = 1 := apply_mul_apply_eq_one p χ fun l hl => by
    by_contra h
    obtain ⟨y, hy, conj | conj⟩ := ramified (p.c l)
      ⟨_, p.cuspGroups.superset ⟨l, 1, by simp⟩, mem_closure_zpowers _⟩ h
    · obtain ⟨φ, hφ, survives, kills⟩ := exists_hom_separating p.isPresentation p.hyperbolic l i
      obtain ⟨a, -, ha, -⟩ := exists_integer_exponents hφ (hi hy) hu m
      exact survives (isConj_one_right.1
        (by simpa only [ha, kills hl.1.symm, one_zpow] using φ.map_isConj conj))
    · obtain ⟨φ, hφ, survives, kills⟩ := exists_hom_separating p.isPresentation p.hyperbolic l j
      obtain ⟨a, b, -, hb, -⟩ := exists_integer_exponents hφ (hi hy) hu m
      exact survives (Eq.symm (by simpa [hb, kills hl.2.symm] using φ.map_isConj conj))
  obtain ⟨a, b, ha, hb, hub⟩ := exists_integer_exponents hχ (hi hx) hu m
  rw [h₂, map_mul, map_mul, map_inv, mul_inv_cancel_comm, eq_inv_of_mul_eq_one_right opposite,
    zpow_comm, inv_zpow, ← ha, h₁] at hb
  simpa [hub] using congrArg toAdd hb.symm

end BranchCycle

open BranchCycle in
theorem cuspCyclotomic : CuspCyclotomic := by
  intro K _ _ X _ M p ℓ _ ε hn hε σ
  have i : Fin p.n := ⟨0, hn.bot_lt⟩
  obtain ⟨V, hV, cusp, hi⟩ := M.cuspGroups.subset (p.cuspGroups.superset ⟨i, 1, rfl⟩)
  rw [one_mul, inv_one, mul_one] at hi
  obtain ⟨s, rfl, hs⟩ : ∃ s, X.proj (M.f s) = σ ∧
      (s • V = V ∨ ∀ d : M.C.geometric, d.1 • s • V ≠ V) := by
    obtain ⟨s, hs⟩ := M.C.exists_lift ⟨M.θ, M.θ_algebraMap⟩ σ
    have hs : X.proj (M.f s) = σ :=
      AlgEquiv.ext fun y => M.θ.injective ((M.proj_apply s y).trans (hs y).symm)
    by_cases! h : ∀ d : M.C.geometric, d.1 • s • V ≠ V
    · exact ⟨s, hs, .inr h⟩
    obtain ⟨d, hd⟩ := h
    exact ⟨d * s, by simpa [hs] using M.map.le ⟨d, d.2, rfl⟩, .inl (by rwa [mul_smul])⟩
  obtain ⟨j, d, hu⟩ := hε (M.f s) i
  refine .trans (Units.ext ?_) (cyclotomicCharacter_extension ℓ M.θ (s := s.toRingEquiv) (M.proj_apply s))
  obtain hs | hs := hs
  · obtain ⟨t, ht, hti⟩ := hi.subset (mem_closure_zpowers _)
    have h := image_closure_subset_closure_image (M.continuous.prodMap continuous_id)
      (Set.mem_image_of_mem _ (conj_mem_closure ℓ M.C hV hs ht))
    simp only [← Set.range_comp', Prod.map_apply, map_mul, map_inv, map_zpow, hti, id] at h
    exact Cusp.exponent_unique p (Cusp.conj_mem_loops (Cusp.mem_loops j) d) (Cusp.mem_loops i) hu h
  · exact exponent_of_moves M p hV cusp hi.superset hs hu

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
