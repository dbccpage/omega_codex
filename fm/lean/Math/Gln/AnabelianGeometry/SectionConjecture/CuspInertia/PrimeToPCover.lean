import Gln.AnabelianGeometry.SectionConjecture.CuspInertia.InertialAutomorphisms

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.BCu
open scoped IntermediateField
open Module

theorem nonunits_mul {L : Type} [Field L] {v : ValuationSubring L} {a b : L} (ha : a ∈ v.nonunits) (hb : b ∈ v) : a * b ∈ v.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, map_mul] at *
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((v.valuation_le_one_iff _).2 hb)) ha

section rational
variable {k F Ω F₁ : Type} [Field k] [Field F] [Field Ω] [Field F₁] [Algebra k F] [Algebra k Ω] [Algebra Ω F₁] [Algebra F F₁]

theorem unit_of_value {v : ValuationSubring F₁} (hv : IsPlace Ω v) {y : F₁} {a : Ω} (ha : a ≠ 0)
    (h : y - algebraMap Ω F₁ a ∈ v.nonunits) : y ∈ v ∧ y ≠ 0 ∧ y⁻¹ ∈ v := by
  refine ⟨by simpa using v.add_mem _ _ (ValuationSubring.nonunits_subset h) (hv.mem a), ?_⟩
  by_contra hn
  have h1 : y ∈ v.nonunits := by rw [ValuationSubring.mem_nonunits_iff_or]; tauto
  have h2 : algebraMap Ω F₁ a ∈ v.nonunits := by simpa using sub_mem h1 h
  rw [ValuationSubring.mem_nonunits_iff_or, ← map_inv₀] at h2
  exact h2.elim (by simpa using ha) fun h3 => h3 (hv.mem _)

variable (hc : ∀ a : k, algebraMap F F₁ (algebraMap k F a) = algebraMap Ω F₁ (algebraMap k Ω a))
  (hs : Submodule.span F (Set.range (algebraMap Ω F₁)) = ⊤) {x : ValuationSubring F}
  (hx : ∀ a ∈ x, ∃ b : k, a - algebraMap k F b ∈ x.nonunits)
include hc hs hx

theorem exists_scale {y : F₁} (hy : y ≠ 0) : ∃ (f : F) (a : Ω), f ≠ 0 ∧ a ≠ 0 ∧ ∀ v : ValuationSubring F₁, IsPlace Ω v →
    v.comap (algebraMap F F₁) = x → y / algebraMap F F₁ f - algebraMap Ω F₁ a ∈ v.nonunits := by
  classical
  let b := Module.Free.chooseBasis k Ω
  have h1 : y ∈ Submodule.span F (Set.range fun i => algebraMap Ω F₁ (b i)) := by
    refine (Submodule.span_le.2 ?_ : Submodule.span F (Set.range (algebraMap Ω F₁)) ≤ _) (hs ▸ Submodule.mem_top)
    rintro _ ⟨a, rfl⟩
    rw [← b.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  have hne : c.support.Nonempty := Finsupp.support_nonempty_iff.2 (by rintro rfl; simp at hy)
  obtain ⟨m, hm, hmax⟩ := c.support.exists_max_image (fun i => x.valuation (c i)) hne
  have h0 : c m ≠ 0 := Finsupp.mem_support_iff.1 hm
  have h2 : ∀ i, ∃ d : k, (i ∈ c.support → c i / c m - algebraMap k F d ∈ x.nonunits) ∧ (i = m → d = 1) := fun i => by
    by_cases e : i = m
    · exact ⟨1, fun _ => by simp [e, h0], fun _ => rfl⟩
    by_cases hi : i ∈ c.support
    · obtain ⟨d, hd⟩ := hx (c i / c m) (by
        rw [← x.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ (hmax i hi) zero_le)
      exact ⟨d, fun _ => hd, fun h => (e h).elim⟩
    · exact ⟨1, fun h => (hi h).elim, fun _ => rfl⟩
  choose d hd hd1 using h2
  refine ⟨c m, ∑ i ∈ c.support, d i • b i, h0, fun h => ?_, fun v hv hvx => ?_⟩
  · have := linearIndependent_iff'.1 b.linearIndependent _ _ h m hm
    rw [hd1 m rfl] at this
    exact one_ne_zero this
  · rw [Finsupp.sum, Finset.sum_div, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun i hi => ?_
    have h3 := hd i hi
    rw [← hvx, mem_nonunits_comap] at h3
    convert nonunits_mul h3 (hv.mem (b i)) using 1
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_sub, map_div₀, hc]
    ring

theorem place_unique {v w : ValuationSubring F₁} (hv : IsPlace Ω v) (hw : IsPlace Ω w) (hvx : v.comap (algebraMap F F₁) = x)
    (hwx : w.comap (algebraMap F F₁) = x) : v = w := by
  ext y
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨f, a, hf, ha, h⟩ := exists_scale hc hs hx hy
  have hf' : algebraMap F F₁ f ≠ 0 := by simpa using hf
  have key : ∀ u : ValuationSubring F₁, IsPlace Ω u → u.comap (algebraMap F F₁) = x → (y ∈ u ↔ f ∈ x) := fun u hu hux => by
    obtain ⟨h1, -, h2⟩ := unit_of_value hu ha (h u hu hux)
    rw [← hux, ValuationSubring.mem_comap]
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · convert u.mul_mem _ _ h2 h3 using 1; field_simp
    · convert u.mul_mem _ _ h1 h3 using 1; field_simp
  rw [key v hv hvx, key w hw hwx]

theorem place_value {v : ValuationSubring F₁} (hv : IsPlace Ω v) (hvx : v.comap (algebraMap F F₁) = x) {y : F₁} (hyv : y ∈ v) :
    ∃ a : Ω, y - algebraMap Ω F₁ a ∈ v.nonunits := by
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  obtain ⟨f, a, hf, ha, h⟩ := exists_scale hc hs hx hy
  have hf' : algebraMap F F₁ f ≠ 0 := by simpa using hf
  obtain ⟨h1, -, h2⟩ := unit_of_value hv ha (h v hv hvx)
  have h3 : algebraMap F F₁ f ∈ v := by convert v.mul_mem _ _ h2 hyv using 1; field_simp
  obtain ⟨d, hd⟩ := hx f (hvx.le h3)
  rw [← hvx, mem_nonunits_comap] at hd
  refine ⟨algebraMap k Ω d * a, ?_⟩
  convert add_mem (nonunits_mul (h v hv hvx) h3) (nonunits_mul hd (hv.mem a)) using 1
  rw [map_mul, map_sub, hc]
  field_simp
  ring

theorem value_or_inv {v : ValuationSubring F₁} (hv : IsPlace Ω v) (hvx : v.comap (algebraMap F F₁) = x) (O : ValuationSubring Ω) (t : F₁) :
    (∃ a ∈ O, t - algebraMap Ω F₁ a ∈ v.nonunits) ∨ ∃ a ∈ O, t⁻¹ - algebraMap Ω F₁ a ∈ v.nonunits := by
  by_cases ht : t ∈ v
  · obtain ⟨a, ha⟩ := place_value hc hs hx hv hvx ht
    by_cases h : a ∈ O
    · exact .inl ⟨a, h, ha⟩
    have h0 : a ≠ 0 := by rintro rfl; exact h O.zero_mem
    obtain ⟨-, h1, h2⟩ := unit_of_value hv h0 ha
    refine .inr ⟨a⁻¹, (O.mem_or_inv_mem a).resolve_left h, ?_⟩
    have h3 : algebraMap Ω F₁ a ≠ 0 := by simpa using h0
    convert neg_mem (nonunits_mul (nonunits_mul ha h2) (hv.mem a⁻¹)) using 1
    rw [map_inv₀]
    field_simp
    ring
  · exact .inr ⟨0, O.zero_mem, by simpa using v.inv_mem_nonunits_iff.2 (.inr ht)⟩
end rational

section prime
variable {F F₁ L : Type} [Field F] [Field F₁] [Field L] [Algebra F F₁] [Algebra F L] [Algebra F₁ L] [IsScalarTower F F₁ L]
  (Δ : Subgroup (L ≃ₐ[F] L)) (hΔ : ∀ τ, τ ∈ Δ ↔ ∀ f : F₁, τ (algebraMap F₁ L f) = algebraMap F₁ L f) {p : ℕ} (hp : p.Prime)

def toGal : Δ ≃* (L ≃ₐ[F₁] L) where
  toFun τ := { τ.1.toRingEquiv with commutes' := (hΔ _).1 τ.2 }
  invFun τ := ⟨τ.restrictScalars F, (hΔ _).2 τ.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def Tame (p : ℕ) (y : L) : Prop := ∃ N : Subgroup Δ, N.Normal ∧ IsOpen (N : Set Δ) ∧ ¬ p ∣ N.index ∧ ∀ n ∈ N, n.1 y = y

include hp in
theorem tame_two {y z w : L} (hy : Tame Δ p y) (hz : Tame Δ p z) (h : ∀ n : L ≃ₐ[F] L, n y = y → n z = z → n w = w) : Tame Δ p w := by
  obtain ⟨N, h1, h2, h3, h4⟩ := hy
  obtain ⟨N', h1', h2', h3', h4'⟩ := hz
  refine ⟨N ⊓ N', inferInstance, h2.inter h2', fun hd => ?_, fun n hn => h _ (h4 n hn.1) (h4' n hn.2)⟩
  rw [← Subgroup.relIndex_mul_index (inf_le_right : N ⊓ N' ≤ N'), Subgroup.inf_relIndex_right, hp.dvd_mul] at hd
  exact hd.elim (fun hd => h3 (hd.trans (Subgroup.relIndex_dvd_index_of_normal N N'))) h3'

include hΔ hp in
theorem tame_algebraMap (f : F₁) : Tame Δ p (algebraMap F₁ L f) :=
  ⟨⊤, inferInstance, isOpen_univ, by simpa using hp.ne_one, fun n _ => (hΔ _).1 n.2 f⟩

def tame : IntermediateField F₁ L where
  carrier := {y | Tame Δ p y}
  mul_mem' ha hb := tame_two Δ hp ha hb fun n a b => by rw [map_mul, a, b]
  add_mem' ha hb := tame_two Δ hp ha hb fun n a b => by rw [map_add, a, b]
  algebraMap_mem' := tame_algebraMap Δ hΔ hp
  inv_mem' _ ha := tame_two Δ hp ha ha fun n a _ => by rw [map_inv₀, a]

theorem tame_map [Δ.Normal] (γ : L ≃ₐ[F] L) {y : L} (hy : Tame Δ p y) : Tame Δ p (γ y) := by
  obtain ⟨N, h1, h2, h3, h4⟩ := hy
  let c : Δ ≃* Δ := MulAut.conjNormal γ⁻¹
  have hc : Continuous c := continuous_induced_rng.2 ((continuous_subtype_val.const_mul γ⁻¹).mul_const γ⁻¹⁻¹)
  refine ⟨N.comap c.toMonoidHom, h1.comap _, h2.preimage hc, by rwa [Subgroup.index_comap_of_surjective (f := c.toMonoidHom) _ c.surjective], fun n hn => ?_⟩
  exact γ.symm_apply_eq.1 (h4 _ hn)

variable [IsGalois F L] [Δ.Normal]

theorem tame_galois : IsGalois F₁ (tame Δ hΔ hp) := by
  have := IsGalois.tower_top_of_isGalois F F₁ L
  have : Normal F₁ (tame Δ hΔ hp) := IntermediateField.normal_iff_forall_map_le'.2 (by
    rintro σ _ ⟨y, hy, rfl⟩
    exact tame_map Δ (σ.restrictScalars F) hy)
  exact {}

theorem tame_degree (M : IntermediateField F₁ (tame Δ hΔ hp)) [FiniteDimensional F₁ M] : ¬ p ∣ finrank F₁ M := by
  have := IsGalois.tower_top_of_isGalois F F₁ L
  obtain ⟨y, hy⟩ := Field.exists_primitive_element F₁ M
  obtain ⟨N, -, -, h3, h4⟩ := y.1.2
  have hi : IsIntegral F₁ y := .of_finite _ _
  have h1 : finrank F₁ M = finrank F₁ F₁⟮y.1.1⟯ := by
    rw [← IntermediateField.finrank_top', ← hy, IntermediateField.adjoin.finrank hi,
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _), IntermediateField.minpoly_eq, IntermediateField.minpoly_eq]
  rw [h1, IntermediateField.finrank_eq_fixingSubgroup_index,
    ← Subgroup.index_comap_of_surjective (f := (toGal Δ hΔ).toMonoidHom) _ (toGal Δ hΔ).surjective]
  refine fun hd => h3 (hd.trans (Subgroup.index_dvd_of_le (Subgroup.map_le_iff_le_comap.1 ?_)))
  rw [← IntermediateField.le_iff_le, IntermediateField.adjoin_simple_le_iff]
  rintro ⟨_, n, hn, rfl⟩
  exact h4 n hn

include hΔ in
theorem mem_of_tame {N : Subgroup Δ} (h1 : N.Normal) (h2 : IsOpen (N : Set Δ)) (h3 : ¬ p ∣ N.index) {z : Δ}
    (hz : ∀ y, Tame Δ p y → z.1 y = y) : z ∈ N := by
  have e : Δ = (IsScalarTower.toAlgHom F F₁ L).fieldRange.fixingSubgroup := by
    ext τ
    rw [hΔ, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨by rintro h _ ⟨f, rfl⟩; exact h f, fun h f => h _ ⟨f, rfl⟩⟩
  have hc : IsClosed (Δ : Set (L ≃ₐ[F] L)) := by rw [e]; exact InfiniteGalois.fixingSubgroup_isClosed _
  have hN : IsClosed (N.map Δ.subtype : Set (L ≃ₐ[F] L)) := hc.isClosedMap_subtype_val _ (N.isClosed_of_isOpen h2)
  have h4 := InfiniteGalois.fixingSubgroup_fixedField ⟨N.map Δ.subtype, hN⟩
  obtain ⟨n, hn, h5⟩ : z.1 ∈ N.map Δ.subtype := h4.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy =>
    hz y ⟨N, h1, h2, h3, fun n hn => hy ⟨n.1, n, hn, rfl⟩⟩)
  exact Subtype.ext h5 ▸ hn

def tameRes (γ : L ≃ₐ[F] L) : tame Δ hΔ hp →+* tame Δ hΔ hp :=
  ((γ : L →+* L).comp (algebraMap (tame Δ hΔ hp) L)).codRestrict (tame Δ hΔ hp) fun y => tame_map Δ γ y.2

theorem tameRes_surjective (γ : L ≃ₐ[F] L) : Function.Surjective (tameRes Δ hΔ hp γ) := fun y =>
  ⟨⟨γ.symm y.1, tame_map Δ _ y.2⟩, Subtype.ext (γ.apply_symm_apply _)⟩

theorem innerOff_of (γ : L ≃ₐ[F] L) (δ : tame Δ hΔ hp ≃ₐ[F₁] tame Δ hΔ hp)
    (h : ∀ x y : tame Δ hΔ hp ≃ₐ[F₁] tame Δ hΔ hp, (∀ z, y (tameRes Δ hΔ hp γ z) = tameRes Δ hΔ hp γ (x z)) → y = δ * x * δ⁻¹) :
    InnerOff p Δ γ := by
  have := IsGalois.tower_top_of_isGalois F F₁ L
  have := tame_galois Δ hΔ hp
  let φ : Δ →* _ := (AlgEquiv.restrictNormalHom (tame Δ hΔ hp)).comp (toGal Δ hΔ).toMonoidHom
  have hφ : ∀ (n : Δ) (z : tame Δ hΔ hp), (φ n z).1 = n.1 z.1 := fun n z => (toGal Δ hΔ n).restrictNormal_commutes _ z
  obtain ⟨d, rfl⟩ : ∃ d, φ d = δ := ((AlgEquiv.restrictNormalHom_surjective L).comp (toGal Δ hΔ).surjective) δ
  refine ⟨d, fun N h1 h2 h3 x y hxy => mem_of_tame Δ hΔ h1 h2 h3 fun z hz => ?_⟩
  have h4 := h (φ x) (φ y) fun z => Subtype.ext (by
    rw [hφ, hxy]
    change γ (x.1 (γ.symm (γ z.1))) = γ (φ x z).1
    rw [hφ, γ.symm_apply_apply])
  refine (hφ _ ⟨z, hz⟩).symm.trans ?_
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← h4, inv_mul_cancel]
  rfl
end prime

end SectionsAndComplements.FunctionField₂.BCu
