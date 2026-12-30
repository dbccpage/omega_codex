import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Unramified

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open IntermediateField

variable {k Ω Ω' : Type} [Field k] [Field Ω] [Algebra k Ω] [Field Ω'] [Algebra k Ω'] {t : Ω} {S : Set k}

theorem mem_ring_of_inv_sub_notMem {v : Place k Ω} {c : k} (h : (t - algebraMap k Ω c)⁻¹ ∉ v.ring) :
    t ∈ v.ring := by
  simpa using add_mem ((v.ring.mem_or_inv_mem _).resolve_right h) (v.algebraMap_mem c)

theorem self_mem_regular : t ∈ regular k t S := fun _ _ _ => mem_ring_of_inv_sub_notMem

theorem sub_mem_regular (c : k) : t - algebraMap k Ω c ∈ regular k t S :=
  sub_mem self_mem_regular (Subalgebra.algebraMap_mem _ c)

theorem inv_sub_mem_regular {c : k} (hc : c ∉ S) : (t - algebraMap k Ω c)⁻¹ ∈ regular k t S := by
  refine fun a ha v h => of_not_not fun h' => ?_
  have := v.ring.nonunits.sub_mem (v.ring.mem_nonunits_iff_or.2 (.inr h')) (v.ring.mem_nonunits_iff_or.2 (.inr h))
  rw [sub_sub_sub_cancel_left, ← map_sub, v.ring.mem_nonunits_iff_or, ← map_inv₀, map_eq_zero, sub_eq_zero] at this
  exact this.elim (fun e => hc (e ▸ ha)) (· (v.algebraMap_mem _))

theorem regular_antitone : Antitone (regular k t) := fun _ _ h _ hx c hc => hx c (h hc)

theorem mem_regular_of_pow_mem {x : Ω} {n : ℕ} (hn : n ≠ 0) (h : x ^ n ∈ regular k t S) :
    x ∈ regular k t S := fun c hc v hv => by
  have := h c hc v hv
  rwa [← v.ring.valuation_le_one_iff, map_pow, pow_le_one_iff hn, v.ring.valuation_le_one_iff] at this

theorem map_mem_regular_iff (φ : Ω →+* Ω') (σ : k ≃+* k)
    (hφ : ∀ c, φ (algebraMap k Ω c) = algebraMap k Ω' (σ c)) (hS : ∀ c, σ c ∈ S ↔ c ∈ S) {x : Ω} :
    φ x ∈ regular k (φ t) S ↔ x ∈ regular k t S := by
  refine ⟨fun h c hc v hv => ?_, fun h c hc v hv => ?_⟩
  · obtain ⟨W, hW, e⟩ : ∃ W : ValuationSubring Ω', W ≠ ⊤ ∧ ∀ x, φ x ∈ W ↔ x ∈ v.ring := by
      let := (φ.comp (algebraMap k Ω)).toAlgebra
      obtain ⟨w, hw⟩ := v.exists_over (⟨φ, fun _ => rfl⟩ : Ω →ₐ[k] Ω')
      exact ⟨w.ring, w.ne_top, hw⟩
    exact (e x).1 (h _ ((hS c).2 hc) ⟨W, hW, σ.surjective.forall.2 fun a => hφ a ▸ (e _).2 (v.algebraMap_mem a)⟩
      (by simpa [← e, hφ] using hv))
  · obtain ⟨c, rfl⟩ := σ.surjective c
    have : (t - algebraMap k Ω c)⁻¹ ∉ v.ring.comap φ := by simpa [hφ] using hv
    exact h c ((hS c).1 hc) ⟨v.ring.comap φ, fun e => this (e.ge trivial),
      fun a => by simpa [hφ] using v.algebraMap_mem _⟩ this

theorem algHom_mem_regular_iff (φ : Ω →ₐ[k] Ω') {x : Ω} : φ x ∈ regular k (φ t) S ↔ x ∈ regular k t S :=
  map_mem_regular_iff (φ : Ω →+* Ω') (.refl k) φ.commutes fun _ => .rfl

theorem mem_polar {x : Ω} : x ∈ polar k t ↔ x ∈ regular k t .univ ∧ t⁻¹ * x ∈ regular k t⁻¹ .univ := .rfl

theorem map_mem_polar_iff (φ : Ω →ₐ[k] Ω') {x : Ω} : φ x ∈ polar k (φ t) ↔ x ∈ polar k t := by
  simp only [mem_polar, ← map_inv₀, ← map_mul, algHom_mem_regular_iff]

@[elab_as_elim] theorem linearFactors_induction [IsAlgClosed k] {motive : Ω → Prop} {x : Ω}
    (hx : x ∈ Algebra.adjoin k {t}) (const : ∀ c, motive (algebraMap k Ω c))
    (mul : ∀ c y, motive y → motive ((t - algebraMap k Ω c) * y)) : motive x := by
  obtain ⟨Q, rfl⟩ := Algebra.adjoin_mem_exists_aeval k t hx
  rw [(IsAlgClosed.splits Q).eq_prod_roots]
  induction Q.roots using Multiset.induction with
  | empty => simpa using const _
  | cons c s h => simpa [mul_left_comm] using mul c _ h

theorem IsParameter.of_transcendental [IsFunctionField k Ω] (ht : Transcendental k t) :
    IsParameter k t :=
  have := IsFunctionField.finiteDimensional_adjoin ht
  ⟨ht, inferInstance⟩

variable [IsParameter k t]

variable (t) in
theorem IsParameter.sub_algebraMap_ne_zero (c : k) : t - algebraMap k Ω c ≠ 0 :=
  sub_ne_zero.2 fun h => IsParameter.transcendental (k := k) (t := t) (h ▸ isAlgebraic_algebraMap c)

variable (k t) in
include k in
theorem IsParameter.ne_zero : t ≠ 0 := by simpa using sub_algebraMap_ne_zero t (0 : k)

variable (k t) in
include t in
theorem IsParameter.trdeg_eq_one : Algebra.trdeg k Ω = 1 :=
  (trdeg_eq_one_iff_isAlgebraic (transcendental (t := t))).2 isAlgebraic

instance instIsParameterInv : IsParameter k t⁻¹ :=
  have : Transcendental k t⁻¹ := fun h => IsParameter.transcendental (IsAlgebraic.inv_iff.1 h)
  ⟨this, (trdeg_eq_one_iff_isAlgebraic this).1 (IsParameter.trdeg_eq_one k t)⟩

instance instIsParameterCoeRingHomAlgebraMapOfIsScalarTowerOfIsAlgebraic [Algebra Ω Ω'] [IsScalarTower k Ω Ω'] [Algebra.IsAlgebraic Ω Ω'] :
    IsParameter k (algebraMap Ω Ω' t) :=
  have := (transcendental_algebraMap_iff (algebraMap Ω Ω').injective).2 (IsParameter.transcendental (k := k) (t := t))
  ⟨this, (trdeg_eq_one_iff_isAlgebraic this).1 <| by
    rw [← trdeg_add_eq k Ω, IsParameter.trdeg_eq_one k t, trdeg_eq_zero, add_zero]⟩

variable [IsAlgClosed k]

theorem exists_inv_sub_notMem {v : Place k Ω} (hv : t ∈ v.ring) : ∃ c, (t - algebraMap k Ω c)⁻¹ ∉ v.ring := by
  by_contra! h
  have := IsParameter.isAlgebraic (k := k) (t := t)
  obtain ⟨⟨x, hx⟩, hn⟩ := v.exists_algebraMap_notMem k⟮t⟯
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 hx
  have key {y} (hy : y ∈ Algebra.adjoin k {t}) : y ∈ v.ring ∧ y⁻¹ ∈ v.ring :=
    linearFactors_induction hy (fun c => ⟨v.algebraMap_mem c, by simpa using v.algebraMap_mem c⁻¹⟩)
      fun c y hy => ⟨mul_mem (sub_mem hv (v.algebraMap_mem c)) hy.1, by simpa using mul_mem hy.2 (h c)⟩
  exact hn (by simpa [div_eq_mul_inv] using mul_mem (key ha).1 (key hb).2)

theorem mem_regular_univ {x : Ω} :
    x ∈ regular k t .univ ↔ ∀ v : Place k Ω, t ∈ v.ring → x ∈ v.ring :=
  ⟨fun h v hv => (exists_inv_sub_notMem hv).elim (h · trivial v),
    fun h _ _ v hv => h v (mem_ring_of_inv_sub_notMem hv)⟩

theorem mem_regular_iff_isIntegral {x : Ω} : x ∈ regular k t .univ ↔ IsIntegral (Algebra.adjoin k {t}) x := by
  have := SetLike.ext_iff.1 (iInf_valuationSubring_superset (s := Set.range (algebraMap k Ω) ∪ {t})) x
  rw [← Algebra.adjoin_eq_ring_closure, Subring.mem_iInf] at this
  refine mem_regular_univ.trans (.trans ⟨fun h V => ?_, fun h v hv => ?_⟩ this)
  · by_cases e : V.1 = ⊤
    · exact e.ge trivial
    exact h ⟨V, e, fun c => V.2 (.inl ⟨c, rfl⟩)⟩ (V.2 (.inr rfl))
  · exact h ⟨v.ring, Set.union_subset (Set.range_subset_iff.2 v.algebraMap_mem) (by simpa)⟩

open scoped algebraAdjoinAdjoin in
variable (k t) in
theorem exists_polynomial_mul_mem_regular (x : Ω) :
    ∃ d ∈ Algebra.adjoin k {t}, d ≠ 0 ∧ d * x ∈ regular k t .univ := by
  have : IsAlgebraic (Algebra.adjoin k {t}) x := isAlgebraic_adjoin_iff.1 (IsParameter.isAlgebraic.1 x)
  obtain ⟨d, hd, h⟩ := this.exists_integral_multiple
  exact ⟨d, d.2, by simpa, mem_regular_iff_isIntegral.2 h⟩

theorem exists_linearFactors_mul_mem_regular {x : Ω} (hx : x ∈ regular k t S) :
    ∃ d ∈ Submonoid.closure ((t - algebraMap k Ω ·) '' Sᶜ), d * x ∈ regular k t .univ := by
  obtain ⟨d, hd, h⟩ := exists_polynomial_mul_mem_regular k t x
  generalize x = z at hx h
  revert z
  refine linearFactors_induction hd (fun c x _ h => ⟨1, one_mem _, ?_⟩) fun c y ih x hx h => ?_
  · simpa only [map_inv₀, inv_mul_cancel_left₀ h.1, one_mul] using
      mul_mem (Subalgebra.algebraMap_mem _ c⁻¹) h.2
  obtain ⟨d, hd, h⟩ := ih _ (mul_mem (sub_mem_regular c) hx)
    ⟨right_ne_zero_of_mul h.1, by rw [mul_left_comm, ← mul_assoc]; exact h.2⟩
  by_cases hc : c ∈ S
  · refine ⟨d, hd, fun a _ v hv => ?_⟩
    by_cases hu : (t - algebraMap k Ω c)⁻¹ ∈ v.ring
    · simpa [mul_left_comm d, IsParameter.sub_algebraMap_ne_zero] using mul_mem hu (h a trivial v hv)
    exact mul_mem ((Submonoid.closure_le (S := (regular k t S).toSubmonoid)).2
      (Set.image_subset_iff.2 fun c _ => sub_mem_regular c) hd c hc v hu) (hx c hc v hu)
  · exact ⟨_, mul_mem hd (Submonoid.subset_closure ⟨c, hc, rfl⟩), by rwa [mul_assoc]⟩

theorem exists_denominator {x : Ω} (hx : x ∈ regular k t S) :
    ∃ d ∈ regular k t .univ, d ≠ 0 ∧ d⁻¹ ∈ regular k t S ∧ d * x ∈ regular k t .univ := by
  obtain ⟨d, hd, h⟩ := exists_linearFactors_mul_mem_regular hx
  use d
  simp only [h, and_true]
  clear h
  induction hd using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨sub_mem_regular c, IsParameter.sub_algebraMap_ne_zero t c, inv_sub_mem_regular hc⟩
  | one => simp
  | mul _ _ _ _ a b => exact ⟨mul_mem a.1 b.1, mul_ne_zero a.2.1 b.2.1, by simpa using mul_mem b.2.2 a.2.2⟩

variable [IsFunctionField k Ω]

theorem polar_eq_sections : polar k t = sections (principalDivisor k t)⁻ := by
  ext x
  obtain rfl | hx := eq_or_ne x 0
  · simp
  simp only [mem_polar, mem_regular_univ, mem_sections, hx, false_or, ← forall_and, ← Place.ord_nonneg_iff,
    negPart_principalDivisor_apply, Place.ord_mul _ (inv_ne_zero (IsParameter.ne_zero k t)) hx, Place.ord_inv]
  exact forall_congr' fun v => by omega

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
