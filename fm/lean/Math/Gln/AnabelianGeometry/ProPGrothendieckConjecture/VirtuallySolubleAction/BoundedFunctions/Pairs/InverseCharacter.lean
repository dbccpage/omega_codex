import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.OpenSubgroupChain

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V]
def inverseCharacterHom {R : Type} [CommMonoid R] (ψ : V →* R) : V →* R := ⟨⟨fun y => ψ y⁻¹, by simp⟩, fun a b => by simp [mul_comm]⟩
variable {ψ χ : Pt p V}
theorem inverseChar_mul_self (ψ : Pt p V) : inverseCharacterHom ψ * ψ = 1 := MonoidHom.ext fun y => (map_mul ψ _ _).symm.trans (by simp)
theorem eq_inverseChar_of_mul_eq_one (h : χ * ψ = 1) : χ = inverseCharacterHom ψ := by rw [← one_mul χ, ← inverseChar_mul_self ψ, mul_assoc, mul_comm ψ, h, mul_one]
theorem sub_one_mem_bc (ψ : Pt p V) : (fun u => ψ u - 1) ∈ TwistedCoboundaries ψ := subset_span rfl
variable [TopologicalSpace V] {v c b : V → ℂ_[p]} {W W' : Submodule ℂ_[p] (V → ℂ_[p])} {M : Fa p V}
theorem bc_le_zc (k : Continuous ψ) : TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := span_le.2 (by rintro _ rfl; exact mem_Zc_iff_continuous_cocycle.2 ⟨k.sub continuous_const, fun a b => by simp; ring⟩)
theorem coboundaries_le_and_le_cocycles_of_sat_eq (h : sat M = M) (k : Continuous ψ) : TwistedCoboundaries ψ ≤ M ψ ∧ M ψ ≤ ContinuousTwistedCocycles ψ := h ▸ ⟨le_sup_left, sup_le (bc_le_zc k) (span_le.2 (by rintro _ ⟨s, -, a, -, rfl⟩; exact a ψ k))⟩
theorem pr_swap₂ (m : v ∈ ContinuousTwistedCocycles χ) (n : c ∈ ContinuousTwistedCocycles ψ) (h : IsCupProductPrimitive₂ χ ψ v c b) : IsCupProductPrimitive₂ ψ χ c v (v * c - b) :=
  ⟨((mem_Zc_iff_continuous_cocycle.1 m).1.mul (mem_Zc_iff_continuous_cocycle.1 n).1).sub h.1, fun x y => by simp only [Pi.sub_apply, Pi.mul_apply, h.2, (mem_Zc_iff_continuous_cocycle.1 m).2, (mem_Zc_iff_continuous_cocycle.1 n).2]; ring⟩
theorem mem_pq_iff (h : χ * ψ = 1) : c ∈ pq ψ W ↔ c ∈ ContinuousTwistedCocycles ψ ∧ ∀ v ∈ W, ∃ b, IsCupProductPrimitive₂ χ ψ v c b := by
  refine ⟨fun m => ?_, fun m => subset_span ⟨m.1, fun v o χ' e => by rw [eq_inverseChar_of_mul_eq_one e, ← eq_inverseChar_of_mul_eq_one h]; exact m.2 v o⟩⟩
  induction m using span_induction with
  | mem _ m => exact ⟨m.1, fun v o => m.2 v o χ h⟩
  | zero => exact ⟨zero_mem _, fun _ _ => ⟨0, continuous_const, by simp⟩⟩
  | add _ _ _ _ s t => exact ⟨add_mem s.1 t.1, fun v o => let ⟨a, k⟩ := s.2 v o; let ⟨b, l⟩ := t.2 v o; ⟨a + b, k.1.add l.1, fun x y => by simp only [Pi.add_apply, k.2, l.2]; ring⟩⟩
  | smul t _ _ s => exact ⟨smul_mem _ _ s.1, fun v o => let ⟨a, k⟩ := s.2 v o; ⟨t • a, k.1.const_smul t, fun x y => by simp only [Pi.smul_apply, smul_eq_mul, k.2]; ring⟩⟩
theorem le_orthogonal_symm (h : χ * ψ = 1) (l : W ≤ ContinuousTwistedCocycles χ) (k : W' ≤ pq ψ W) : W ≤ pq χ W' := fun v m =>
  (mem_pq_iff (mul_comm χ ψ ▸ h)).2 ⟨l m, fun _ n => let a := (mem_pq_iff h).1 (k n); (a.2 v m).elim fun _ o => ⟨_, pr_swap₂ (l m) a.1 o⟩⟩
theorem bc_le_pq (h : χ * ψ = 1) (k : Continuous ψ) (l : W ≤ ContinuousTwistedCocycles χ) : TwistedCoboundaries ψ ≤ pq ψ W := span_le.2 (by
  rintro _ rfl
  refine (mem_pq_iff h).2 ⟨bc_le_zc k (sub_one_mem_bc ψ), fun v m => ⟨v * ψ, (mem_Zc_iff_continuous_cocycle.1 (l m)).1.mul k, fun x y => ?_⟩⟩
  simp only [Pi.mul_apply, (mem_Zc_iff_continuous_cocycle.1 (l m)).2, map_mul]; ring)
theorem comp_mem_zc_comp {U : Type} [Group U] [TopologicalSpace U] {k : U →* V} (o : Continuous k) (m : c ∈ ContinuousTwistedCocycles ψ) : c ∘ k ∈ ContinuousTwistedCocycles (ψ.comp k) := mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp o, fun a b => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2]⟩
theorem pr_comp₂ {U : Type} [Group U] [TopologicalSpace U] {k : U →* V} (o : Continuous k) (m : IsCupProductPrimitive₂ χ ψ v c b) : IsCupProductPrimitive₂ (χ.comp k) (ψ.comp k) (v ∘ k) (c ∘ k) (b ∘ k) := ⟨m.1.comp o, fun a b => by simp [m.2]⟩
variable (p V) in
def boundedStableUnderTwistedPullback : Prop := ∀ (j : V → V) (ω : Pt p V → Pt p V), ∀ ζ ∈ FiniteOrderCharacters₂ p V, Continuous j → (∀ Ψ y, ω Ψ y = Ψ (j y) * ζ y) → ∀ φ ∈ BoundedCharacterFunctions p V, φ ∘ ω ∈ BoundedCharacterFunctions p V
theorem one_mem_finiteOrderCharacters_point : 1 ∈ FiniteOrderCharacters₂ p V := IsLocallyConstant.const 1
theorem holdsOffThinSet_twisted_pullback (B : boundedStableUnderTwistedPullback p V) {j : V → V} {ω : Pt p V → Pt p V} {ζ} (z : ζ ∈ FiniteOrderCharacters₂ p V) (o : Continuous j) (h : ∀ Ψ y, ω Ψ y = Ψ (j y) * ζ y) (s : ∀ ψ : Pt p V, Continuous ψ → ∃ χ : Pt p V, Continuous χ ∧ ω χ = ψ) {R} (t : HoldsOffThinSet R) : HoldsOffThinSet fun ψ => R (ω ψ) := by
  obtain ⟨φ, m, ⟨ψ, -, c', n⟩, t⟩ := t
  obtain ⟨χ, c, rfl⟩ := s ψ c'
  exact ⟨_, B j ω ζ z o h φ m, ⟨χ, trivial, c, n⟩, fun ψ _ c => t _ trivial (((c.comp o).mul (IsLocallyConstant.continuous z)).congr fun y => (h ψ y).symm)⟩
variable [IsTopologicalGroup V]
theorem continuous_of_mul_eq_one (h : χ * ψ = 1) (k : Continuous ψ) : Continuous χ := eq_inverseChar_of_mul_eq_one h ▸ k.comp continuous_inv
theorem th_inverseChar (B : boundedStableUnderTwistedPullback p V) {R : Pt p V → Prop} (t : HoldsOffThinSet R) : HoldsOffThinSet fun ψ => R (inverseCharacterHom ψ) :=
  holdsOffThinSet_twisted_pullback B one_mem_finiteOrderCharacters_point continuous_inv (fun _ _ => (mul_one _).symm) (fun ψ c => ⟨_, continuous_of_mul_eq_one (inverseChar_mul_self ψ) c, (eq_inverseChar_of_mul_eq_one (mul_comm ψ _ ▸ inverseChar_mul_self ψ)).symm⟩) t
theorem th_mul_of_mem_ch (B : boundedStableUnderTwistedPullback p V) {ζ} (z : ζ ∈ FiniteOrderCharacters₂ p V) {R : Pt p V → Prop} (t : HoldsOffThinSet R) : HoldsOffThinSet fun ψ => R (ψ * ζ) :=
  holdsOffThinSet_twisted_pullback B z continuous_id (fun _ _ => rfl) (fun ψ c => ⟨ψ * inverseCharacterHom ζ, c.mul (continuous_of_mul_eq_one (inverseChar_mul_self ζ) (IsLocallyConstant.continuous z)), by rw [mul_assoc, inverseChar_mul_self, mul_one]⟩) t
theorem comp_mem_orthogonalFamily (B : boundedStableUnderTwistedPullback p V) {k k' : V →* V} (o : Continuous k) (o' : Continuous k') (e : ∀ y, k (k' y) = y) (e' : ∀ y, k' (k y) = y) (h : ∀ ψ : Pt p V, Continuous ψ → ∀ c ∈ M ψ, c ∘ k' ∈ M (ψ.comp k'))
    (m : c ∈ pp M ψ) : c ∘ k ∈ pp M (ψ.comp k) := by
  have i : ∀ χ : Pt p V, (χ.comp k').comp k = χ := fun χ => MonoidHom.ext fun y => congrArg χ (e' y)
  have i' : ∀ χ : Pt p V, (χ.comp k).comp k' = χ := fun χ => MonoidHom.ext fun y => congrArg χ (e y)
  refine (show pp M ψ ≤ (pp M (ψ.comp k)).comap (LinearMap.funLeft _ _ k) from sup_le (span_le.2 ?_) (span_le.2 ?_)) m
  · rintro _ rfl
    exact mem_sup_left (sub_one_mem_bc (ψ.comp k))
  rintro _ ⟨s, a, b, t, rfl⟩
  refine mem_sup_right (subset_span ⟨fun χ => s (χ.comp k') ∘ k, fun y => B k' (·.comp k') 1 one_mem_finiteOrderCharacters_point o' (fun _ _ => (mul_one _).symm) _ (a (k y)), fun χ c => ?_, ?_, by beta_reduce; rw [i']; rfl⟩)
  · simpa only [i] using comp_mem_zc_comp o (b (χ.comp k') (c.comp o'))
  refine holdsOffThinSubset_mono (holdsOffThinSet_twisted_pullback B (ω := (·.comp k')) one_mem_finiteOrderCharacters_point o' (fun _ _ => (mul_one _).symm) (fun χ c => ⟨χ.comp k, c.comp o, i' χ⟩) t) fun χ _ c t => ?_
  simp only [mem_iInf] at t ⊢
  intro ω u
  have u' : ω.comp k' * χ.comp k' = 1 := by rw [← MonoidHom.mul_comp, u]; rfl
  replace t := (mem_pq_iff u').1 (t _ u')
  refine (mem_pq_iff u).2 ⟨by simpa only [i] using comp_mem_zc_comp o t.1, fun v l => ?_⟩
  obtain ⟨b, t⟩ := t.2 _ (h ω (continuous_of_mul_eq_one u c) v l)
  exact ⟨_, by simpa only [i, show (v ∘ k') ∘ k = v from funext fun y => congrArg v (e' y)] using pr_comp₂ o t⟩
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] {O U : Subgroup Q} (h : IsOpenAbelianQuotient O U)
omit [CompactSpace Q] [IsTopologicalGroup Q] in
theorem trivialCharacter_apply_eq_one_of_mem (ζ : charactersTrivialOnSubgroup p h.2.1) {y : U} (m : y.1 ∈ O) : ζ.1 y = 1 := DFunLike.congr_fun ζ.2 ⟨_, m⟩
omit [CompactSpace Q] [IsTopologicalGroup Q] in
theorem comp_inclusion_mem_up {M : Fa p U} {ψ : Pt p U} (ζ : charactersTrivialOnSubgroup p h.2.1) {c} (m : c ∈ M (ψ * ζ.1)) : c ∘ Subgroup.inclusion h.2.1 ∈ up h.2.1 M ψ := mem_iSup_of_mem ζ.1 (mem_iSup_of_mem ζ.2 ⟨c, m, rfl⟩)
omit [CompactSpace Q] in
theorem trivialOn_mem_finiteOrderCharacters (ζ : charactersTrivialOnSubgroup p h.2.1) : ζ.1 ∈ FiniteOrderCharacters₂ p U := (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(fun y => (x⁻¹ * y).1) ⁻¹' O, h.1.preimage (by fun_prop), by simp, fun y m => by
  rw [← mul_inv_cancel_left x y, map_mul, trivialCharacter_apply_eq_one_of_mem h ζ m, mul_one]⟩
omit [CompactSpace Q] [IsTopologicalGroup Q] in
theorem mul_trivialOn_comp_inclusion (ψ : Pt p U) (ζ : charactersTrivialOnSubgroup p h.2.1) : (ψ * ζ.1).comp (Subgroup.inclusion h.2.1) = ψ.comp (Subgroup.inclusion h.2.1) := by rw [MonoidHom.mul_comp, ζ.2, mul_one]
theorem finite_characters_trivial_on_subgroup : Finite (charactersTrivialOnSubgroup p h.2.1) := Nat.finite_of_card_ne_zero ((card_characters_eq_relIndex_and_separate (p := p) h).1 ▸ relIndex_ne_zero_of_isOpen₃ h.1)
theorem finrank_sup_up_eq_mul_relIndex_add_one {M : Fa p U} {ψ : Pt p U} {r : ℕ} (n : ψ.comp (Subgroup.inclusion h.2.1) ≠ 1) (k : ∀ ζ : charactersTrivialOnSubgroup p h.2.1, TwistedCoboundaries (ψ * ζ.1) ≤ M (ψ * ζ.1) ∧ M (ψ * ζ.1) ≤ ContinuousTwistedCocycles (ψ * ζ.1) ∧ finrank ℂ_[p] (M (ψ * ζ.1)) = r + 1) :
    finrank ℂ_[p] ↥(TwistedCoboundaries (ψ.comp (Subgroup.inclusion h.2.1)) ⊔ up h.2.1 M ψ) = r * O.relIndex U + 1 := by
  have := finite_characters_trivial_on_subgroup (p := p) h
  have := Fintype.ofFinite (charactersTrivialOnSubgroup p h.2.1)
  obtain ⟨y, n⟩ := DFunLike.ne_iff.1 n
  set ι := Subgroup.inclusion h.2.1
  have v : ∀ (ζ : charactersTrivialOnSubgroup p h.2.1) y, (ψ * ζ.1) (ι y) = ψ (ι y) := fun ζ => DFunLike.congr_fun (mul_trivialOn_comp_inclusion h ψ ζ)
  replace n : ψ (ι y) - 1 ≠ 0 := sub_ne_zero.2 n
  let P := fun ζ : charactersTrivialOnSubgroup p h.2.1 => M (ψ * ζ.1) ⊓ LinearMap.ker (LinearMap.proj (ι y) : _ →ₗ[ℂ_[p]] ℂ_[p])
  have f : ∀ ζ : charactersTrivialOnSubgroup p h.2.1, Module.Finite ℂ_[p] (M (ψ * ζ.1)) := fun ζ => finite_of_finrank_eq_succ (k ζ).2.2
  have : ∀ ζ, Module.Finite ℂ_[p] (P ζ) := fun ζ => .of_injective _ (inclusion_injective inf_le_left)
  have d : ∀ ζ, finrank ℂ_[p] (P ζ) = r := fun ζ => by
    have := finrank_eq_finrank_inf_ker_proj_add_one _ ((k ζ).1 (sub_one_mem_bc _)) (j := ι y) (by rwa [v])
    rw [(k ζ).2.2] at this
    exact (Nat.succ_injective this).symm
  let g : (ℂ_[p] × ∀ ζ, P ζ) →ₗ[ℂ_[p]] O → ℂ_[p] := .coprod (.toSpanSingleton _ _ fun u => ψ (ι u) - 1) (∑ ζ, LinearMap.funLeft _ _ ι ∘ₗ (P ζ).subtype ∘ₗ .proj ζ)
  have ga : ∀ a u, g a u = a.1 * (ψ (ι u) - 1) + ∑ ζ, (a.2 ζ).1 (ι u) := fun a u => by simp [g, LinearMap.funLeft_apply]
  have e : LinearMap.range g = TwistedCoboundaries (ψ.comp ι) ⊔ up h.2.1 M ψ := by
    refine le_antisymm ?_ (sup_le (span_le.2 ?_) (iSup₂_le fun ζ z => ?_))
    · rintro _ ⟨a, rfl⟩
      convert add_mem (mem_sup_left (smul_mem _ a.1 (sub_one_mem_bc (ψ.comp ι)))) (mem_sup_right (sum_mem (t := Finset.univ) fun (ζ : charactersTrivialOnSubgroup p h.2.1) _ => comp_inclusion_mem_up h ζ (a.2 ζ).2.1)) using 1
      ext u; simp [ga, ι]
    · rintro _ rfl
      exact ⟨(1, 0), funext fun u => by simp [ga]⟩
    · rintro _ ⟨c, m, rfl⟩
      refine ⟨(c (ι y) / (ψ (ι y) - 1), Pi.single ⟨ζ, z⟩ ⟨c - (c (ι y) / (ψ (ι y) - 1)) • fun u => (ψ * ζ) u - 1, sub_mem m (smul_mem _ _ ((k ⟨ζ, z⟩).1 (sub_one_mem_bc _))), ?_⟩), funext fun u => ?_⟩
      · show c _ - _ * (_ - 1) = 0
        rw [v ⟨ζ, z⟩, div_mul_cancel₀ _ n, sub_self]
      · rw [ga, Finset.sum_eq_single ⟨ζ, z⟩ (fun _ _ o => by simp [Pi.single_eq_of_ne o]) (by simp)]
        simp only [Pi.single_eq_same]
        show _ + (c _ - _ * (_ - 1)) = c _
        rw [v ⟨ζ, z⟩, add_sub_cancel]
  rw [← e, LinearMap.finrank_range_of_inj, finrank_prod, finrank_pi_fintype, finrank_self, ← (card_characters_eq_relIndex_and_separate (p := p) h).1]
  · simp [d, add_comm, mul_comm]
  refine (injective_iff_map_eq_zero _).2 fun a o => ?_
  have z : ∀ ζ, (a.2 ζ).1 (ι y) = 0 := fun ζ => (a.2 ζ).2.2
  have c := fun ζ => (mem_Zc_iff_continuous_cocycle.1 ((k ζ).2.1 (a.2 ζ).2.1)).2
  have a1 : a.1 = 0 := by simpa [ga, z, n] using congrFun o y
  have s : ∀ u, ∑ ζ, (a.2 ζ).1 u = 0 := fun u => by
    let w : O := ⟨_, (Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)).conj_mem (ι y) y.2 u⟩
    have t := congrFun o w
    rw [ga, a1, zero_mul, zero_add, Finset.sum_congr rfl (g := fun ζ => -(ψ (ι y) - 1) * (a.2 ζ).1 u) fun ζ _ => ?_, ← Finset.mul_sum] at t
    · exact (mul_eq_zero.1 t).resolve_left (neg_ne_zero.2 n)
    · have := c ζ (ι w) u
      rw [show ι w * u = u * ι y from inv_mul_cancel_right _ _, c, z, v, show ψ (ι w) = ψ (ι y) by rw [show ι w = u * ι y * u⁻¹ from rfl, map_mul, map_mul, mul_right_comm, ← map_mul]; simp] at this
      linear_combination -this
  refine Prod.ext a1 (funext fun ζ => Subtype.ext (funext fun u => ?_))
  refine Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom U ℂ_[p]).comp (fun ζ : charactersTrivialOnSubgroup p h.2.1 => ψ * ζ.1) fun s t e => Subtype.ext ?_) (fun ζ => (a.2 ζ).1 u) (funext fun t => ?_) ζ
  · simpa only [← mul_assoc, inverseChar_mul_self, one_mul] using congrArg (inverseCharacterHom ψ * ·) e
  · have := s (t * u)
    simp only [c, Finset.sum_add_distrib, s, zero_add] at this
    simpa [mul_comm] using this
theorem sum_trivialOn_characters_orthogonality [Fintype (charactersTrivialOnSubgroup p h.2.1)] (y : U) : (y.1 ∈ O → ∑ ζ : charactersTrivialOnSubgroup p h.2.1, ζ.1 y = O.relIndex U) ∧ (y.1 ∉ O → ∑ ζ : charactersTrivialOnSubgroup p h.2.1, ζ.1 y = 0) := by
  refine ⟨fun m => ?_, fun m => ?_⟩
  · rw [Finset.sum_congr rfl fun ζ _ => trivialCharacter_apply_eq_one_of_mem h ζ m, ← (card_characters_eq_relIndex_and_separate (p := p) h).1]
    simp
  · obtain ⟨ζ, n⟩ := (card_characters_eq_relIndex_and_separate (p := p) h).2 y m
    have := Fintype.sum_bijective (fun t : charactersTrivialOnSubgroup p h.2.1 => (⟨t.1 * ζ.1, (mul_trivialOn_comp_inclusion h _ _).trans t.2⟩ : charactersTrivialOnSubgroup p h.2.1)) (Finite.injective_iff_bijective.1 fun s t e => Subtype.ext (by
      have := congrArg (· * inverseCharacterHom ζ.1) (show s.1 * ζ.1 = t.1 * ζ.1 from congrArg Subtype.val e)
      simpa only [mul_assoc, mul_comm ζ.1, inverseChar_mul_self, mul_one] using this)) (fun t => t.1 y * ζ.1 y) (·.1 y) fun _ => rfl
    rw [← Finset.sum_mul] at this
    exact by_contra fun o => n (mul_left_cancel₀ o (this.trans (mul_one _).symm))
theorem coboundaries_sup_up_cocycles_eq {ψ : Pt p U} (k : Continuous ψ) : TwistedCoboundaries (ψ.comp (Subgroup.inclusion h.2.1)) ⊔ up h.2.1 ContinuousTwistedCocycles ψ = ContinuousTwistedCocycles (ψ.comp (Subgroup.inclusion h.2.1)) := by
  have := finite_characters_trivial_on_subgroup (p := p) h
  have := Fintype.ofFinite (charactersTrivialOnSubgroup p h.2.1)
  have := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  have o : Continuous (Subgroup.inclusion h.2.1) := continuous_inclusion h.2.1
  refine le_antisymm (sup_le (bc_le_zc (k.comp o)) (iSup₂_le fun ζ z => ?_)) fun c m => ?_
  · rintro _ ⟨c, m, rfl⟩
    have := comp_mem_zc_comp o m
    rwa [mul_trivialOn_comp_inclusion h ψ ⟨ζ, z⟩] at this
  have i : ((O.subgroupOf U).index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (relIndex_ne_zero_of_isOpen₃ h.1)
  have m' : (fun y : O.subgroupOf U => c ⟨y, y.2⟩) ∈ ContinuousTwistedCocycles (ψ.comp (O.subgroupOf U).subtype) :=
    mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun a b => (mem_Zc_iff_continuous_cocycle.1 m).2 ⟨a, a.2⟩ ⟨b, b.2⟩⟩
  obtain ⟨b, m, a, e⟩ := sh_holds U ℂ_[p] (O.subgroupOf U) (charactersTrivialOnSubgroup p h.2.1) ψ (·.1) (.mk0 _ i) (h.1.preimage continuous_subtype_val) k rfl (relIndex_ne_zero_of_isOpen₃ h.1) (fun ζ y m => trivialCharacter_apply_eq_one_of_mem h ζ m) (sum_trivialOn_characters_orthogonality h) _ m'
  convert add_mem (mem_sup_right (sum_mem (t := Finset.univ) fun (ζ : charactersTrivialOnSubgroup p h.2.1) _ => comp_inclusion_mem_up (M := ContinuousTwistedCocycles) h ζ (m ζ))) (mem_sup_left (smul_mem _ a (sub_one_mem_bc (ψ.comp (Subgroup.inclusion h.2.1))))) using 1
  ext u
  simpa using e ⟨Subgroup.inclusion h.2.1 u, u.2⟩
end ProPGrothendieck.VirtuallySolubleAction
