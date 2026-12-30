import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Module Submodule
open scoped Classical
section
variable {A J : Type} [CommRing A] [IsDomain A]
theorem finrank_range_add_finrank_ker_eq {M N : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) : finrank A (LinearMap.range f) + finrank A (LinearMap.ker f) = finrank A M := by
  rw [← f.quotKerEquivRange.finrank_eq, finrank_quotient_add_finrank]
theorem finrank_map_add_finrank_inf_ker₂ {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (S : Submodule A M) [Module.Finite A S] (f : M →ₗ[A] N) : finrank A (S.map f) + finrank A ↥(S ⊓ LinearMap.ker f) = finrank A S := by
  rw [← finrank_range_add_finrank_ker_eq (f.domRestrict S), LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← map_comap_subtype, finrank_map_subtype_eq]
theorem finrank_eq_finrank_inf_ker_proj_add_one (S : Submodule A (J → A)) [Module.Finite A S] {w j} (m : w ∈ S) (n : w j ≠ 0) : finrank A S = finrank A ↥(S ⊓ LinearMap.ker (LinearMap.proj j : _ →ₗ[A] A)) + 1 := by
  rw [← finrank_map_add_finrank_inf_ker₂ S (LinearMap.proj j : _ →ₗ[A] A), add_comm]
  exact congrArg _ (((finrank_le _).trans_eq (finrank_self A)).antisymm (Nat.pos_of_ne_zero fun z => n ((finrank_eq_zero.1 z).le (mem_map_of_mem m))))
theorem exists_smul_mem_of_le_of_finrank_le {M : Type} [AddCommGroup M] [Module A M] {S T : Submodule A M} [Module.Finite A T] (h : S ≤ T) (e : finrank A T ≤ finrank A S) {s} (m : s ∈ T) : ∃ a : A, a ≠ 0 ∧ a • s ∈ S := by
  have := finrank_map_add_finrank_inf_ker₂ T S.mkQ
  rw [ker_mkQ, inf_eq_right.2 h] at this
  obtain ⟨a, n, z⟩ := finrank_eq_zero_iff.1 (show finrank A (T.map S.mkQ) = 0 by omega) ⟨_, mem_map_of_mem m⟩
  exact ⟨a, n, (Quotient.mk_eq_zero S).1 (congrArg Subtype.val z)⟩
variable {C : Type} [Field C]
def vs (e : A →+* C) (W : Submodule A (J → A)) : Submodule C (J → C) := span C ((e ∘ ·) '' (W : Set (J → A)))
omit [IsDomain A]
theorem comp_mem_valueSpan (e : A →+* C) {W : Submodule A (J → A)} {s} (m : s ∈ W) : e ∘ s ∈ vs e W := subset_span ⟨s, m, rfl⟩
theorem valueSpan_span (e : A →+* C) (T : Set (J → A)) : vs e (span A T) = span C ((e ∘ ·) '' T) := by
  refine (span_le.2 ?_).antisymm (span_mono (Set.image_mono subset_span))
  rintro _ ⟨s, m, rfl⟩
  show e ∘ s ∈ span C ((e ∘ ·) '' T)
  induction m using span_induction with
  | mem s m => exact subset_span ⟨s, m, rfl⟩
  | zero => convert zero_mem (span C _) using 1; ext; simp
  | add _ _ _ _ a b => convert add_mem a b using 1; ext; simp
  | smul a _ _ b => convert smul_mem _ (e a) b using 1; ext; simp
theorem valueSpan_sup (e : A →+* C) (W W' : Submodule A (J → A)) : vs e (W ⊔ W') = vs e W ⊔ vs e W' := by rw [← span_eq W, ← span_eq W', ← span_union, valueSpan_span, valueSpan_span, valueSpan_span, Set.image_union, span_union]
instance finite_valueSpan (e : A →+* C) (W : Submodule A (J → A)) [h : Module.Finite A W] : Module.Finite C (vs e W) := by
  obtain ⟨T, rfl⟩ := Module.Finite.iff_fg.1 h
  exact valueSpan_span e _ ▸ .span_of_finite _ (T.finite_toSet.image _)
theorem finrank_valueSpan_eq_off_hypersurface [IsDomain A] [IsNoetherianRing A] {f : A} (P : (Ideal.span {f}).IsPrime) (W : Submodule A (J → A)) [Module.Finite A W] (h : f = 0 ∨ ∀ t, f • t ∈ W → t ∈ W) :
    ∃ d, ¬ f ∣ d ∧ ∀ e : A →+* C, e d ≠ 0 → finrank C (vs e W) = finrank A W := by
  have u : ¬ f ∣ 1 := fun o => P.ne_top (Ideal.span_singleton_eq_top.2 (isUnit_of_dvd_one o))
  induction r : finrank A W using Nat.strong_induction_on generalizing W with | _ r ih
  subst r
  by_cases z : ∀ w ∈ W, ∀ j, f ∣ w j
  · obtain rfl : W = ⊥ := h.elim (fun o => eq_bot_iff.2 fun w m => funext fun j => by simpa [o] using z w m j) fun o => by
      obtain ⟨a, b, c⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (Ideal.span {f}) W (Module.Finite.iff_fg.1 ‹_›) fun w m => by
        choose t k using z w m
        have : w = f • t := funext k
        exact this ▸ smul_mem_smul (Ideal.mem_span_singleton_self f) (o t (this ▸ m))
      exact eq_bot_iff.2 fun w m => (smul_eq_zero.1 (c w m)).resolve_left (by rintro rfl; exact u (by simpa [Ideal.mem_span_singleton] using b))
    exact ⟨1, u, fun e _ => by rw [finrank_bot, ← span_empty, valueSpan_span, Set.image_empty, span_empty, finrank_bot]⟩
  push Not at z
  obtain ⟨w, m, j, n⟩ := z
  have k := finrank_eq_finrank_inf_ker_proj_add_one W m (j := j) fun o => n (o ▸ dvd_zero f)
  have : Module.Finite A ↥(W ⊓ LinearMap.ker (LinearMap.proj j : _ →ₗ[A] A)) := .of_injective _ (inclusion_injective inf_le_left)
  obtain ⟨d, a, b⟩ := ih _ (by omega) (W ⊓ LinearMap.ker (LinearMap.proj j : _ →ₗ[A] A)) ((em (f = 0)).imp_right fun o t l => ⟨h.resolve_left o t l.1, by simpa [o] using l.2⟩) rfl
  refine ⟨d * w j, fun o => (P.mem_or_mem (Ideal.mem_span_singleton.2 o)).elim (a ∘ Ideal.mem_span_singleton.1) (n ∘ Ideal.mem_span_singleton.1), fun e o => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at o
  rw [k, ← b e o.1, finrank_eq_finrank_inf_ker_proj_add_one _ (comp_mem_valueSpan e m) o.2]
  suffices vs e W ⊓ LinearMap.ker (LinearMap.proj j : _ →ₗ[C] C) = vs e (W ⊓ LinearMap.ker (LinearMap.proj j : _ →ₗ[A] A)) by rw [this]
  · refine le_antisymm (fun v l => ?_) (span_le.2 (by rintro _ ⟨s, l, rfl⟩; exact ⟨comp_mem_valueSpan e l.1, (congrArg e l.2).trans (map_zero e)⟩))
    have := (span_le (p := (vs e (W ⊓ LinearMap.ker (LinearMap.proj j : _ →ₗ[A] A))).comap (e (w j) • LinearMap.id - (LinearMap.proj j : _ →ₗ[C] C).smulRight (e ∘ w)))).2 (by
      rintro _ ⟨s, l, rfl⟩
      refine mem_comap.2 ?_
      convert comp_mem_valueSpan e (W := W ⊓ LinearMap.ker (LinearMap.proj j : _ →ₗ[A] A)) (s := w j • s - s j • w) ⟨sub_mem (smul_mem _ _ l) (smul_mem _ _ m), by simp [mul_comm]⟩ using 1
      ext; simp) l.1
    simpa [show v j = 0 from l.2, smul_mem_iff _ o.2] using this
theorem valueSpan_inf_ker_off_hypersurface [IsDomain A] [IsNoetherianRing A] {J' : Type} (W : Submodule A (J → A)) [Module.Finite A W] (T : (J → A) →ₗ[A] J' → A) :
    ∃ d ≠ 0, ∀ e : A →+* C, e d ≠ 0 → ∀ T' : (J → C) →ₗ[C] J' → C, (∀ s ∈ W, T' (e ∘ s) = e ∘ T s) → vs e (W ⊓ LinearMap.ker T) = vs e W ⊓ LinearMap.ker T' := by
  have P : (Ideal.span {(0 : A)}).IsPrime := by simpa using Ideal.isPrime_bot
  have : Module.Finite A ↥(W ⊓ LinearMap.ker T) := .of_injective _ (inclusion_injective inf_le_left)
  obtain ⟨a, a0, h1⟩ := finrank_valueSpan_eq_off_hypersurface (C := C) P W (.inl rfl)
  obtain ⟨b, b0, h2⟩ := finrank_valueSpan_eq_off_hypersurface (C := C) P (W ⊓ LinearMap.ker T) (.inl rfl)
  obtain ⟨c, c0, h3⟩ := finrank_valueSpan_eq_off_hypersurface (C := C) P (W.map T) (.inl rfl)
  refine ⟨a * b * c, by simp_all, fun e o T' h => eq_of_le_of_finrank_eq (span_le.2 (by rintro _ ⟨s, l, rfl⟩; exact ⟨comp_mem_valueSpan e l.1, (h s l.1).trans (by rw [show T s = 0 from l.2]; ext; simp)⟩)) ?_⟩
  simp only [map_mul, mul_ne_zero_iff] at o
  have := finrank_map_add_finrank_inf_ker₂ (vs e W) T'
  rw [show (vs e W).map T' = vs e (W.map T) by rw [vs, vs, map_span, map_coe, Set.image_image, Set.image_image, Set.image_congr h], h1 e o.1.1, h3 e o.2, ← finrank_map_add_finrank_inf_ker₂ W T, ← h2 e o.1.2] at this
  omega
end
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {R R' : Pt p V → Prop} {S : Set (Pt p V)}
theorem mul_mem_boundedFunctions {a b : Pt p V → ℂ_[p]} (h : a ∈ BoundedCharacterFunctions p V) (h' : b ∈ BoundedCharacterFunctions p V) : a * b ∈ BoundedCharacterFunctions p V := by
  refine (span_le (p := (BoundedCharacterFunctions p V).comap (LinearMap.mulRight _ b))).2 ?_ h
  rintro a ⟨s, k⟩
  refine (span_le (p := (BoundedCharacterFunctions p V).comap (LinearMap.mulLeft _ a))).2 ?_ h'
  rintro b ⟨t, l⟩
  refine subset_span ⟨fun n => (s n).sum fun y c => c • (t n).mapDomain (y * ·), fun ψ c => ((k ψ c).mul (l ψ c)).congr fun n => ?_⟩
  rw [Finsupp.sum_sum_index (by simp) (by simp [add_mul]), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun y _ => ?_
  rw [Finsupp.sum_smul_index' (by simp), Finsupp.sum_mapDomain_index (by simp) (by simp [mul_add, add_mul]), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun z _ => by simp; ring
theorem character_apply_mem_boundedFunctions (y : V) : (fun ψ : Pt p V => ψ y) ∈ BoundedCharacterFunctions p V := subset_span ⟨fun _ => .single y 1, fun _ _ => by simp⟩
theorem exists_boundedFunction_eq_value (f : Br p V) : ∃ φ ∈ BoundedCharacterFunctions p V, ∀ Ψ : ContinuousCharacterPoint p V, φ Ψ.1 = vl Ψ f := by
  obtain ⟨f, m⟩ := f
  induction m using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨φ, m, rfl⟩ := h; exact ⟨φ, m, fun _ => rfl⟩
  | algebraMap a => exact ⟨_, smul_mem _ a (character_apply_mem_boundedFunctions 1), fun Ψ => by simp [Algebra.smul_def]; rfl⟩
  | add _ _ _ _ a b => obtain ⟨_, a, c⟩ := a; obtain ⟨_, b, d⟩ := b; exact ⟨_, add_mem a b, fun Ψ => congrArg₂ (· + ·) (c Ψ) (d Ψ)⟩
  | mul _ _ _ _ a b => obtain ⟨_, a, c⟩ := a; obtain ⟨_, b, d⟩ := b; exact ⟨_, mul_mem_boundedFunctions a b, fun Ψ => congrArg₂ (· * ·) (c Ψ) (d Ψ)⟩
def bq {φ : Pt p V → ℂ_[p]} (h : φ ∈ BoundedCharacterFunctions p V) : Br p V := ⟨φ ∘ Subtype.val, Algebra.subset_adjoin ⟨φ, h, rfl⟩⟩
theorem mem_Bf_iff_comp_val_mem_Br (φ) : φ ∈ BoundedCharacterFunctions p V ↔ φ ∘ Subtype.val ∈ Br p V := ⟨fun h => (bq h).2, fun h => (exists_boundedFunction_eq_value ⟨_, h⟩).elim fun _ a => mem_boundedFunctions_congr a.1 fun ψ c => (a.2 ⟨ψ, c⟩).symm⟩
theorem Ti_iff_exists_nonvanishing_function : HoldsOffThinSubset S R ↔ ∃ f : Br p V, (∃ Ψ : ContinuousCharacterPoint p V, Ψ.1 ∈ S ∧ vl Ψ f ≠ 0) ∧ ∀ Ψ : ContinuousCharacterPoint p V, Ψ.1 ∈ S → vl Ψ f ≠ 0 → R Ψ.1 :=
  ⟨fun ⟨_, m, ⟨ψ, a, c, n⟩, h⟩ => ⟨bq m, ⟨⟨ψ, c⟩, a, n⟩, fun Ψ b => h _ b Ψ.2⟩, fun ⟨f, ⟨Ψ, a, n⟩, h⟩ => let ⟨φ, m, k⟩ := exists_boundedFunction_eq_value f; ⟨φ, m, ⟨_, a, Ψ.2, k Ψ ▸ n⟩, fun ψ b c o => h ⟨ψ, c⟩ b (k ⟨ψ, c⟩ ▸ o)⟩⟩
theorem Br_ne_zero_iff_exists_value_ne_zero {f : Br p V} : f ≠ 0 ↔ ∃ Ψ, vl Ψ f ≠ 0 := ⟨fun n => not_forall.1 fun o => n (boundedFunctionRing_ext fun Ψ => by simp [o]), fun ⟨_, n⟩ o => n (by simp [o])⟩
theorem Th_iff_exists_ne_zero_function : HoldsOffThinSet R ↔ ∃ f : Br p V, f ≠ 0 ∧ ∀ Ψ : ContinuousCharacterPoint p V, vl Ψ f ≠ 0 → R Ψ.1 := by simp only [HoldsOffThinSet, Ti_iff_exists_nonvanishing_function, Br_ne_zero_iff_exists_value_ne_zero, Set.mem_univ, true_and, true_imp_iff]
theorem holdsOffThinSubset_mono (h : HoldsOffThinSubset S R) (k : ∀ ψ ∈ S, Continuous ψ → R ψ → R' ψ) : HoldsOffThinSubset S R' := h.imp fun _ a => ⟨a.1, a.2.1, fun ψ m c n => k ψ m c (a.2.2 ψ m c n)⟩
theorem Th_of_forall_continuous (k : ∀ ψ : Pt p V, Continuous ψ → R ψ) : HoldsOffThinSet R := Th_iff_exists_ne_zero_function.2 ⟨1, Br_ne_zero_iff_exists_value_ne_zero.2 ⟨⟨1, continuous_const⟩, by simp⟩, fun Ψ _ => k _ Ψ.2⟩
theorem exists_point_of_holdsOffThinSubset (h : HoldsOffThinSubset S R) : ∃ ψ ∈ S, Continuous ψ ∧ R ψ := let ⟨_, _, ⟨ψ, a, c, n⟩, k⟩ := h; ⟨ψ, a, c, k ψ a c n⟩
theorem Gp_univ_iff_value_injective {Ψ : ContinuousCharacterPoint p V} : IsGenericPointOf Set.univ Ψ.1 ↔ Function.Injective (vl Ψ) := by
  rw [injective_iff_map_eq_zero]
  exact ⟨fun h f o => by_contra fun n => h.2.2 (fun ψ => ∀ c, vl ⟨ψ, c⟩ f ≠ 0) (Th_iff_exists_ne_zero_function.2 ⟨f, n, fun _ a _ => a⟩) Ψ.2 o, fun h => ⟨trivial, Ψ.2, fun R k => (Th_iff_exists_ne_zero_function.1 k).elim fun f a => a.2 Ψ (mt (h f) a.1)⟩⟩
theorem Th_and_of_isDomain [IsDomain (Br p V)] (h : HoldsOffThinSet R) (h' : HoldsOffThinSet R') : HoldsOffThinSet fun ψ => R ψ ∧ R' ψ :=
  let ⟨f, a, b⟩ := Th_iff_exists_ne_zero_function.1 h
  let ⟨g, c, d⟩ := Th_iff_exists_ne_zero_function.1 h'
  Th_iff_exists_ne_zero_function.2 ⟨f * g, mul_ne_zero a c, fun Ψ n => by rw [map_mul, mul_ne_zero_iff] at n; exact ⟨b Ψ n.1, d Ψ n.2⟩⟩
theorem holdsOffThinSet_forall_finite [IsDomain (Br p V)] {I : Type} {T : Set I} (f : T.Finite) {R : I → Pt p V → Prop} (h : ∀ i ∈ T, HoldsOffThinSet (R i)) : HoldsOffThinSet fun ψ => ∀ i ∈ T, R i ψ := by
  induction T, f using Set.Finite.induction_on with
  | empty => exact Th_of_forall_continuous (by simp)
  | insert _ _ i => exact holdsOffThinSubset_mono (Th_and_of_isDomain (h _ (.inl rfl)) (i fun j m => h j (.inr m))) fun ψ _ _ => by simp
variable (p V) in
def uc : V →* Br p V := ⟨⟨fun y => bq (character_apply_mem_boundedFunctions y), boundedFunctionRing_ext fun Ψ => Ψ.1.map_one⟩, fun u v => boundedFunctionRing_ext fun Ψ => Ψ.1.map_mul u v⟩
end ProPGrothendieck.VirtuallySolubleAction
