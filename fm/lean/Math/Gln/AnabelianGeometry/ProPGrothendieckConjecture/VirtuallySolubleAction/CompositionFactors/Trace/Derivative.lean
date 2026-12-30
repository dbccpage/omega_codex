import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.MatrixRingKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module Submodule Function LinearMap ProPGrothendieck.IR
open scoped Classical
variable {C B M : Type} [Field C] [Ring B] [Algebra C B] [AddCommGroup M] [Module C M]
theorem trace_eq_sub_of_exact {P R : Type} [AddCommGroup P] [Module C P] [AddCommGroup R] [Module C R] [FiniteDimensional C M] {f : P →ₗ[C] M} {g : M →ₗ[C] R} (i : Injective f) (s : Surjective g) (e : Exact f g)
    {a : End C P} {b : End C M} {c : End C R} (h : b ∘ₗ f = f ∘ₗ a) (k : g ∘ₗ b = c ∘ₗ g) : trace C R c = trace C M b - trace C P a := by
  have := Module.Finite.of_injective f i
  have := Module.Finite.of_surjective g s
  obtain ⟨u, hu⟩ := g.exists_rightInverse_of_surjective (range_eq_top.2 s)
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (ker_eq_bot.2 i)
  have l : b = b ∘ₗ f ∘ₗ (r ∘ₗ (1 - u ∘ₗ g)) + b ∘ₗ u ∘ₗ g := LinearMap.ext fun v => by
    obtain ⟨w, o⟩ := (e (v - u (g v))).1 (by rw [map_sub, show g (u (g v)) = g v from LinearMap.congr_fun hu _, sub_self])
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, End.one_apply]
    rw [← o, show r (f w) = w from LinearMap.congr_fun hr _, o, ← map_add, sub_add_cancel]
  rw [l, map_add, ← LinearMap.comp_assoc, h, trace_comp_comm', ← LinearMap.comp_assoc g, trace_comp_comm' g, ← LinearMap.comp_assoc u, k, LinearMap.comp_assoc u, hu, LinearMap.comp_id,
    show (r ∘ₗ (1 - u ∘ₗ g)) ∘ₗ f ∘ₗ a = a from LinearMap.ext fun v => by simpa [e.apply_apply_eq_zero] using LinearMap.congr_fun hr (a v), add_sub_cancel_left]
variable (ρ : B →ₐ[C] End C M)
def isStableUnderAlgebra (W : Submodule C M) : Prop := ∀ x, ∀ c ∈ W, ρ x c ∈ W
def subquotientAnnihilator (T' T : Submodule C M) : Submodule C B := (T.compatibleMaps T').comap ρ.toLinearMap
def traceOnStableSubspace (W : Submodule C M) (x : B) : C := if h : isStableUnderAlgebra ρ W then trace C W ((ρ x).restrict (h x)) else 0
def isCoveringInFamily (𝒮 : Submodule C M → Prop) (T' T : Submodule C M) : Prop := 𝒮 T' ∧ 𝒮 T ∧ T' < T ∧ ∀ W, 𝒮 W → T' < W → W ≤ T → W = T
variable {ρ} {T' T S' S A Z : Submodule C M} {𝒮 : Submodule C M → Prop} {x : B}
theorem mem_subquotientAnnihilator_iff : x ∈ subquotientAnnihilator ρ T' T ↔ ∀ c ∈ T, ρ x c ∈ T' := Iff.rfl
theorem trace_quotient_eq_traceOnStableSubspace_sub {R : Type} [AddCommGroup R] [Module C R] [FiniteDimensional C T] (h' : isStableUnderAlgebra ρ T') (h : isStableUnderAlgebra ρ T) (l : T' ≤ T) {g : T →ₗ[C] R} (s : Surjective g) (e : ∀ c, g c = 0 ↔ c.1 ∈ T') {a : End C R}
    (k : ∀ c, a (g c) = g ⟨_, h x _ c.2⟩) : trace C R a = traceOnStableSubspace ρ T x - traceOnStableSubspace ρ T' x := by
  rw [traceOnStableSubspace, traceOnStableSubspace, dif_pos h, dif_pos h']
  exact trace_eq_sub_of_exact (inclusion_injective l) s (fun c => (e c).trans ⟨fun m => ⟨⟨c, m⟩, rfl⟩, fun ⟨d, o⟩ => o ▸ d.2⟩) rfl (LinearMap.ext fun c => (k c).symm)
variable [FiniteDimensional C Z] (hS : ∀ W, 𝒮 W ↔ A ≤ W ∧ W ≤ Z ∧ isStableUnderAlgebra ρ W)
include hS
theorem isCoveringInFamily_induction {P : Submodule C M → Prop} (st : ∀ T' T, isCoveringInFamily 𝒮 T' T → P T' → P T) (t : 𝒮 T) (t' : 𝒮 T') (l : T' ≤ T) (h : P T') : P T := by
  have fd W (w : 𝒮 W) : FiniteDimensional C W := finiteDimensional_of_le ((hS W).1 w).2.1
  induction r : finrank C T - finrank C T' using Nat.strong_induction_on generalizing T' with | _ r ih
  obtain rfl | l := l.eq_or_lt
  · exact h
  obtain ⟨W, ⟨w, a, b⟩, m⟩ := exists_minimalFor_of_wellFoundedLT (fun W => 𝒮 W ∧ T' < W ∧ W ≤ T) (fun W => finrank C W) ⟨T, t, l, le_rfl⟩
  have := fd W w
  have := fd T t
  have := finrank_lt_finrank_of_lt a
  have := finrank_mono b
  exact ih _ (by omega) w b (st _ _ ⟨t', w, a, fun U u c d => eq_of_le_of_finrank_le d (m ⟨u, c, d.trans b⟩ (finrank_mono d))⟩ h) rfl
variable [IsAlgClosed C]
theorem exists_subquotient_action_trace_eq_sub (h : isCoveringInFamily 𝒮 T' T) : ∃ (_ : FiniteDimensional C (T.map T'.mkQ)) (_ : Nontrivial (T.map T'.mkQ)) (π : B →ₐ[C] End C (T.map T'.mkQ)), Surjective π ∧ ∀ x, (x ∈ subquotientAnnihilator ρ T' T ↔ π x = 0) ∧
    ∀ a : End C (T.map T'.mkQ), ((∀ c (m : c ∈ T), (a ⟨_, c, m, rfl⟩).1 = T'.mkQ (ρ x c)) ↔ a = π x) ∧ trace C _ (π x) = traceOnStableSubspace ρ T x - traceOnStableSubspace ρ T' x := by
  obtain ⟨a', -, s'⟩ := (hS _).1 h.1
  obtain ⟨-, z, s⟩ := (hS _).1 h.2.1
  have := finiteDimensional_of_le z
  have ex {a b : End C (T.map T'.mkQ)} (e : ∀ c (m : c ∈ T), (a ⟨_, c, m, rfl⟩).1 = (b ⟨_, c, m, rfl⟩).1) : a = b := LinearMap.ext (by rintro ⟨_, c, m, rfl⟩; exact Subtype.ext (e c m))
  let π : B →ₐ[C] End C (T.map T'.mkQ) := ⟨⟨⟨⟨fun x => (T'.mapQ T' (ρ x) (s' x)).restrict (by rintro _ ⟨c, m, rfl⟩; exact ⟨_, s x c m, rfl⟩), ex fun c m => congrArg T'.mkQ (by simp)⟩,
    fun x y => ex fun c m => congrArg T'.mkQ (by simp)⟩, ex fun c m => congrArg T'.mkQ (by simp), fun x y => ex fun c m => congrArg T'.mkQ (by simp)⟩, fun a => ex fun c m => congrArg T'.mkQ (by simp)⟩
  obtain ⟨c, m, n⟩ := SetLike.exists_of_lt h.2.2.1
  refine ⟨inferInstance, ⟨⟨_, c, m, rfl⟩, 0, fun o => n ((Quotient.mk_eq_zero _).1 (congrArg Subtype.val o))⟩, π, range_eq_top.1 ((span_eq (LinearMap.range π.toLinearMap)).symm.trans (span_eq_top_of_irreducible_monoid ⟨1, map_one π⟩
    (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x * y, map_mul π x y⟩) fun W w => ?_)), fun x => ⟨⟨fun j => ex fun c m => (Quotient.mk_eq_zero _).2 (j m),
      fun j => mem_subquotientAnnihilator_iff.2 fun c m => (Quotient.mk_eq_zero T').1 (congrArg Subtype.val (LinearMap.congr_fun j ⟨_, c, m, rfl⟩))⟩, fun a => ⟨⟨fun o => ex o, fun o _ _ => o ▸ rfl⟩,
      trace_quotient_eq_traceOnStableSubspace_sub s' s h.2.2.1.le (g := T'.mkQ.submoduleMap T) (submoduleMap_surjective _ _) (fun c => Subtype.ext_iff.trans (Quotient.mk_eq_zero _)) fun _ => rfl⟩⟩⟩
  have l : T' ≤ T ⊓ (W.map (Submodule.subtype _)).comap T'.mkQ := le_inf h.2.2.1.le (le_comap_mkQ _ _)
  refine l.eq_or_lt.imp (fun e => eq_bot_iff.2 ?_) fun e => eq_top_iff.2 ?_
  · rintro ⟨_, c, m, rfl⟩ u
    exact Subtype.ext ((Quotient.mk_eq_zero _).2 (e.ge ⟨m, _, u, rfl⟩))
  · rintro ⟨_, c, m, rfl⟩ -
    obtain ⟨-, d, u, v⟩ := (h.2.2.2 _ ((hS _).2 ⟨a'.trans l, inf_le_left.trans z, fun x c ⟨m, d, u, v⟩ => ⟨s x c m, _, w _ ⟨x, rfl⟩ d u, by rw [show d = ⟨_, c, m, rfl⟩ from Subtype.ext v]; rfl⟩⟩) e inf_le_left).ge m
    exact (show d = ⟨_, c, m, rfl⟩ from Subtype.ext v) ▸ u
theorem isMatrixRingKernel_subquotientAnnihilator (h : isCoveringInFamily 𝒮 T' T) : isMatrixRingKernel (subquotientAnnihilator ρ T' T) := let ⟨a, b, π, s, k⟩ := exists_subquotient_action_trace_eq_sub hS h; ⟨_, _, _, a, b, π, s, fun x => (k x).1⟩
theorem subquotientAnnihilator_eq_iff_trace_eq {A' Z' : Submodule C M} {𝒮'} [FiniteDimensional C Z'] (hS' : ∀ W, 𝒮' W ↔ A' ≤ W ∧ W ≤ Z' ∧ isStableUnderAlgebra ρ W) (h : isCoveringInFamily 𝒮 S' S) (h' : isCoveringInFamily 𝒮' T' T) :
    subquotientAnnihilator ρ S' S = subquotientAnnihilator ρ T' T ↔ ∀ x, traceOnStableSubspace ρ S x - traceOnStableSubspace ρ S' x = traceOnStableSubspace ρ T x - traceOnStableSubspace ρ T' x := by
  obtain ⟨_, _, π, s, k⟩ := exists_subquotient_action_trace_eq_sub hS h
  obtain ⟨_, _, π', s', k'⟩ := exists_subquotient_action_trace_eq_sub hS' h'
  simp only [← fun x => ((k x).2 0).2, ← fun x => ((k' x).2 0).2]
  refine ⟨fun e x => ?_, fun e => Submodule.ext fun x => ?_⟩
  · have o : RingHom.ker π = RingHom.ker π' := Ideal.ext fun x => (k x).1.symm.trans (e ▸ (k' x).1)
    rw [← trace_map ((Ideal.quotientKerAlgEquivOfSurjective s).symm.trans ((Ideal.quotientEquivAlgOfEq C o).trans (Ideal.quotientKerAlgEquivOfSurjective s'))) (π x), AlgEquiv.trans_apply,
      (AlgEquiv.symm_apply_eq _).2 (show π x = Ideal.quotientKerAlgEquivOfSurjective s (Ideal.Quotient.mk _ x) from rfl)]
    rfl
  · rw [(k x).1, (k' x).1]
    exact ⟨fun o => eq_zero_of_trace_mul_eq_zero (s'.forall.2 fun y => by rw [← map_mul, ← e, map_mul, o, mul_zero, map_zero]), fun o => eq_zero_of_trace_mul_eq_zero (s.forall.2 fun y => by rw [← map_mul, e, map_mul, o, mul_zero, map_zero])⟩
variable (a : 𝒮 A) (z : 𝒮 Z)
include a z
theorem exists_one_on_step_annihilating_others (h : isCoveringInFamily 𝒮 S' S) : ∃ e, 1 - e ∈ subquotientAnnihilator ρ S' S ∧ ∀ T' T, isCoveringInFamily 𝒮 T' T → subquotientAnnihilator ρ T' T ≠ subquotientAnnihilator ρ S' S → e ∈ subquotientAnnihilator ρ T' T := by
  have mu {T' T} (t : isCoveringInFamily 𝒮 T' T) {x y} (u : 1 - x ∈ subquotientAnnihilator ρ T' T) (v : 1 - y ∈ subquotientAnnihilator ρ T' T) : 1 - x * y ∈ subquotientAnnihilator ρ T' T := by
    simpa [mul_sub] using add_mem u (c0_tw (isMatrixRingKernel_subquotientAnnihilator hS t) v x).1
  obtain ⟨e, u, v⟩ := isCoveringInFamily_induction hS (P := fun W => ∃ e, 1 - e ∈ subquotientAnnihilator ρ S' S ∧ ∀ T' T, isCoveringInFamily 𝒮 T' T → subquotientAnnihilator ρ T' T ≠ subquotientAnnihilator ρ S' S → e ∈ subquotientAnnihilator ρ T' T ∨ ∃ y ∈ subquotientAnnihilator ρ A W, 1 - y ∈ subquotientAnnihilator ρ T' T) (fun W' W w ⟨e, u, v⟩ => by
    have k T' T (t : isCoveringInFamily 𝒮 T' T) (n : subquotientAnnihilator ρ T' T ≠ subquotientAnnihilator ρ W' W) : (∃ y ∈ subquotientAnnihilator ρ A W', 1 - y ∈ subquotientAnnihilator ρ T' T) → ∃ y ∈ subquotientAnnihilator ρ A W, 1 - y ∈ subquotientAnnihilator ρ T' T := fun ⟨y, b, c⟩ =>
      let ⟨d, f, g⟩ := c0_cm (isMatrixRingKernel_subquotientAnnihilator hS w) (isMatrixRingKernel_subquotientAnnihilator hS t) n; ⟨y * d, mem_subquotientAnnihilator_iff.2 fun c m => by rw [map_mul]; exact b (f m), mu t c g⟩
    by_cases n : subquotientAnnihilator ρ S' S = subquotientAnnihilator ρ W' W
    · exact ⟨e, u, fun T' T t o => (v _ _ t o).imp_right (k _ _ t (n ▸ o))⟩
    obtain ⟨d, f, g⟩ := c0_cm (isMatrixRingKernel_subquotientAnnihilator hS w) (isMatrixRingKernel_subquotientAnnihilator hS h) n
    exact ⟨e * d, mu h u g, fun T' T t o => (em (subquotientAnnihilator ρ T' T = subquotientAnnihilator ρ W' W)).elim (fun q => .inl (c0_tw (isMatrixRingKernel_subquotientAnnihilator hS t) (q ▸ f) e).1) fun q => (v _ _ t o).imp (fun r => (c0_tw (isMatrixRingKernel_subquotientAnnihilator hS t) r d).2) (k _ _ t q)⟩)
    z a ((hS _).1 z).1 ⟨1, by simp, fun _ _ _ _ => .inr ⟨1, mem_subquotientAnnihilator_iff.2 (by simp), by simp⟩⟩
  refine ⟨e, u, fun T' T t o => (v _ _ t o).resolve_right fun ⟨y, b, c⟩ => t.2.2.1.not_ge fun d m => ?_⟩
  simpa using add_mem (mem_subquotientAnnihilator_iff.1 c d m) (((hS _).1 t.1).1 (mem_subquotientAnnihilator_iff.1 b d (((hS _).1 t.2.1).2.1 m)))
theorem trace_derivative_mul_eq_zero_iff [CharZero C] (h : isCoveringInFamily 𝒮 S' S) (D : C →+ C) (δ : B →+ B) (lb : ∀ x y, δ (x * y) = x * δ y + δ x * y) {E : Submodule C M → B → C} (hE : ∀ W x, E W x = D (traceOnStableSubspace ρ W x) - traceOnStableSubspace ρ W (δ x)) :
    (∀ x y, (∀ T' T, isCoveringInFamily 𝒮 T' T → subquotientAnnihilator ρ T' T ≠ subquotientAnnihilator ρ S' S → x ∈ subquotientAnnihilator ρ T' T ∧ y ∈ subquotientAnnihilator ρ T' T) → E Z (x * y) - E A (x * y) = 0) ↔ ∀ x, E S x - E S' x = 0 := by
  have e0 {T' T} x : E T x - E T' x = D (traceOnStableSubspace ρ T x - traceOnStableSubspace ρ T' x) - (traceOnStableSubspace ρ T (δ x) - traceOnStableSubspace ρ T' (δ x)) := by rw [hE, hE, map_sub]; ring
  have e1 {T' T} (t : isCoveringInFamily 𝒮 T' T) : (∀ x y, E T (x + y) - E T' (x + y) = E T x - E T' x + (E T y - E T' y)) ∧ ∀ x ∈ subquotientAnnihilator ρ T' T, ∀ y ∈ subquotientAnnihilator ρ T' T, E T (x * y) - E T' (x * y) = 0 := by
    obtain ⟨_, _, π, -, k⟩ := exists_subquotient_action_trace_eq_sub hS t
    simp only [e0, ← fun x => ((k x).2 0).2]
    exact ⟨fun x y => by simp only [map_add]; ring, fun x u y v => by simp [lb, (k x).1.1 u, (k y).1.1 v]⟩
  have e2 x y (i : ∀ T' T, isCoveringInFamily 𝒮 T' T → subquotientAnnihilator ρ T' T ≠ subquotientAnnihilator ρ S' S → x ∈ subquotientAnnihilator ρ T' T ∧ y ∈ subquotientAnnihilator ρ T' T) : E Z (x * y) - E A (x * y) = 0 ↔ E S (x * y) - E S' (x * y) = 0 := by
    have k {W' W} (w' : 𝒮 W') (w : 𝒮 W) (l : W' ≤ W) := isCoveringInFamily_induction hS (P := fun W => ∃ n : ℕ, E W (x * y) - E W' (x * y) = n * (E S (x * y) - E S' (x * y))) (fun T' T t ⟨n, o⟩ => by
      by_cases q : subquotientAnnihilator ρ T' T = subquotientAnnihilator ρ S' S
      · have := e0 (T' := T') (T := T) (x * y)
        simp only [(subquotientAnnihilator_eq_iff_trace_eq hS hS t h).1 q, ← e0] at this
        exact ⟨n + 1, by push_cast; linear_combination this + o⟩
      · exact ⟨n, by linear_combination (e1 t).2 x (i _ _ t q).1 y (i _ _ t q).2 + o⟩) w w' l ⟨0, by simp⟩
    obtain ⟨m, u⟩ := k a h.1 ((hS _).1 h.1).1
    obtain ⟨n, v⟩ := k h.2.1 z ((hS _).1 h.2.1).2.1
    rw [show E Z (x * y) - E A (x * y) = (m + n + 1 : ℕ) * (E S (x * y) - E S' (x * y)) by push_cast; linear_combination u + v, mul_eq_zero_iff_left (Nat.cast_ne_zero.2 (by omega))]
  refine ⟨fun H x => ?_, fun H x y i => (e2 x y i).2 (H _)⟩
  obtain ⟨e, u, v⟩ := exists_one_on_step_annihilating_others hS a z h
  have i T' T t o := (⟨(c0_tw (isMatrixRingKernel_subquotientAnnihilator hS t) (v T' T t o) x).1, (c0_tw (isMatrixRingKernel_subquotientAnnihilator hS t) (v T' T t o) (3 - 2 * e)).2⟩ : _ ∧ _)
  rw [show x = x * e * (e * (3 - 2 * e)) + x * (1 - e) * ((1 - e) * (1 + 2 * e)) by noncomm_ring, (e1 h).1, (e2 _ _ i).1 (H _ _ i), (e1 h).2 _ (c0_tw (isMatrixRingKernel_subquotientAnnihilator hS h) u _).1 _ (c0_tw (isMatrixRingKernel_subquotientAnnihilator hS h) u _).2, add_zero]
end ProPGrothendieck.VirtuallySolubleAction
