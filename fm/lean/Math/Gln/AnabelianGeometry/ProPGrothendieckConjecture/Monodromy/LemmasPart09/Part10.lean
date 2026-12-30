import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.MainPart04

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.V
open IntermediateField Module Filter ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
theorem comp_mem_span_bot_of_comp_mem {p : ℕ} [Fact p.Prime] {A B : Type} [AddCommMonoid A] [Module ℂ_[p] A] [AddCommMonoid B] [Module ℂ_[p] B] (i : A →ₗ[ℂ_[p]] B) (q : B →ₗ[ℂ_[p]] A) {S : Set (End ℂ_[p] A)} {T : Set (End ℂ_[p] B)} (h : ∀ a ∈ S, i ∘ₗ a ∘ₗ q ∈ T) :
    ∀ a ∈ Submodule.span (⊥ : Subfield ℂ_[p]) S, i ∘ₗ a ∘ₗ q ∈ Submodule.span (⊥ : Subfield ℂ_[p]) T :=
  (Submodule.span_le (p := (Submodule.span _ T).comap ((LinearMap.llcomp _ _ _ _ i ∘ₗ LinearMap.lcomp ℂ_[p] _ q).restrictScalars (⊥ : Subfield ℂ_[p])))).2 fun a m => Submodule.subset_span (h a m)
theorem conj_mem_span_of_conj_mem {p : ℕ} [Fact p.Prime] {A B : Type} [AddCommMonoid A] [Module ℂ_[p] A] [AddCommMonoid B] [Module ℂ_[p] B] (Θ : A ≃ₗ[ℂ_[p]] B) {S : Set (End ℂ_[p] A)} {T : Set (End ℂ_[p] B)} (h : ∀ a ∈ S, Θ.conj a ∈ T) :
    ∀ a ∈ Submodule.span (⊥ : Subfield ℂ_[p]) S, Θ.conj a ∈ Submodule.span (⊥ : Subfield ℂ_[p]) T := comp_mem_span_bot_of_comp_mem Θ.toLinearMap Θ.symm.toLinearMap h
theorem commute_and_trace_comp_retract {k A B : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [Module.Finite k A] [Module.Finite k B] {i : A →ₗ[k] B} {q : B →ₗ[k] A} {b ρ : End k A} {ρ' : End k B} (a1 : q ∘ₗ i = .id)
    (h : q ∘ₗ ρ' = ρ ∘ₗ q ∧ ρ' ∘ₗ i = i ∘ₗ ρ) {t} (h3 : Commute b ρ ∧ t = LinearMap.trace _ _ (b * ρ)) : Commute (i ∘ₗ b ∘ₗ q) ρ' ∧ t = LinearMap.trace _ _ ((i ∘ₗ b ∘ₗ q) * ρ') :=
  have c : (i ∘ₗ b ∘ₗ q) * ρ' = i ∘ₗ (b * ρ) ∘ₗ q := congrArg (i ∘ₗ b ∘ₗ ·) h.1
  ⟨c.trans ((congrArg (i ∘ₗ · ∘ₗ q) h3.1).trans (congrArg (· ∘ₗ b ∘ₗ q) h.2.symm)), by
    rw [h3.2, c, LinearMap.trace_comp_comm', LinearMap.comp_assoc, a1, LinearMap.comp_id]⟩
theorem commute_and_trace_conj {k A B : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] (Θ : A ≃ₗ[k] B) {b ρ : End k A} {t} (h : Commute b ρ ∧ t = LinearMap.trace _ _ (b * ρ)) :
    Commute (Θ.conj b) (Θ.conj ρ) ∧ t = LinearMap.trace _ _ (Θ.conj b * Θ.conj ρ) :=
  have m : ∀ a b, Θ.conj (a * b) = Θ.conj a * Θ.conj b := fun a b => Θ.conj_comp b a
  ⟨(m _ _).symm.trans ((congrArg _ h.1).trans (m _ _)), by
    rw [← m, LinearMap.trace_conj', h.2]⟩
theorem exists_smoothCurveAction_trace_eq {p : ℕ} [Fact p.Prime] {κ F Γ : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] [IsAlgClosed F] [Group Γ] [TopologicalSpace Γ] {ϖ : Γ → κ → κ} {f : Γ → ℂ_[p]}
    (tr : ∀ (F' : Type) [Field F'] [Algebra κ F'] [IsAlgClosed F'], Algebra.trdeg κ F' = 1 → Algebra.trdeg κ F = 1) (h : IsCorrespondenceTrace₂ ϖ f) :
    ∃ (r : ℕ) (C : Fin r → IntermediateField κ F) (ρ : _) (B : _), IsSmoothCurveAction C ϖ ρ ∧ B ∈ Submodule.span (⊥ : Subfield ℂ_[p]) (AbsoluteGenusZero.CurveCorrespondenceOperators p C) ∧ ∀ e, Commute B (ρ e) ∧ f e = LinearMap.trace _ _ (B * ρ e) := by
  obtain ⟨F', _, _, _, r, C, ρ, B, h1, h2, h3⟩ := h
  cases r with
  | zero => exact ⟨0, nofun, 0, 0, ⟨1, 1, nofun, fun _ => nofun⟩, zero_mem _, fun e => ⟨.zero_left _, by rw [(h3 e).2, Subsingleton.elim B 0]; simp⟩⟩
  | succ r =>
    have cv := (h1.choose_spec.choose_spec.1 0).1
    have := cv.2.2.2.1
    have t : Algebra.trdeg κ F' = 1 := trdeg_eq_of_isAlgebraic_intermediate (C 0) ▸ cv.2.1
    obtain ⟨φ⟩ := nonempty_algEquiv_of_trdeg_eq_one t (tr F' t)
    obtain ⟨C', Θ, k1, k2⟩ := exists_linearEquiv_isSmoothCurveAction_conj φ (tr F' t) h1
    exact ⟨_, C', _, Θ.conj B, k1, conj_mem_span_of_conj_mem Θ k2 B h2, fun e => commute_and_trace_conj Θ (h3 e)⟩
theorem exists_algClosed_trdeg_eq_one (κ : Type) [Field κ] [IsAlgClosed κ] : ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (_ : IsAlgClosed F), ∀ (F' : Type) [Field F'] [Algebra κ F'] [IsAlgClosed F'], Algebra.trdeg κ F' = 1 → Algebra.trdeg κ F = 1 :=
  (em (∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (_ : IsAlgClosed F), Algebra.trdeg κ F = 1)).elim (fun ⟨F, a, b, c, t⟩ => ⟨F, a, b, c, fun _ _ _ _ _ => t⟩) fun n => ⟨κ, _, Algebra.id κ, ‹_›, fun F a b c t => (n ⟨F, a, b, c, t⟩).elim⟩
theorem exists_equivariant_retract_preserving_co {p : ℕ} [Fact p.Prime] {κ F Γ T : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] [IsAlgClosed F] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Finite T] (π : Γ → RingAut κ) {r : T → ℕ}
    {C : ∀ f, Fin (r f) → IntermediateField κ F} {ρ : ∀ f, Γ → End ℂ_[p] (CurveHomProduct p (C f))} (h1 : ∀ f, IsSmoothCurveAction (C f) (π ·) (ρ f)) : ∃ (n : ℕ) (C' : Fin n → IntermediateField κ F) (ρ' : Γ →* End ℂ_[p] (CurveHomProduct p C')), IsSmoothCurveAction C' (π ·) ρ' ∧
      ∀ f, ∃ (i : CurveHomProduct p (C f) →ₗ[ℂ_[p]] CurveHomProduct p C') (q : CurveHomProduct p C' →ₗ[ℂ_[p]] CurveHomProduct p (C f)), q ∘ₗ i = .id ∧ (∀ B ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p (C f), i ∘ₗ B ∘ₗ q ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C') ∧ ∀ e, q ∘ₗ ρ' e = ρ f e ∘ₗ q ∧ ρ' e ∘ₗ i = i ∘ₗ ρ f e := by
  choose σ a h1 h4 using h1
  obtain ⟨σ', s1⟩ : ∃ σ' : Γ →* Equiv.Perm (Σ f, Fin (r f)), ∀ e j, σ' e j = ⟨j.1, σ j.1 e j.2⟩ := ⟨(Equiv.Perm.sigmaCongrRightHom _).comp (MonoidHom.pi σ), fun _ _ => rfl⟩
  obtain ⟨b, b1, b0⟩ : ∃ b : Γ → (Σ f, Fin (r f)) → ConstantPreservingAutomorphisms κ F, (∀ e j c, (b e j).1.2 c = π e c) ∧ ∀ e j, (b e j).1.1 = a j.1 e j.2 := ⟨fun e j => ⟨(a j.1 e j.2, π e), (h4 j.1 e j.2).1⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨D, d⟩ : ∃ D : (Σ f, Fin (r f)) → IntermediateField κ F, ∀ j, D j = C j.1 j.2 := ⟨_, fun _ => rfl⟩
  have c3 : ∀ e x z, (b e x).1.1 z ∈ D (σ' e x) ↔ z ∈ D x := fun e j z => by rewrite [s1, d, d, b0]; exact (h4 j.1 e j.2).2.1 z
  have c4 : ∀ e e' x, ∀ z ∈ D x, (b (e' * e) x).1.1 z = (b e' (σ' e x)).1.1 ((b e x).1.1 z) := fun e e' j z m => by rewrite [s1, b0, b0, b0]; exact ((h1 j.1 j.2).2 z ((d j).le m)).2 e e'
  have c5 : ∀ x, ∀ z ∈ D x, ∀ᶠ e in nhds 1, σ' e x = x ∧ (b e x).1.1 z = z := fun j z m => (eventually_nhds_one_fixed_of_isOpen (p := p) (Ω := κ) ((h1 j.1 j.2).2 z ((d j).le m))).mono fun e o => ⟨(s1 e j).trans (congrArg (Sigma.mk j.1) o.1), by rw [b0, o.2]⟩
  exact (exists_retract_intertwining_of_sy (p := p) (fun j => by rw [d]; exact (h1 j.1 j.2).1) b1 c3 c4 c5).imp fun n => .imp fun C' => .imp fun ρ' k => ⟨k.1, fun f => (k.2.2 (r f) (C f) (@Sigma.mk T (fun f => Fin (r f)) f) sigma_mk_injective fun j => (d ⟨f, j⟩).symm).imp fun i => .imp fun q y =>
    ⟨y.1, y.2.1, fun e => (y.2.2 e).2 (π e) (σ f e) (a f e) (ρ f e) (h4 f e) (fun j => b0 e ⟨f, j⟩) fun j => s1 e ⟨f, j⟩⟩⟩
theorem exists_mem_span_commute_trace_eq {p : ℕ} [Fact p.Prime] {A B Γ : Type} [AddCommGroup A] [Module ℂ_[p] A] [AddCommGroup B] [Module ℂ_[p] B] (_ : Module.Finite ℂ_[p] A) (_ : Module.Finite ℂ_[p] B) {S : Set (End ℂ_[p] A)} {T : Set (End ℂ_[p] B)} {ρ : Γ → End ℂ_[p] A} {ρ' : Γ → End ℂ_[p] B}
    (h : ∃ (i : A →ₗ[ℂ_[p]] B) (q : B →ₗ[ℂ_[p]] A), q ∘ₗ i = .id ∧ (∀ b ∈ S, i ∘ₗ b ∘ₗ q ∈ T) ∧ ∀ e, q ∘ₗ ρ' e = ρ e ∘ₗ q ∧ ρ' e ∘ₗ i = i ∘ₗ ρ e) {b} {f : Γ → ℂ_[p]}
    (k : b ∈ Submodule.span (⊥ : Subfield ℂ_[p]) S ∧ ∀ e, Commute b (ρ e) ∧ f e = LinearMap.trace _ _ (b * ρ e)) : ∃ b ∈ Submodule.span (⊥ : Subfield ℂ_[p]) T, ∀ e, Commute b (ρ' e) ∧ f e = LinearMap.trace _ _ (b * ρ' e) :=
  let ⟨i, q, y⟩ := h; ⟨_, comp_mem_span_bot_of_comp_mem i q y.2.1 _ k.1, fun e => commute_and_trace_comp_retract y.1 (y.2.2 e) (k.2 e)⟩
theorem cv_empty_of_isSmoothCurveAction {p : ℕ} [Fact p.Prime] {κ F Γ : Type} [Field κ] [Field F] [Algebra κ F] [Group Γ] [TopologicalSpace Γ] {r : ℕ} {C : Fin r → IntermediateField κ F} {ϖ : Γ → κ → κ} {ρ : Γ → End ℂ_[p] (CurveHomProduct p C)} (h : IsSmoothCurveAction C ϖ ρ) (i) : Cv (C i) ∅ :=
  h.elim fun _ h => h.elim fun _ h => (h.1 i).1
theorem exists_common_smoothCurveAction_trace_eq {p : ℕ} [Fact p.Prime] {κ Γ : Type} [Field κ] [IsAlgClosed κ] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (π : Γ → RingAut κ)
    (fi : ∀ {F : Type} [Field F] [Algebra κ F] [IsAlgClosed F] {r : ℕ} {C : Fin r → IntermediateField κ F}, (∀ i, Cv (C i) ∅) → Module.Finite ℂ_[p] (CurveHomProduct p C)) (s : Finset (Γ → ℂ_[p])) (h : ∀ f ∈ s, IsCorrespondenceTrace₂ (π ·) f) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (_ : IsAlgClosed F) (r : ℕ) (C : Fin r → IntermediateField κ F) (ρ : Γ →* End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)),
      IsSmoothCurveAction C (π ·) ρ ∧ ∀ f ∈ s, ∃ B ∈ Submodule.span (⊥ : Subfield ℂ_[p]) (AbsoluteGenusZero.CurveCorrespondenceOperators p C), ∀ e, Commute B (ρ e) ∧ f e = LinearMap.trace _ _ (B * ρ e) := by
  obtain ⟨F, _, _, _, tr⟩ := exists_algClosed_trdeg_eq_one κ
  choose r C ρ B h1 h2 using fun f : s => exists_smoothCurveAction_trace_eq tr (h f f.2)
  exact ⟨F, _, _, ‹_›, (exists_equivariant_retract_preserving_co π h1).imp fun n => .imp fun C' => .imp fun ρ' k => ⟨k.1, fun f m =>
    exists_mem_span_commute_trace_eq (A := CurveHomProduct p (C ⟨f, m⟩)) (B := CurveHomProduct p C') (ρ := ρ ⟨f, m⟩) (ρ' := ρ') (fi (cv_empty_of_isSmoothCurveAction (h1 _))) (fi (cv_empty_of_isSmoothCurveAction k.1)) (k.2 ⟨f, m⟩) (h2 ⟨f, m⟩)⟩⟩
end ProPGrothendieck.MonodromyTensorLemmas.V
