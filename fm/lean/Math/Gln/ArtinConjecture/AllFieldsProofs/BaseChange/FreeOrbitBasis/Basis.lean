import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FreeOrbitRepresentatives
open ArtinAllFields ArtinAllFields.Tr

variable {A R : Type} [CommGroup A] [CommRing R] {χ : A →* R} {S ι : Type} [MulAction A S]

theorem tw_of_eq_zero (hχ : ∀ a, a ≠ 1 → IsUnit (χ a - 1)) {a : A} {s : S} (ha : a ≠ 1) (h : a • s = s) :
    TwistedCoefficientModule.of χ s = 0 := by
  have h1 : (χ a - 1) • TwistedCoefficientModule.of χ s = (χ a - 1) • 0 := by
    rw [sub_smul, one_smul, ← TwistedCoefficientModule.of_smul, h, sub_self, smul_zero]
  exact (hχ a ha).smul_left_cancel.mp h1

theorem tw_of_mem_span (hχ : ∀ a, a ≠ 1 → IsUnit (χ a - 1)) (x : ι → S)
    (hs : ∀ s : S, (∀ a : A, a • s = s → a = 1) → ∃ (a : A) (i : ι), a • x i = s) (s : S) :
    TwistedCoefficientModule.of χ s ∈ Submodule.span R (Set.range fun i => TwistedCoefficientModule.of χ (x i)) := by
  by_cases hf : ∀ a : A, a • s = s → a = 1
  · obtain ⟨a, i, rfl⟩ := hs s hf
    rw [TwistedCoefficientModule.of_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · push Not at hf
    obtain ⟨a, h, ha⟩ := hf
    rw [tw_of_eq_zero hχ ha h]
    exact Submodule.zero_mem _

theorem tw_span (hχ : ∀ a, a ≠ 1 → IsUnit (χ a - 1)) (x : ι → S)
    (hs : ∀ s : S, (∀ a : A, a • s = s → a = 1) → ∃ (a : A) (i : ι), a • x i = s) :
    ⊤ ≤ Submodule.span R (Set.range fun i => TwistedCoefficientModule.of χ (x i)) := by
  rintro v -
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine Finsupp.induction_linear f ?_ ?_ ?_
  · rw [Submodule.Quotient.mk_zero]; exact Submodule.zero_mem _
  · intro f g hf hg
    rw [Submodule.Quotient.mk_add]; exact Submodule.add_mem _ hf hg
  · intro s r
    rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ r (tw_of_mem_span hχ x hs s)

theorem tw_indep (x : ι → S) (hi : Function.Injective fun y : A × ι => y.1 • x y.2) :
    LinearIndependent R (fun i => TwistedCoefficientModule.of χ (x i)) := by
  classical
  let g : A × ι → S := fun y => y.1 • x y.2
  let f : S → (ι →₀ R) := fun s =>
    if h : s ∈ Set.range g then χ (Classical.choose h).1 • Finsupp.single (Classical.choose h).2 1 else 0
  have hf_eq : ∀ y : A × ι, f (g y) = χ y.1 • Finsupp.single y.2 1 := by
    intro y
    have h : g y ∈ Set.range g := ⟨y, rfl⟩
    have hy : Classical.choose h = y := hi (Classical.choose_spec h)
    simp only [f, dif_pos h, hy]
  have hf : ∀ (a : A) (s : S), f (a • s) = χ a • f s := by
    intro a s
    by_cases h : s ∈ Set.range g
    · obtain ⟨y, rfl⟩ := h
      have e : a • g y = g (a * y.1, y.2) := by simp only [g, mul_smul]
      rw [e, hf_eq, hf_eq, map_mul, mul_smul]
    · have h' : a • s ∉ Set.range g := by
        rintro ⟨y, hy⟩
        refine h ⟨(a⁻¹ * y.1, y.2), ?_⟩
        have hy' : y.1 • x y.2 = a • s := hy
        show (a⁻¹ * y.1) • x y.2 = s
        rw [mul_smul, hy', inv_smul_smul]
      simp only [f, dif_neg h, dif_neg h', smul_zero]
  refine LinearIndependent.of_comp (TwistedCoefficientModule.lift χ f hf) ?_
  have e : (TwistedCoefficientModule.lift χ f hf) ∘ (fun i => TwistedCoefficientModule.of χ (x i)) = fun i => Finsupp.single i (1 : R) := by
    funext i
    have h1 := hf_eq (1, i)
    simp only [g, one_smul, map_one] at h1
    simp only [Function.comp_apply, TwistedCoefficientModule.lift_of]
    exact h1
  rw [e]
  exact Finsupp.linearIndependent_single_one R ι

theorem exists_free_reps (A : Type) [CommGroup A] (S : Type) [MulAction A S] :
    ∃ (ι : Type) (x : ι → S), (Function.Injective fun y : A × ι => y.1 • x y.2) ∧
      ∀ s : S, (∀ a : A, a • s = s → a = 1) → ∃ (a : A) (i : ι), a • x i = s := by
  classical
  let P : S → Prop := fun s => ∀ a : A, a • s = s → a = 1
  have hmk : ∀ (a : A) (s : S),
      (Quotient.mk (MulAction.orbitRel A S) (a • s)) = Quotient.mk (MulAction.orbitRel A S) s :=
    fun a s => Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit s a))
  refine ⟨{q : MulAction.orbitRel.Quotient A S // P q.out}, fun q => q.1.out, ?_, ?_⟩
  · rintro ⟨a, q⟩ ⟨b, q'⟩ h
    have h' : a • q.1.out = b • q'.1.out := h
    have hq : q = q' := by
      apply Subtype.ext
      calc q.1 = Quotient.mk (MulAction.orbitRel A S) q.1.out := (Quotient.out_eq _).symm
        _ = Quotient.mk (MulAction.orbitRel A S) (a • q.1.out) := (hmk a _).symm
        _ = Quotient.mk (MulAction.orbitRel A S) (b • q'.1.out) := by rw [h']
        _ = Quotient.mk (MulAction.orbitRel A S) q'.1.out := hmk b _
        _ = q'.1 := Quotient.out_eq _
    subst hq
    have hab : (b⁻¹ * a) • q.1.out = q.1.out := by rw [mul_smul, h', inv_smul_smul]
    have h1 := q.2 _ hab
    have hab' : a = b := by
      rw [mul_eq_one_iff_eq_inv] at h1
      exact (inv_injective h1).symm
    subst hab'
    rfl
  · intro s hs
    let q0 : MulAction.orbitRel.Quotient A S := Quotient.mk (MulAction.orbitRel A S) s
    have hmem : q0.out ∈ MulAction.orbit A s :=
      MulAction.orbitRel_apply.1 (Quotient.exact (Quotient.out_eq q0))
    obtain ⟨c, hc⟩ := hmem
    have hP : P q0.out := by
      intro a ha
      rw [← hc] at ha
      have : a • s = s := by
        have := congrArg (fun t => c⁻¹ • t) ha
        simp only [smul_smul] at this
        rwa [show c⁻¹ * (a * c) = a by rw [mul_comm a c, inv_mul_cancel_left],
          inv_mul_cancel, one_smul] at this
      exact hs a this
    refine ⟨c⁻¹, ⟨q0, hP⟩, ?_⟩
    show c⁻¹ • q0.out = s
    rw [← hc, inv_smul_smul]

end ArtinAllFieldsProofs.FreeOrbitRepresentatives
