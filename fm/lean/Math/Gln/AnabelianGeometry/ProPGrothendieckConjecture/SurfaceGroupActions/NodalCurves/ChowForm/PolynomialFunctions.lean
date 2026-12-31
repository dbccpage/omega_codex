import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

section
variable {E σ τ : Type} [Field E]
def isMvPolynomialFunction (f : (σ → E) → E) : Prop := ∃ P : MvPolynomial σ E, ∀ x, f x = MvPolynomial.eval x P

theorem isMvPolynomialFunction_c (c : E) : isMvPolynomialFunction fun _ : σ → E => c := ⟨MvPolynomial.C c, by simp⟩
theorem isMvPolynomialFunction_x (i : σ) : isMvPolynomialFunction fun x : σ → E => x i := ⟨MvPolynomial.X i, by simp⟩
theorem isMvPolynomialFunction_add {f g : (σ → E) → E} (hf : isMvPolynomialFunction f) (hg : isMvPolynomialFunction g) : isMvPolynomialFunction fun x => f x + g x := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, by simp [hP, hQ]⟩
theorem isMvPolynomialFunction_sub {f g : (σ → E) → E} (hf : isMvPolynomialFunction f) (hg : isMvPolynomialFunction g) : isMvPolynomialFunction fun x => f x - g x := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P - Q, by simp [hP, hQ]⟩
theorem isMvPolynomialFunction_mul {f g : (σ → E) → E} (hf : isMvPolynomialFunction f) (hg : isMvPolynomialFunction g) : isMvPolynomialFunction fun x => f x * g x := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, by simp [hP, hQ]⟩
theorem isMvPolynomialFunction_prod {ι : Type} [Fintype ι] {f : ι → (σ → E) → E} (hf : ∀ i, isMvPolynomialFunction (f i)) :
    isMvPolynomialFunction fun x => ∏ i, f i x := by
  choose P hP using hf
  exact ⟨∏ i, P i, by simp [hP]⟩
theorem isMvPolynomialFunction_comp {f : (σ → E) → E} (hf : isMvPolynomialFunction f) {g : (τ → E) → σ → E}
    (hg : ∀ i, isMvPolynomialFunction fun x => g x i) : isMvPolynomialFunction fun x => f (g x) := by
  obtain ⟨P, hP⟩ := hf
  choose Q hQ using hg
  refine ⟨MvPolynomial.bind₁ Q P, fun x => ?_⟩
  have := MvPolynomial.aeval_bind₁ (R := E) x Q P
  simp only [MvPolynomial.aeval_eq_eval] at this
  show f (g x) = _
  rw [hP]
  refine Eq.trans ?_ this.symm
  congr 2
  funext i
  exact hQ i x
theorem isMvPolynomialFunction_sy {h : ℕ} (n : Ix h → E) : isMvPolynomialFunction fun x => sy n x :=
  ⟨sy (MvPolynomial.C ∘ n) MvPolynomial.X, fun x => by simp [sy]⟩
theorem isMvPolynomialFunction_l (F : MvPolynomial (σ ⊕ σ) E) (b : σ → E) : isMvPolynomialFunction fun a => e2 F a b :=
  isMvPolynomialFunction_comp (f := fun x => MvPolynomial.eval x F) ⟨F, fun _ => rfl⟩
    (g := fun a => Sum.elim a b) fun i => by
      cases i with
      | inl i => exact isMvPolynomialFunction_x i
      | inr i => exact isMvPolynomialFunction_c _
theorem isMvPolynomialFunction_r (F : MvPolynomial (σ ⊕ σ) E) (a : σ → E) : isMvPolynomialFunction fun b => e2 F a b :=
  isMvPolynomialFunction_comp (f := fun x => MvPolynomial.eval x F) ⟨F, fun _ => rfl⟩
    (g := fun b => Sum.elim a b) fun i => by
      cases i with
      | inl i => exact isMvPolynomialFunction_c _
      | inr i => exact isMvPolynomialFunction_x i

theorem polyFun_eq_zero_or_of_mul_eq_zero_on_infinite {f g : (σ → E) → E} (hf : isMvPolynomialFunction f) (hg : isMvPolynomialFunction g) (s : Set E) (hs : s.Infinite)
    (H : ∀ x, (∀ i, x i ∈ s) → f x * g x = 0) : (∀ x, f x = 0) ∨ ∀ x, g x = 0 := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  have : P * Q = 0 := by
    apply MvPolynomial.funext_set (fun _ => s) (fun _ => hs)
    intro x hx
    rw [map_mul, ← hP, ← hQ, map_zero]
    exact H x fun i => hx i trivial
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl fun x => by rw [hP, h, map_zero]
  · exact Or.inr fun x => by rw [hQ, h, map_zero]

def ratCastPoint (E : Type) [Field E] (a : σ → ℚ) : σ → E := fun i => (a i : E)

theorem polyFun_eq_zero_or_of_mul_eq_zero_on_rat [CharZero E] {f g : (σ → E) → E} (hf : isMvPolynomialFunction f) (hg : isMvPolynomialFunction g)
    (H : ∀ a, f (ratCastPoint E a) * g (ratCastPoint E a) = 0) : (∀ x, f x = 0) ∨ ∀ x, g x = 0 := by
  refine polyFun_eq_zero_or_of_mul_eq_zero_on_infinite hf hg (Set.range ((↑) : ℚ → E)) (Set.infinite_range_of_injective Rat.cast_injective) ?_
  intro x hx
  choose a ha using hx
  have : x = ratCastPoint E a := funext fun i => (ha i).symm
  rw [this]
  exact H a

theorem eq_zero_of_forall_sy_eq_zero₃ {h : ℕ} {n : Ix h → E} (H : ∀ x, sy n x = 0) : n = 0 := by
  funext i
  cases i with
  | inl i => simpa [sy, Pi.single_apply] using H (Pi.single (.inr i) 1)
  | inr i => simpa [sy, Pi.single_apply] using H (Pi.single (.inl i) 1)

theorem polyFun_eq_zero_of_rat_sy_ne_zero [CharZero E] {h : ℕ} (N : Finset (Ix h → E)) (hN : 0 ∉ N) :
    ∀ f : (Ix h → E) → E, isMvPolynomialFunction f → (∀ a, (∀ n ∈ N, sy n (ratCastPoint E a) ≠ 0) → f (ratCastPoint E a) = 0) → ∀ x, f x = 0 := by
  induction N using Finset.induction_on with
  | empty =>
    intro f hf H
    have := polyFun_eq_zero_or_of_mul_eq_zero_on_rat hf hf fun a => by rw [H a (by simp), mul_zero]
    tauto
  | insert n N _ ih =>
    intro f hf H
    rw [Finset.mem_insert, not_or] at hN
    have h1 := ih hN.2 (fun x => f x * sy n x) (isMvPolynomialFunction_mul hf (isMvPolynomialFunction_sy n)) fun a ha => by
      by_cases h0 : sy n (ratCastPoint E a) = 0
      · simp [h0]
      · rw [H a (by simpa [h0] using ha), zero_mul]
    rcases polyFun_eq_zero_or_of_mul_eq_zero_on_rat hf (isMvPolynomialFunction_sy n) fun a => h1 _ with h2 | h2
    · exact h2
    · exact absurd (eq_zero_of_forall_sy_eq_zero₃ h2).symm hN.1

theorem exists_ratCastPoint_sy_ne_zero [CharZero E] {h : ℕ} (N : Finset (Ix h → E)) (hN : 0 ∉ N) :
    ∃ a, ∀ n ∈ N, sy n (ratCastPoint E a) ≠ 0 := by
  by_contra hc
  exact one_ne_zero (polyFun_eq_zero_of_rat_sy_ne_zero N hN (fun _ => 1) (isMvPolynomialFunction_c 1) (fun a ha => absurd ⟨a, ha⟩ hc) 0)
end

section
variable {C D E : Type} [Field C] [Field D] [Field E] {h : ℕ}
theorem comp_ratCastPoint {σ : Type} (e : C →+* E) [CharZero E] (a : σ → ℚ) : e ∘ ratCastPoint C a = ratCastPoint E a := by
  have : CharZero C := e.charZero
  funext i
  simp [ratCastPoint]
theorem map_sy_eq_sy_comp (e : C →+* E) (u v : Ix h → C) : e (sy u v) = sy (e ∘ u) (e ∘ v) := by
  simp [sy]
theorem ringHom_comp_ne_zero {σ : Type} (e : C →+* E) {u : σ → C} (hu : u ≠ 0) : e ∘ u ≠ 0 := by
  intro h0
  apply hu
  funext i
  simpa using congrFun h0 i

theorem polyFun_eq_zero_of_rat_sy_ne_zero_two_fields [CharZero E] (e : C →+* E) (e' : D →+* E) (N : Finset (Ix h → C)) (N' : Finset (Ix h → D))
    (hN : 0 ∉ N) (hN' : 0 ∉ N') (f : (Ix h → E) → E) (hf : isMvPolynomialFunction f)
    (H : ∀ a, (∀ n ∈ N, sy n (ratCastPoint C a) ≠ 0) → (∀ n ∈ N', sy n (ratCastPoint D a) ≠ 0) → f (ratCastPoint E a) = 0) :
    ∀ x, f x = 0 := by
  refine polyFun_eq_zero_of_rat_sy_ne_zero (N.image (e ∘ ·) ∪ N'.image (e' ∘ ·)) ?_ f hf fun a ha => H a ?_ ?_
  · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rintro (⟨n, hn, h0⟩ | ⟨n, hn, h0⟩)
    · exact ringHom_comp_ne_zero e (fun h1 => hN (h1 ▸ hn)) h0
    · exact ringHom_comp_ne_zero e' (fun h1 => hN' (h1 ▸ hn)) h0
  · intro n hn h0
    apply ha (e ∘ n) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn))
    rw [← comp_ratCastPoint e, ← map_sy_eq_sy_comp, h0, map_zero]
  · intro n hn h0
    apply ha (e' ∘ n) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))
    rw [← comp_ratCastPoint e', ← map_sy_eq_sy_comp, h0, map_zero]

theorem ratCastPoint_add_smul (K : Type) [Field K] [CharZero K] (a b : Ix h → ℚ) (t : ℚ) :
    ratCastPoint K (a + t • b) = ratCastPoint K a + (t : K) • ratCastPoint K b := by
  funext i
  simp [ratCastPoint]

theorem polyFun_eq_zero_of_ratCastPoint_mem [CharZero E] (e : C →+* E) (e' : D →+* E) {S : Set (Ix h → C)} {S' : Set (Ix h → D)}
    (hS : VectorSetCondition S) (hS' : VectorSetCondition S') (f : (Ix h → E) → E) (hf : isMvPolynomialFunction f)
    (H : ∀ a, ratCastPoint C a ∈ S → ratCastPoint D a ∈ S' → f (ratCastPoint E a) = 0) : ∀ x, f x = 0 := by
  have : CharZero C := e.charZero
  have : CharZero D := e'.charZero
  obtain ⟨N, hN, h1⟩ := hS
  obtain ⟨N', hN', h1'⟩ := hS'
  obtain ⟨b, hb, hb'⟩ : ∃ b, (∀ n ∈ N, sy n (ratCastPoint C b) ≠ 0) ∧ ∀ n ∈ N', sy n (ratCastPoint D b) ≠ 0 := by
    by_contra hc
    exact one_ne_zero (polyFun_eq_zero_of_rat_sy_ne_zero_two_fields e e' N N' hN hN' (fun _ => 1) (isMvPolynomialFunction_c 1)
      (fun a ha ha' => absurd ⟨a, ha, ha'⟩ hc) 0)
  obtain ⟨M, hM, h2⟩ := h1 _ hb
  obtain ⟨M', hM', h2'⟩ := h1' _ hb'
  refine polyFun_eq_zero_of_rat_sy_ne_zero_two_fields e e' M M' hM hM' f hf fun a ha ha' => ?_
  have h3 := (Rat.cast_injective (α := C)).tendsto_cofinite.eventually (h2 _ ha)
  have h3' := (Rat.cast_injective (α := D)).tendsto_cofinite.eventually (h2' _ ha')
  have h4 : {t : ℚ | f (ratCastPoint E (a + t • b)) = 0}.Infinite := by
    apply Set.infinite_of_finite_compl
    refine (Filter.eventually_cofinite.1 (h3.and h3')).subset fun t ht hh => ht ?_
    apply H
    · rw [ratCastPoint_add_smul]; exact hh.1
    · rw [ratCastPoint_add_smul]; exact hh.2
  have h5 : isMvPolynomialFunction fun x : Unit → E => f (ratCastPoint E a + x () • ratCastPoint E b) :=
    isMvPolynomialFunction_comp hf fun i => isMvPolynomialFunction_add (isMvPolynomialFunction_c _) (isMvPolynomialFunction_mul (isMvPolynomialFunction_x ()) (isMvPolynomialFunction_c _))
  have h6 := polyFun_eq_zero_or_of_mul_eq_zero_on_infinite h5 h5 _ (h4.image (Rat.cast_injective (α := E)).injOn) fun x hx => by
    obtain ⟨t, ht, hx⟩ := hx ()
    rw [← hx, ← ratCastPoint_add_smul, ht, mul_zero]
  rw [or_self] at h6
  simpa using h6 0

theorem lg_comp_ringHom {J : Type} [Finite J] (e : C →+* E) {n : ℕ} {y : Fin n → J → C} (hy : HasOneQuadraticRelationHalfRank y) :
    HasOneQuadraticRelationHalfRank fun j => e ∘ y j := by
  obtain ⟨h0, h1, c, hc, h2⟩ := hy
  refine ⟨fun j => ringHom_comp_ne_zero e (h0 j), ?_, fun j => e (c j), fun j => by simpa using hc j, fun i l => ?_⟩
  · let _ := e.toAlgebra
    obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' C y
    have : Finite κ := Finite.of_injective a ha
    let _ := Fintype.ofFinite κ
    have hl' : LinearIndependent E fun k => e ∘ y (a k) :=
      (linearIndependent_algebraMap_comp_iff (S := E)).2 hl
    have hs' : Submodule.span E (Set.range fun k => e ∘ y (a k)) = Submodule.span E (Set.range fun j => e ∘ y j) := by
      apply le_antisymm
      · apply Submodule.span_mono
        rintro _ ⟨k, rfl⟩
        exact ⟨a k, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have : y j ∈ Submodule.span C (Set.range (y ∘ a)) := hs ▸ Submodule.subset_span ⟨j, rfl⟩
        obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 this
        refine (Submodule.mem_span_range_iff_exists_fun E).2 ⟨fun k => e (d k), ?_⟩
        funext i
        simp [← hd, Finset.sum_apply]
    rw [← hs', finrank_span_eq_card hl', ← finrank_span_eq_card hl, hs, h1]
  · simpa using congrArg e (h2 i l)
end
end ProPGrothendieck.NodalCurveReduction
