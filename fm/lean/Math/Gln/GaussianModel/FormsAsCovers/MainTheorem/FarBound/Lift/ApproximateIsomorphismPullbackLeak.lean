import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.Defs

noncomputable section
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory Limits RamanujanBound

variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {A A' B B' E T U V W : C} {x : ℝ}

theorem exists_pull (f : T ⟶ B) (m : A ⟶ B) : ∃ (U : C) (k : U ⟶ T) (l : _), k ≫ f = l ≫ m ∧ len T ≤ rank k + rank (f ≫ cokernel.π m) := by
  obtain ⟨U, p, _, l, e⟩ := (ShortComplex.exact_cokernel m).exact_up_to_refinements (kernel.ι (f ≫ cokernel.π m) ≫ f) (by simp)
  exact ⟨U, p ≫ kernel.ι _, l, by simpa using e, by simp [rank_of_mono (kernel.ι _), len_kernel]⟩

theorem exists_keep (p : T ⟶ A) (p' : T ⟶ A') (e e') : ∃ (U : C) (k l : U ⟶ T), k ≫ p ≫ e = l ≫ p ∧ k ≫ p' ≫ e' = l ≫ p' ∧ len T ≤ rank k + imageInvarianceDefectLeak p p' e e' :=
  let ⟨U, k, l, h, le⟩ := exists_pull (biprod.lift (p ≫ e) (p' ≫ e')) (biprod.lift p p')
  ⟨U, k, l, by simpa using h =≫ biprod.fst, by simpa using h =≫ biprod.snd, le⟩

def Keeps {P P' : C} (p : U ⟶ A) (p' : U ⟶ A') (a b : P ⟶ A) (a' b' : P' ⟶ A') (γ : ℝ) : Prop := ∃ (W : C) (k l : W ⟶ U) (u : W ⟶ P) (u' : W ⟶ P'),
  k ≫ p = u ≫ a ∧ l ≫ p = u ≫ b ∧ k ≫ p' = u' ≫ a' ∧ l ≫ p' = u' ≫ b' ∧ len U ≤ rank k + γ

theorem Keeps.mono {P P' : C} {p : U ⟶ A} {p' : U ⟶ A'} {a b : P ⟶ A} {a' b' : P' ⟶ A'} {γ} (h : Keeps p p' a b a' b' γ) (le : γ ≤ x) : Keeps p p' a b a' b' x :=
  let ⟨W, k, l, u, u', e₁, e₂, e₃, e₄, big⟩ := h
  ⟨W, k, l, u, u', e₁, e₂, e₃, e₄, by linarith⟩

theorem isoError_pullback {f : T ⟶ V} {g : T ⟶ A} {p : V ⟶ B} {α : A ⟶ B} (h : IsPullback f g p α) : isoError f ≤ isoError α := by
  obtain ⟨U, k, l, e, le⟩ := exists_pull p α
  have a := rank_comp_le_right (h.lift k l e) f
  have : Mono (kernel.ι f ≫ g) := Preadditive.mono_of_cancel_zero _ fun u z => zero_of_comp_mono (kernel.ι f) (h.hom_ext (by simp) (by simpa))
  have b := rank_add_rank_le (f := kernel.ι f ≫ g) (g := α) (by simp [← h.w])
  grw [rank_le_tgt (p ≫ _), len_cokernel] at le
  rw [rank_of_mono, len_kernel] at b; rw [h.lift_fst] at a
  simp only [isoError_eq]; linarith

def Carries {P : C} (α : A ⟶ B) (c d : P ⟶ A) (a b : E ⟶ B) (x : ℝ) : Prop := ∀ ⦃T⦄ (k : T ⟶ E),
  ∃ (U : C) (p : U ⟶ T) (l : _), p ≫ k ≫ a = l ≫ c ≫ α ∧ p ≫ k ≫ b = l ≫ d ≫ α ∧ len T ≤ rank p + x

variable {P P' : C} {α : A ⟶ B} {c d : P ⟶ A} {a b : E ⟶ B}

theorem carries_of (θ : W ⟶ E) (w : W ⟶ P) (u : θ ≫ a = w ≫ c ≫ α) (h : θ ≫ b = w ≫ d ≫ α) (le : len (cokernel (w ≫ c)) + isoError α + len E ≤ rank a + x) :
    Carries α c d a b x := fun T k => by
  obtain ⟨U, p, l, e, big⟩ := exists_pull k θ
  have s := rank_sylvester (w ≫ c) α
  rw [Category.assoc, ← u] at s; rw [len_cokernel, isoError_eq] at le
  exact ⟨U, p, l ≫ w, by simp [reassoc_of% e, u], by simp [reassoc_of% e, h],
    by linarith [rank_le_tgt (k ≫ cokernel.π θ), len_cokernel θ, rank_comp_le_left θ a, rank_le_tgt a, rank_le_src α]⟩

theorem Carries.comp (h : Carries α c d a b x) (f : W ⟶ E) : Carries α c d (f ≫ a) (f ≫ b) x := fun _ k => by simpa using h (k ≫ f)

theorem exists_chain {p : V ⟶ B} {p' : V ⟶ B'} {α' : A' ⟶ B'} (h₁ : isoError p ≤ x) (h₂ : isoError p' ≤ x) (h₃ : isoError α ≤ x) (h₄ : isoError α' ≤ x) :
    ∃ (S : C) (q : S ⟶ A) (q' : S ⟶ A'), isoError q ≤ 2 * x ∧ isoError q' ≤ 2 * x ∧ ∀ {P P' W y} {c d : P ⟶ A} {c' d' : P' ⟶ A'} {a b : W ⟶ V},
      Carries α c d (a ≫ p) (b ≫ p) y → Carries α' c' d' (a ≫ p') (b ≫ p') y → Keeps q q' c d c' d' (3 * x + 2 * y + len (cokernel (a ≫ p))) := by
  obtain ⟨S, j, q, h⟩ : ∃ (S : C) (j : S ⟶ V) (q : _), IsPullback j q p α := ⟨_, _, _, .of_hasPullback ..⟩
  obtain ⟨S', j', q', h'⟩ : ∃ (S' : C) (j' : S' ⟶ S) (q : _), IsPullback j' q (j ≫ p') α' := ⟨_, _, _, .of_hasPullback ..⟩
  have l := isoError_pullback h; have l' := isoError_pullback h'
  refine ⟨S', j' ≫ q, q', by linarith [isoError_comp_le j' q, isoError_pullback h.flip], by linarith [isoError_comp_le j p', isoError_pullback h'.flip],
    fun {P P' W y c d c' d' a b} first second => ?_⟩
  obtain ⟨U, k, u, e₁, e₂, big⟩ := first (𝟙 _)
  obtain ⟨U', k', u', e₃, e₄, big'⟩ := second k
  have lift {a : W ⟶ V} {c c'} (e : k ≫ 𝟙 _ ≫ a ≫ p = u ≫ c ≫ α) (e' : k' ≫ k ≫ a ≫ p' = u' ≫ c' ≫ α') :
      ∃ s, s ≫ j' ≫ q = (k' ≫ u) ≫ c ∧ s ≫ q' = u' ≫ c' ∧ s ≫ j' ≫ j = k' ≫ k ≫ a :=
    ⟨h'.lift (k' ≫ h.lift (k ≫ a) (u ≫ c) (by simpa using e)) (u' ≫ c') (by simpa), by simp, by simp, by simp⟩
  obtain ⟨⟨s, s₁, s₂, s₃⟩, t, t₁, t₂, -⟩ := And.intro (lift e₁ e₃) (lift e₂ e₄)
  have r := rank_comp_le_left s (j' ≫ j ≫ p)
  rw [reassoc_of% s₃] at r
  have m {X Y : C} (f : X ⟶ Y) := le_of_abs_le (abs_len_sub_le f)
  exact ⟨U', s, t, _, _, s₁, t₁, s₂, t₂, by linarith [rank_sylvester k (a ≫ p), rank_sylvester k' (k ≫ a ≫ p), m j', m j, m p, len_cokernel (a ≫ p)]⟩

end FormsAsCovers.Summit.Far.Lift
