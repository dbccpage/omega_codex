import Gln.GaussianModel.Ramanujan.LengthCategory.Basic

noncomputable section
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory Limits RamanujanBound

variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {ι κ : Type*} {A A' B B' B'' E Z : C} {f : ι → (A ⟶ B)} {f' : κ → (A' ⟶ B)} {x : ℝ}

def reach (f : ι → (A ⟶ B)) : ℝ := sInf {x | ∃ (Z : C) (m : Z ⟶ B), (∀ i, ∃ g, g ≫ m = f i) ∧ rank m = x}

theorem reach_le (m : Z ⟶ B) (h : ∀ i, ∃ g, g ≫ m = f i) : reach f ≤ rank m :=
  csInf_le ⟨0, fun _ ⟨_, _, _, e⟩ => e ▸ rank_nonneg _⟩ ⟨Z, m, h, rfl⟩

theorem le_reach (h : ∀ {Z} (m : Z ⟶ B) [Mono m] (g : ι → (A ⟶ Z)), (∀ i, g i ≫ m = f i) → x ≤ len Z) : x ≤ reach f := by
  refine le_csInf ⟨_, B, 𝟙 _, by simp, rfl⟩ ?_
  rintro _ ⟨Z, m, k, rfl⟩
  choose g e using k
  exact h (image.ι m) (g · ≫ factorThruImage m) (by simpa using e)

theorem reach_nonneg (f : ι → (A ⟶ B)) : 0 ≤ reach f := le_reach fun _ _ _ _ => len_nonneg _

theorem reach_le_len (f : ι → (A ⟶ B)) : reach f ≤ len B := (reach_le (𝟙 _) (by simp)).trans (rank_le_tgt _)

theorem reach_add_rank (γ : B ⟶ Z) (z : ∀ i, f i ≫ γ = 0) : reach f + rank γ ≤ len B := by
  have := reach_le (f := f) (kernel.ι γ) fun i => ⟨_, kernel.lift_ι _ _ (z i)⟩
  linarith [rank_add_rank_le (kernel.condition γ)]

def Among (f' : κ → (A' ⟶ B)) (f : ι → (A ⟶ B)) : Prop := ∀ ⦃W⦄ (γ : B ⟶ W), (∀ i, f i ≫ γ = 0) → ∀ k, f' k ≫ γ = 0

omit [SemiLength C] in
theorem Among.lift (h : Among f' f) (m : Z ⟶ B) [Mono m] {g : ι → (A ⟶ Z)} (e : ∀ i, g i ≫ m = f i) (k) : ∃ g, g ≫ m = f' k :=
  ⟨_, Abelian.monoLift_comp m _ (h _ (fun i => by simp [← e]) k)⟩

theorem Among.add_le (h : Among f' f) (q : B ⟶ B') : reach f' + reach (f · ≫ q) ≤ reach f + reach (f' · ≫ q) := by
  refine sub_le_iff_le_add.1 (le_reach fun m _ g e => sub_le_comm.1 (le_reach fun n _ _ z => ?_))
  have a := reach_le (f := (f · ≫ q)) (m ≫ q) fun i => ⟨g i, by simp [← e]⟩
  have b := reach_le (f := f') (kernel.ι (m ≫ q ≫ cokernel.π n) ≫ m) fun k => by
    obtain ⟨u, e⟩ := h.lift m e k
    exact ⟨kernel.lift _ u (by simp [reassoc_of% e, ← reassoc_of% z]), by simpa⟩
  have c := rank_sylvester (m ≫ q) (cokernel.π n)
  rw [rank_of_epi (cokernel.π n), len_cokernel, Category.assoc] at c
  linarith [rank_comp_eq m (q ≫ cokernel.π n), rank_le_src m, rank_le_src n]

theorem Among.le (h : Among f' f) : reach f' ≤ reach f := le_reach fun m _ _ e => (reach_le m (h.lift m e)).trans (rank_le_src _)

theorem reach_comp_le (f : ι → (A ⟶ B)) (q : B ⟶ B') : reach (f · ≫ q) ≤ reach f :=
  le_reach fun m _ g e => (reach_le (m ≫ q) fun i => ⟨g i, by simp [← e]⟩).trans (rank_le_src _)

theorem reach_precomp (u : A' ⟶ A) (f : ι → (A ⟶ B)) : reach (u ≫ f ·) ≤ reach f := Among.le fun _ _ z _ => by simp [z]

theorem reach_modular (F : ι → (A ⟶ E)) (p : E ⟶ B) (p' : E ⟶ B') (q : B ⟶ B'') (z : ∀ {T} (k : T ⟶ E), k ≫ p' = 0 → k ≫ p ≫ q = 0)
    (small : ∀ {T} (k : T ⟶ E), k ≫ p' = 0 → k ≫ p = 0 → rank k ≤ x) : reach F + reach (F · ≫ p ≫ q) ≤ reach (F · ≫ p) + reach (F · ≫ p') + x := by
  suffices reach F + reach (F · ≫ p ≫ q) - x - reach (F · ≫ p') ≤ reach (F · ≫ p) by linarith
  refine le_reach fun {Z} m _ g e => sub_le_comm.1 (le_reach fun {Z'} m' _ g' e' => ?_)
  let u := kernel.ι (biprod.lift (p ≫ cokernel.π m) (p' ≫ cokernel.π m'))
  have c : u ≫ biprod.lift _ _ = 0 := kernel.condition _
  obtain ⟨s, hs⟩ : ∃ s, s ≫ m = u ≫ p := ⟨_, Abelian.monoLift_comp _ _ (by simpa using c =≫ biprod.fst)⟩
  obtain ⟨s', hs'⟩ : ∃ s, s ≫ m' = u ≫ p' := ⟨_, Abelian.monoLift_comp _ _ (by simpa using c =≫ biprod.snd)⟩
  have a := reach_le (f := F) u fun i => ⟨_, kernel.lift_ι _ _ (by ext <;> simp [← reassoc_of% e, ← reassoc_of% e'])⟩
  have b := reach_le (f := (F · ≫ p ≫ q)) (m ≫ q) fun i => ⟨g i, by simp [reassoc_of% e]⟩
  have k : (kernel.ι (u ≫ p') ≫ u) ≫ p' = 0 := by simp
  have h₁ : rank (u ≫ p') ≤ len Z' := hs' ▸ rank_comp_le_mid ..
  have h₂ := small (kernel.ι ((kernel.ι (u ≫ p') ≫ u) ≫ p) ≫ kernel.ι (u ≫ p') ≫ u) (by simp) ((Category.assoc ..).trans (kernel.condition _))
  have h₃ := rank_add_rank_le (f := kernel.ι (u ≫ p') ≫ s) (g := m ≫ q) (by simpa [reassoc_of% hs] using z _ k)
  have h₄ : rank ((kernel.ι (u ≫ p') ≫ u) ≫ p) = rank (kernel.ι (u ≫ p') ≫ s) := by rw [Category.assoc, ← hs, ← Category.assoc, rank_comp_mono]
  linarith [rank_comp_eq u p', rank_comp_eq (kernel.ι (u ≫ p') ≫ u) p]

theorem reach_le_comp (f : ι → (A ⟶ B)) (q : B ⟶ B') : reach f + rank q ≤ reach (f · ≫ q) + len B := by
  refine sub_le_iff_le_add.1 (le_reach fun m _ _ z => ?_)
  have c := rank_sylvester q (cokernel.π m)
  rw [rank_of_epi (cokernel.π m), len_cokernel] at c
  linarith [reach_add_rank (f := f) (q ≫ cokernel.π m) fun _ => by simp [← reassoc_of% z], rank_le_src m]

theorem reach_comp_mono (f : ι → (A ⟶ B)) (q : B ⟶ B') [Mono q] : reach (f · ≫ q) = reach f :=
  (reach_comp_le ..).antisymm (by linarith [reach_le_comp f q, rank_of_mono q])

end FormsAsCovers.Summit.Far.Lift
