import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Main

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Filter
open scoped NNReal Pointwise

variable {K Φ P Arr B J I E : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {S : Surface K Φ P} {f : P → ℝ} {Q : Set Site}

variable (J) in
def cases {Λ : ℕ → Degrees K Φ} (F : ℕ → ∀ j, Letters Arr I E (Λ j) Q) (R : ℕ → Rule Arr B) (𝓕 : ∀ j, Filter (Lat (Λ j))) : Filter (Case K Φ Arr B J I E Q) :=
  (atTop.curry atTop).bind fun a : ℕ × ℕ => (𝓕 a.2).bind fun W => 𝓟 {Y | ∃ w h k, ⟨_, F a.1 a.2, R a.1, W, w, h, k⟩ = Y}

omit [Serves K Φ] in
theorem eventually_cases {Λ : ℕ → Degrees K Φ} {F R} {𝓕 : ∀ j, Filter (Lat (Λ j))} {p : Case K Φ Arr B J I E Q → Prop} :
    (∀ᶠ Y in cases J F R 𝓕, p Y) ↔ ∀ᶠ n in atTop, ∀ᶠ j in atTop, ∀ᶠ W in 𝓕 j, ∀ w h k, p ⟨_, F n j, R n, W, w, h, k⟩ := by
  simp only [cases, eventually_bind, eventually_curry_iff, eventually_principal]
  exact eventually_congr (.of_forall fun _ => eventually_congr (.of_forall fun _ => eventually_congr (.of_forall fun _ =>
    ⟨fun a w h k => a _ ⟨w, h, k, rfl⟩, fun a _ ⟨w, h, k, e⟩ => e ▸ a w h k⟩)))

def Decides (c : NNReal) (r : ℕ) (D₀ : S.Excess) (X : ℕ → Cross S f) (𝒩 : Set Φ) (ring : Subring Φ) (arrow : ℕ → ℕ → Arr → Φ) (R : ℕ → Rule Arr B) (π : Fin 3 ↪ B) : Prop :=
  ∀ ⦃J I E α : Type⦄ ⦃Q⦄ (count b) (F : ℕ → ∀ j, Letters Arr I E (X j).degrees Q) (o : I) (𝓐 : ℕ → Set (Subring Φ)),
    (∀ n j, (F n j).ring = ring ∧ (F n j).arrow = arrow n j ∧ (F n j).letter (.inl o) = 1) → (∀ j, ∀ A ∈ 𝓐 j, (X j).degrees.IsTame A) →
    (∀ n j, ring ∈ 𝓐 j ∧ ∀ s : Finset ℕ, s.sup ((F n j).rings b) ∈ 𝓐 j) → ∀ (m : ℕ → _) (a) (𝓘 : Ultrafilter α) (Y : α → Case K Φ Arr B J I E Q),
    Tendsto Y 𝓘 (cases J F R fun j => Lat.deep _ (𝓐 j) 𝒩 (m j) ⊓ (X j).boxed r D₀ a) → ∀ μ > 0, (∀ᶠ i in 𝓘, μ ≤ (Y i).len) →
      ∃ 𝒰 𝒱, Case.IsLimit c count b (some ∘ π) (.map Y 𝓘) 𝒰 ∧ Orders.Compares (𝒰.map (.comap (.op <| .own ·))) 𝒱 o

end FormsAsCovers.Summit.Far.Boxes
