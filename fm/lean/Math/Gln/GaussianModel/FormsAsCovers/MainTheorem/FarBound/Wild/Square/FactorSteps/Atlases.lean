import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.ChoicesExist

noncomputable section

namespace FormsAsCovers.Summit.Far.WingBlurStep

open Filter Main

variable {G : Given}

def atlases (Y : Scene G) : Filter (Atlases Y) :=
  Y.T.counted.aligned.bind fun one => Y.target.square.counted.aligned.bind fun two => ⨆ (above) (spare), pure ⟨one, two, above, spare⟩

theorem eventually_atlases {Y : Scene G} {p : Atlases Y → Prop} :
    (∀ᶠ A in atlases Y, p A) ↔ ∀ᶠ one in Y.T.counted.aligned, ∀ᶠ two in Y.target.square.counted.aligned, ∀ above spare, p ⟨one, two, above, spare⟩ := by
  simp only [atlases, eventually_iSup, eventually_bind, eventually_pure]

instance (Y : Scene G) : (atlases Y).NeBot := ⟨fun e => by
  obtain ⟨one, h, a⟩ := ((eventually_atlases.1 (eventually_false_iff_eq_bot.2 e)).and (Counted.aligned_le (Transport.eventually_isSpare Y.T.counted))).exists
  obtain ⟨two, h, above, b⟩ := (h.and ((Y.target.square.eventually_above one).and (Counted.aligned_le (Transport.eventually_isSpare Y.target.square.counted)))).exists
  exact h above ⟨a, b⟩⟩

theorem of_atlases {p q : Choices G → Prop} (h : ∀ᶠ C in Main.choices G, p C)
    (key : ∀ C : Choices G, (∀ᶠ A in atlases C.toScene, p { C with atlases := A }) → ∀ᶠ A in atlases C.toScene, q { C with atlases := A }) : ∀ᶠ C in Main.choices G, q C :=
  eventually_choices.2 fun Y => (eventually_choices.1 h Y).mono fun k h => h.mono fun o h => h.mono fun N h => h.mono fun ε h A => (h A).mono fun S h => h.mono fun η h =>
    h.mono fun κ h K B => eventually_atlases.1 (key ⟨Y, k, o, N, ε, A, η, κ, S, K, B, (atlases Y).nonempty_of_neBot.some⟩ (eventually_atlases.2 (h K B)))

end FormsAsCovers.Summit.Far.WingBlurStep
