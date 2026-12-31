import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.KernelFormula
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.LosTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.Pullback

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Diagonal Diagonal.Seeds

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] [Fintype ι] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {B : Fibration X} {B₀ : Fibration X₀}

theorem contracts_product {S : Pairing X} {E : Base X} {c : (P → ℝ) → ℝ → E.cone} {R N : Type} [Ring R] [AddCommGroup N] [Module R N] [Module S.Φ N] [SMulCommClass S.Φ R N]
    {G : Gauge R} (flat : (S.product R N).IsFlat G E c) : Contracts ⟨R, N, G, _, flat⟩ := fun π => ⟨AddMonoidHom.eval π, fun _ _ => rfl⟩

namespace Along

variable (f : Along ι B₀ B) (Z : B₀.Seed) (S : B.Square)

theorem agree (w) : ((f.seed Z).pairing S).x (X.self.embed (f.x w)) = ((f.seed Z).pairing S).y (X.self.embed (f.x w)) :=
  (S.embed_x _).symm.trans ((congrArg _ (f.emb_unit w ▸ S.x_base _)).trans (S.embed_y _))

abbrev lowering : f.link.Lowering ((f.seed Z).pairing S) (degrees B₀) := (f.seed Z).descent S (f.carries Z)

example {C : S.Slight} {T : ((f.seed Z).pairing S).Contacts} (same : T.Slight = C.Exact) (E : Base X) (H : P → ℝ) :=
  f.exists_words_seq (E := E) (H := H) (f.agree Z S) (f.lowering Z S) ((f.seed Z).contactTransfer S same) ((f.seed Z).isFree S)

end Along

end FormsAsCovers.Summit.Far
