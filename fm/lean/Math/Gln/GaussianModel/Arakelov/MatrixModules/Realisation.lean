import Gln.GaussianModel.Arakelov.MatrixModules.FreeModules
import Gln.GaussianModel.Varieties.Transfer.Defs
import Gln.GaussianModel.RankTwo.Planes.Matrices.Size

noncomputable section
namespace Arakelov
open Filter GaussianVarieties GaussianCohomology GaussianFoundations.Laurent
open Maass (Scale)
open GaussianFoundations (Site)
open RankTwoForms.Planes (Adm)
variable {τ : Scale}

instance {P : (τ → Qbar) → Prop} [h : RankTwoForms.Planes.SumClosed P] : SumClosed P := ⟨h.congr, h.neg, fun p k => h.long_sum p fun x e => k x (by simpa using e)⟩
instance {P : (τ → Qbar) → Prop} [h : RankTwoForms.Planes.RingClosed P] : RingClosed P := ⟨h.one, h.mul⟩

structure Realisation (τ : Scale) {F R : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] (γ : Germs F R) (𝔽 : Type) [Ring 𝔽] [Norm 𝔽] [Neumann 𝔽] where
  legs : Action 𝔽 (Adm (τ := τ))
  coef : F →+* 𝔽
  commute (m x) : Commute (legs.op m) (coef x)
  scalars (c : Qbar) : legs.op (.const fun _ => c) = coef (algebraMap Qbar F c)
  rank_le {Λ : Type} [Fintype Λ] {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (l : Λ ↪ Site) (P : Place Λ V) (Q : Place Λ W)
      {f : ∀ i, Matrix (V i) (W i) Qbar} {r : ℝ} : Entries Adm f → (∀ᶠ i in τ.𝒰, (f i).rank ≤ r * τ.N i ^ Fintype.card Λ) → mrank (legs.mat l P Q f) ≤ r
  lines {Λ α β : Type} [Fintype Λ] [DecidableEq Λ] [Fintype α] [Fintype β] (A : Matrix α β (Λ × Qbar × ℝ ⊕ F)) (l : Λ ↪ Site) {b : ℝ}
      (P : Place Λ fun i : τ => Λ → Fin ⌈b * τ.N i⌉₊) : 0 < b →
    mrank (Matrix.comp _ _ _ _ _ <| A.map <| Sum.elim (fun m => legs.mat l P P fun _ => Line.jet _ m) fun x => coef x • legs.mat l P P fun _ => 1) =
      b ^ Fintype.card Λ * γ.lineRank b A

end Arakelov
