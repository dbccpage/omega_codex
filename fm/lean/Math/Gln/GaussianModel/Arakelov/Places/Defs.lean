import Gln.GaussianModel.Varieties.Pascal.Main

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Places Filter Topology GaussianVarieties GaussianVarieties.Pascal Setting Ground

def Conj {L : Lin} [World L] {α : Type} (ε h : ℝ) (X Y : α → L.Sub Unit) : Prop :=
  ∃ u : L.Map Unit Unit, Function.Bijective u ∧ Bdl u.graph ∧ ht u.graph ≤ h ∧ ∀ a, dist (u.image (X a)) (Y a) ≤ ε

variable [Ground] {ι : Type} [Finite ι]

structure OverNumbers (X : L.Sub ι) : Prop where
  field : field matrices X
  fixed : ∀ᶠ σ in 𝓝 1, translate matrices 0 σ X = X

def spot (s : Option Nat.Primes) : L.Div := s.elim matrices.infty matrices.splitting.div

abbrev time (t : ℝ) : Z := (.ofAdd t, 1)

structure IsWanderingPlace (v : L.Place) : Prop where
  remote : Remote matrices v
  lossless {ι : Type} [Finite ι] {X Y : L.Sub ι} : Kbar X → Kbar Y →
    Tendsto (fun t => dist (val v (flow t X)) (val v (flow t Y))) atBot (𝓝 (dist X Y))
  lines {Λ α β : Type} [Fintype Λ] [DecidableEq Λ] [Fintype α] [Fintype β] (A : Matrix α β (Λ × Qbar × ℝ ⊕ F)) {b ε : ℝ} : 0 < b → 0 < ε →
    ∀ᶠ t in atBot, ∀ ⦃n⦄ (P : Legs n), (∀ k, (RankTwoForms.Planes.Width.N τ).Ratio (n · k) (b * Real.exp t)) →
      (∀ p q y, A p q = .inr y → Laurent.Lies P.frame.sitesᶜ y) →
        |rankAt v (A.map (Sum.elim P.jet fun y => toOps (actOp (time t) y))) - germs.lineRank b A| ≤ ε

end Arakelov.Places
