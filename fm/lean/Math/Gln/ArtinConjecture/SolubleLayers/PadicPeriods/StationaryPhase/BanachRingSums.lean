import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.OverconvergentSums
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.BanachRing

open Filter Topology

namespace ArtinSoluble.P.Boundary
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] (B : Boundary p C)

theorem nonempty_banach (m : ℕ) : Nonempty (B.Banach m) :=
  ⟨Bdry.banach B m⟩

theorem padicInt_mem (x : ℤ_[p]) : algebraMap (PadicAlgCl p) C (algebraMap ℚ_[p] _ x) ∈ Set.range B.j :=
  Bdry.padicInt_mem' B x

theorem isIntegralElem_of_norm_le {x : PadicAlgCl p} (h : ‖x‖ ≤ 1) : B.j.IsIntegralElem (algebraMap _ C x) :=
  Bdry.isIntegral_of_le B h

theorem isClosed_O {s : Finset C} (hs : ∀ c ∈ s, B.j.IsIntegralElem c) : IsClosed (B.O s : Set B.F) :=
  Bdry.closed_O hs

theorem norm_O {s : Finset C} (hs : ∀ c ∈ s, B.j.IsIntegralElem c) {x : B.F} (hx : x ∈ B.O s) : ‖x‖ ≤ 1 :=
  Bdry.O_le_one hs x hx

theorem sum_dagger {m : ℕ} (R : B.Banach m) {s : Finset C} (hs : ∀ c ∈ s, B.j.IsIntegralElem c) {ω α : Type}
    (deg : ω → ℕ) (hdeg : Tendsto deg cofinite atTop) {η Λ : ℝ} (h0 : 0 < η) (h1 : η < 1) (hΛ : 1 ≤ Λ)
    (y : ω → C) (hy : ∀ w, y w ∈ Subring.closure (Set.range B.j ∪ s) ∧ ‖y w‖ ≤ η ^ deg w)
    (c : α → ω → R.R) (δ : α → ℝ) (hδ : Tendsto δ cofinite (𝓝 0)) (hc : ∀ a w, ‖c a w‖ ≤ δ a * Λ ^ deg w) :
    ∀ᶠ n in atTop, B.Null n (fun a => ∑' w, y w • B.wit (R.incl (c a w))) ∧
      ∀ a, (∑' w, y w • B.wit (R.incl (c a w)), ∑' w, y w * B.ιW n (R.incl (c a w))) ∈ B.graph n :=
  (Bdry.sum_bounded_overconvergent R hs deg hdeg h0 h1 hΛ y hy c δ hδ hc).mono fun n ⟨x, u, z, h⟩ => by
    simp only [fun a => (h a).2.1.tsum_eq, fun a => (h a).2.2.tsum_eq]
    exact ⟨z, fun a => (h a).1⟩

theorem null_sum {m : ℕ} {α ι : Type} (s : Finset ι) (c : ι → B.F) (x : ι → α → B.F)
    (hc : ∀ i ∈ s, c i ∈ Subring.closure {y | B.Bounded m {y}}) (hx : ∀ i ∈ s, B.Null m (x i)) :
    B.Null m fun a => ∑ i ∈ s, c i * x i a :=
  Finset.sum_fn s (fun i a => c i * x i a) ▸
    Finset.sum_induction _ (B.Null m) (fun _ _ => Bdry.null_add) Bdry.null_zero fun i h => Bdry.null_mul (hc i h) (hx i h)

end ArtinSoluble.P.Boundary
