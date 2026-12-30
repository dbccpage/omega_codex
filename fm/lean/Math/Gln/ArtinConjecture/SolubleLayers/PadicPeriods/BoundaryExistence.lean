import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.TwistMap
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscIdentity
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.Existence
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryField

open Filter Topology

namespace ArtinSoluble.P
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]
  {σ : Type} [Fintype σ]

theorem Roots.nonempty : Nonempty (Roots p) := Disc.nonempty_roots

theorem Roots.isOfFinOrder_θ (z : Roots p) (ℓ : σ → ℚ_[p]) (n : ℕ) : IsOfFinOrder (z.θ ℓ n) := Disc.finOrder_θ z ℓ n

theorem norm_coord_lt (χ : Chars p σ) (i : σ) : ‖coord χ i‖ < 1 := Disc.coord_lt χ i

theorem existsUnique_char (t : σ → PadicAlgCl p) (h : ∀ i, ‖t i‖ < 1) : ∃! χ : Chars p σ, coord χ = t := Disc.unique_char t h

theorem ev_add [CompleteSpace C] {a b : MvPowerSeries σ C} (ha : Bdd a) (hb : Bdd b) (χ : Chars p σ) :
    ev (a + b) χ = ev a χ + ev b χ := Disc.add_ev ha hb χ

theorem ev_mul [CompleteSpace C] {a b : MvPowerSeries σ C} (ha : Bdd a) (hb : Bdd b) (χ : Chars p σ) :
    ev (a * b) χ = ev a χ * ev b χ := Disc.mul_ev ha hb χ

theorem P1_1b [CompleteSpace C] {a : MvPowerSeries σ C} (ha : Bdd a) (χ₀ : Chars p σ)
    (h : ∀ ξ, IsOfFinOrder ξ → ev a (χ₀ * ξ) = 0) : a = 0 := Disc.eq_zero ha χ₀ h

theorem Boundary.exists [CompleteSpace C] [IsAlgClosed C] (z : Roots p) (k : Type) [Field k] [CharP k p]
    [IsAlgClosed k] (j : WittVector p k →+* C) (hj : ∀ x, ‖j x‖ ≤ 1)
    (hd : Dense {c : C | IsAlgebraic j.range c}) : ∃ B : Boundary p C, B.toRoots = z ∧ B.j.range = j.range :=
  (Bdry.Closure.exists_boundary z j hj hd).imp fun _ h => ⟨h.1, h.2.1⟩

namespace Boundary
variable (B : Boundary p C) {x y : B.F}

theorem mem_graph (n : ℕ) (c : C) : (x, c) ∈ B.graph n ↔ x ∈ B.R n ∧ B.ι n x = c :=
  Bdry.mem_graph_iff

theorem ι_algebraMap (n : ℕ) (c : C) : B.ι n (algebraMap C B.F c) = c :=
  ((B.mem_graph n c).1 ((B.graph n).algebraMap_mem c)).2

theorem ι_add (hx : x ∈ B.dagger) (hy : y ∈ B.dagger) : ∀ᶠ n in atTop, B.ι n (x + y) = B.ι n x + B.ι n y :=
  (Bdry.ev_ι_add_mul hx hy).mono fun _ h => h.1

theorem ι_mul (hx : x ∈ B.dagger) (hy : y ∈ B.dagger) : ∀ᶠ n in atTop, B.ι n (x * y) = B.ι n x * B.ι n y :=
  (Bdry.ev_ι_add_mul hx hy).mono fun _ h => h.2

theorem P1_1a (hx : x ∈ B.dagger) : Tendsto (fun n => ‖B.ι n x‖) atTop (𝓝 ‖x‖) :=
  Bdry.tendsto_dagger hx

theorem eq_zero_of_takes {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) (h : B.Takes l x 0) : x = 0 :=
  norm_eq_zero.1 <| tendsto_nhds_unique ((B.P1_1a h.1).mono_left hl)
    (tendsto_const_nhds.congr' (h.2.mono fun n hn => by simp [hn]))

theorem exists_tw (ℓ : σ → ℚ_[p]) (s : Finset C) (hs : ∀ c ∈ s, B.j.IsIntegralElem c) (y : MvPowerSeries σ C)
    (hy : ∀ m, y.coeff m ∈ Subring.closure (Set.range B.j ∪ s)) :
    ∃ a, B.IsTw ℓ (ev y) a ∧ ∀ m, a.coeff m ∈ B.O s :=
  (Bdry.exists_isTw ℓ hs y hy).imp fun _ h => ⟨h.1, h.2.1⟩

end Boundary
end ArtinSoluble.P
