import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.GlobalMatching

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open NumberField Matrix MeasureTheory Filter Topology Chevalley Module
open GaussianFoundations.Ideles (Place arch)
open scoped AdeleRing Pointwise
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {E F H : Type} [Field E] [NumberField E]
  [Field F] [NumberField F] [Algebra E F] {v : Place E} {w : Place F} {θ : Gal(F/E)} {m : ℕ}

structure Lifts (c : Convenient v w) (S : Splitting G θ m) (L : Subgroup (G.points 𝔸[E])) (L' : Subgroup (G.points 𝔸[F])) : Prop where
  level : IsLevel G v L
  level' : IsLevel G w L'
  mem (g) : extend G E F g ∈ L' ↔ g ∈ L
  matching (μ) (z : ι → (w.adicCompletion F)ˣ) : Contracts C μ → (∀ a b, G.wt a ⬝ᵥ μ = G.wt b ⬝ᵥ μ → G.wt a = G.wt b) →
    (∀ i, Valued.v (z i).1 = WithZero.exp (-μ i)) →
    letI a := G.place v (toral G (c.norm ∘ z))
    letI a' := G.place w (toral G z)
    (ConjAct.toConjAct a • L).relIndex L = (ConjAct.toConjAct a' • L').relIndex L' ∧
    ∃ M : Matching (extend G E F) (twist G θ) (spin G θ) L' (DoubleCoset.doubleCoset a L L) (DoubleCoset.doubleCoset a' L' L'), ∀ k,
      S.toMulEquiv (toReal G F (M.δ k)) = Pi.mulSingle (Fin.last m) (toReal G E (M.h k)) ∧ SameFlat G (extend G E F (M.h k)) (M.ω k) (M.ω' k)

theorem exists_lifts : ∃ N : ℕ, ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (v : Place E) (w : Place F)
    (c : Convenient v w) (θ : Gal(F/E)) (m) (S : Splitting G θ m), N < finrank E F → θ ≠ 1 →
    ∀ V ∈ 𝓝 (1 : G.points 𝔸[E]), ∃ L L', Lifts G c S L L' ∧ ∀ g ∈ L, toReal G E g = 1 → G.component v g = 1 → g ∈ V := by
  obtain ⟨N, large⟩ := eventually_atTop.1 (Norms.eventually_large G)
  refine ⟨N, fun E F _ _ _ _ _ v w c θ m S big ne V nhds => ?_⟩
  obtain ⟨a, p, small⟩ := Norms.exists_principal nhds
  obtain ⟨b, q, good⟩ := Norms.exists_good c ne
  refine ⟨_, _, ⟨Norms.isLevel G v (mul_ne_zero p q), Norms.isLevel G w (mul_ne_zero p q), Norms.extend_mem_level c, fun μ z contracts sep order => ?_⟩,
    fun g m real one => small _ (dvd_mul_right a b) g ?_ real⟩
  · have h : Norms.Data G θ (a * b) μ z := ⟨ne, good _ (dvd_mul_left b a), contracts, sep, order⟩
    exact ⟨by rw [Norms.relIndex_level, Norms.relIndex_level, h.relIndex c], h.exists_matching c (large _ big.le c.prime) S⟩
  · rw [Norms.ext_away v (g := g) (h := Norms.away G v g) (by simpa) (by simpa) (by simp)]
    exact (Norms.mem_level.1 m).1

end ArthurParameters.Change
