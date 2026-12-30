import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.DeepGammaFactors
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.DeepPrimitivity

noncomputable section
namespace ArtinSoluble.C.Crit
open Mix Filter Topology Lines
open Z (Twist Coords)
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {fr : Frame t K} {z : P.Roots p} {k : GQ → ℤ} {χ : Twist K} {σ : Type} [Fintype σ]
  {X : ℕ → GQ → ℂ_[p]} (ht : t.Good) (hK : t.Over K) (fixed : IsFixedField K.toSubgroup) (alg : MixedFunctionalEquation.Alg B k χ X) (crit : t.Crit k)
include ht hK fixed alg crit

theorem exists_eps_eq_one_not_isOfFinOrder : ∃ g : K.toSubgroup, eps p g = 1 ∧ ¬ IsOfFinOrder (χ g) := by
  refine (DeepGammaFactors.exists_infinite fixed alg ⊤ isClosed_univ (b := ofAbsGaloisRat p Qb.conj) (c := 1) (s := 1) (s' := 1) (fun _ => trivial)
    (fun _ => trivial) fun e => ?_).imp fun _ h => h.2
  have := ht.conj_mem 1
  simp only [map_one, one_mul, toAbsGaloisRat_ofAbsGaloisRat] at e
  rw [← crit, ← crit, mul_one, e] at this; exact iff_not_self this

theorem exists_nondeg (i : Fin fr.n) : ∃ g : K.toSubgroup, ↑g ∈ (fr.place i).D ∧ eps p g = 1 ∧ ¬ IsOfFinOrder (χ g) := by
  have l := (Loc.lists fr i ht hK).2
  obtain ⟨s, hs⟩ := l.ne
  have m : ∀ s, decAt B (fr.base i) s ∈ (fr.place i).D := fun s => (Loc.D_eq fr i).ge ⟨s, rfl⟩
  exact DeepGammaFactors.exists_infinite fixed alg _ (fr.place i).isClosed_D m m (s := s) (s' := fr.s i) fun e =>
    l.off ⟨i, rfl⟩ ((crit _).1 (((crit _).2 hs).trans e.le))

theorem exists_gamma (sub : B.P false ⊆ t.conn) (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : Twist K, IsDepth S n θ → ∃ Γ : 𝕌 p,
    ‖Γ‖ = √p ^ (-n * weightSum₃ K k {g | B.inducedPlace g ∈ t.conn \ B.P false}) ∧
    ∀ T (ψ : Twist K) v, IsLevel K.toSubgroup T → (∀ w ∈ pPlaces p, TrivOn ψ.toMonoidHom w.D) →
      HasVal t T k (χ * θ * ψ) (B.P false) v → HasVal t T k (χ * θ * ψ) t.conn (Γ * v) :=
  DeepGammaFactors.gamma ht fixed alg crit mu hK (DeepGammaFactors.finitePrime_P ht hK) sub

variable (fr z) in
theorem exists_prim (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) : ∃ M : ℕ → ℝ, Tendsto M atTop (𝓝 1) ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (θ : Twist K) (ρ : MatRep K.toSubgroup Unit (IntegersOfPadicAlgCl p)), IsDepth S n θ → (∀ g, (ρ g () ()).1 = (χ * θ) g) →
      ∃ (c : fr.Vec (IntegersOfPadicAlgCl p)) (a : IntegersOfPadicAlgCl p) (l : Fin fr.n → 𝕌 p), Gal.IsPrim ℤ_[p] ρ fr.place c a ∧ ‖a.1‖⁻¹ ∈ Set.Icc 1 (M n) ∧
        ‖∏ i, l i * (-k (embOf fr i)).toNat.factorial‖ / √p ^ (-n * ∑ i, (2 * k (embOf fr i) - 1)) ∈ Set.Icc 1 (M n) ∧
        fr.IsStar z (χ * θ) (fun i => l i • (c i).mapRange integersEmbedding (map_zero _)) ∧
        fr.BK .univ (χ * θ) fun i => l i • (c i).mapRange integersEmbedding (map_zero _) :=
  DeepGammaFactors.diagonal fun _ => DeepGammaFactors.prim fr z ht hK fixed alg crit mu

end ArtinSoluble.C.Crit
