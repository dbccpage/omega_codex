import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Logarithm
open Filter Topology Finsupp

variable (p : ℕ) {A B : Type} [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]

def HasSlope (u : ℕ → A) (d : A) : Prop := ∃ v : ℕ → A, Tendsto v atTop (𝓝 d) ∧ ∀ j, u (p ^ j) = u 0 + p ^ j • v j

namespace HasSlope
variable {p} {u u' : ℕ → A} {d d' : A}

theorem congr (h : HasSlope p u d) (eq : ∀ m, u' m = u m) : HasSlope p u' d := funext eq ▸ h

theorem const (a : A) : HasSlope p (fun _ => a) 0 := ⟨0, tendsto_const_nhds, by simp⟩

theorem map (h : HasSlope p u d) (T : A →+ B) (hT : Continuous T) : HasSlope p (fun m => T (u m)) (T d) :=
  h.elim fun _ h => ⟨_, (hT.tendsto _).comp h.1, fun j => by simp only [h.2, map_add, map_nsmul, Function.comp_apply]⟩

theorem unique [NeZero p] [T2Space A] [IsAddTorsionFree A] (h : HasSlope p u d) (h' : HasSlope p u d') : d = d' :=
  h.elim fun _ h => h'.elim fun _ h' => tendsto_nhds_unique h.1 <| h'.1.congr fun j =>
    nsmul_right_injective (NeZero.ne (p ^ j)) (add_left_cancel ((h'.2 j).symm.trans (h.2 j)))

open PowerSeries in
open scoped PowerSeries.WithPiTopology in
theorem of_coeff {u : ℕ → A⟦X⟧} {d : ℕ → A} (h : ∀ n, HasSlope p (fun m => coeff n (u m)) (d n)) :
    HasSlope p u (.mk d) := by
  choose v lim eq using h
  exact ⟨fun j => .mk (v · j), (WithPiTopology.tendsto_iff_coeff_tendsto ..).2 (by simpa),
    fun j => PowerSeries.ext fun n => by rw [map_add, map_nsmul, coeff_mk]; exact eq n j⟩

variable [IsTopologicalRing A]

theorem add (h : HasSlope p u d) (h' : HasSlope p u' d') : HasSlope p (fun m => u m + u' m) (d + d') :=
  h.elim fun _ h => h'.elim fun _ h' => ⟨_, h.1.add h'.1, fun j => by simp only [h.2, h'.2]; ring⟩

theorem const_mul (h : HasSlope p u d) (a : A) : HasSlope p (fun m => a * u m) (a * d) :=
  h.map (.mulLeft a) (continuous_const_mul a)

theorem sum {ι : Type} [Fintype ι] {u : ι → ℕ → A} {d : ι → A} (h : ∀ i, HasSlope p (u i) (d i)) :
    HasSlope p (fun m => ∑ i, u i m) (∑ i, d i) := by
  choose v lim eq using h
  exact ⟨_, tendsto_finsetSum _ fun i _ => lim i, fun j => by simp only [eq, Finset.sum_add_distrib, Finset.smul_sum]⟩

theorem mul (hp : IsTopologicallyNilpotent (p : A)) (h : HasSlope p u d) (h' : HasSlope p u' d') :
    HasSlope p (fun m => u m * u' m) (u' 0 * d + u 0 * d') := by
  obtain ⟨v, lim, eq⟩ := h
  obtain ⟨v', lim', eq'⟩ := h'
  refine ⟨fun j => u' 0 * v j + u 0 * v' j + p ^ j * (v j * v' j), ?_, fun j => ?_⟩
  · simpa using ((lim.const_mul _).add (lim'.const_mul _)).add (Tendsto.mul hp (lim.mul lim'))
  · simp only [eq, eq', nsmul_eq_mul, Nat.cast_pow]
    ring

theorem pow (hp : IsTopologicallyNilpotent (p : A)) (h : HasSlope p u d) :
    ∀ n : ℕ, HasSlope p (fun m => u m ^ n) (n * u 0 ^ (n - 1) * d)
  | 0 => by simpa using const 1
  | 1 => by simpa
  | n + 2 => by
    convert (h.pow hp (n + 1)).mul hp h using 1
    · simp only [pow_succ]
    · simp
      ring

end HasSlope

variable {G X k : Type} [Group G] [MulAction G X] [CommRing k] [Algebra k A] [Algebra k B]

def lie (γ : G) (f : X → A) (y : X) : A := Classical.epsilon (HasSlope p fun m => f (γ ^ m • y))

def lieSum (ξ : G →₀ k) (f : X → A) (y : X) : A := linearCombination k (lie p · f y) ξ

variable (G) in
def IsDifferentiable (f : X → A) : Prop := ∀ (γ : G) y, HasSlope p (fun m => f (γ ^ m • y)) (lie p γ f y)

def transport (σ : k →+* k) (τ : X → X) (μ : X →₀ k) : X →₀ k := μ.sum fun x c => single (τ x) (σ c)

omit [TopologicalSpace A] [TopologicalSpace B] in
theorem linearCombination_transport {σ : k →+* k} {τ : X → X} {f : X → A} {f' : X → B} (T : A →ₛₗ[σ] B)
    (h : ∀ x, f' (τ x) = T (f x)) (μ : X →₀ k) : linearCombination k f' (transport σ τ μ) = T (linearCombination k f μ) := by
  rw [linearCombination_apply k μ, transport]
  simp [map_finsuppSum, h]

variable {p} {f : X → A} {f' : X → B} {γ γ' : G} {y y' : X} {d : A}

theorem lieSum_apply (ξ : G →₀ k) : lieSum p ξ f y = ∑ γ ∈ ξ.support, ξ γ • lie p γ f y := rfl

theorem lieSum_eq (ξ : G →₀ k) : lieSum p ξ f = ∑ γ ∈ ξ.support, ξ γ • lie p γ f := by
  ext
  simp [lieSum_apply]

theorem HasSlope.hasSlope_lie (h : HasSlope p (fun m => f (γ ^ m • y)) d) :
    HasSlope p (fun m => f (γ ^ m • y)) (lie p γ f y) := Classical.epsilon_spec ⟨d, h⟩

variable [NeZero p] [T2Space B] [IsAddTorsionFree B]

theorem HasSlope.lie_eq {u : ℕ → B} {d : B} (h : HasSlope p u d) (eq : ∀ m, f' (γ ^ m • y) = u m) : lie p γ f' y = d :=
  (h.congr eq).hasSlope_lie.unique (h.congr eq)

theorem lie_sum [IsTopologicalRing B] {ι : Type} [Fintype ι] {f : ι → X → B} (h : ∀ i, IsDifferentiable p G (f i))
    (c : ι → B) (γ : G) : lie p γ (∑ i, c i • f i) = ∑ i, c i • lie p γ (f i) :=
  funext fun y => ((HasSlope.sum fun i => (h i γ y).const_mul (c i)).lie_eq (by simp)).trans (by simp)

namespace IsDifferentiable
variable (hf : IsDifferentiable p G f)
include hf

theorem lie_map (T : A →+ B) (hT : Continuous T) (h : ∀ γ : G, f' (γ • y') = T (f (γ • y))) (γ : G) :
    lie p γ f' y' = T (lie p γ f y) := ((hf γ y).map T hT).lie_eq fun _ => h _

theorem lieSum_map (T : A →ₗ[k] B) (hT : Continuous T) (h : ∀ γ : G, f' (γ • y') = T (f (γ • y))) (ξ : G →₀ k) :
    lieSum p ξ f' y' = T (lieSum p ξ f y) := by
  simp [lieSum_apply, hf.lie_map T.toAddMonoidHom hT h]

theorem lie_conj {σ : G} (T : A →+ B) (hT : Continuous T) (h : ∀ y, f' (σ • y) = T (f y)) (γ : G) (y : X) :
    lie p (σ * γ * σ⁻¹) f' (σ • y) = T (lie p γ f y) := ((hf γ y).map T hT).lie_eq fun _ => by simp [mul_smul, h]

theorem lieSum_conj {σ : G} {s : k →+* k} (T : A →ₛₗ[s] B) (hT : Continuous T) (h : ∀ y, f' (σ • y) = T (f y))
    (ξ : G →₀ k) (y : X) : lieSum p (transport s (σ * · * σ⁻¹) ξ) f' (σ • y) = T (lieSum p ξ f y) :=
  linearCombination_transport T (hf.lie_conj T.toAddMonoidHom hT h · y) ξ

end IsDifferentiable
end MainClauses.AnabelianReciprocity.ProP.Two.Logarithm
