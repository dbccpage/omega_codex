import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Purity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.LeadingCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter Topology Chars

variable {p n : ℕ} [Fact p.Prime] {ι G G' C Λ : Type} [Fintype ι] [DecidableEq ι] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] {E : Edge p G} {y : G →ₜ* Multiplicative ℤ_[p]}

namespace Arc

variable (p C) in
def small : Filter (Chars (Multiplicative ℤ_[p]) C) := comap (fun θ => (θ (.ofAdd 1) : C) - 1) (𝓝[≠] 0)

theorem basis : TorusBasis p fun _ : Unit => Multiplicative.ofAdd (1 : ℤ_[p]) :=
  TorusBasis.of_equiv (p := p) (G := Multiplicative ℤ_[p]) (σ := Unit) ⟨⟨⟨fun a => .ofAdd fun _ => a.toAdd, fun f => .ofAdd (f.toAdd ()), fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩,
    continuous_ofAdd.comp (continuous_pi fun _ => continuous_toAdd), continuous_ofAdd.comp ((continuous_apply ()).comp continuous_toAdd)⟩

theorem ball_mem {r : ℝ} (h : 0 < r) : Chars.ball C .univ r ∈ small p C :=
  ⟨_, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds 0 h), fun _ m => (basis.mem_ball h.le).2 fun _ => mem_closedBall_zero_iff.1 m⟩

instance : (small p C).NeBot :=
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  let := NontriviallyNormedField.ofNormNeOne (𝕜 := C) ⟨algebraMap ℚ_[p] C p, by simpa using NeZero.ne p, by rw [norm_algebraMap']; exact Padic.norm_p_lt_one.ne⟩
  (NormedField.nhdsNE_neBot (0 : C)).comap_of_range_mem (nhdsWithin_le_nhds (mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun x m =>
    ((basis (p := p)).existsUnique (fun _ => x) fun _ => mem_ball_zero_iff.1 m).exists.imp fun _ h => h ()))

theorem tendsto_apply (χ : Chars G C) (g) : Tendsto (fun θ : Chars _ C => ((χ * θ.comp y) g : C)) (small p C) (𝓝 (χ g)) := by
  have : Tendsto (fun θ : Chars _ C => (θ (y g) : C)) (small p C) (𝓝 1) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ h =>
    mem_of_superset (ball_mem h) fun _ m => mem_closedBall_iff_norm.2 (m _ trivial)
  simpa using this.const_mul (χ g : C)

variable (hy : ∀ d ∈ E.D, y d = 1)
include hy

theorem t_eq (χ : Chars G C) (θ : Chars _ C) : E.t (χ * θ.comp y) = E.t χ := by simp [Edge.t, hy _ E.γ_mem]

theorem near {P : Chars G C → Prop} (h : ∀ᶠ χ in E.near C, P χ) : ∀ᶠ χ in E.near C, ∀ θ : Chars _ C, P (χ * θ.comp y) := by
  obtain ⟨c, -, h⟩ := (hasBasis_iInf_principal (s := E.nearSet C) (Antitone.directed_ge fun _ _ => E.nearSet_anti)).eventually_iff.1 h
  refine (E.eventually_nearSet C c).mono fun χ m θ => h ⟨?_, fun d a b => ?_⟩ <;> rw [t_eq hy]
  exacts [m.1, by simpa [hy d a] using m.2 d a b]

theorem tendsto {f : Chars G C → C} (h : E.HolNear f) : ∀ᶠ χ in E.near C, Tendsto (fun θ : Chars _ C => f (χ * θ.comp y)) (small p C) (𝓝 (f χ)) := by
  obtain ⟨c, h⟩ := h
  filter_upwards [E.eventually_nearSet C (c + 1), near hy (E.eventually_nearSet (C := C) (c + 1))] with χ m mθ
  obtain ⟨r, r0, r1, mr⟩ := Chars.exists_ball (p := p) χ
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨a, k, h⟩ := h _ (affinoid_ball (p := p) r1) (ε / 3) (by positivity)
  have : Tendsto (fun θ : Chars _ C => (E.t χ ^ k)⁻¹ • poly a (χ * θ.comp y)) (small p C) (𝓝 ((E.t χ ^ k)⁻¹ • poly a χ)) :=
    (tendsto_finset_sum _ fun g _ => (tendsto_apply χ g).smul_const _).const_smul _
  filter_upwards [ball_mem r0, Metric.tendsto_nhds.1 this (ε / 3) (by positivity)] with θ b d
  have u := h (χ * θ.comp y) ⟨mul_mem_ball r1 mr fun g _ => b _ trivial, mθ θ⟩
  have v := h χ ⟨mr, m⟩
  rw [t_eq hy, ← dist_eq_norm] at u
  rw [← dist_eq_norm'] at v
  exact (dist_triangle4 ..).trans_lt ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt u d) v).trans_eq (add_thirds ε))

end Arc

theorem HasLead.eq {f f' : Chars G C → C} {χ d d' s g} (h : HasLead n y f χ d) (h' : HasLead n y f' χ d')
    (e : ∀ θ : Chars _ C, f (χ * θ.comp y) = s * (((χ * θ.comp y) g : C) * f' (χ * θ.comp y))) : d = s * χ g * d' :=
  tendsto_nhds_unique (l := Arc.small p C) h ((((Arc.tendsto_apply (y := y) χ g).const_mul s).mul h').congr fun θ => by rw [e]; ring)

theorem hasLead_val {E' : Edge p G'} {π} (hπ : E.IsHom E' π) {τ φ : ι → G}
    (tame : ∀ k : ι ⊕ ι, ∃ a : G →ₜ* Multiplicative ℤ_[p], a (k.elim τ φ) = .ofAdd 1 ∧ (∀ j ≠ k, a (j.elim τ φ) = 1) ∧ ∀ d ∈ E.D, a d = 1)
    {Θ : E.𝔸 Λ} (h : Θ.IsOver) {c} (e : Θ = Expansion.form c (fun i => (E.univ Λ (τ i)).1 - 1) fun i => 1 - E.univ Λ (φ i))
    (πτ : ∀ i, π (τ i) = 1) (πφ : ∀ i, π (φ i) = 1) {j : Λ →+* C} (hj : IsPoint j) (J : Finset ι) (hy : ∀ d ∈ E.D, y d = 1)
    (yτ : ∀ i, y (τ i) = .ofAdd (if i ∈ J then 1 else 0)) (yφ : ∀ i, y (φ i) = .ofAdd (if i ∈ J then 0 else -1)) :
    (Edge.map hπ (.id Λ) (c J)).IsOver ∧ ∀ᶠ χ in E'.near C, HasLead (Fintype.card ι) y (E.val j Θ) (χ.comp π) (E'.val j (Edge.map hπ (.id Λ) (c J)) χ) := by
  obtain ⟨c', e', o⟩ := Purity₂.Tr.exists_over E tame h e (Edge.map hπ (.id Λ)) (by simp [Edge.univ, πτ]) (by simp [Edge.univ, πφ])
  rw [← (o J).2, e']
  refine ⟨Edge.isOver_map _ _ (o J).1, ?_⟩
  filter_upwards [E.val_map (C := C) hj hπ (.id Λ) (o J).1, (hπ.tendsto C).eventually (Arc.tendsto hy (E.overFun_val (C := C) hj (o J).1).1),
    (hπ.tendsto C).eventually (Arc.near hy (Purity₂.Tr.val_form (C := C) E hj τ φ fun J => (o J).1))] with χ v lim form
  have lim := lim.mul ((Arc.tendsto_apply (y := .id _) (1 : Chars _ C) (Multiplicative.ofAdd (-1 : ℤ_[p]))).pow Jᶜ.card)
  rw [show ((1 : Chars _ C) (Multiplicative.ofAdd (-1 : ℤ_[p])) : C) = 1 from rfl, one_pow, mul_one] at lim
  rw [v]
  refine lim.congr' ?_
  filter_upwards [preimage_mem_comap self_mem_nhdsWithin] with θ (ne : (θ (.ofAdd 1) : C) - 1 ≠ 0)
  have a (i) : algebraMap C C ((χ.comp π * θ.comp y) (τ i)) - 1 = if i ∈ J then (θ (.ofAdd 1) : C) - 1 else 0 := by split_ifs with m <;> simp [πτ, yτ, m]
  have b (i) : 1 - algebraMap C C ((χ.comp π * θ.comp y) (φ i)) = if i ∈ J then 0 else ((θ (.ofAdd 1) : C) - 1) * θ (.ofAdd (-1)) := by
    split_ifs with m <;> simp [πφ, yφ, m, sub_mul]
  simp only [form, a, b]
  have mo (a b : ι → C) (J) : Expansion.mono a b J = (∏ i ∈ J, a i) * ∏ i ∈ Jᶜ, b i := by
    simp [Expansion.mono, Finset.prod_ite, Finset.filter_not, Finset.compl_eq_univ_sdiff]
  rw [Expansion.form, Fintype.sum_eq_single J, mo, Finset.prod_ite_of_true fun _ h => h, Finset.prod_ite_of_false fun _ => Finset.mem_compl.1,
    Finset.prod_const, Finset.prod_const, eq_div_iff (pow_ne_zero _ ne), ← J.card_add_card_compl, mul_pow, one_mul, show θ.comp (.id _) = θ from rfl]
  · ring
  intro I n
  by_contra z
  simp only [mo, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists] at z
  exact n (Finset.ext fun i => by by_cases u : i ∈ J <;> grind [Finset.mem_compl])

end ArtinSoluble.L.LagrangianBundles
