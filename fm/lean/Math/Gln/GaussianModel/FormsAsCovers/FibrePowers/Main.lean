import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.DegreeIndependence
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Transfer
import Gln.GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Main

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations.Laurent Grand Filter Topology
open Grand.Variety (late Consts HasPoints)

section
open Grand.Variety QuaternionForms
open scoped Pointwise
variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ}

def IsRatio (X : Pads K E) (N : Set X.F) : Prop := ∀ ε > 0, ∃ D, IsPolytope D ∧ ∀ᶠ i in late, ∃ σ ∈ Submodule.span Kᵐᵒᵖ (X.pad D i ∪ 1), IsUnit σ ∧
  ∃ (g : 𝔖) (y : X.F), ‖y‖ ≤ ε ∧ ∀ s ∈ N, ev s * od σ ∈ Submodule.span Kᵐᵒᵖ ((g • ·) '' X.pad (D + D) i) ⊔ ideal K y

theorem isRatio_of_narrow (X : Variety K E d) {N} (f : N.Finite) (h : ∀ δ > 0, ∃ t : ℚ, 0 < t ∧ IsNarrow X.toPads ((t : ℝ) • X.H) δ N) : IsRatio X.toPads N := by
  intro ε e
  obtain ⟨m, lt⟩ := exists_nat_one_div_lt (div_pos e three_pos)
  obtain ⟨θ, z, small⟩ := exists_pos_mul_lt (div_pos e three_pos) (m + 1 + 1)
  obtain ⟨δ, z, tiny⟩ := exists_pos_mul_lt z (2 ^ d)
  obtain ⟨t, p, h⟩ := h δ z
  obtain ⟨v, q, s⟩ := X.axioms.stable t p
  have vol {t : ℚ} (p : 0 < t) : X.vol ((t : ℝ) • X.H) = t ^ d * X.vol X.H := Grand.Variety.vol_smul X X.polytope p.le
  have le : X.vol ((t : ℝ) • X.H) ≤ v * 2 ^ d := by
    rw [← div_le_iff₀ (by positivity), vol p, mul_div_right_comm, ← div_pow]
    refine le_of_eq_of_le (mod_cast (vol (half_pos p)).symm) (ENNReal.toReal_le_of_le_ofReal q.le (Pads.Rk_space s ▸ Rk.mono_left
      (show X.Γ (((t / 2 : ℚ) : ℝ) • X.H) ≤ _ from iInf₂_le_of_le (t / 2) (by positivity) (by simp [← add_smul]))))
  refine ⟨_, X.polytope.ratCast_smul p.le, ?_⟩
  filter_upwards [h, (s v q).eventually_const_le (u := 1 - ε / 3) (by simpa [q.ne'])] with i h full
  obtain ⟨σ, a, u, g, y, n, b⟩ := exists_unit_denominator (Λ := X.κ i * v) (θ := θ) f (X.finite_pad ((t : ℝ) • X.H) i) (X.finite_pad ((t : ℝ) • X.H + (t : ℝ) • X.H) i)
    (mul_pos (Nat.cast_pos.2 (X.κ_pos i)) q) (by grw [excess_le_mul (K := K) (one_le_pow₀ (n := d) one_le_two), mul_assoc, ← le, h]; exact tiny) m.succ_pos
  exact ⟨σ, a, u, g, y, by push_cast [one_div] at n lt; linarith, b⟩

end

namespace Compositum
open GaussianFoundations GaussianFoundations.Galois Maass Grand.Count
open Grand.Volume (Exact)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor} {φ : Flow k}
  (𝓚 : Compositum 𝓕 φ) {d : ℕ}

structure Model (Y : Numbers (∀ j, (𝓕 j).E) d) where
  E : Type
  [group : AddCommGroup E]
  [module : Module ℚ E]
  f : E →+ ∀ j, (𝓕 j).E
  X : Variety (Op k.lin) E d
  numbers : X.numbers = Y.comap f
  [consts : Consts (Op Ω) X.F]
  covers : X.Covers late fun ψ => 𝓚.unit (f ψ)
  H : J → Val E → ℝ
  polytope (j) : IsPolytope (H j)
  nonneg (j) : 0 ≤ H j
  sum : X.H = ∑ j, H j
  big (j) : ∃ Q, IsPolytope Q ∧ 0 < Volume.vol (𝓕 j).numbers Q ∧ ∀ G : Val _, H j (G.comp f) = lift j Q G
  growth (n : ℕ) {δ : ℝ} : 0 < δ → ∃ e C, ∀ a : J → ℚ, (∀ j, 0 < a j) → HasGrowth X.toPads (∑ j, (a j : ℝ) • H j) n δ e C
  even : IsEven X.toPads

attribute [instance] Model.group Model.module Model.consts

instance (R) : Nonempty (𝓚.smallness.Stable late (𝓚.ruler R)) := (𝓚.isRuler R).nonempty_stable

variable [HasPoints (Op k.lin) (Op Ω)] [Algebra ℚ (Op Ω)] {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R))

theorem exists_model_ratio (e : 𝓢.D = d) (pos : 0 < d) (s : Finset (∀ j, (𝓕 j).E)) {S : Set (Σ j, Finset (Op (𝓕 j).F))} (count : S.Countable) :
    ∃ M : 𝓚.Model (𝓚.numbers 𝓢 e), ↑s ⊆ Set.range M.f ∧ ∀ N ∈ S, IsRatio M.X.toPads (Variety.emb (Op Ω) M.X.F '' (𝓚.op N.1 '' N.2)) := by
  classical
  choose t _ vertex using fun j => isPolytope_iff.1 (R j).polytope
  let T j := s.image (· j) ∪ t j
  let f := Fintype.linearCombination ℚ fun i : Σ j, T j => (Pi.single i.1 i.2.1 : ∀ j, (𝓕 j).E)
  have single j (ψ : T j) : f (Pi.single ⟨j, ψ⟩ 1) = Pi.single j ψ.1 := by simp [f]
  let P j (G : Val (𝓕 j).E) := ∑ ψ : T j, |G ψ|
  let H j (G : Val ((Σ j, T j) → ℚ)) := ∑ ψ : T j, |G (Pi.single ⟨j, ψ⟩ 1)|
  have p j : IsPolytope (P j) := by fun_prop
  have poly j : IsPolytope (H j) := by fun_prop
  have z j : 0 ≤ H j := fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have push j (G : Val _) : H j (G.comp f.toAddMonoidHom) = lift j (P j) G := by simp [H, P, lift, single]
  have le j : (R j).Q ≤ P j := fun G => by
    obtain ⟨ψ, m, e⟩ := vertex j G
    exact le_trans (e ▸ le_abs_self _) (Finset.single_le_sum (f := fun ψ : T j => |G ψ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨ψ, Finset.mem_union_right _ m⟩))
  have big j := (R j).big.trans_le (Volume.vol_mono _ (R j).polytope (p j) (le j))
  choose X x b using fun j => (𝓕 j).isUnits.exists_fills (𝓕 j).stable (p j) ((R j).nonneg.trans (le j))
  obtain ⟨X, num, sum, _, ⟨covers, even⟩, growth, narrow⟩ := 𝓚.exists_variety 𝓢 e (fun j => ⟨P j, p j, (R j).nonneg.trans (le j), big j, X j, x j, b j⟩) pos f.toAddMonoidHom poly z
    (fun ψ => ⟨‖ψ‖ + 1, by positivity, fun G => by
      nth_rw 1 [← (Pi.basisFun ℚ _).sum_repr ψ, map_sum, Finset.sum_apply, ← Fintype.sum_sigma fun i => |G (Pi.single i 1)|, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      grw [Val.map_rat, le_abs_self (_ * G _), abs_mul, ← norm_le_pi_norm ψ i, ← Rat.norm_cast_real, Real.norm_eq_abs]; simp [add_mul]⟩) push
    ((one_pos.trans_eq (𝓚.vol_ruler 𝓢 e).symm).trans_le (Volume.vol_mono _ (.sum fun j _ => isPolytope_lift (R j).polytope) (.sum fun j _ => isPolytope_lift (p j))
      (Finset.sum_le_sum fun j _ _ => le j _))) count
  refine ⟨⟨_, _, X, num, covers, H, poly, z, sum, fun j => ⟨_, p j, big j, push j⟩, fun n => growth n _, even⟩, fun ψ m =>
    ⟨∑ j, Pi.single ⟨j, ψ j, Finset.mem_union_left _ (Finset.mem_image_of_mem (· j) m)⟩ 1, by simp [single, Finset.univ_sum_single]⟩,
    fun N m => isRatio_of_narrow X (Set.toFinite _) fun δ q => ?_⟩
  obtain ⟨b, h⟩ := narrow N m δ q
  exact ⟨max b 1, by positivity, by simpa only [sum, Finset.smul_sum] using h (fun _ => max b 1) (fun _ => by positivity) (le_max_left ..)⟩

theorem exists_model (e : 𝓢.D = d) (pos : 0 < d) (s : Finset (∀ j, (𝓕 j).E)) : ∃ M : 𝓚.Model (𝓚.numbers 𝓢 e), ↑s ⊆ Set.range M.f :=
  (𝓚.exists_model_ratio 𝓢 e pos s Set.countable_empty).imp fun _ => And.left

end Compositum
end FormsAsCovers.Powers
