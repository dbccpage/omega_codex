import Gln.GaussianModel.ArthurParameters.Tower.DualPairing
import Gln.GaussianModel.ArthurParameters.Tower.ProductDescent
import Gln.GaussianModel.ArthurParameters.Tower.Lift.Main
import Gln.GaussianModel.ArthurParameters.Tower.Matching.Main
import Gln.GaussianModel.ArthurParameters.Tower.Matching.SymmetricFunctions
import Gln.GaussianModel.Ramanujan.Averaging.LiftClasses
import Gln.GaussianModel.Ramanujan.Averaging.UnipotentFactors

namespace ArthurParameters.Tower

open RamanujanBound Variety RamanujanBound.Lift Average Spectator Filter Function
open Finsupp (linearCombination)
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {k : Type} [Field k] [IsAlgClosed k] [Countable k] {p : ℕ} [Fact p.Prime] [CharP k p] {P : Variety k} [P.Projective]
  [P.Integral] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ} [π.Smooth] {𝒞 : Colours Ω} [𝒞.Invariant Γ]
  [𝒞.FiniteEntropy Γ] {𝔽 : Fld p} [IsHard 𝔽.L] (Λ : π.Laminates 𝒞 𝔽) {B : P.Params} [B.Good π.I] (R : Roots B) [Symmetric R] (F : P.Frames p π.I)
  (lef : P.WeakLefschetz₃ π.I) (hB : B.Regular) {z : P.Point} (hz : z ∈ π.Z) (lci : ∀ y, z ≤ y → ∃ l, y.Equations z.ideal (B.forms ++ l)) {w : P.Mod → ℝ}
  (t : Tends p π.Z (fun n => (F.dual n).G) (·.rootEuler p 0) w)
include Λ lef hz t

theorem limit_add {K : Type} [Field K] {D : LenCat K} {E : P.Sheaf D} (col : E.Colouring π 𝒞) {c : P.Point → P.Mod → 𝒞 → ℝ}
    (e : ∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A, col.cls x V A = c x V A) (φ : (𝒞 → ℝ) →ₗ[ℝ] ℝ) {x} {V : P.Mod} (m : x ∈ π.Z) (o : V.Over x) (A) :
    F.limit (fun x V A => c x V A + φ (meet p π z x V A)) x V A = F.limit col.cls x V A + φ (overlap A (cross π w z x V)) := by
  have r := isRoots_dual F
  have := r.finite
  have h := Λ.isWeight_rootEuler lef
  refine Tendsto.limUnder_eq (((tendsto_limit col F m o A).add
    ((t.isWeight r upper h).tendsto_cross hz m (fun n => h.tensor upper (r.flat n)) t o (φ ∘ₗ overlap A))).congr fun n => ?_)
  simp only [meet, h.cross_tensor hz m o (r.flat n), smul_eq_mul, LinearMap.comp_apply, e x m _ (over_tensor o (F.dual n).G)]; ring

include hB lci

set_option maxHeartbeats 600000 in
theorem exists_near (balls : Spectator.Exists k) : ∃ b, ∀ δ > 0, ∃ W, ∀ {N : ℕ} {ι : Type} [Fintype ι] (c : ι → 𝒞) (u : ι → EuclideanSpace ℝ (Fin N)),
    Pairwise (Disjoint on c) → (∀ i, ‖u i‖ ≤ 1) → ∃ S S₀, IsNear π (fun i => B.deg (B.block (R.e i))) b δ W S ∧ IsNear π (fun i => B.deg (B.block (R.e i))) b δ W S₀ ∧
      ∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A : 𝒞, S x V A = S₀ x V A + ∑ i, overlap A (cross π w z x V) (c i) • u i := by
  classical
  obtain ⟨q, cost, l, m, s, balls⟩ := balls
  choose _ _ left right' ball using balls
  obtain ⟨𝔏, _, left, F₁⟩ := exists_factors left
  obtain ⟨ℜ, _, right', F₂⟩ := exists_factors right'
  obtain ⟨β, b, d, std, lifts⟩ := Tower.exists_lifts 𝔏 hz Λ lef hB lci R left cost
  obtain ⟨r, H, pol, cube⟩ := matches' Λ R F 𝔏 ℜ Covering.Smooth.out Nonneg.out β b d
  obtain ⟨n, ne, ε, pos, bound, descent⟩ := exists_descend 𝔏 (Λ.operators p Covering.Smooth.out Λ.c_ne) p (f := R.toBase r)
    (R.flat.comp (Map.flatOn_of_ring (flat_fst ..)) (Set.mapsTo_univ ..)) Roots.deg_injective (R.lines r) pol (g := fun i => B.deg (B.block (R.e i)))
    (J := fun v => {i | B.block (R.e i) = B.block (R.e v)}) (by simp)
    (fun v => (congrArg (R.Q.fst _).deg ((R.deg_eq _).trans (finsum_cond_eq_sum_of_cond_iff _ (by simp)))).trans (map_sum ..))
    (Z := (R.toBase r).pt ⁻¹' horizontal B π.I) (fun w z g => ⟨z, (Roots.generic_lines w).1 g⟩) right' cost
  obtain ⟨poles, σ, hσ, cube⟩ := cube ε pos n ne
  obtain ⟨S, j₀, descent⟩ := descent poles σ hσ
  obtain ⟨M, cube⟩ := cube S j₀ (l (b + j₀)) (m (b + j₀)) (max (∑ j ∈ .range (b + j₀ + 1), s j) (s (b + j₀)))
  refine ⟨bound, fun δ pos => ?_⟩
  obtain ⟨η, W, pos, descent⟩ := descent M δ pos
  obtain ⟨ρ, n, cube⟩ := cube η pos
  obtain ⟨_, -, one⟩ := lifts 1
  obtain ⟨a, inj, lifts⟩ := lifts n
  refine ⟨W (ρ R.s), fun {N ι} _ c u dis small => ?_⟩
  have X := (F₁ N).some.ball (F₂ N).some (ball N).some
  have run (v : ι → Bundle 𝔏 →₀ ℝ) (cheap : ∀ i, IsBoundedBundleCombination cost (v i)) : ∃ cl, IsNear π (fun i => B.deg (B.block (R.e i))) bound δ (W (ρ R.s)) (vector X.θ cl) ∧
      ∀ W n (N' : ℕ → _), (∀ s, Nonempty (IsSections (right X.N) W ((s + 1) * n) (N' s))) → ∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A : 𝒞, cl W x V A = extra q fun s =>
        F.limit (fun x V A => X.d⁻¹ * std ((N' s).twist 0) V * 𝒞.mass A +
          X.d⁻¹ * ∑ i, linearCombination ℝ (euler ((N' s).twist 0) cost) (v i) * meet p π z x V A (c i)) x V A := by
    obtain ⟨C, hC, lifts⟩ := lifts dis cheap X.d X.pos
    have := X.pos
    obtain ⟨D, Φ, Y, T, cube, ⟨iso⟩⟩ := cube hC a inj X.N X.d X.pos (by grw [← le_max_left, Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => X.small j)
      { X.network (b + j₀) with small g F m j l := ((X.network _).small g F m j l).trans (by gcongr; exact le_max_right ..) } _ lifts
    obtain ⟨cl, near, e⟩ := descent Φ (right X.N) cube iso
    exact ⟨cl, near _ X.round, fun W n N' S x m V o A => by simp only [e W n N' fun s => (S s).some, m, o, and_self, ite_true]⟩
  have zero (_ : ι) : IsBoundedBundleCombination cost (0 : Bundle 𝔏 →₀ ℝ) := ⟨by simp, by simp⟩
  obtain ⟨_, -, L⟩ := one dis zero X.d X.pos
  choose v cheap dual using fun i => X.dual _ (small i)
  obtain ⟨⟨cl, near, e⟩, cl₀, near₀, e₀⟩ := And.intro (run v cheap) (run _ zero)
  refine ⟨_, _, near, near₀, fun x m V o A => PiLp.ext fun j => ?_⟩
  obtain ⟨L, -, cls⟩ := L 0
  have limit (v : ι → Bundle 𝔏 →₀ ℝ) N := limit_add Λ F lef hz t (L.col N) (cls N) (X.d⁻¹ • ∑ i, linearCombination ℝ (euler N cost) (v i) • LinearMap.proj (c i)) m o A
  simp only [map_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul] at limit
  obtain ⟨n, ⟨N', S⟩, dual⟩ := ((eventually_sections X.N (X.θ j)).and (eventually_all.2 fun i => exists_dual cost (dual i j))).exists
  have key W (h : W ∈ (X.θ j).support) : cl W x V A = cl₀ W x V A +
      ∑ i, (X.d⁻¹ * overlap A (cross π w z x V) (c i)) • extra q fun s => linearCombination ℝ (euler ((N' W s).twist 0) cost) (v i) := by
    rw [e W n _ (S W h) x m V o, e₀ W n _ (S W h) x m V o]
    simp only [limit v, limit fun _ => 0, ← map_smul (extra q), ← map_sum (extra q), ← map_add (extra q)]
    congr 1; ext s
    simp [Finset.mul_sum, mul_assoc, mul_comm (overlap A _ _)]
  have value i : u i j = X.d⁻¹ * linearCombination ℝ (fun W => extra q fun s => linearCombination ℝ (euler ((N' W s).twist 0) cost) (v i)) (X.θ j) := by
    rw [dual i N' S, inv_mul_cancel_left₀ X.pos.ne']
  simp only [vector, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, value, Finsupp.linearCombination_apply _ (X.θ j), Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun W h => by rw [key W h, mul_add, Finset.mul_sum]; exact congrArg _ (Finset.sum_congr rfl fun _ _ => by rw [smul_eq_mul]; ring)

theorem nearFibres_of (balls : Spectator.Exists k) : NearFibres π 𝒞 (fun i => B.deg (B.block (R.e i))) (cross π w z) := by
  obtain ⟨b, H⟩ := exists_near Λ R F lef hB hz lci t balls
  refine ⟨b, fun δ pos => ?_⟩
  obtain ⟨W, H⟩ := H _ (half_pos pos)
  refine ⟨2 * W, fun {N ι κ} _ _ c u dis small x V A v o a a' test => ?_⟩
  obtain ⟨S, S₀, near, near₀, e⟩ := H c u dis small
  let ℓ : (P.Point → P.Mod → 𝒞 → EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] ℝ := ⟨⟨fun S => ∑ j, ⟪v j, S (x j) (V j) (A j)⟫, by simp [inner_add_right, Finset.sum_add_distrib]⟩,
    by simp [inner_smul_right, Finset.mul_sum]⟩
  refine le_of_eq_of_le (congrArg _ ?_) ((abs_sub (ℓ S) (ℓ S₀)).trans
    ((add_le_add (near ℓ a a' (by simpa [ℓ] using test)) (near₀ ℓ a a' (by simpa [ℓ] using test))).trans_eq (by ring)))
  simp [ℓ, e _ (o _).1 _ (o _).2, inner_add_right, Finset.sum_add_distrib, inner_sum, inner_smul_right]

end ArthurParameters.Tower
