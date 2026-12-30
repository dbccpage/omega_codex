import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.EscapingCharacters
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.GaloisFixedPoints
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.ShortLoops

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open NumberField Matrix MeasureTheory Filter Topology Chevalley Module
open GaussianFoundations.Ideles (Place arch)
open scoped AdeleRing Pointwise
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {E F H : Type} [Field E] [NumberField E]
  [Field F] [NumberField F] {v : Place E} {ℓ : Tame v} {χ : ι → ℂˣ}

variable {G} in
theorem Escapes.levi (h : Escapes G ℓ χ) : ∃ (i : ι) (w : C.Weyl), (∀ j ≠ i, (w • C.simple j).Pos) ∧ Occurs (omitNode G i) ℓ (turn χ w ·) ∧
    ∃ c : {j // j ≠ i} → ℝ, ∀ k, Real.log ‖(turn χ w k).1‖ = ∑ j, c j * C.A j k := by
  obtain ⟨i, W, inv, no⟩ := Cusp.exists_constant h
  obtain ⟨w, pos, one, occurs⟩ := Cusp.occurs_levi _ W inv no
  exact ⟨i, w, fun j ne => pos ⟨j, ne⟩, occurs, Cusp.exists_coeff (by rwa [Cusp.char_turn])⟩

def HasPolynomialSublevelCover (f : G.Space E → ℝ) : Prop :=
  ∃ (Z : Set (G.points 𝔸[E])) (c : ℝ) (d : ℕ), IsCompact Z ∧ ∀ T ≥ 1, ∃ s : Finset (G.Space E), s.card ≤ c * T ^ d ∧ ∀ ω, f ω ≤ T → ∃ x ∈ s, ∃ z ∈ Z, z • x = ω

variable [Algebra E F] (θ : Gal(F/E)) {m : ℕ}

variable {θ} in
structure Truncation (S : Splitting G θ m) where
  height : G.Space F → ι → ℝ
  measurable : Measurable height
  level (k ω) : toReal G F k = 1 → (∀ u, G.component u k ∈ G.integral u) → height (k • ω) = height ω
  lipschitz (Z : Set (G.points 𝔸[F])) : IsCompact Z → ∃ c, ∀ z ∈ Z, ∀ ω, ‖height (z • ω) - height ω‖ ≤ c
  slim : HasPolynomialSublevelCover G fun ω : G.Space E => ‖height (extend G E F ω.out)‖
  slim' : HasPolynomialSublevelCover G (‖height ·‖)
  τ : (ι → ℝ) → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) τ
  compact : HasCompactSupport τ
  zero : τ 0 = 1
  mean (Z : Set (G.points 𝔸[E])) (Y : Set (RealGroup G E)) : IsCompact Z → IsCompact Y → ∃ c : ℝ, ∀ N : ℕ, ∀ T ≥ c * (N + 1), ∀ h ∈ Z ^ N,
    ∀ (y : Fin (m + 1) → RealGroup G E) (ω ω'), (∀ k, y k ∈ Y ^ N) → spin G θ ω = ω → SameFlat G (extend G E F h) ω ω' →
      τ (T⁻¹ • height (ofReal G F (S.toMulEquiv.symm y) • ω')) = τ (T⁻¹ • (m + 1 : ℝ)⁻¹ • ∑ k, height (extend G E F (ofReal G E (y k)) • ω))

theorem exists_truncation (S : Splitting G θ m) : Nonempty (Truncation G S) := open Cusp in by
  obtain ⟨τ, smooth, compact, one, a, mean⟩ := exists_mean S
  refine ⟨peak G, measurable_peak, fun k ω p q => peak_smul_of_mem_maximalCompact ((mem_maximalCompact_iff₂ G).2 ⟨?_, fun a b => ?_⟩), fun Z c => (peak_lipschitz c).imp fun _ => And.right,
    exists_polynomial_card_cover_of_peak_le G (algebraMap E F), ?_, τ, smooth, compact, one, fun Z Y cZ cY => ?_⟩
  · rw [← coe_mapPoints, ← toReal, p]; exact one_mem _
  · exact GaussianFoundations.Ideles.mem_integral.2 fun u => GaussianFoundations.Ideles.mem_integers.1 ((G.mem_integral_iff u).1 (q u) a b)
  · have e (g) : G.mapPoints (adeleMap (.id F)) g = g := Norms.ext_entries fun _ _ => adeleMap_id _
    simpa only [HasPolynomialSublevelCover, e, QuotientGroup.out_eq'] using exists_polynomial_card_cover_of_peak_le G (.id F)
  obtain ⟨c, pos, p, q⟩ := ((eventually_ge_atTop 0).and ((short_pow _ (isClosedEmbedding_extend (F := F) G).continuous cZ).and
    (short_pow (factors S) ((continuous_ofReal G).comp S.toMulEquiv.symm.continuous) (isCompact_univ_pi fun _ => cY)))).exists
  refine ⟨|a| + 1 + 2 * c, fun N T big h m y ω ω' hy fix flat => ?_⟩
  simp only [S.ofReal, ← factors_apply]
  exact mean (c * N) (by positivity) T (by nlinarith [le_abs_self a, abs_nonneg a, N.cast_nonneg (α := ℝ)]) _ y ω ω' (p N h m) (q N y (mem_pi_pow hy))
    (fun k => q N _ (mem_pi_pow fun _ => hy k)) fix flat

def Descends : Prop := ∀ ω, spin G θ ω = ω → ∃ g, ↑(extend G E F g) = ω

theorem exists_orbits (prime : (finrank E F).Prime) (ne : θ ≠ 1) (h : ∀ i, Descends (omitNode G i) θ) :
    ∃ (s : Finset (G.Space F)) (Z : Set (G.points 𝔸[E])), IsCompact Z ∧ ∀ ω, spin G θ ω = ω →
      (∃ g, ↑(extend G E F g) = ω) ∨ ∃ x ∈ s, ∃ z ∈ Z, extend G E F z • x = ω := open Cusp in by
  obtain ⟨-, _, gen⟩ := Norms.generates prime ne
  obtain ⟨Z, cZ, core⟩ := exists_core F G 1
  obtain ⟨W, cW, hW⟩ := exists_compact_mem_nhds (1 : G.points 𝔸[F])
  obtain ⟨s, near⟩ := exists_finite_orbits (isHomeomorph_twist G θ).continuous (spin_mk G θ) cZ hW
  refine ⟨s, _, (isClosedEmbedding_extend G).isCompact_preimage cW, fun ω fix => (em' (ω ∈ Z)).imp (fun no => ?_) fun m => ?_⟩
  · obtain ⟨i, g, rfl, d⟩ := core ω no
    refine comes_deep G (comes_crown G (comes_horo G _ (comes_rad G gen _) (h i))) d fun s => ?_
    obtain ⟨k, rfl⟩ := gen s
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', spin_mk, ← twist_twist, ← spin_mk, ← spin_mk, ih, fix]
  obtain ⟨x, p, z, q, e, o⟩ := near ω m fix
  obtain ⟨z, rfl⟩ := exists_extend G θ prime ne e
  exact ⟨x, p, z, q, o⟩

end ArthurParameters.Change
