import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.Defs
import Gln.ArtinConjecture.GaloisFields.Topology.FanTriangulation.FineImpliesSmall
import Gln.ArtinConjecture.GaloisFields.Topology.ConeFan.OpenCone
noncomputable section
namespace ArtinSoluble.L.FE
open Filter Topology ArtinGalois.Z
open scoped Classical
open ArtinSoluble.Z.K (cob)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {c c' : ℝ} {A : Type} [AddCommGroup A]

namespace FineP
open ArtinGalois.LoewnerFineOrderedFan ArtinGaloisProofs.FineTriangulationFan
open scoped ComplexOrder

def P (y : X.H) : Prop := ∀ σ, (hm (y σ)).PosSemidef

theorem P.add {x y : X.H} (hx : P x) (hy : P y) : P (x + y) := fun σ => by
  rw [Pi.add_apply, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_add]; exact (hx σ).add (hy σ)

theorem P.smul {x : X.H} (hx : P x) {r : ℝ} (hr : 0 ≤ r) : P (r • x) := fun σ => by
  rw [Pi.smul_apply, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_smul]; exact (hx σ).smul (by exact_mod_cast hr)

theorem matrixMap_sub (x y : Fin N → Fin N → ℝ) : hm (x - y) = hm x - hm y := by
  rw [eq_sub_iff_add_eq, ← ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_add, sub_add_cancel]

theorem near_iff {ε : ℝ} {x y : X.H} :
    Near X ε x y ↔ ∃ s : ℝ, 0 < s ∧ P (y - ((1 - ε) * s) • x) ∧ P (((1 + ε) * s) • x - y) := by
  simp only [Near, P, Pi.sub_apply, Pi.smul_apply, matrixMap_sub, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_smul, forall_and]

theorem near_add {ε : ℝ} {x y z : X.H} (hy : Near X ε x y) (hz : Near X ε x z) : Near X ε x (y + z) := by
  obtain ⟨s, hs, a, b⟩ := near_iff.1 hy
  obtain ⟨t, ht, a', b'⟩ := near_iff.1 hz
  refine near_iff.2 ⟨s + t, by positivity, ?_, ?_⟩
  · convert a.add a' using 1; module
  · convert b.add b' using 1; module

theorem near_smul {ε r : ℝ} {x y : X.H} (hy : Near X ε x y) (hr : 0 < r) : Near X ε x (r • y) := by
  obtain ⟨s, hs, a, b⟩ := near_iff.1 hy
  refine near_iff.2 ⟨r * s, by positivity, ?_, ?_⟩
  · convert a.smul hr.le using 1; module
  · convert b.smul hr.le using 1; module

theorem near_mono {ε δ : ℝ} {x y : X.H} (hx : x ∈ X.cone) (hy : Near X ε x y) (h : ε ≤ δ) : Near X δ x y := by
  obtain ⟨s, hs, a, b⟩ := near_iff.1 hy
  have p := P.smul (x := x) (fun σ => (hx σ).posSemidef) (mul_nonneg (sub_nonneg.2 h) hs.le)
  refine near_iff.2 ⟨s, hs, ?_, ?_⟩
  · convert a.add p using 1; module
  · convert b.add p using 1; module

theorem near_nhds {ε δ : ℝ} {x z : X.H} (h0 : 0 < ε) (h : ε < δ) (h1 : δ < 1) (hz : z ∈ X.cone)
    (cl : z ∈ closure {y | Near X ε x y}) : {y | Near X δ x y} ∈ 𝓝 z := by
  have e1 : 0 < 1 - ε := by linarith
  obtain ⟨a, a0, a1, ea⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ 1 - δ = a * (1 - ε) :=
    ⟨(1 - δ) / (1 - ε), div_pos (by linarith) e1, (div_lt_one e1).2 (by linarith), by field_simp⟩
  obtain ⟨b, b1, eb⟩ : ∃ b : ℝ, 1 < b ∧ 1 + δ = b * (1 + ε) :=
    ⟨(1 + δ) / (1 + ε), (one_lt_div (by linarith)).2 (by linarith), by field_simp⟩
  have key : ∀ u v : ℝ, 0 < u + v → ∀ᶠ p : X.H × X.H in 𝓝 (z, z), P (u • p.1 + v • p.2) := fun u v huv => by
    have ct : Continuous fun p : X.H × X.H => u • p.1 + v • p.2 := by fun_prop
    have m : u • z + v • z ∈ X.cone := fun σ => by
      rw [← add_smul, Pi.smul_apply, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_smul]; exact (hz σ).smul (by exact_mod_cast huv)
    filter_upwards [((ArtinGaloisProofs.OrderedFanCone.cone_open X).preimage ct).mem_nhds (x := (z, z)) m] with p hp σ
    exact (hp σ).posSemidef
  filter_upwards [((key 1 (-a) (by linarith)).and (key (-1) b (by linarith))).curry_nhds] with y hy
  obtain ⟨w, ⟨p, q⟩, hw⟩ := mem_closure_iff_nhds.1 cl _ hy
  obtain ⟨s, hs, p', q'⟩ := near_iff.1 hw
  refine near_iff.2 ⟨s, hs, ?_, ?_⟩
  · convert p.add (p'.smul a0.le) using 1; rw [ea]; module
  · convert q.add (q'.smul (zero_le_one.trans b1.le)) using 1; rw [eb]; module

theorem scaleFreeLength_ball {δ : ℝ} {x y y' : X.H} (h0 : 0 < δ) (h1 : δ < 1) (hx : x ∈ X.cone) (hy : Near X δ x y)
    (hy' : Near X δ x y') (g) (v : Fin N → K) :
    X.scaleFreeLength (y', g) v ≤ ((1 + δ) / (1 - δ)) ^ 2 * X.scaleFreeLength (y, g) v := by
  have e1 : 0 < 1 - δ := by linarith
  have m : y ∈ X.cone := fun σ => by
    obtain ⟨s, hs, h⟩ := hy
    exact posDef_of_le ((hx σ).smul (by exact_mod_cast mul_pos e1 hs)) (h σ).1
  obtain ⟨s, hs, p, q⟩ := near_iff.1 hy
  obtain ⟨t, ht, p', q'⟩ := near_iff.1 hy'
  have ha : 0 < (1 - δ) * t / ((1 + δ) * s) := by positivity
  have hb : 0 < (1 + δ) * t / ((1 - δ) * s) := by positivity
  have l : P (y' - ((1 - δ) * t / ((1 + δ) * s)) • y) := by
    convert p'.add (q.smul ha.le) using 1; match_scalars <;> field_simp; ring
  have r : P (((1 + δ) * t / ((1 - δ) * s)) • y - y') := by
    convert q'.add (p.smul hb.le) using 1; match_scalars <;> field_simp; ring
  simp only [P, Pi.sub_apply, Pi.smul_apply, matrixMap_sub, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_smul] at l r
  refine (scaleFreeLength_le X (z := (y, g)) (z' := (y', g)) rfl ha hb m l r v).trans_eq ?_
  field_simp

theorem card_pos (X : Setup K N) : 0 < Fintype.card X.ι := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨τ, h⟩ : ∃ τ, τ ∈ X.Φ := by
    by_contra! h
    exact h σ ((X.typ σ).2 (h _))
  exact Fintype.card_pos_iff.2 ⟨⟨τ, h⟩, ⟨0, X.pos⟩, ⟨0, X.pos⟩⟩

end FineP

theorem eventually_fine (std : X.Std) (pos : 0 < c) (lt : c < c') : ∀ᶠ ε in 𝓝[>] 0, ∀ ρ : Simplex₂ X, ArtinGalois.LoewnerFineOrderedFan.Fine X ε ρ →
    ∃ O, X.openSimplexCone ρ ⊆ O ∧ (∀ x ∈ X.cone, x ∈ closure (X.openSimplexCone ρ) → O ∈ 𝓝 x) ∧ ∀ y ∈ O, X.Short c (y, X.tag ρ) →
      ∀ s : Finset X.Z, (∀ z ∈ s, z ∈ Set.range ρ ∨ z.1 ∈ O ∧ z.2 = X.tag ρ) → X.Bdc c' s := by
  have ct : ContinuousAt (fun ε : ℝ => ((1 + 2 * ε) / (1 - 2 * ε)) ^ 2 * c) 0 := by fun_prop (disch := norm_num)
  have e := ct.eventually_lt (continuousAt_const (y := c')) (by simpa using lt)
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
  rintro ε e ⟨h0, h1⟩ ρ ⟨hc, ht, hn⟩
  set i : Fin (Fintype.card X.ι) := ⟨0, FineP.card_pos X⟩
  have sub : X.openSimplexCone ρ ⊆ {y | ArtinGalois.LoewnerFineOrderedFan.Near X ε (ρ i).1 y} := by
    rintro _ ⟨t, h, rfl⟩
    exact Finset.sum_induction_nonempty _ (ArtinGalois.LoewnerFineOrderedFan.Near X ε (ρ i).1) (fun _ _ => FineP.near_add) ⟨i, Finset.mem_univ _⟩
      fun j _ => FineP.near_smul (hn i j) (h j)
  refine ⟨{y | ArtinGalois.LoewnerFineOrderedFan.Near X (2 * ε) (ρ i).1 y}, fun y hy => FineP.near_mono (hc i) (sub hy) (by linarith),
    fun x hx cl => FineP.near_nhds h0 (by linarith) (by linarith) hx (closure_mono sub cl), ?_⟩
  rintro y hy ⟨v, v0, vl, vs⟩ s hs
  have hs' : ∀ z ∈ s, ArtinGalois.LoewnerFineOrderedFan.Near X (2 * ε) (ρ i).1 z.1 ∧ z.2 = X.tag ρ := fun z hz => by
    obtain ⟨j, rfl⟩ | h := hs z hz
    · exact ⟨FineP.near_mono (hc i) (hn i j) (by linarith), by rw [Setup.tag, dif_pos (FineP.card_pos X)]; exact ht _ _⟩
    · exact h
  refine ⟨(X.tag ρ).out, fun z hz => by rw [QuotientGroup.out_eq', (hs' z hz).2], v, v0, vl, fun w hw => ?_⟩
  have hw' := convexHull_min (fun _ h => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
    exact (hs' z hz).1) (ArtinGaloisProofs.FineTriangulationFan.near_convex X (2 * ε) (ρ i).1) hw
  rw [QuotientGroup.out_eq']
  exact ((FineP.scaleFreeLength_ball (by linarith) (by linarith) (hc i) hy hw' _ v).trans
    (mul_le_mul_of_nonneg_left vs.le (sq_nonneg _))).trans_lt e

end ArtinSoluble.L.FE
