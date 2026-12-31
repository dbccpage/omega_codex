import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.CoordinateLimit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.ScalingFactor
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.EmbeddingLimit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.LimitPoint


namespace AbsoluteGrothendieck.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}
variable {M M' : ModAtEveryPrime X}

open Classical in
theorem exists_isPt_tendsto_coordinates_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {g : Fin (M'.d + 1) → T.KK}
    {𝒰 : Ultrafilter ℕ} {io : ℕ → (T.KK →+* z'.G.CC)} {q : ℕ → z'.G.De → X.F} (hz : z.Alg A) (hz' : z'.Alg A)
    (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z' g) (hne : ∃ j, g (s.ι j) ≠ 0) (hU : (𝒰 : Filter ℕ) ≤ atTop)
    (hev : ∀ᶠ N in (𝒰 : Filter ℕ), IsPtAtEveryPrime T.toPre0AtEveryPrime M'.V z'.G (io N) (q N) ∧
      ∀ k, ∑ j, z'.G.θ j * EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) j k = 0)
    (hb : ∀ a, ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖io N a‖ ≤ C) :
    ∃ (io0 : T.KK →+* z.G.CC) (q0 : z.G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io0 q0 ∧ (∃ j k, EptAtEveryPrime z q0 j k ≠ 0) ∧
      ∀ j k, Tendsto (fun N => EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰 (𝓝 (s.φ (EptAtEveryPrime z q0 j k))) := by
  have := (h.h.gal X A T.toPre0AtEveryPrime M'.V M'.ex.1).1
  obtain ⟨Dx, hDx, -⟩ := (h.h.om X A T M'.V M'.ex.1).2
  have hov : ∀ᶠ N in (𝒰 : Filter ℕ), IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z'.G (io N) := hev.mono fun N hN => hN.1.1
  have hf0 : (fun j => g (s.ι j)) ≠ 0 := by
    obtain ⟨j, hj⟩ := hne
    exact fun h0 => hj (congrFun h0 j)
  have hw : ∀ l, Tendsto (fun N => scalingFactorImage z'.G (Set.range s.ι) N l) 𝒰
      (𝓝 (if l ∈ Set.range s.ι then 1 else 0)) := fun l => by
    convert (tendsto_scalingFactorImage z'.G (Set.range s.ι) l).mono_left hU
  have hzl : Tendsto (fun N => ∑ j, z'.G.θ (s.ι j) * io N (g (s.ι j))) 𝒰 (𝓝 0) := by
    have h1 := (tendsto_weighted_sum_sub_sum_zero s.ι 𝒰 z'.G.θ (fun N l => scalingFactorImage z'.G (Set.range s.ι) N l) (fun N l => io N (g l)) hw
      fun l => hb (g l)).neg
    rw [neg_zero] at h1
    refine h1.congr' (hev.mono fun N hN => ?_)
    simp only
    rw [(scaled_point_coordinate_eq_div_sum_atEveryPrime h T s hz' hg hne hN.1 hN.2).1]
    ring
  obtain ⟨io0, hio0⟩ := exists_limit_ringHom s.φ 𝒰 io (exists_tendsto_embedding_apply_atEveryPrime h T.toPre0AtEveryPrime M'.ex.1 z.G z'.G s.φ s.mapCompEmbedding
    (fun j => z'.G.θ (s.ι j)) s.φ_θ (fun j => g (s.ι j))
    (fun j => characterDifferential_mem_atEveryPrime h.h.gal h.h.om T M'.ex.1 ((h.span X A M' z' hz').1 (s.ι j)) (hg (s.ι j))) hf0 𝒰 io hb
    hov hzl)
  have hov0 : IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z.G io0 := fun s0 => s.φ.injective (tendsto_nhds_unique (hio0 _)
    (tendsto_const_nhds.congr' (hov.mono fun N hN => ((hN s0).trans (s.mapCompEmbedding _).symm).symm)))
  have hzero : ∑ j, z.G.θ j * io0 (g (s.ι j)) = 0 := by
    apply s.φ.injective
    rw [map_zero, map_sum]
    simp only [map_mul, s.φ_θ]
    exact tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hio0 _)) hzl
  have hom := omZ_comp_step_embedding_atEveryPrime h T s hz hz' hg
  obtain ⟨q0, hq0⟩ := exists_isPt_of_zero_on_hyperplane_atEveryPrime h T z hz hom hf0 io0 hov0 hzero
  obtain ⟨-, hEF⟩ := (pointFormValueAtZero_of_hypotheses_atEveryPrime h X A T M).2 z _ io0 q0 hz hom hq0
  obtain ⟨-, hEF2⟩ := hEF hzero hf0
  obtain ⟨hS0, hE0⟩ := hEF2 Dx hDx
  have hSl : Tendsto (fun N => ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * io N (Dx (g l)))) 𝒰
      (𝓝 (s.φ (∑ j, z.G.θ j * io0 (Dx (g (s.ι j)))))) := by
    have e : s.φ (∑ j, z.G.θ j * io0 (Dx (g (s.ι j)))) =
        ∑ l, z'.G.θ l * ((if l ∈ Set.range s.ι then 1 else 0) * s.φ (io0 (Dx (g l)))) := by
      rw [map_sum]
      simp only [map_mul, s.φ_θ]
      rw [← sum_ite_mem_range_eq s.ι (fun l => z'.G.θ l * s.φ (io0 (Dx (g l))))]
      exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
    rw [e]
    exact tendsto_finsetSum _ fun l _ => tendsto_const_nhds.mul ((hw l).mul (hio0 _))
  refine ⟨io0, q0, hq0, ?_, fun j k => ?_⟩
  · obtain ⟨j, hj⟩ := hne
    refine ⟨j, j, ?_⟩
    rw [hE0]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ((map_ne_zero io0).mpr hj) ((map_ne_zero io0).mpr hj))) hS0
  · rw [hE0, map_div₀, map_neg, map_mul]
    have hS0' : s.φ (∑ j, z.G.θ j * io0 (Dx (g (s.ι j)))) ≠ 0 := (map_ne_zero s.φ).mpr hS0
    refine (((hio0 _).mul (hio0 _)).neg.div hSl hS0').congr' (hev.mono fun N hN => ?_)
    exact (((scaled_point_coordinate_eq_div_sum_atEveryPrime h T s hz' hg hne hN.1 hN.2).2 Dx hDx).2 j k).symm

end

end AbsoluteGrothendieck.W82.Ff
