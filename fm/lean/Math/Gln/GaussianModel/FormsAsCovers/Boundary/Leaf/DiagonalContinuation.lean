import Gln.GaussianModel.FormsAsCovers.Boundary.Leaf.GraphNeighbourhood
import Gln.GaussianModel.FormsAsCovers.Boundary.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.PairSymmetries
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.EntryTimes

noncomputable section

namespace FormsAsCovers.Boundary.Leaf

open Filter Topology NumberField Grand Grand.𝔸 Grand.Limit FormsAsCovers.Graph
open FormsAsCovers.Infinity.Patch (Complexify IsComplex InPatch)
open FormsAsCovers.Tube (view reframe)

variable {n k : ℕ} [HasField n] {P : Type}

theorem isChains_smul [Divisors P] {c : P → Chain n} (h : IsChains c) (g : linearGL n) : IsChains fun p => g.1 • c p :=
  have U := Tests.Flat.IsUnits.smul ⟨h.2, h.3⟩ g.1
  ⟨fun p => (h.1 p).smul g.2, U.1, U.2⟩

@[reducible] def moved (I : PairPlaces n P) (g : linearGL n) (h : linearGL (base n)) (e : absDet h.1 = absDet g.1) : PairPlaces n P where
  toMeets := I.toMeets
  pair p := (pair p).move g h e
  chains := isChains_smul (PairPlaces.chains P) g
  dets := isChains_smul (PairPlaces.dets P) h
  exists_exponent m := let ⟨φ, e⟩ := PairPlaces.exists_exponent m; ⟨(g.1 • φ.1, h.1 • φ.2), fun p => by
    simp only [e, Pair.val, AddMonoidHom.coprod_apply, Pair.move_chain, Pair.move_det, Chain.smul_val, inv_smul_smul]⟩
  size conv := by
    obtain ⟨C, le⟩ := PairPlaces.size conv
    obtain ⟨D, -, bound : ∀ φ : Test _ ℝ, (h.1⁻¹ • φ).chebNorm ≤ _⟩ := (Operator.act h.1⁻¹).bound
    refine ⟨|C| * D, fun φ => ?_⟩
    simp only [Pair.move_det, Chain.smul_val]
    grw [le, mul_assoc, ← bound]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Test.chebNorm_nonneg _)

theorem exists_absDet [NeZero n] {r : ℝ} (p : 0 < r) : ∃ h : linearGL n, absDet h.1 = r :=
  have q := Real.rpow_pos_of_pos p (n : ℝ)⁻¹
  ⟨⟨_, scalar_mem_linearGL (idele (.mk0 _ q.ne') 1)⟩, by simp [absDet_scalar, inorm_idele, abs_of_pos q, Real.rpow_inv_natCast_pow p.le (NeZero.ne n)]⟩

variable [IsPrincipalIdealRing (𝓞 (Fld n))]

def OnPatch (K : Complexify n k) (δ : ℝ) : Prop := ∀ (P : Type) [PairPlaces n P], (∀ p : P, IsComplex K (view (pair p).chain 1)) →
  ∀ᶠ p in almost P, ∀ b κ, InPatch (view (pair p).chain 1) δ b → IsWeak (pair p).chain κ → IsWeak (pair p).det κ

variable {i : 𝓞 (Fld n)} {K : Complexify n k} {δ : ℝ} (hi : i * i = -1) (two : fdeg n = 2) (rot : K.rot = GraphBandOrders.acting n i) (pδ : 0 < δ) (on : OnPatch K δ)
  [I : PairPlaces n P] (planar : ∀ p : P, (pair p).chain.IsPlanar)
include hi two rot pδ on planar

theorem OnPatch.spread : ∃ ε > 0, ∀ᶠ p in almost P, IsWeak (pair p).chain ε → ∀ κ, IsWeak (pair p).chain κ → IsWeak (pair p).det κ := by
  refine (exists_frames K pδ).imp fun ε => .imp_right fun frames => ?_
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (reframe (n := n) ⁻¹' (linearGL n : Set (GL (Fin n) 𝔸)))
  have eq (u : GL (Fin n) 𝔸) (c : Chain n) : view (reframe u • c) 1 = u • view c 1 := by simp [view, reframe, mul_smul]
  have (u) (m : reframe u ∈ linearGL n) : ∀ᶠ p in almost P, ∀ b κ, InPatch (view (reframe u • (pair p).chain) 1) δ b →
      IsWeak (pair p).chain κ → IsWeak (pair p).det κ := by
    obtain ⟨h, e⟩ := exists_absDet (n := base n) (absDet_pos (reframe u))
    refine (@on P (moved I ⟨_, m⟩ h e) fun p => ?_).mono fun p a b κ near w => isWeak_smul.1 (a b κ near (w.smul _))
    have := isComplex_view hi rot (pair p).fixed (planar p) (inv_mem m)
    rwa [← Tube.view_smul (g := reframe u), mul_inv_cancel] at this
  filter_upwards [(eventually_countable_ball count).2 fun u _ => this u.1 u.2] with p a w κ
  obtain ⟨u, comm, near⟩ := frames _ (isComplex_view hi rot (pair p).fixed (planar p) (one_mem _)) (w.smul _)
  obtain ⟨v, m, b, h⟩ := dense.inter_nhds_nonempty ((continuous_subtype_val.tendsto ⟨u, reframe_mem hi two (rot ▸ comm)⟩).eventually near)
  exact a v m b κ (by rwa [eq])

theorem OnPatch.onLeaf [IsGauss (Fld n)] [NeZero n] : Lower.OnLeaf fun p : P => thetaProfileOrder (pair p) := fun R => by
  obtain ⟨ε, pε, spread⟩ := on.spread hi two rot pδ planar
  obtain ⟨C, le⟩ := exists_le_theta (n := base n) two R
  refine ⟨max C |Real.log ε|, spread.mono fun p h b E hb w lo hi => ?_⟩
  dsimp only
  have z := hb.z_pos
  have τ : 0 ≤ thetaProfileOrder (pair p) := le_max_right ..
  obtain l | l := le_total E |Real.log ε|
  · grw [← le_max_right, ← τ, l]; linarith
  have e := z_eq_of_fieldAnomaly (pair p).first
  have e' := z_eq_of_fieldAnomaly (pair p).second
  rw [Chain.fieldMirror_z, Chain.fieldMirror_z] at e'
  grw [← le_max_left, ← e]
  refine le _ E (pair p).det_fixed (h ⟨b, hb, fun s ξ e => (w s ξ e).trans ?_⟩ _ ⟨b, hb, w⟩) (by rwa [e, e']) (by rwa [e, e'])
  gcongr
  exacts [b.q'_nonneg.dotProduct_mulVec_nonneg ξ, (Real.le_log_iff_exp_le pε).1 (neg_le_of_abs_le l)]

end FormsAsCovers.Boundary.Leaf
