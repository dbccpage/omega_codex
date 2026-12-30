import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Hypotheses
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.CoveringPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.ClausePart05

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem gen {ι : Type} [Countable ι] (f : ι → ℝ → V) (hf : ∀ i, ContDiff ℝ 1 (f i))
    (μ : ι → ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ w : V, ‖w‖ < ε ∧ ∀ i, μ i ≠ 0 → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ¬ Lat 1 (f i s + (s * (1 - s)) • μ i • w) := by
  let c : ι × (Fin 2 → ℤ) → ℝ → V := fun a s =>
    (μ a.1)⁻¹ • (s * (1 - s))⁻¹ • ((fun k => (a.2 k : ℝ)) - f a.1 s)
  have ne : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s * (1 - s) ≠ 0 := fun s hs =>
    (mul_pos hs.1 (sub_pos.2 hs.2)).ne'
  have hc : ∀ a, ContDiffOn ℝ 1 (c a) (Set.Ioo 0 1) := fun a =>
    (ContDiffOn.smul (ContDiffOn.inv (by fun_prop) ne)
      (contDiff_const.sub (hf a.1)).contDiffOn).const_smul _
  have hd : dimH (⋃ a, c a '' Set.Ioo 0 1) < Module.finrank ℝ V := by
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (b := 1) (iSup_le fun a => ?_) (by simp)
    refine ((hc a).dimH_image_le (convex_Ioo _ _) subset_rfl).trans ?_
    exact (dimH_mono (Set.subset_univ _)).trans Real.dimH_univ.le
  obtain ⟨w, hw, h⟩ := (dense_compl_of_dimH_lt_finrank hd).exists_dist_lt 0 hε
  refine ⟨w, by simpa using h, fun i hi s hs H => hw ?_⟩
  choose m hm using H
  refine Set.mem_iUnion.2 ⟨(i, m), s, hs, ?_⟩
  have : ((fun k => (m k : ℝ)) - f i s : V) = (s * (1 - s)) • μ i • w := by
    funext k
    have := hm k
    simp only [one_mul, Pi.add_apply] at this
    simp only [Pi.sub_apply]
    linarith
  simp only [c, this]
  rw [inv_smul_smul₀ (ne s hs), inv_smul_smul₀ hi]

private theorem lattice_one_of_lattice_two {v : V} (h : Lat 2 v) : Lat 1 v := fun k => by
  obtain ⟨m, hm⟩ := h k
  exact ⟨2 * m, by rw [hm, one_mul]⟩

private theorem exists_goodTuple_curve_near {K : Type} [Fintype K] (a : ℝ → K → V) (ha : Continuous a) (h0 : IsAdmissibleTuple (a 0))
    (h1 : IsAdmissibleTuple (a 1)) {ε : ℝ} (hε : 0 < ε) : ∃ b : ℝ → K → V, Continuous b ∧ b 0 = a 0 ∧ b 1 = a 1 ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖b s - a s‖ < ε ∧ IsAdmissibleTuple (b s) := by
  obtain ⟨q, hq, hd, -⟩ := ha.exists_contDiff_approx 1 (ε := fun _ => ε / 4) continuous_const
    (fun _ => by positivity)
  have hq : ContDiff ℝ 1 q := hq
  let r : ℝ → K → V := fun s => q s + (1 - s) • (a 0 - q 0) + s • (a 1 - q 1)
  have hr : ContDiff ℝ 1 r := by fun_prop
  have hri : ∀ i, ContDiff ℝ 1 fun s => r s i := contDiff_pi.1 hr
  obtain ⟨n, hn⟩ := exists_injective_nat K
  let l : K → ℝ := fun i => ((n i : ℝ) + 1)⁻¹
  have lp : ∀ i, 0 < l i := fun i => by positivity
  have l1 : ∀ i, l i ≤ 1 := fun i => inv_le_one_of_one_le₀ (by simp)
  have li : ∀ i j, l i = l j → i = j := fun i j h => hn (by simpa [l] using h)
  obtain ⟨w, hw, H⟩ := gen (ι := K × K × ℤ) (fun u s => r s u.1 + (u.2.2 : ℝ) • r s u.2.1)
    (fun u => (hri _).add ((hri _).const_smul _)) (fun u => l u.1 + u.2.2 * l u.2.1)
    (show 0 < ε / 4 by positivity)
  let c : K → V := fun i => l i • w
  have hc : ‖c‖ ≤ ε / 4 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [norm_smul, Real.norm_of_nonneg (lp i).le]
    nlinarith [l1 i, lp i, norm_nonneg w]
  have e0 : r 0 + ((0 : ℝ) * (1 - 0)) • c = a 0 := by simp [r]
  have e1 : r 1 + ((1 : ℝ) * (1 - 1)) • c = a 1 := by simp [r]
  have sm : ∀ (t : ℝ) (v : K → V), 0 ≤ t → t ≤ 1 → ‖t • v‖ ≤ ‖v‖ := fun t v a b => by
    rw [norm_smul, Real.norm_of_nonneg a]
    nlinarith [norm_nonneg v]
  refine ⟨fun s => r s + (s * (1 - s)) • c, hr.continuous.add (by fun_prop), e0, e1,
    fun s hs => ⟨?_, ?_⟩⟩
  · have e : r s + (s * (1 - s)) • c - a s =
        (q s - a s) + (1 - s) • (a 0 - q 0) + s • (a 1 - q 1) + (s * (1 - s)) • c := by
      simp only [r]; abel
    have a1 := hd s
    have a2 := hd 0
    have a3 := hd 1
    rw [dist_eq_norm] at a1
    rw [dist_comm, dist_eq_norm] at a2 a3
    have b2 := sm (1 - s) (a 0 - q 0) (by linarith [hs.2]) (by linarith [hs.1])
    have b3 := sm s (a 1 - q 1) hs.1 hs.2
    have b4 := sm (s * (1 - s)) c (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1, hs.2])
    simp only [e]
    refine lt_of_le_of_lt (norm_add₄_le) ?_
    linarith
  · rcases hs.1.eq_or_lt with rfl | p0
    · exact (congrArg IsAdmissibleTuple e0).mpr h0
    rcases hs.2.eq_or_lt with rfl | p1
    · exact (congrArg IsAdmissibleTuple e1).mpr h1
    refine ⟨fun i h => H (i, i, 0) (by simpa using (lp i).ne') s ⟨p0, p1⟩ (by simpa [c] using h),
      fun i j ij => ⟨fun h => H (i, j, -1) (fun z => ij (li _ _ ?_)) s ⟨p0, p1⟩ ?_,
        fun h => H (i, j, 1) (by simpa using (add_pos (lp i) (lp j)).ne') s ⟨p0, p1⟩ ?_⟩⟩
    · push_cast at z; linarith
    · convert lattice_one_of_lattice_two h using 1
      simp only [c, Pi.add_apply, Pi.smul_apply]; push_cast; module
    · convert lattice_one_of_lattice_two h using 1
      simp only [c, Pi.add_apply, Pi.smul_apply]; push_cast; module

private theorem isOpen_setOf_ok {K : Type} [Finite K] : IsOpen {A : K → V | IsAdmissibleTuple A} := by
  unfold IsAdmissibleTuple
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite fun i => ?_).inter (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => IsOpen.inter ?_ ?_)
  · exact (isClosed_setOf_lat 1).isOpen_compl.preimage (f := fun A : K → V => A i) (by fun_prop)
  · exact (isClosed_setOf_lat 2).isOpen_compl.preimage (f := fun A : K → V => A i - A j) (by fun_prop)
  · exact (isClosed_setOf_lat 2).isOpen_compl.preimage (f := fun A : K → V => A i + A j) (by fun_prop)

theorem exists_homotopic_path_ok_smul {K : Type} [Finite K] {c : ℝ} (hc : c ≠ 0) {x y : X K} (p : Path x y)
    (hx : IsAdmissibleTuple (c • x.1.2)) (hy : IsAdmissibleTuple (c • y.1.2)) :
    ∃ q : Path x y, p.Homotopic q ∧ ∀ s, (q s).1.1 = (p s).1.1 ∧ IsAdmissibleTuple (c • (q s).1.2) := by
  have := Fintype.ofFinite K
  let a : ℝ → K → V := fun s => c • (p.extend s).1.2
  have ha : Continuous a := by fun_prop
  have hs : ∀ s : unitInterval, a s = c • (p s).1.2 := fun s => by simp [a]
  obtain ⟨ε, hε, hU⟩ := (isCompact_Icc.image ha (s := Set.Icc 0 1)).exists_thickening_subset_open
    (isOpen_setOf_ok.preimage (f := fun A : K → V => c⁻¹ • A) (by fun_prop)) (by
      rintro _ ⟨s, -, rfl⟩
      simpa [a, inv_smul_smul₀ hc] using (p.extend s).2)
  obtain ⟨b, hb, b0, b1, h⟩ := exists_goodTuple_curve_near a ha (by simpa [a] using hx) (by simpa [a] using hy) hε
  have ok : ∀ t s : unitInterval, IsAdmissibleTuple (c⁻¹ • (a s + (t : ℝ) • (b s - a s))) := fun t s => by
    refine hU (Metric.mem_thickening_iff.2 ⟨a s, ⟨s, s.2, rfl⟩, ?_⟩)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]
    nlinarith [(h s s.2).1, norm_nonneg (b s - a s), t.2.1, t.2.2]
  let F : C(unitInterval × unitInterval, X K) :=
    ⟨fun u => ⟨((p u.2).1.1, c⁻¹ • (a u.2 + (u.1 : ℝ) • (b u.2 - a u.2))), ok _ _⟩, by
      refine Continuous.subtype_mk ?_ _
      fun_prop⟩
  have hF : ∀ t s : unitInterval, (t : ℝ) • (b s - a s) = 0 → F (t, s) = p s := fun t s e =>
    Subtype.ext (Prod.ext rfl (by
      change c⁻¹ • (a s + (t : ℝ) • (b s - a s)) = _
      rw [e, add_zero, hs, inv_smul_smul₀ hc]))
  have F0 : ∀ t, F (t, 0) = p 0 := fun t => hF t 0 (by simp [b0])
  have F1 : ∀ t, F (t, 1) = p 1 := fun t => hF t 1 (by simp [b1])
  refine ⟨⟨⟨fun s => F (1, s), by fun_prop⟩, (F0 1).trans p.source, (F1 1).trans p.target⟩,
    ⟨⟨⟨F, fun s => hF 0 s (by simp), fun s => rfl⟩, ?_⟩⟩, fun s => ⟨rfl, ?_⟩⟩
  · rintro t s (rfl | rfl)
    · exact F0 t
    · exact F1 t
  · change IsAdmissibleTuple (c • c⁻¹ • (a s + ((1 : unitInterval) : ℝ) • (b s - a s)))
    simpa [smul_inv_smul₀ hc] using (h s s.2).2

theorem snd_image_divisionPairs (hy : Hy) (rk : ForgetTransportLiftCompatibility) (e : El) (K : Type) [Finite K] (L : ℕ) (x x' : X K) (hL : Odd L)
    (hτ : x.1.1 = x'.1.1) (hx : x.1.2 = (L : ℝ) • x'.1.2) :
    Prod.snd '' e.DivisionRelation L x x' = ProfiniteFundamentalGroup (e.Wm K x') := by
  have hc : (L : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  have hP : (ProfiniteFundamentalGroup (e.Wm K x') : Set _) = closure (PathClassesBetween (e.Wm K x') (e.Wm K x')) :=
    Set.ext fun _ => mem_Pi
  rw [hP, El.DivisionRelation, ← continuous_snd.isClosedMap.closure_image_eq_of_continuous continuous_snd]
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨y, y', p, p', -, h, rfl⟩, rfl⟩
    exact ⟨(p'.map (e.Wm K).continuous).cast rfl h.symm, by rw [cls_cast]; exact (gmap_cls_eq_cls_map _ _).symm⟩
  · rintro ⟨l, rfl⟩
    obtain ⟨Γ, h, h0⟩ := (e.cov.cov K).1.exists_path_lifts l.toContinuousMap x' l.source
    have h1 : e.Wm K (Γ 1) = e.Wm K x' := (congrFun h 1).trans l.target
    obtain ⟨g, s, t, -, -, h3⟩ := (e.cov.fib K _ _).1 h1.symm
    have ok : IsAdmissibleTuple ((L : ℝ) • (Γ 1).1.2) := by
      convert admissible_deck_image x.2 g s (fun i k => L * t i k) using 1
      funext i k
      simp only [Pi.smul_apply, h3, hx, rm, smul_vecMul, Pi.add_apply, smul_eq_mul]
      push_cast; ring
    let p0 : Path x' (Γ 1) := ⟨Γ, h0, rfl⟩
    obtain ⟨q, hq, H⟩ := exists_homotopic_path_ok_smul hc p0 (hx ▸ x.2) ok
    let γ : C(unitInterval, X K) := ⟨fun s => ⟨((q s).1.1, (L : ℝ) • (q s).1.2), (H s).2⟩, by
      refine Continuous.subtype_mk ?_ _
      fun_prop⟩
    have g0 : γ 0 = x := Subtype.ext (by
      change ((q 0).1.1, (L : ℝ) • (q 0).1.2) = _
      rw [q.source, ← hτ, ← hx])
    refine ⟨_, ⟨γ 1, Γ 1, ⟨γ, g0, rfl⟩, q, fun s => ⟨rfl, rfl⟩, h1, rfl⟩, ?_⟩
    change profinitePathMap _ (cls q) = _
    rw [← cls_hom hq, gmap_cls_eq_cls_map, ← cls_cast l rfl h1]
    congr 1
    ext s
    exact congrFun h s

end PadicSections.GrothendieckTeichmullerTheory.R
