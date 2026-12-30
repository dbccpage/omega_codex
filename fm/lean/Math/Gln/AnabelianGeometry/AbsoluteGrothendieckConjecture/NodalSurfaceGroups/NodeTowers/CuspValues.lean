import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.CappedCuspValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.InnerAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Converse

namespace AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [T2Space D] [TotallyDisconnectedSpace D]

theorem tw_nbhd (I : Subgroup D) (hI : IsClosed (I : Set D)) (a b : D) (ha : a ∉ I) (hb : b ∉ I) :
    ∃ N : Subgroup D, IsOpen (N : Set D) ∧ N.Normal ∧ ∀ u ∈ N, u * a ∉ I ∧ u * b ∉ I := by
  have hU : IsOpen ((fun u : D => u * a) ⁻¹' (I : Set D)ᶜ ∩ (fun u : D => u * b) ⁻¹' (I : Set D)ᶜ) :=
    (hI.isOpen_compl.preimage (continuous_mul_right a)).inter (hI.isOpen_compl.preimage (continuous_mul_right b))
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    ⟨by simpa using ha, by simpa using hb⟩
  exact ⟨H.toSubgroup, H.isOpen', H.isNormal', fun u hu => hH hu⟩

theorem tw_vals {g n : ℕ} {α β : Fin g → D} {x : Fin n → D} (hp : p ≠ 2) (hP : ProP p D) (hM : MarkSys p α β x)
    {c : Fin n} {s y : D} (hy : Cyc y = Cyc (s * x c * s⁻¹)) :
    ∃ (V : Subgroup D) (d : D) (m : ℕ), IsOpen (V : Set D) ∧ y ^ m ∈ V ∧ (d * y * d⁻¹) ^ m ∈ V ∧
      ∀ r0 r1 : ℤ_[p], ∃ l : D → ℤ_[p], IsHom p V l ∧ l (y ^ m) = r0 ∧ l ((d * y * d⁻¹) ^ m) = r1 := by
  have hFr := CurveSurfaceGroup.freeP_of_markSys hM
  have hcj : ∀ t : D, Cyc (t * y * t⁻¹) = Cyc (t * s * x c * (t * s)⁻¹) := fun t => by
    rw [cyc_conj_eq t hy]; congr 1; group
  have mal : ∀ t w : D, w ≠ 1 → w ∈ Cyc y → w ∈ Cyc (t * y * t⁻¹) → t ∈ Cyc y := fun t w h1 h2 h3 => by
    have h4 := (cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp hP hM c c s (t * s) w h1 (hy ▸ h2) (hcj t ▸ h3)).2
    rw [hy, mem_cyc_conj_iff_conj_mem_cyc, mul_assoc]
    exact h4
  have hy1 : y ≠ 1 := fun h => by
    have h1 : Cyc y ≤ ⊥ := MalnormalProcyclic.cyc_le_of_isClosed₂ (W := ⊥) (by simp) (by simp [h])
    have h2 := h1 (hy ▸ grp_self (s * x c * s⁻¹))
    exact (grp_cusp_max p hp hP hM c).1 (by simpa using h2)
  obtain ⟨d, hd⟩ : ∃ d : D, d ∉ Cyc y := by
    by_contra h
    push Not at h
    exact hy1 (MarkedGraphOfGroups.as_center hp hP hM fun t => mul_comm_of_mem_cyc₃ y (h t) (grp_self y))
  have hd2 : d * d ∉ Cyc y := fun h => by
    refine hd (mal d (d * d) (fun e => hd ?_) h ?_)
    · rw [WeightOfLifts.sc_tors p hP hFr d 2 two_pos (by rw [pow_two]; exact e)]
      exact one_mem _
    · rw [mem_cyc_conj_iff_conj_mem_cyc]
      simpa [mul_assoc] using h
  obtain ⟨V, hV, hn, hVd⟩ := tw_nbhd (Cyc y) (Subgroup.isClosed_topologicalClosure _) d (d * d) hd hd2
  have : Finite (D ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℕ, 0 < m ∧ Cyc (y ^ m) = Cyc y ⊓ V := ⟨_, relIndex_cyc_pos V y, cyc_pow_relIndex_eq_cyc_inf V hV y⟩
  have hc : ∀ t : D, Cyc ((t * y * t⁻¹) ^ m) = Cyc (t * y * t⁻¹) ⊓ V := fun t => by
    ext z
    rw [conj_pow, Subgroup.mem_inf, mem_cyc_conj_iff_conj_mem_cyc, mem_cyc_conj_iff_conj_mem_cyc, hm, Subgroup.mem_inf]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · simpa [mul_assoc] using hn.conj_mem _ h t
    · simpa using hn.conj_mem _ h t⁻¹
  choose j v hv hz using fun t : D => exists_cyc_eq_cyc_conj_subgroupCuspGenerator (x := x) V hV _ c (t * s) ((hc t).trans (by rw [hcj]))
  have hne : ∀ t t' : D, j t = j t' → ∃ u ∈ V, u * (t⁻¹ * t') ∈ Cyc y := fun t t' e => by
    have h1 := grp_self ((t * y * t⁻¹) ^ m)
    rw [hz, mem_cyc_conj_iff_conj_mem_cyc, e] at h1
    have h2 := MalnormalProcyclic.conj_mem_cyc_conj₄ (v t') h1
    rw [← hz, hc] at h2
    have h3 := (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 h2.1
    refine ⟨t⁻¹ * (v t * (v t')⁻¹) * t⁻¹⁻¹, hn.conj_mem _ (V.mul_mem (hv t) (V.inv_mem (hv t'))) _,
      mal _ (y ^ m) (fun k => hy1 (WeightOfLifts.sc_tors p hP hFr y m hm0 k)) (pow_mem (grp_self y) m) ?_⟩
    rw [mem_cyc_conj_iff_conj_mem_cyc]
    convert h3 using 1
    rw [conj_pow]
    group
  have hmem : ∀ t : D, (t * y * t⁻¹) ^ m ∈ V := fun t => by
    have h1 := grp_self ((t * y * t⁻¹) ^ m)
    rw [hc] at h1
    exact h1.2
  have n01 : j 1 ≠ j d := fun e => by
    obtain ⟨u, hu, k⟩ := hne _ _ e
    exact (hVd u hu).1 (by simpa using k)
  have n02 : j 1 ≠ j (d * d) := fun e => by
    obtain ⟨u, hu, k⟩ := hne _ _ e
    exact (hVd u hu).2 (by simpa using k)
  have n12 : j d ≠ j (d * d) := fun e => by
    obtain ⟨u, hu, k⟩ := hne _ _ e
    exact (hVd u hu).1 (by simpa using k)
  refine ⟨V, d, m, hV, by simpa using hmem 1, hmem d, fun r0 r1 => ?_⟩
  let f : Fin 2 → D := ![1, d]
  obtain ⟨l, hl, k⟩ := exists_isHom_apply_eq_of_distinct_cusps p V hp hP hFr hM hV (fun i => (f i * y * (f i)⁻¹) ^ m) (fun i => v (f i))
    (fun i => j (f i)) (fun i => hv _) (fun i => hz _) (fun a b e => by
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd e n01
      · exact absurd e n01.symm
      · rfl) (j (d * d)) (fun i => by
      fin_cases i
      · exact n02
      · exact n12) ![r0, r1]
  exact ⟨l, hl, by simpa [f] using k 0, k 1⟩

end
end AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
