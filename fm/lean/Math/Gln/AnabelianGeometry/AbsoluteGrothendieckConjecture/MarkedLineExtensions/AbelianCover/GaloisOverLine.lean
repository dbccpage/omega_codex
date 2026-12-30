import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.BaseLine

namespace AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
open scoped IntermediateField
noncomputable section

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {M : ℕ+} {m : ℕ} {x : Fin (m + 3) → E} {p : ℕ} [Fact p.Prime] {ι : Kb k →+* Qb p}
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] {q : Uab pr M →* F1}
  {G1 : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut F1} {s : G1 →* E} {n' : ℕ} {y1 : Fin n' → F1}
  {cb : Fin n' → Fin (m + 3)} {tb : Fin n' → E}
  {κ : E →* MulAut F1} {Mf : Type} [Field Mf] [Algebra (Qb p) Mf] {b : Fin n' → Place (Qb p) Mf}
  {am : Gam pr p ι →* RingAut Mf}

theorem cover_galois_over_line (p : ℕ) [Fact p.Prime] (hPl : ProPCurveIsomorphisms.Plc_Cut p) (hQ : Quo_Cut p) : Tw_Cut p := by
  intro hp k _ _ E _ _ _ _ _ _ pr m x _ ι M F1 _ _ _ _ _ _ q G1 ρ1 s g n' α β y1 cb tb Mf _ _ _ _ _ b S π1 a ε1 κ' ac
    hm hι hC hP hS hcnt hW hK hD
  obtain ⟨κ, hκ⟩ := exists_isConjugationAction hC
  have hy := malnormal_of_markSys hp hP hS
  obtain ⟨w1, w2, w3⟩ := ProPIsomorphismAssembly.grp_eps_cus_of_isCurveW hW
  obtain ⟨⟨a1, ha⟩, h0⟩ := hPl Mf F1 n' y1 b S π1 ε1 w1 w2 w3
  obtain ⟨i1, -, i3, i4, i5, i6⟩ := h0 a1 ha
  obtain ⟨am, m1, m2⟩ := fd_am hD
  have hb := w3.1
  have h : Fd q κ y1 b ac a1 am := ⟨fd_one hC hκ hK hD w1.2.1 ha,
    fun e d z => by rw [fieldAction_conj_compatible hD w1.2.1 ha, fd_kap hC hκ hK], m1, m2, i1, i3, i4, i5, fun O => by
      obtain ⟨V, v1, v2, v3⟩ := i6 O
      exact ⟨V, v1, fun v4 => v2 fun v5 => ((w3.2.1 V).1 v5).elim v4, v3⟩⟩
  obtain ⟨c1, c2⟩ := card_map_ker_eq_relIndex hm hC hκ h hy hb
  obtain ⟨t, y, t1, t2, t3, t4, t5, t6, t7, t8⟩ := hQ Mf (Gam pr p ι) (prG pr p ι) am m n' b cb (gm_onto hm hι) m2 c1 hb
    (cover_cusp_map_surjective hC) (fun e i => by
      obtain ⟨j, u, hj, z, hz, h1⟩ := exists_eq_mul_representative_mul_normalizer hm hC ((e : E × padicAbsGaloisGroup p).1 * tb i) (cb i)
      exact ⟨j, hj, mem_place_iff_of_mul_eq hm hC hκ h hy e u hj hz h1⟩)
    (fun i j hij => ⟨th pr ι ⟨tb j * (tb i)⁻¹, mul_mem (hC.mem j) (inv_mem (hC.mem i))⟩, rfl,
      mem_place_iff_of_mul_eq hm hC hκ h hy _ 1 hij.symm (one_mem _) (by simp [th])⟩) (by rw [hW.1, c2]; exact hcnt)
  have hs : ∀ c : Qb p, algebraMap Mf (KernelFixedField₃ π1) t - algebraMap (Qb p) (KernelFixedField₃ π1) c =
      algebraMap Mf (KernelFixedField₃ π1) (t - algebraMap (Qb p) Mf c) := fun c => by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
  refine ⟨t, y, action_algebraMap_semilinear h, fun e => by rw [m1, t4],
    (transcendental_algebraMap_iff (algebraMap Mf (KernelFixedField₃ π1)).injective).2 t2, isAlgebraic_adjoin_simple_algebraMap t, fun z hz => ?_,
    action_eq_one_iff_mem_coverQuotientKernel hm hC hκ h hy hb, fd_cont hm hC hκ hK hD, t1, fun O c hO h1 h2 => ?_, fun c => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := (i3 z).1 fun d => by
      obtain ⟨u, rfl⟩ := hC.onto d
      rw [← h.one (th pr ι ⟨u, u.2.1⟩) u rfl rfl]
      exact hz _ rfl
    exact algebraMap_mem_adjoin_simple t (t5 w fun e he => (algebraMap Mf (KernelFixedField₃ π1)).injective (by rw [← m1, hz e he]))
  · rw [hs, ← mem_nonunits_comap_algebraMap_iff] at h1
    have h3 : O ≠ ⊤ := by
      rintro rfl
      rcases (ValuationSubring.mem_nonunits_iff_or _).1 h1 with h4 | h4
      · exact t2 (sub_eq_zero.1 h4 ▸ isAlgebraic_algebraMap c)
      · exact h4 trivial
    refine mem_coverQuotientKernel_of_stabilises hm hC hκ h hy hb ⟨O, hO, h3⟩ (fun i h4 => ?_) t8
    rw [show O.comap (algebraMap Mf (KernelFixedField₃ π1)) = (b i).1 from h4] at h1
    rcases Fin.eq_castSucc_or_eq_last (cb i) with ⟨j, hj⟩ | hj
    · have h5 := (b i).1.nonunits.sub_mem h1 ((t6 (b i) j).2 ⟨i, hj, rfl⟩)
      rw [sub_sub_sub_cancel_left, ← map_sub] at h5
      rcases (ValuationSubring.mem_nonunits_iff_or _).1 h5 with h6 | h6
      · exact h2 j (sub_eq_zero.1 ((map_eq_zero _).1 h6)).symm
      · exact h6 (map_inv₀ (algebraMap (Qb p) Mf) _ ▸ (b i).2.1 _)
    · refine (t7 (b i)).2 ⟨i, hj, rfl⟩ ?_
      have h5 := add_mem ((b i).1.nonunits_subset h1 : t - algebraMap (Qb p) Mf c ∈ (b i).1) ((b i).2.1 c)
      rwa [sub_add_cancel] at h5
  · obtain ⟨i, hi⟩ := cover_cusp_map_surjective hC c.castSucc
    obtain ⟨O, f, h1, h2⟩ := exists_place_over_cusp_stb hm hC hκ h hy i
    exact ⟨O.1, f, O.2.1, by rw [hs, ← mem_nonunits_comap_algebraMap_iff, h1]; exact (t6 (b i) c).2 ⟨i, hi, rfl⟩, hi ▸ h2⟩
  · obtain ⟨i, hi⟩ := cover_cusp_map_surjective hC (Fin.last (m + 2))
    obtain ⟨O, f, h1, h2⟩ := exists_place_over_cusp_stb hm hC hκ h hy i
    exact ⟨O.1, f, O.2.1, fun h3 => (t7 (b i)).2 ⟨i, hi, rfl⟩ (h1 ▸ h3), hi ▸ h2⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
