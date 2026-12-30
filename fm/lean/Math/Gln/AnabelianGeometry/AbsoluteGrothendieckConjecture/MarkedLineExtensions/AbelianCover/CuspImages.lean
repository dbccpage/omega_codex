import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.ProPKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {M : ℕ+} {m : ℕ} {x : Fin (m + 3) → E} {p : ℕ} [Fact p.Prime] {ι : Kb k →+* Qb p}
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] {q : Uab pr M →* F1}
  {G1 : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut F1} {s : G1 →* E} {n' : ℕ} {y1 : Fin n' → F1}
  {cb : Fin n' → Fin (m + 3)} {tb : Fin n' → E}
  {κ : E →* MulAut F1}

def MemCuspGroupImage (q : Uab pr M →* F1) (g y : E) (d : F1) : Prop := ∃ w : Uab pr M, g⁻¹ * w * g ∈ ClosedCyclicSubgroup₂ y ∧ q w = d

theorem memCuspGroupImage_conjugationAction (hκ : IsConjugationAction q κ) (e : E) {g y : E} {d : F1} (h : MemCuspGroupImage q g y d) : MemCuspGroupImage q (e * g) y (κ e d) := by
  obtain ⟨w, h1, rfl⟩ := h
  exact ⟨cj e w, by simpa [coe_cj_eq_conj, mul_assoc] using h1, (hκ e w).symm⟩

theorem memCuspGroupImage_iff_conjugationAction (hκ : IsConjugationAction q κ) (e : E) {g y : E} {d : F1} : MemCuspGroupImage q g y d ↔ MemCuspGroupImage q (e * g) y (κ e d) :=
  ⟨memCuspGroupImage_conjugationAction hκ e, fun h => by simpa using memCuspGroupImage_conjugationAction hκ e⁻¹ h⟩

theorem memCuspGroupImage_mul_normalizer_iff {g y z : E} {d : F1} (hz : z ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ y : Set E)) : MemCuspGroupImage q (g * z) y d ↔ MemCuspGroupImage q g y d := by
  refine exists_congr fun w => and_congr_left fun _ => ?_
  rw [(Subgroup.mem_normalizer_iff.1 hz) _]
  simp [mul_assoc]

theorem memCuspGroupImage_mul_of_mem_sup (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) {g y e : E} {d : F1} (he : e ∈ ClosedCyclicSubgroup₂ y ⊔ CoverQuotientKernel pr M q)
    (h : MemCuspGroupImage q g y d) : MemCuspGroupImage q (g * e) y d := by
  have := coverQuotientKernel_normal hC
  have h2 : e ∈ ((ClosedCyclicSubgroup₂ y ⊔ CoverQuotientKernel pr M q : Subgroup E) : Set E) := he
  rw [Subgroup.mul_normal] at h2
  obtain ⟨z, hz, n, hn, rfl⟩ := h2
  obtain ⟨h3, h4⟩ := mem_coverQuotientKernel_iff.1 (this.conj_mem n hn (g * z))
  have h5 := memCuspGroupImage_conjugationAction hκ (g * z * n * (g * z)⁻¹) ((memCuspGroupImage_mul_normalizer_iff (Subgroup.le_normalizer hz)).2 h)
  rw [conjugationAction_coe_eq_conj hC hκ ⟨_, h3⟩, h4] at h5
  simpa [mul_assoc] using h5

theorem exists_eq_mul_representative_mul_normalizer (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (g : E) (c : Fin (m + 3)) :
    ∃ (b : Fin n') (u : Uab pr M), cb b = c ∧ ∃ z ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x c) : Set E), g = u * tb b * z := by
  obtain ⟨e, he, h1⟩ := hm.onto (pr g) c
  obtain ⟨b, ⟨hb, u, hu, z, hz, h2⟩, -⟩ := hC.existsUniqueIndex c (g * e⁻¹) (by simp [MonoidHom.mem_ker, h1])
  exact ⟨b, ⟨u, hu⟩, hb, z * e, mul_mem (Subgroup.le_normalizer hz) he, by rw [← mul_assoc, ← h2]; simp⟩

theorem cover_cusp_map_surjective (hC : Cov pr x p ι M q ρ1 s y1 cb tb) : Function.Surjective cb := fun c => by
  obtain ⟨b, ⟨hb, -⟩, -⟩ := hC.existsUniqueIndex c 1 (one_mem _)
  exact ⟨b, hb⟩

variable [CompactSpace E] [T2Space F1]

theorem memCuspGroupImage_iff_mem_cyc_pow (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (g : E) (c : Fin (m + 3)) (d : F1) :
    MemCuspGroupImage q g (x c) d ↔ d ∈ Cyc (q (cj g ⟨x c ^ (M : ℕ), pow_mem_characterKernel (hm.mem c)⟩)) := by
  have : CompactSpace (Uab pr M) := isCompact_iff_compactSpace.1 (isClosed_characterKernel hm).isCompact
  rw [CuspGroups₂.grp_cyc_map q hC.cont]
  refine exists_congr fun w => and_congr_left fun _ => ?_
  rw [mem_closedCyclic_iff_mem_closedCyclic_pow (M := M) hm c (by simpa using instNormalCommonKernel.conj_mem _ w.2 g⁻¹), ← mem_closedCyclic_conj_iff]
  exact (StableOpenSubgroup.mem_cyc_iff_coe_mem_cyc₂ w (cj g ⟨x c ^ (M : ℕ), pow_mem_characterKernel (hm.mem c)⟩)).symm

theorem memCuspGroupImage_iff_mem_cyc_conj (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (u : Uab pr M) (b : Fin n') {z : E}
    (hz : z ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x (cb b)) : Set E)) (d : F1) :
    MemCuspGroupImage q (u * tb b * z) (x (cb b)) d ↔ d ∈ Cyc (q u * y1 b * (q u)⁻¹) := by
  rw [memCuspGroupImage_mul_normalizer_iff hz, memCuspGroupImage_iff_mem_cyc_pow hm hC, ← hC.cuspCondition₂ b (cj (tb b) ⟨_, pow_mem_characterKernel (hm.mem (cb b))⟩) rfl, ← map_inv, ← map_mul,
    ← map_mul]
  congr! 3
  exact Subtype.ext (by simp [coe_cj_eq_conj, mul_assoc])

theorem memCuspGroupImage_representative_iff (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (b : Fin n') (d : F1) :
    MemCuspGroupImage q (tb b) (x (cb b)) d ↔ d ∈ Cyc (y1 b) := by
  simpa using memCuspGroupImage_iff_mem_cyc_conj hm hC 1 b (one_mem _) d

theorem exists_cyc_iff_conjugationAction_mem_cyc (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) (e : E) (b : Fin n') :
    ∃ (b' : Fin n') (t : F1), ∀ d : F1, d ∈ Cyc (y1 b) ↔ κ e d ∈ Cyc (t * y1 b' * t⁻¹) := by
  obtain ⟨b', u, hb, z, hz, h⟩ := exists_eq_mul_representative_mul_normalizer hm hC (e * tb b) (cb b)
  refine ⟨b', q u, fun d => ?_⟩
  rw [← memCuspGroupImage_representative_iff hm hC, memCuspGroupImage_iff_conjugationAction hκ e, h, ← hb, memCuspGroupImage_iff_mem_cyc_conj hm hC u b' (hb ▸ hz)]

theorem conjugationAction_keeps_cusps (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) (e : E) :
    PreservesCuspClasses y1 y1 (κ e) := by
  refine ⟨exists_cyc_iff_conjugationAction_mem_cyc hm hC hκ e, fun b' => ?_⟩
  obtain ⟨b, t, h⟩ := exists_cyc_iff_conjugationAction_mem_cyc hm hC hκ e⁻¹ b'
  refine ⟨b, (κ e t)⁻¹, fun d => ?_⟩
  rw [ProPIsomorphismAssembly.mem_cyc_conj_iff_conj_mem₂, h, ProPIsomorphismAssembly.mem_cyc_conj_iff_conj_mem₂]
  simp [mul_assoc]

def Mal (y1 : Fin n' → F1) : Prop := (∀ c, y1 c ≠ 1) ∧
  ∀ (c c' : Fin n') (s z : F1), z ≠ 1 → z ∈ Cyc (y1 c) → s * z * s⁻¹ ∈ Cyc (y1 c') → c = c' ∧ s ∈ Cyc (y1 c)

omit [CompactSpace E] [T2Space F1] in
theorem malnormal_eq_of_mem_two_cusp_groups (h : Mal y1) {b b' : Fin n'} {t t' d : F1} (hd : d ≠ 1) (h1 : d ∈ Cyc (t * y1 b * t⁻¹))
    (h2 : d ∈ Cyc (t' * y1 b' * t'⁻¹)) : b = b' ∧ t'⁻¹ * t ∈ Cyc (y1 b) := by
  rw [ProPIsomorphismAssembly.mem_cyc_conj_iff_conj_mem₂] at h1 h2
  exact h.2 b b' _ _ (fun h0 => hd (by simpa [mul_assoc] using congrArg (fun v => t * v * t⁻¹) h0)) h1 (by simpa [mul_assoc] using h2)

theorem exists_ne_one_memCuspGroupImage (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) (h : Mal y1) (hm : Mark pr x) (g : E)
    (c : Fin (m + 3)) : ∃ d : F1, d ≠ 1 ∧ MemCuspGroupImage q g (x c) d := by
  obtain ⟨b, rfl⟩ := cover_cusp_map_surjective hC c
  refine ⟨κ (g * (tb b)⁻¹) (y1 b), by simpa using h.1 b, ?_⟩
  simpa using memCuspGroupImage_conjugationAction hκ (g * (tb b)⁻¹) ((memCuspGroupImage_representative_iff hm hC b _).2 (CuspGroups₂.grp_self _))

theorem inv_mul_mem_sup_of_memCuspGroupImage (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (h : Mal y1) {f f' : E} (hf : f ∈ pr.ker)
    (hf' : f' ∈ pr.ker) {c : Fin (m + 3)} {d : F1} (hd : d ≠ 1) (h1 : MemCuspGroupImage q f (x c) d) (h2 : MemCuspGroupImage q f' (x c) d) :
    f'⁻¹ * f ∈ ClosedCyclicSubgroup₂ (x c) ⊔ CoverQuotientKernel pr M q := by
  obtain ⟨b, ⟨rfl, u, hu, z, hz, rfl⟩, -⟩ := hC.existsUniqueIndex c f hf
  obtain ⟨b', ⟨hb, u', hu', z', hz', rfl⟩, -⟩ := hC.existsUniqueIndex (cb b) f' hf'
  have h3 := (memCuspGroupImage_iff_mem_cyc_conj hm hC ⟨u, hu⟩ b (Subgroup.le_normalizer hz) d).1 h1
  have h4 := (memCuspGroupImage_iff_mem_cyc_conj hm hC ⟨u', hu'⟩ b' (Subgroup.le_normalizer (hb ▸ hz')) d).1 (hb ▸ h2)
  obtain ⟨rfl, h5⟩ := malnormal_eq_of_mem_two_cusp_groups h hd h3 h4
  obtain ⟨w, hw, h6⟩ := (memCuspGroupImage_representative_iff hm hC b _).2 h5
  have h7 : ((w⁻¹ * (⟨u', hu'⟩⁻¹ * ⟨u, hu⟩) : Uab pr M) : E) ∈ CoverQuotientKernel pr M q := (coe_mem_coverQuotientKernel_iff _).2 (by simp [h6])
  have h8 := (coverQuotientKernel_normal hC).conj_mem _ h7 (tb b)⁻¹
  have h9 := mul_mem (mul_mem (mul_mem (Subgroup.mem_sup_left (T := CoverQuotientKernel pr M q) (inv_mem hz'))
    (Subgroup.mem_sup_left hw)) (Subgroup.mem_sup_right h8)) (Subgroup.mem_sup_left hz)
  simpa [mul_assoc] using h9

end
end AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
