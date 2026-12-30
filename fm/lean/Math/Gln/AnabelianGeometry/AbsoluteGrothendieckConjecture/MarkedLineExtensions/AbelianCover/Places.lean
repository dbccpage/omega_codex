import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.FieldActions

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
  {KK : Type} [Field KK] [Algebra Mf KK] [Algebra (Qb p) KK] [IsScalarTower (Qb p) Mf KK]
  {ac : Gam pr p ι →* RingAut KK} {a1 : F1 →* RingAut KK}

theorem action_algebraMap_semilinear (h : Fd q κ y1 b ac a1 am) (g : Gam pr p ι) (c : Qb p) :
    ac g (algebraMap (Qb p) KK c) = algebraMap (Qb p) KK ((g : E × padicAbsGaloisGroup p).2 c) := by
  rw [IsScalarTower.algebraMap_apply (Qb p) Mf KK, h.res, h.semi g c, ← IsScalarTower.algebraMap_apply]
  rfl

theorem exists_place_translate (h : Fd q κ y1 b ac a1 am) (g : Gam pr p ι) (O : Place (Qb p) KK) :
    ∃ O' : Place (Qb p) KK, ∀ z : KK, z ∈ O.1 ↔ ac g z ∈ O'.1 := by
  refine ⟨⟨O.1.comap (ac g⁻¹).toRingHom, fun c => ?_, fun h0 => O.2.2 ?_⟩, fun z => ?_⟩
  · show ac g⁻¹ _ ∈ O.1
    rw [action_algebraMap_semilinear h]
    exact O.2.1 _
  · refine eq_top_iff.2 fun z _ => ?_
    have h1 : ac g z ∈ O.1.comap (ac g⁻¹).toRingHom := by rw [h0]; trivial
    have h2 : (ac g).symm (ac g z) ∈ O.1 := by simpa using h1
    simpa using h2
  · show _ ↔ ac g⁻¹ (ac g z) ∈ O.1
    rw [map_inv]
    exact ((ac g).symm_apply_apply z).symm ▸ Iff.rfl

theorem sb_translate_of_mem_iff (h : Fd q κ y1 b ac a1 am) {g : Gam pr p ι} {O O' : ValuationSubring KK}
    (hO : ∀ z : KK, z ∈ O ↔ ac g z ∈ O') {d : F1} (hd : StabilisesValuationSubring a1 O d) : StabilisesValuationSubring a1 O' (κ (g : E × padicAbsGaloisGroup p).1 d) := by
  intro z
  obtain ⟨w, rfl⟩ := (ac g).surjective z
  rw [← h.cj, ← hO, ← hO]
  exact hd w

theorem exists_cusp_of_stabilises_place (h : Fd q κ y1 b ac a1 am) (O : Place (Qb p) KK) {d : F1} (hd : d ≠ 1) (h1 : StabilisesValuationSubring a1 O.1 d) :
    ∃ (c : Fin n') (t : F1), O.1.comap (algebraMap Mf KK) = (b c).1 ∧
      ∀ d : F1, StabilisesValuationSubring a1 O.1 d ↔ d ∈ Cyc (t * y1 c * t⁻¹) := by
  obtain ⟨V, h2, h3, h4⟩ := h.st O
  by_cases hV : ∀ c : Fin n', b c ≠ V
  · exact (hd (h3 hV d h1)).elim
  · push Not at hV
    obtain ⟨c, rfl⟩ := hV
    obtain ⟨t, ht⟩ := h4 c rfl
    exact ⟨c, t, h2, ht⟩

theorem exists_place_over_cusp_stabiliser (h : Fd q κ y1 b ac a1 am) (c : Fin n') : ∃ (O : Place (Qb p) KK) (t : F1),
    O.1.comap (algebraMap Mf KK) = (b c).1 ∧ ∀ d : F1, StabilisesValuationSubring a1 O.1 d ↔ d ∈ Cyc (t * y1 c * t⁻¹) := by
  obtain ⟨O, hO⟩ := h.ex (b c)
  obtain ⟨V, h2, -, h4⟩ := h.st O
  obtain ⟨t, ht⟩ := h4 c (Subtype.ext (h2.symm.trans hO))
  exact ⟨O, t, hO, ht⟩

theorem place_eq_of_sb_of_ne_one (h : Fd q κ y1 b ac a1 am) (hy : Mal y1) {O O' : Place (Qb p) KK} {d : F1} (hd : d ≠ 1)
    (h1 : StabilisesValuationSubring a1 O.1 d) (h2 : StabilisesValuationSubring a1 O'.1 d) : O.1 = O'.1 := by
  obtain ⟨c, t, h3, h4⟩ := exists_cusp_of_stabilises_place h O hd h1
  obtain ⟨c', t', h5, h6⟩ := exists_cusp_of_stabilises_place h O' hd h2
  obtain ⟨rfl, -⟩ := malnormal_eq_of_mem_two_cusp_groups hy hd ((h4 d).1 h1) ((h6 d).1 h2)
  obtain ⟨r, hr⟩ := h.tr O O' (h3.trans h5.symm)
  have h7 : StabilisesValuationSubring a1 O.1 (r⁻¹ * d * r) := fun z => by
    rw [hr, hr, h2, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
    simp [mul_assoc]
  have h8 : d ∈ Cyc (r * t * y1 c * (r * t)⁻¹) := by
    have h9 := (h4 _).1 h7
    rw [ProPIsomorphismAssembly.mem_cyc_conj_iff_conj_mem₂] at h9 ⊢
    simpa [mul_assoc] using h9
  have h9 : StabilisesValuationSubring a1 O.1 r := by
    rw [h4, ProPIsomorphismAssembly.mem_cyc_conj_iff_conj_mem₂]
    simpa [mul_assoc] using (malnormal_eq_of_mem_two_cusp_groups hy hd h8 ((h4 d).1 h1)).2
  ext z
  obtain ⟨w, rfl⟩ := (a1 r).surjective z
  rw [← hr, ← h9]

theorem mem_place_iff_of_mem_cyc_conj (h : Fd q κ y1 b ac a1 am) (hy : Mal y1) (g : Gam pr p ι) {i j : Fin n'} {t' : F1}
    (h1 : κ (g : E × padicAbsGaloisGroup p).1 (y1 i) ∈ Cyc (t' * y1 j * t'⁻¹)) (z : Mf) : z ∈ (b i).1 ↔ am g z ∈ (b j).1 := by
  obtain ⟨O, t, h2, h3⟩ := exists_place_over_cusp_stabiliser h i
  obtain ⟨O', hO⟩ := exists_place_translate h g O
  have h4 := sb_translate_of_mem_iff h hO ((h3 _).2 (CuspGroups₂.grp_self _))
  have h5 : κ (g : E × padicAbsGaloisGroup p).1 (t * y1 i * t⁻¹) ≠ 1 := by simpa using hy.1 i
  obtain ⟨c, t1, h6, h7⟩ := exists_cusp_of_stabilises_place h O' h5 h4
  have h8 : κ (g : E × padicAbsGaloisGroup p).1 (t * y1 i * t⁻¹) ∈
      Cyc (κ (g : E × padicAbsGaloisGroup p).1 t * t' * y1 j * (κ (g : E × padicAbsGaloisGroup p).1 t * t')⁻¹) := by
    rw [ProPIsomorphismAssembly.mem_cyc_conj_iff_conj_mem₂] at h1 ⊢
    simpa [mul_assoc] using h1
  obtain ⟨rfl, -⟩ := malnormal_eq_of_mem_two_cusp_groups hy h5 ((h7 _).1 h4) h8
  rw [← h2, ← h6, ValuationSubring.mem_comap, ValuationSubring.mem_comap, hO, h.res]

variable [CompactSpace E] [T2Space F1]

theorem mem_place_iff_of_mul_eq (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) (h : Fd q κ y1 b ac a1 am)
    (hy : Mal y1) (g : Gam pr p ι) {i j : Fin n'} (u : Uab pr M) {z : E} (hij : cb j = cb i)
    (hz : z ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x (cb i)) : Set E)) (h1 : (g : E × padicAbsGaloisGroup p).1 * tb i = u * tb j * z)
    (w : Mf) : w ∈ (b i).1 ↔ am g w ∈ (b j).1 := by
  have h2 := memCuspGroupImage_conjugationAction hκ (g : E × padicAbsGaloisGroup p).1 ((memCuspGroupImage_representative_iff hm hC i _).2 (CuspGroups₂.grp_self _))
  rw [h1, ← hij, memCuspGroupImage_iff_mem_cyc_conj hm hC u j (hij ▸ hz)] at h2
  exact mem_place_iff_of_mem_cyc_conj h hy g h2 w

theorem am_eq_one_iff_mem_uab (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) (h : Fd q κ y1 b ac a1 am)
    (hy : Mal y1) (hb : Function.Injective b) (g : Gam pr p ι) (h2 : (g : E × padicAbsGaloisGroup p).2 = 1) :
    am g = 1 ↔ (g : E × padicAbsGaloisGroup p).1 ∈ Uab pr M := by
  refine ⟨fun h1 => mem_characterKernel_of_forall_character hm (gm_ker g h2) fun c l hl h0 => ?_, fun h1 => ?_⟩
  · obtain ⟨i, rfl⟩ := cover_cusp_map_surjective hC c
    obtain ⟨j, ⟨hj, u, hu, z, hz, h3⟩, -⟩ := hC.existsUniqueIndex (cb i) _ (mul_mem (gm_ker g h2) (hC.mem i))
    have h4 := mem_place_iff_of_mul_eq hm hC hκ h hy g ⟨u, hu⟩ hj (Subgroup.le_normalizer hz) h3
    rw [h1] at h4
    obtain rfl : i = j := hb (Subtype.ext (SetLike.ext h4))
    have h5 := congrArg l h3
    rw [hl.2 _ (gm_ker g h2) _ (hC.mem i), hl.2 _ (mul_mem hu.1 (hC.mem i)) _
      (closedCyclic_le_of_isClosed (ker_closed hm.cont) (hm.mem _) hz), hl.2 _ hu.1 _ (hC.mem i), hu.2 l hl,
      ker_character_eq_zero_on_closedCyclic hm hl (hm.mem _) h0 z hz] at h5
    simpa using h5
  · refine RingEquiv.ext fun w => (algebraMap Mf KK).injective ?_
    rw [← h.res, h.one g ⟨_, h1⟩ h2 rfl]
    exact (h.fix _).2 ⟨w, rfl⟩ _

end
end AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
