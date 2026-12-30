import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.Places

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

theorem mem_nonunits_comap_algebraMap_iff (O : ValuationSubring KK) (w : Mf) :
    w ∈ (O.comap (algebraMap Mf KK)).nonunits ↔ algebraMap Mf KK w ∈ O.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or]

theorem algebraMap_mem_adjoin_simple (t : Mf) {w : Mf} (hw : w ∈ (Qb p)⟮t⟯) : algebraMap Mf KK w ∈ (Qb p)⟮algebraMap Mf KK t⟯ := by
  have h : ((Qb p)⟮t⟯).map (IsScalarTower.toAlgHom (Qb p) Mf KK) = (Qb p)⟮algebraMap Mf KK t⟯ := by
    rw [IntermediateField.adjoin_map]
    simp
  exact h ▸ ⟨w, hw, rfl⟩

theorem isAlgebraic_adjoin_simple_algebraMap [Algebra.IsAlgebraic Mf KK] (t : Mf) [FiniteDimensional (Qb p)⟮t⟯ Mf] (z : KK) :
    IsAlgebraic (Qb p)⟮algebraMap Mf KK t⟯ z := by
  have : Algebra.IsAlgebraic (Qb p)⟮t⟯ KK := Algebra.IsAlgebraic.trans (Qb p)⟮t⟯ Mf KK
  let φ : (Qb p)⟮t⟯ →+* (Qb p)⟮algebraMap Mf KK t⟯ :=
    ((algebraMap Mf KK).comp (algebraMap (Qb p)⟮t⟯ Mf)).codRestrict _ fun w => algebraMap_mem_adjoin_simple t w.2
  exact (this.1 z).ringHom_of_comp_eq φ (RingHom.id KK) φ.injective rfl

variable [CompactSpace E] [T2Space F1]

theorem action_eq_one_iff_mem_coverQuotientKernel (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) (h : Fd q κ y1 b ac a1 am)
    (hy : Mal y1) (hb : Function.Injective b) (g : Gam pr p ι) (h2 : (g : E × padicAbsGaloisGroup p).2 = 1) :
    ac g = 1 ↔ (g : E × padicAbsGaloisGroup p).1 ∈ CoverQuotientKernel pr M q := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h3 := (am_eq_one_iff_mem_uab hm hC hκ h hy hb g h2).1 (RingEquiv.ext fun w => (algebraMap Mf KK).injective (by
      rw [← h.res, h1]; rfl))
    exact mem_coverQuotientKernel_iff.2 ⟨h3, h.inj (by rw [← h.one g ⟨_, h3⟩ h2 rfl, h1, map_one])⟩
  · obtain ⟨h3, h4⟩ := mem_coverQuotientKernel_iff.1 h1
    rw [h.one g ⟨_, h3⟩ h2 rfl, h4, map_one]

theorem exists_place_over_cusp_stb (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) (h : Fd q κ y1 b ac a1 am)
    (hy : Mal y1) (i : Fin n') : ∃ (O : Place (Qb p) KK) (f : E), O.1.comap (algebraMap Mf KK) = (b i).1 ∧
      IsKernelPlaceStabiliser pr p ι (CoverQuotientKernel pr M q) ac O.1 f (x (cb i)) := by
  obtain ⟨O, t, h1, h2⟩ := exists_place_over_cusp_stabiliser h i
  obtain ⟨u, rfl⟩ := hC.onto t
  have hf : (u : E) * tb i ∈ pr.ker := mul_mem u.2.1 (hC.mem i)
  have h3 : ∀ d, StabilisesValuationSubring a1 O.1 d ↔ MemCuspGroupImage q (u * tb i) (x (cb i)) d := fun d => by
    rw [h2, ← memCuspGroupImage_iff_mem_cyc_conj hm hC u i (one_mem _), mul_one]
  generalize (u : E) * tb i = f at hf h3
  refine ⟨O, f, h1, hf, fun g e hg he => ?_⟩
  obtain ⟨d, hd, h4⟩ := exists_ne_one_memCuspGroupImage hC hκ hy hm f (cb i)
  have h5 : κ (g : E × padicAbsGaloisGroup p).1 d ≠ 1 := by simpa using hd
  refine ⟨fun h6 => ?_, fun h6 => ?_⟩
  · have h7 := inv_mul_mem_sup_of_memCuspGroupImage hm hC hy (mul_mem (gm_ker g hg) hf) hf h5 (memCuspGroupImage_conjugationAction hκ _ h4)
      ((h3 _).1 (sb_translate_of_mem_iff h h6 ((h3 d).2 h4)))
    simpa [he, mul_assoc] using h7
  · obtain ⟨O', hO⟩ := exists_place_translate h g O
    have h7 := memCuspGroupImage_conjugationAction hκ (g : E × padicAbsGaloisGroup p).1 (memCuspGroupImage_mul_of_mem_sup hC hκ (inv_mem h6) h4)
    rw [show (g : E × padicAbsGaloisGroup p).1 * (f * e⁻¹) = f by simp [he, mul_assoc]] at h7
    intro z
    rw [hO, place_eq_of_sb_of_ne_one h hy h5 ((h3 _).2 h7) (sb_translate_of_mem_iff h hO ((h3 d).2 h4))]

theorem mem_coverQuotientKernel_of_stabilises (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) (h : Fd q κ y1 b ac a1 am)
    (hy : Mal y1) (hb : Function.Injective b) (O : Place (Qb p) KK)
    (h1 : ∀ i : Fin n', O.1.comap (algebraMap Mf KK) ≠ (b i).1)
    (h2 : ∀ V : Place (Qb p) Mf, (∀ i : Fin n', V ≠ b i) → ∀ e ∈ (prG pr p ι).ker,
      (∀ z : Mf, z ∈ V.1 ↔ am e z ∈ V.1) → am e = 1)
    (g : Gam pr p ι) (hg : (g : E × padicAbsGaloisGroup p).2 = 1) (h3 : St pr p ι ac g O.1) :
    (g : E × padicAbsGaloisGroup p).1 ∈ CoverQuotientKernel pr M q := by
  obtain ⟨V, h4, h5, -⟩ := h.st O
  have h6 : ∀ i : Fin n', V ≠ b i := fun i h0 => h1 i (h0 ▸ h4)
  have h7 := (am_eq_one_iff_mem_uab hm hC hκ h hy hb g hg).1 (h2 V h6 g hg fun z => by
    rw [← h4, ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← h.res]
    exact h3 _)
  refine mem_coverQuotientKernel_iff.2 ⟨h7, h5 (fun i => (h6 i).symm) _ fun z => ?_⟩
  rw [← h.one g ⟨_, h7⟩ hg rfl]
  exact h3 z

theorem card_map_ker_eq_relIndex (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) (h : Fd q κ y1 b ac a1 am)
    (hy : Mal y1) (hb : Function.Injective b) : Finite ((prG pr p ι).ker.map am) ∧
      Nat.card ((prG pr p ι).ker.map am) = (Uab pr M).relIndex pr.ker := by
  have h1 : (am.comp (th pr ι)).ker = (Uab pr M).subgroupOf pr.ker :=
    Subgroup.ext fun f => am_eq_one_iff_mem_uab hm hC hκ h hy hb (th pr ι f) rfl
  have h2 : Nat.card ((prG pr p ι).ker.map am) = (Uab pr M).relIndex pr.ker := by
    rw [← th_range, ← MonoidHom.range_comp, ← Subgroup.index_ker, h1]
    rfl
  have : CompactSpace pr.ker := isCompact_iff_compactSpace.1 (ker_closed hm.cont).isCompact
  have : Finite (pr.ker ⧸ (Uab pr M).subgroupOf pr.ker) := Subgroup.quotient_finite_of_isOpen _ (isOpen_characterKernel₂ hm)
  exact ⟨Nat.finite_of_card_ne_zero (h2 ▸ Subgroup.index_ne_zero_of_finite), h2⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
