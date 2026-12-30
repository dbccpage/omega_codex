import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix
open AbsoluteGrothendieck.ProcyclicUniformWeights (MaxCyc ConjCyc)
section
variable {F G : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem self_mem_cyc₇ (c : F) : c ∈ Cyc c := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers c)
theorem cyc_le_of_isClosed_of_mem {c : F} {D : Subgroup F} (hD : IsClosed (D : Set F)) (h : c ∈ D) : Cyc c ≤ D :=
  Subgroup.topologicalClosure_minimal _ (by rwa [Subgroup.zpowers_le]) hD
theorem isClosed_cyc (c : F) : IsClosed (Cyc c : Set F) := Subgroup.isClosed_topologicalClosure _
theorem cyc_le_cyc_of_mem₄ {c d : F} (h : c ∈ Cyc d) : Cyc c ≤ Cyc d := cyc_le_of_isClosed_of_mem (isClosed_cyc d) h
theorem map_mem_cyc_map₄ (f : F ≃* G) (hf : Continuous f) {c y : F} (h : y ∈ Cyc c) : f y ∈ Cyc (f c) :=
  cyc_le_of_isClosed_of_mem (D := (Cyc (f c)).comap f.toMonoidHom) ((isClosed_cyc _).preimage hf) (self_mem_cyc₇ (f c)) h
theorem cyc_map_eq_of_cyc_eq (f : F ≃* G) (hf : Continuous f) {c d : F} (h : Cyc c = Cyc d) : Cyc (f c) = Cyc (f d) :=
  le_antisymm (cyc_le_cyc_of_mem₄ (map_mem_cyc_map₄ f hf (h ▸ self_mem_cyc₇ c))) (cyc_le_cyc_of_mem₄ (map_mem_cyc_map₄ f hf (h.symm ▸ self_mem_cyc₇ d)))
theorem continuous_mulAut_conj₅ (t : F) : Continuous (MulAut.conj t) := by
  show Continuous fun x => t * x * t⁻¹
  fun_prop
theorem maxCyc_map_mulEquiv (f : F ≃* G) (hf : Continuous f) (hf' : Continuous f.symm) {c : F} (h : MaxCyc c) : MaxCyc (f c) := by
  refine ⟨fun e => h.1 (by simpa using e), fun c' hc => ?_⟩
  have h1 := map_mem_cyc_map₄ f.symm hf' (hc (self_mem_cyc₇ _))
  rw [f.symm_apply_apply] at h1
  have h2 := map_mem_cyc_map₄ f hf (h.2 _ (cyc_le_cyc_of_mem₄ h1) (self_mem_cyc₇ _))
  rw [f.apply_symm_apply] at h2
  exact cyc_le_cyc_of_mem₄ h2
theorem maxCyc_conj (t : F) {c : F} (h : MaxCyc c) : MaxCyc (t * c * t⁻¹) :=
  maxCyc_map_mulEquiv (MulAut.conj t) (continuous_mulAut_conj₅ t) (by simpa using continuous_mulAut_conj₅ t⁻¹) h
theorem conjCyc_map_mulEquiv (f : F ≃* G) (hf : Continuous f) {c d : F} (h : ConjCyc c d) : ConjCyc (f c) (f d) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨f t, by simpa using cyc_map_eq_of_cyc_eq f hf ht⟩
theorem conjCyc_of_conjCyc_of_conjCyc {a b c : F} (h : ConjCyc a b) (h' : ConjCyc a c) : ConjCyc b c := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, hs⟩ := h'
  refine ⟨s * t⁻¹, hs.trans ?_⟩
  have := cyc_map_eq_of_cyc_eq (MulAut.conj (s * t⁻¹)) (continuous_mulAut_conj₅ _) ht
  simp only [MulAut.conj_apply] at this
  rw [this]
  congr 1
  group
theorem conjCyc_refl (a : F) : ConjCyc a a := ⟨1, by simp⟩
theorem conj_eq_self_of_mem_cyc [T2Space F] {c d : F} (h : d ∈ Cyc c) : c * d * c⁻¹ = d :=
  cyc_le_of_isClosed_of_mem (D := (MulAut.conj c).toMonoidHom.eqLocus (MonoidHom.id F)) (isClosed_eq (continuous_mulAut_conj₅ c) continuous_id)
    (show c * c * c⁻¹ = c by group) h
variable (κ : G →* MulAut F) (hκ : ∀ e, Continuous (κ e)) (c : F)
def conjCycStabilizer : Subgroup G where
  carrier := {e | ConjCyc c (κ e c)}
  one_mem' := by simpa using conjCyc_refl c
  mul_mem' := fun {a b} ha hb => by
    have := conjCyc_map_mulEquiv (κ a) (hκ a) hb
    show ConjCyc c (κ (a * b) c)
    rw [map_mul]
    exact conjCyc_of_conjCyc_of_conjCyc (conjCyc_of_conjCyc_of_conjCyc ha (conjCyc_refl c)) this
  inv_mem' := fun {a} ha => by
    have := conjCyc_map_mulEquiv (κ a⁻¹) (hκ _) ha
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
    exact conjCyc_of_conjCyc_of_conjCyc this (conjCyc_refl _)
include hκ in
theorem not_exists_openSubgroup_cyc_iff_maxCyc_infinite_orbit [CompactSpace F] [T2Space F] [CompactSpace G] (hκ' : ∀ x, Continuous fun e => κ e x)
    (m1 : ∀ d : F, d ≠ 1 → ∃ c : F, MaxCyc c ∧ d ∈ Cyc c)
    (m2 : ∀ c s d : F, MaxCyc c → d ≠ 1 → d ∈ Cyc c → s * d * s⁻¹ ∈ Cyc c → s ∈ Cyc c) :
    (∀ x : F, x ≠ 1 → ¬ ∃ U : OpenSubgroup G, ∀ e ∈ U, ∃ q, κ e x ∈ Cyc (q * x * q⁻¹)) ↔
      ∀ c : F, MaxCyc c → ¬ ∃ S : Finset F, ∀ γ, ∃ z ∈ S, ConjCyc z (κ γ c) := by
  classical
  have hm : ∀ e c, MaxCyc c → MaxCyc (κ e c) := fun e c h => maxCyc_map_mulEquiv (κ e) (hκ e) (by simpa using hκ e⁻¹) h
  constructor
  · rintro h c hc ⟨S, hS⟩
    choose z hz hz' using hS
    have hi : ∀ e, e ∈ conjCycStabilizer κ hκ c ↔ ∃ q, κ e c ∈ Cyc (q * c * q⁻¹) := fun e =>
      ⟨fun ⟨t, ht⟩ => ⟨t, ht ▸ self_mem_cyc₇ _⟩, fun ⟨t, ht⟩ => ⟨t, le_antisymm (cyc_le_cyc_of_mem₄ ht) ((hm e c hc).2 _ (cyc_le_cyc_of_mem₄ ht))⟩⟩
    have hcl : IsClosed (conjCycStabilizer κ hκ c : Set G) := by
      have k : IsCompact ((fun w : F × F => w.1 * w.2 * w.1⁻¹) '' (Set.univ ×ˢ (Cyc c : Set F))) :=
        (isCompact_univ.prod (isClosed_cyc c).isCompact).image (by fun_prop)
      convert k.isClosed.preimage (hκ' c) using 1
      ext e
      rw [SetLike.mem_coe, hi]
      constructor
      · rintro ⟨q, hq⟩
        have := map_mem_cyc_map₄ (MulAut.conj q⁻¹) (continuous_mulAut_conj₅ _) hq
        refine ⟨(q, q⁻¹ * κ e c * q), ⟨trivial, by simpa [mul_assoc] using this⟩, ?_⟩
        show q * (q⁻¹ * κ e c * q) * q⁻¹ = κ e c
        group
      · rintro ⟨⟨q, y⟩, ⟨-, hy⟩, he⟩
        have he' : q * y * q⁻¹ = κ e c := he
        exact ⟨q, he' ▸ map_mem_cyc_map₄ (MulAut.conj q) (continuous_mulAut_conj₅ _) hy⟩
    have hf : Finite (G ⧸ conjCycStabilizer κ hκ c) := by
      refine Finite.of_injective (fun w => (⟨z w.out, hz _⟩ : S)) fun a b hab => ?_
      have e : z a.out = z b.out := congrArg Subtype.val hab
      have k := conjCyc_map_mulEquiv (κ a.out⁻¹) (hκ _) (conjCyc_of_conjCyc_of_conjCyc (hz' a.out) (e ▸ hz' b.out))
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, ← MulAut.mul_apply, ← map_mul] at k
      rw [← a.out_eq, ← b.out_eq]
      exact QuotientGroup.eq.2 k
    have := Subgroup.finiteIndex_of_finite_quotient (H := conjCycStabilizer κ hκ c)
    exact h c hc.1 ⟨⟨conjCycStabilizer κ hκ c, Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl⟩, fun e he => (hi e).1 he⟩
  · rintro h x hx ⟨U, hU⟩
    obtain ⟨c, hc, hxc⟩ := m1 x hx
    have k : ∀ e ∈ U, ConjCyc c (κ e c) := fun e he => by
      obtain ⟨q, hq⟩ := hU e he
      have a1 : κ e x ∈ Cyc (q * c * q⁻¹) := cyc_le_cyc_of_mem₄ (map_mem_cyc_map₄ (MulAut.conj q) (continuous_mulAut_conj₅ _) hxc) hq
      have a2 := map_mem_cyc_map₄ (κ e) (hκ e) hxc
      have a3 := cyc_le_cyc_of_mem₄ (m2 _ (κ e c) _ (maxCyc_conj q hc) (by simpa using hx) a1 ((conj_eq_self_of_mem_cyc a2).symm ▸ a1))
      exact ⟨q, le_antisymm a3 ((hm e c hc).2 _ a3)⟩
    have : Finite (G ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
    have := Fintype.ofFinite (G ⧸ U.toSubgroup)
    refine h c hc ⟨Finset.univ.image fun w : G ⧸ U.toSubgroup => κ w.out c, fun γ => ?_⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup γ
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (γ : G ⧸ U.toSubgroup)), ?_⟩
    rw [hu, map_mul]
    exact conjCyc_of_conjCyc_of_conjCyc (conjCyc_map_mulEquiv (κ γ) (hκ γ) (k u u.2)) (conjCyc_refl _)
end
theorem noStableClassDictionary_of_extensionDictionary : ExtensionDictionary → NoStableClassDictionary := by
  intro hDI p _ Y Z φ hE hφ
  obtain ⟨c1, c2, hP, hS, -⟩ := hDI p Y Z φ hE hφ
  have : CompactSpace Z.pr.rangeRestrict.ker := ⟨by
    rw [← φ.surjective.range_eq]
    exact isCompact_range c1⟩
  obtain ⟨m1, m2, -⟩ := AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p _ Y.g _ _ hP hS
  have k : ∀ e q, φ (Z.κ e q) = MulAut.conjNormal e (φ q) := fun e q => Subtype.ext (by
    rw [hφ, (Z.inn e q).1, MulAut.conjNormal_apply, hφ])
  have h := not_exists_openSubgroup_cyc_iff_maxCyc_infinite_orbit (F := Z.pr.rangeRestrict.ker) MulAut.conjNormal
    (fun e => continuous_induced_rng.2 (show Continuous fun x : Z.pr.rangeRestrict.ker => e * x * e⁻¹ by fun_prop))
    (fun x => continuous_induced_rng.2 (show Continuous fun e : Z.E => e * x * e⁻¹ by fun_prop)) m1 m2
  constructor
  · rintro hN c hc - ⟨S, hS⟩
    refine h.1 ?_ c hc ⟨S, fun γ => hS γ _ rfl⟩
    rintro x hx ⟨U, hU⟩
    obtain ⟨x, rfl⟩ := φ.surjective x
    refine hN x (by rintro rfl; exact hx (map_one φ)) ⟨U, fun e _ he => ?_⟩
    obtain ⟨q, hq⟩ := hU e he
    have := map_mem_cyc_map₄ φ.symm c2 hq
    rw [← k] at this
    exact ⟨φ.symm q, by simpa using this⟩
  · rintro hN x hx ⟨U, hU⟩
    refine h.2 ?_ (φ x) (by simpa using hx) ⟨U, fun e he => ?_⟩
    · rintro c hc ⟨S, hS⟩
      refine hN c hc ?_ ⟨S, fun γ c' e => ?_⟩
      · rintro ⟨i, -⟩
        exact i.elim0
      · obtain rfl : c' = MulAut.conjNormal γ c := Subtype.ext e
        exact hS γ
    · obtain ⟨q, hq⟩ := hU e trivial he
      have := map_mem_cyc_map₄ φ c1 hq
      rw [k] at this
      exact ⟨φ q, by simpa using this⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
