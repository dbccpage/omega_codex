import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients

noncomputable section
namespace ProPGrothendieck.OpenImageReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.ProSigmaSurfaceGroups
section
variable {P : Set ℕ} {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {g : ℕ}
omit [T2Space G] [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace Q] in
theorem surfaceSystem_subgroupComap (hP : ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P) (r : G →* Q) (rc : Continuous r)
    (rs : Function.Surjective r) (rk : ∀ W : Subgroup G, W.Normal → IsOpen (W : Set G) → (∀ q, q.Prime → q ∣ W.index → q ∈ P) → r.ker ≤ W)
    (V : Subgroup Q) (hV : IsOpen (V : Set Q)) {α β : Fin g → V.comap r} (h : SfS Set.univ α β) :
    SfS P (r.subgroupComap V ∘ α) (r.subgroupComap V ∘ β) := by
  have hU : IsOpen (V.comap r : Set G) := hV.preimage rc
  have sc : Continuous (r.subgroupComap V) := (rc.comp continuous_subtype_val).subtype_mk _
  have ss := r.subgroupComap_surjective_of_surjective V rs
  have : CompactSpace (V.comap r) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hU).isCompact
  have co : ∀ {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] (W : Subgroup A), IsOpen (W : Set A) →
      IsOpen (W.normalCore : Set A) := fun W hW =>
    have := Subgroup.quotient_finite_of_isOpen _ hW
    have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ hW))
  refine ⟨h.1, by rw [← map_surfaceRel, h.2.1, map_one], fun H _ _ hH a b hr => ?_⟩
  obtain ⟨t, ⟨t1, t2, t3⟩, hu⟩ := h.2.2 H (fun _ _ _ => trivial) a b hr
  let : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  have ho := co (t.ker.map (V.comap r).subtype) (hU.isOpenMap_subtype_val _ (t1.isOpen_fiber 1))
  obtain ⟨s, s1, s2⟩ := CurveSurfaceGroup.as_lift (r.subgroupComap V) t sc ss t1.continuous fun x hx => by
    obtain ⟨y, hy, e⟩ := Subgroup.normalCore_le _ (rk _ inferInstance ho (fun q hq hd => by
      have := Fact.mk hq
      have := Subgroup.quotient_finite_of_isOpen _ ho
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ (t.ker.map (V.comap r).subtype).normalCore) q hd
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
      have : q ∣ V.normalCore.index * Nat.card H := by
        rw [← hx, orderOf_dvd_iff_pow_eq_one, ← map_pow]
        refine (QuotientGroup.eq_one_iff _).2 fun s => ⟨⟨(s * x * s⁻¹) ^ V.normalCore.index, ?_⟩ ^ Nat.card H, ?_, ?_⟩
        · exact (map_pow t _ _).trans pow_card_eq_one'
        · rw [map_pow, Subgroup.subtype_apply, ← pow_mul, conj_pow]
        · exact V.normalCore_le (map_pow r _ _ ▸ V.normalCore.pow_index_mem _)
      exact ((Nat.Prime.dvd_mul hq).1 this).elim (hP ⟨⟨_, co V hV⟩, V.normalCore_normal⟩ q hq) (hH q hq))
      (show x.1 ∈ r.ker from congrArg Subtype.val hx))
    exact Subtype.ext e ▸ hy
  refine ⟨s, ⟨(IsLocallyConstant.iff_continuous _).2 s1, funext fun i => (s2 _).trans (congrFun t2 i),
    funext fun i => (s2 _).trans (congrFun t3 i)⟩, fun s' ⟨k1, k2, k3⟩ => ?_⟩
  have e := hu (s'.comp (r.subgroupComap V)) ⟨k1.comp_continuous sc, k2, k3⟩
  ext y
  obtain ⟨u, rfl⟩ := ss y
  rw [s2, ← e]; rfl
variable {p : ℕ} [Fact p.Prime]
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem isHom_toAdd_of_continuous {l : Q →* Multiplicative ℤ_[p]} (h : Continuous l) : IsHom p ⊤ fun x => (l x).toAdd :=
  ⟨(continuous_toAdd.comp h).continuousOn, fun x _ y _ => by simp⟩
theorem existsUnique_form_multiplier {a b : Fin g → Q} (h : IsProPSurfaceGroup p a b) (c : Q →* Q) : ∃! u, ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m →
    om p (c ∘ a) (c ∘ b) l m = u * om p a b l m := by
  obtain ⟨z, hz⟩ := OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p Q ⊤ g g _ _ (tp (c ∘ a)) (tp (c ∘ b)) (surfaceSystem_top_of_isProPSurfaceGroup h)
    (Subtype.ext ((map_surfaceRel (⊤ : Subgroup Q).subtype _ _).trans ((map_surfaceRel c a b).symm.trans (by rw [h.2.1, map_one]; rfl))))
  obtain ⟨l, m, hl, hm, e⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p (surfaceSystem_top_of_isProPSurfaceGroup h)
  refine ⟨z, fun l m hl hm => hz _ _ (isHom_toAdd_of_continuous hl) (isHom_toAdd_of_continuous hm), fun u hu => ?_⟩
  have e1 : SecondMomentModules.om p (tp (c ∘ a)) (tp (c ∘ b)) l m = u * SecondMomentModules.om p (tp a) (tp b) l m :=
    hu (.mk' (fun x => .ofAdd (l x)) fun x y => hl.2 _ trivial _ trivial) (.mk' (fun x => .ofAdd (m x)) fun x y => hm.2 _ trivial _ trivial)
      (continuousOn_univ.1 hl.1) (continuousOn_univ.1 hm.1)
  rw [hz l m hl hm, e, mul_one, mul_one] at e1
  exact e1.symm
end

theorem sc : SchreierForClosedSurfaces := by
  intro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j ρ ⟨⟨hp2, hp, hP⟩, jc, ji, jk⟩ g a b R hS hR
  have hV : IsOpen (R.comap j : Set Q) := hR.preimage jc
  obtain ⟨_, E', _, _, _, _, _, _, π, α, β, -, hπ, -, h0, -⟩ := (ProfiniteSurfaceLocalTheorem.instances_section_condition p hp2).2 g hS.1
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (show IsClosed {x | π x = 1} from isClosed_eq hπ continuous_const).isCompact
  have : CompactSpace (R.comap j) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hV).isCompact
  obtain ⟨r, rc, rs, rfl, rfl, rk⟩ := exists_map_from_profinite_surface_group (profiniteSurface_of_preAll hS.1 h0) hS hP
  have hU : IsOpen ((R.comap j).comap r : Set π.ker) := hV.preimage rc
  obtain ⟨α1, β1, h1, ho⟩ := ProfiniteSurfaceLocalTheorem.openSubgroupIsSurfaceGroup_holds _ g α β _ (le_of_lt hS.1) h0 hU
  have := Subgroup.quotient_finite_of_isOpen _ hU
  have hi := ((R.comap j).comap r).index_ne_zero_of_finite
  have s1 := surfaceSystem_subgroupComap hP r rc rs rk _ hV (profiniteSurface_of_preAll (Nat.succ_le_succ (Nat.mul_pos (Nat.pos_of_ne_zero hi) (by have := hS.1; omega))) h1)
  refine ⟨_, _, _, s1, fun s u => ?_⟩
  choose c0 hc using fun x => show s.1 * j x * s.1⁻¹ ∈ j.range from jk ▸ ρ.normal_ker.conj_mem _ (jk ▸ ⟨x, rfl⟩) _
  let c : Q →* Q := .mk' c0 fun x y => ji (by simp [hc])
  have cc : Continuous c := (jc.isClosedEmbedding ji).isInducing.continuous_iff.2
    ((show j ∘ c = _ from funext hc) ▸ (continuous_const.mul jc).mul continuous_const)
  let d : R.comap j →* R.comap j := (c.comp (R.comap j).subtype).codRestrict _ fun x =>
    show j (c0 x) ∈ R from hc x ▸ mul_mem (mul_mem s.2 x.2) (inv_mem s.2)
  obtain ⟨z, hz, hu⟩ := existsUnique_form_multiplier (sf_of_sfS hp s1) d
  have hz' : ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m →
      om p (c ∘ r ∘ α) (c ∘ r ∘ β) l m = z * om p (r ∘ α) (r ∘ β) l m := fun l m hl hm => by
    have e := hz (l.comp (R.comap j).subtype) (m.comp (R.comap j).subtype) (hl.comp continuous_subtype_val) (hm.comp continuous_subtype_val)
    have e1 := ho p _ _ (isHom_toAdd_of_continuous (l := l.comp r) (hl.comp rc)) (isHom_toAdd_of_continuous (l := m.comp r) (hm.comp rc))
    have e2 := ho p _ _ (isHom_toAdd_of_continuous (l := (l.comp c).comp r) ((hl.comp cc).comp rc)) (isHom_toAdd_of_continuous (l := (m.comp c).comp r) ((hm.comp cc).comp rc))
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hi) (e2.symm.trans (e.trans ((congrArg (z * ·) e1).trans (mul_left_comm _ _ _))))
  refine ⟨fun h c' hc' => ?_, fun h c' hc' => ?_⟩
  · obtain rfl : c' = d := funext fun x => Subtype.ext (ji ((congrArg Subtype.val (hc' x)).trans (hc x).symm))
    exact (existsUnique_form_multiplier (sf_of_sfS hp hS) c).unique hz' (h c hc) ▸ hz
  · obtain rfl : c' = c := funext fun x => ji ((hc' x).trans (hc x).symm)
    exact (hu u (h d fun x => Subtype.ext (hc x))).symm ▸ hz'
end ProPGrothendieck.OpenImageReduction
