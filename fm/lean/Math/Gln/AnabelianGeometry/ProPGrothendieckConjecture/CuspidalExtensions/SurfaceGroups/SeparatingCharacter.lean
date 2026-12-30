import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem map_surface_relator₄ {D D' : Type} [Group D] [Group D'] {g n : ℕ} (f : D →* D') (a b : Fin g → D) (c : Fin n → D) :
    f (rel a b c) = rel (fun i => f (a i)) (fun i => f (b i)) (fun i => f (c i)) := by
  simp [rel, map_list_prod, List.map_ofFn, Function.comp_def]

theorem relator_eq_one_of_commGroup {D : Type} [CommGroup D] {g : ℕ} (a b : Fin g → D) (c : Fin 0 → D) : rel a b c = 1 := by
  simp [rel]

theorem closed_surface_locallyConstant_hom_ext (hD : SurfaceGeneratorsDense₂) {p : ℕ} [Fact p.Prime] {g : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g 0 F)
    {D : Type} [Group D] (f f' : F →* D) (hf : IsLocallyConstant f) (hf' : IsLocallyConstant f')
    (ha : ∀ i, f (S.a i) = f' (S.a i)) (hb : ∀ i, f (S.b i) = f' (S.b i)) : f = f' := by
  let _ : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  refine continuous_hom_ext_of_topological_generators (hD p g 0 F S) f f' hf.continuous hf'.continuous ?_
  rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact ha i
  · exact hb i
  · exact i.elim0

theorem exists_zmod_hom_apply_eq_of_pow_eq_one {p : ℕ} [Fact p.Prime] {C : Type} [Group C] (c : C) (hc : c ^ p = 1) (a : Multiplicative (ZMod p)) (ha : a ≠ 1) :
    ∃ f : Multiplicative (ZMod p) →* C, f a = c := by
  let φ : ZMod p →+ Additive C := ZMod.lift p ⟨zmultiplesHom (Additive C) (Additive.ofMul c), by
    simp only [zmultiplesHom_apply, natCast_zsmul]
    rw [← ofMul_pow, hc]; rfl⟩
  have h1 : φ 1 = Additive.ofMul c := by
    have := ZMod.lift_coe p ⟨zmultiplesHom (Additive C) (Additive.ofMul c), by
      simp only [zmultiplesHom_apply, natCast_zsmul]
      rw [← ofMul_pow, hc]; rfl⟩ 1
    simpa using this
  have ha' : toAdd a ≠ 0 := ha
  refine ⟨AddMonoidHom.toMultiplicativeLeft (φ.comp (AddMonoidHom.mulLeft (toAdd a)⁻¹)), ?_⟩
  simp [inv_mul_cancel₀ ha', h1]

theorem isLocallyConstant_of_eq_one_on_nhds_one {P A : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group A] (f : P →* A) (V : Set P)
    (hV : V ∈ nhds (1 : P)) (h : ∀ x ∈ V, f x = 1) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have hc : Continuous fun x => a⁻¹ * x := by fun_prop
  have : (fun x => a⁻¹ * x) ⁻¹' V ∈ nhds a := hc.continuousAt.preimage_mem_nhds (by simpa using hV)
  filter_upwards [this] with b hb
  have := h _ hb
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact this.symm

theorem profinite_openSubgroup {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] (U : OpenSubgroup Q) : Pf U := by
  have : IsTopologicalGroup U := inferInstanceAs (IsTopologicalGroup U.toSubgroup)
  have : CompactSpace U := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  exact {}

theorem exists_openSubgroup_extend_locallyConstant_hom {Q A : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [Group A] (H : Subgroup Q) (l : H →* A) (hl : IsLocallyConstant l) :
    ∃ (O : OpenSubgroup Q) (h : ∀ x ∈ H, x ∈ O) (l' : O →* A), IsLocallyConstant l' ∧ ∀ x : H, l' ⟨x, h x x.2⟩ = l x := by
  obtain ⟨U, hU, hU'⟩ := isOpen_induced_iff.1 (hl {1})
  have h1 : (1 : Q) ∈ U := by
    have : (1 : H) ∈ Subtype.val ⁻¹' U := by rw [hU']; simp
    exact this
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  let q := QuotientGroup.mk' V.toSubgroup
  let O : OpenSubgroup Q := ⟨(H.map q).comap q, Subgroup.isOpen_mono (H₁ := V.toSubgroup) (fun x hx => by
    have : q x = 1 := (QuotientGroup.eq_one_iff x).2 hx
    rw [Subgroup.mem_comap, this]; exact one_mem _) V.isOpen⟩
  have hk : (q.subgroupMap H).ker ≤ l.ker := fun x hx => by
    have h2 : q x = 1 := congrArg Subtype.val hx
    have h3 : (x : Q) ∈ U := hV ((QuotientGroup.eq_one_iff (x : Q)).1 h2)
    have : x ∈ Subtype.val ⁻¹' U := h3
    rw [hU'] at this
    exact this
  let l0 : H.map q →* A := (q.subgroupMap H).liftOfSurjective (q.subgroupMap_surjective H) ⟨l, hk⟩
  let r : O →* H.map q := q.subgroupComap (H.map q)
  have := profinite_openSubgroup O
  refine ⟨O, fun x hx => Subgroup.mem_map_of_mem q hx, l0.comp r, ?_, fun x => ?_⟩
  · refine isLocallyConstant_of_eq_one_on_nhds_one _ (Subtype.val ⁻¹' (V : Set Q)) ((V.isOpen.preimage continuous_subtype_val).mem_nhds (one_mem V)) fun x hx => ?_
    have : r x = 1 := Subtype.ext ((QuotientGroup.eq_one_iff (x : Q)).2 hx)
    simp [this]
  · exact (q.subgroupMap H).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv (q.subgroupMap_surjective H)) ⟨l, hk⟩ x

theorem exists_openSubgroup_separating_character (hF : FT) {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] (hQ : IsProPGroup₃ p Q) (y z : Q)
    (K : Subgroup Q) (hK : IsClosed (K : Set Q)) (hz : z ∈ K) (hy : y ∉ K) :
    ∃ (O : OpenSubgroup Q) (hy : y ∈ O) (hz : z ∈ O) (l : O →* Multiplicative (ZMod p)), IsLocallyConstant l ∧ l ⟨y, hy⟩ ≠ 1 ∧ l ⟨z, hz⟩ = 1 := by
  let H := (Subgroup.closure {y, z}).topologicalClosure
  have hH : IsClosed (H : Set Q) := Subgroup.isClosed_topologicalClosure _
  have yH : y ∈ H := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
  have zH : z ∈ H := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
  obtain ⟨i1, i2⟩ := (hF p Q hQ H).2 hH
  have : ∃ l : H →* Multiplicative (ZMod p), IsLocallyConstant l ∧ l ⟨y, yH⟩ ≠ 1 ∧ l ⟨z, zH⟩ = 1 := by
    by_contra hn
    push Not at hn
    have hd := (hF p H i2 (K.subgroupOf H)).1 fun l hl h => by
      have h1 : l ⟨z, zH⟩ = 1 := h _ hz
      have h2 : l ⟨y, yH⟩ = 1 := by
        by_contra h2
        exact hn l hl h2 h1
      have h3 : H ≤ l.ker.map H.subtype := by
        refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) ?_
        · rintro x (rfl | rfl)
          · exact ⟨⟨_, yH⟩, h2, rfl⟩
          · exact ⟨⟨_, zH⟩, h1, rfl⟩
        · exact hH.isClosedMap_subtype_val _ (hl.isClosed_fiber 1)
      ext x
      obtain ⟨x', h4, h5⟩ := h3 x.2
      have : x' = x := Subtype.ext h5
      subst this
      have h6 : l x' = 1 := h4
      simp [h6]
    have hc : IsClosed ((K.subgroupOf H : Subgroup H) : Set H) := hK.preimage continuous_subtype_val
    have := hd ⟨y, yH⟩
    rw [hc.closure_eq] at this
    exact hy this
  obtain ⟨l, hl, h1, h2⟩ := this
  obtain ⟨O, h, l', hl', e⟩ := exists_openSubgroup_extend_locallyConstant_hom H l hl
  exact ⟨O, h y yH, h z zH, l', hl', by rw [← e ⟨y, yH⟩] at h1; exact h1, by rw [← e ⟨z, zH⟩] at h2; exact h2⟩
end ProPGrothendieck.CuspidalExtension
