import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace DerivedPatching.SpecialFibreFrobenius
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
theorem specMap_comp₁₆ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spm (g.comp f) = spm g ≫ spm f := by
  rw [spm, spm, spm, CommRingCat.ofHom_comp, Spec.map_comp]
theorem specMap_id_eq₃ (R : Type) [CommRing R] : spm (RingHom.id R) = 𝟙 _ := by
  rw [spm, CommRingCat.ofHom_id, Spec.map_id]
variable (c : Cy)
instance algk : IsAlgClosed c.κ := EtaleCohomologyTheory.Trait.cl' (O := c.𝒪) (K := c.Ω)
theorem lz : (c.L.l : c.κ) = 0 := by
  have h1 : ((c.L.l : ℕ) : c.O₀) ∈ maximalIdeal c.O₀ := c.ov.1
  have h2 : c.r (c.L.l : c.O₀) ∈ maximalIdeal c.𝒪 := (map_mem_nonunits_iff c.r _).2 h1
  have h3 := (residue_eq_zero_iff _).2 h2
  simpa using h3
instance primeL : Fact c.L.l.Prime := ⟨c.L.prime⟩
instance charL : CharP c.κ c.L.l := (CharP.charP_iff_prime_eq_zero c.L.prime).2 (lz c)
instance smS : SmoothOfRelativeDimension c.D.g c.A.fs :=
  (smoothOfRelativeDimension_isStableUnderBaseChange.{0} (n := c.D.g)).of_isPullback c.A.sqs inferInstance
instance locallyOfFiniteType_special_fibre : LocallyOfFiniteType c.A.fs := by
  have := SmoothOfRelativeDimension.smooth c.D.g c.A.fs
  infer_instance
instance qcX : QuasiCompact c.A.f := inferInstance
instance sepX : IsSeparated c.A.f := inferInstance
instance qcS : QuasiCompact c.A.fs := MorphismProperty.of_isPullback (P := @QuasiCompact) c.A.sqs inferInstance
instance sepS : IsSeparated c.A.fs := MorphismProperty.of_isPullback (P := @IsSeparated) c.A.sqs inferInstance
variable {c}
theorem specialFibre_ext_of_comp_eq {Y : SmallScheme₄} {u v : Y ⟶ c.A.Xs} (h : u ≫ c.ia = v ≫ c.ia) (h' : u ≫ c.A.fs = v ≫ c.A.fs) : u = v := by
  have e2 : c.A.i ≫ c.A.f = c.A.fs ≫ spm (residue c.𝒪) := c.A.sqs.w
  refine c.A.sqs.hom_ext (c.sq.hom_ext ?_ ?_) h'
  · simpa [Cy.ia] using h
  · rw [Category.assoc, Category.assoc, e2, reassoc_of% h']
theorem specialFibre_point_over_base {T : Type} [CommRing T] [Algebra c.κ T] {x : Sp T ⟶ c.A.Xs} (h : x ≫ c.A.fs = spm (algebraMap c.κ T)) :
    (x ≫ c.ia) ≫ c.S.f = spm (c.sT T) := by
  have e1 : c.a ≫ c.S.f = c.A.f ≫ spm c.r := c.sq.w
  have e2 : c.A.i ≫ c.A.f = c.A.fs ≫ spm (residue c.𝒪) := c.A.sqs.w
  simp only [Cy.ia, Category.assoc, e1]
  rw [reassoc_of% e2, reassoc_of% h, Cy.sT, Cy.sκ, specMap_comp₁₆, specMap_comp₁₆]
theorem exists_specialFibre_lift {T : Type} [CommRing T] [Algebra c.κ T] (y : Sp T ⟶ c.S.X) (h : y ≫ c.S.f = spm (c.sT T)) :
    ∃ x : Sp T ⟶ c.A.Xs, x ≫ c.ia = y ∧ x ≫ c.A.fs = spm (algebraMap c.κ T) := by
  have h1 : y ≫ c.S.f = (spm (algebraMap c.κ T) ≫ spm (residue c.𝒪)) ≫ spm c.r := by
    rw [h, Cy.sT, Cy.sκ, specMap_comp₁₆, specMap_comp₁₆]; simp
  refine ⟨c.A.sqs.lift (c.sq.lift y _ h1) (spm (algebraMap c.κ T)) (by simp), ?_, by simp⟩
  simp [Cy.ia]
theorem pt_over (x : c.A.Pts) : (x.1 ≫ c.ia) ≫ c.S.f = spm c.sκ := by
  have := specialFibre_point_over_base (c := c) (T := c.κ) (x := x.1) (by rw [x.2]; exact (specMap_id_eq₃ _).symm)
  simpa using this
theorem F_inj (fr : FrobeniusRadicial₂) {w : c.D.I} {J : HeckeCorrespondenceScheme₂ c.toCx w 2} (Φ : FrobeniusSectionData₃ c w J) : Function.Injective Φ.F := by
  intro a b hab
  obtain ⟨z, ha, hb⟩ := Scheme.Pullback.exists_preimage_pullback a b hab
  let K : Type := (pullback Φ.F Φ.F).residueField z
  let p : Sp K ⟶ pullback Φ.F Φ.F := (pullback Φ.F Φ.F).fromSpecResidueField z
  have hp : p (closedPoint K) = z := Scheme.fromSpecResidueField_apply _ _
  have hov : (p ≫ pullback.fst _ _) ≫ c.A.fs = (p ≫ pullback.snd _ _) ≫ c.A.fs := by
    simp only [Category.assoc]; rw [← Φ.ov, pullback.condition_assoc, Φ.ov]
  obtain ⟨ι, hι⟩ := Spec.map_surjective ((p ≫ pullback.fst _ _) ≫ c.A.fs)
  let _ : Algebra c.κ K := ι.hom.toAlgebra
  have hs : (p ≫ pullback.fst _ _) ≫ c.A.fs = spm (algebraMap c.κ K) := hι.symm
  have : CharP K c.L.l := charP_of_injective_algebraMap (algebraMap c.κ K).injective _
  have : ExpChar K c.L.l := ExpChar.prime c.L.prime
  have e := fr c w J Φ K (frobenius K c.L.l) (p ≫ pullback.fst _ _) (p ≫ pullback.snd _ _)
    (fun y => frobenius_def _ y) hs (hov ▸ hs) (by simp [pullback.condition])
  have e2 := congrArg (fun m : Sp K ⟶ c.A.Xs => m (closedPoint K)) e
  have hc : (spm (frobenius K c.L.l)) (closedPoint K) = closedPoint K := Subsingleton.elim _ _
  have key : ∀ m : pullback Φ.F Φ.F ⟶ c.A.Xs, (spm (frobenius K c.L.l) ≫ p ≫ m) (closedPoint K) = m z := fun m => by
    show m (p ((spm (frobenius K c.L.l)) (closedPoint K))) = m z
    rw [hc, hp]
  have e3 : pullback.fst Φ.F Φ.F z = pullback.snd Φ.F Φ.F z := (key _).symm.trans (e2.trans (key _))
  rwa [ha, hb] at e3
theorem F_fin (fr : FrobeniusRadicial₂) {w : c.D.I} {J : HeckeCorrespondenceScheme₂ c.toCx w 2} (Φ : FrobeniusSectionData₃ c w J) : IsFinite Φ.F := by
  have := Φ.frobeniusIsProper
  have := LocallyQuasiFinite.of_injective (F_inj fr Φ)
  exact IsFinite.of_isProper_of_locallyQuasiFinite Φ.F
end DerivedPatching.SpecialFibreFrobenius
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace SpecialFibrePullbackSquares
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
variable (c : Cy)

theorem alg_closed : IsAlgClosed c.κ := by
  refine IsAlgClosed.of_exists_root _ fun p hm hi => ?_
  have hs : Function.Surjective (residue c.𝒪) := residue_surjective
  obtain ⟨q, hq, hdeg, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ hs p)) hm
  have hd : (q.map c.𝒪.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (Subtype.val_injective), hdeg]
    exact fun h => hi.natDegree_pos.ne' (Polynomial.natDegree_eq_of_degree_eq_some h)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (q.map c.𝒪.subtype) hd
  rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hx
  have hint : IsIntegral c.𝒪 x := ⟨q, hqm, hx⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have h0 : q.eval y = 0 := by
    apply Subtype.val_injective
    have : Polynomial.eval₂ c.𝒪.subtype (c.𝒪.subtype y) q = 0 := hx
    rw [Polynomial.eval₂_at_apply] at this
    exact this
  refine ⟨residue c.𝒪 y, ?_⟩
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]

theorem l_zero : (c.L.l : c.κ) = 0 := by
  have h : (c.L.l : c.O₀) ∈ maximalIdeal c.O₀ := c.ov.1
  have h2 : ¬ IsUnit (c.r (c.L.l : c.O₀)) := fun hu => h (isUnit_of_map_unit c.r _ hu)
  have h3 := (residue_eq_zero_iff (c.r (c.L.l : c.O₀))).2 h2
  simpa using h3

theorem isPullback_specialFibre₄ : IsPullback c.ia c.A.fs c.S.f (spm c.sκ) := by
  have h := c.A.sqs.paste_horiz c.sq
  have e : EtaleCohomologyTheory.specMapOfRingHom₂ (residue c.𝒪) ≫ spm c.r = spm c.sκ := by
    simp [EtaleCohomologyTheory.specMapOfRingHom₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [e] at h
  exact h
theorem fs_smooth : SmoothOfRelativeDimension c.D.g c.A.fs := by
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := c.D.g)
  exact MorphismProperty.of_isPullback (P := fun {_ _} f => SmoothOfRelativeDimension c.D.g f) c.A.sqs c.A.sm
theorem f_sep : IsSeparated c.A.f := by
  have := c.A.proj.isProper
  rw [← c.A.jf]; infer_instance
theorem specialFibre_locallyOfFiniteType₂ : LocallyOfFiniteType c.A.f := by
  have := c.A.proj.isProper
  rw [← c.A.jf]; infer_instance
theorem specialFibre_locallyOfFiniteType₃ : LocallyOfFiniteType c.A.fs := by
  have := specialFibre_locallyOfFiniteType₂ c
  exact MorphismProperty.of_isPullback c.A.sqs ‹_›
theorem fs_sep : IsSeparated c.A.fs := by
  have := f_sep c
  exact MorphismProperty.of_isPullback c.A.sqs ‹_›
theorem fs_qc : QuasiCompact c.A.fs := by
  have : QuasiCompact c.A.f := inferInstance
  exact MorphismProperty.of_isPullback c.A.sqs ‹_›
variable {c}
variable {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme₂ c.toCx w j)
abbrev CorrespondenceSpecialFibre : SmallScheme₄ := pullback J.c₂ c.ia
abbrev correspondenceFibreFst : CorrespondenceSpecialFibre J ⟶ J.C := pullback.fst _ _
abbrev d₂ : CorrespondenceSpecialFibre J ⟶ c.A.Xs := pullback.snd _ _
theorem sq₂ : IsPullback (correspondenceFibreFst J) (d₂ J) J.c₂ c.ia := IsPullback.of_hasPullback _ _
theorem sqo : IsPullback (correspondenceFibreFst J) (d₂ J ≫ c.A.fs) (J.c₂ ≫ c.S.f) (spm c.sκ) := (sq₂ J).paste_vert (isPullback_specialFibre₄ c)
def d₁ : CorrespondenceSpecialFibre J ⟶ c.A.Xs := (isPullback_specialFibre₄ c).lift (correspondenceFibreFst J ≫ J.c₁) (d₂ J ≫ c.A.fs) (by
  rw [Category.assoc, J.ov]; exact (sqo J).w)
theorem firstLeg_comp_inclusion : d₁ J ≫ c.ia = correspondenceFibreFst J ≫ J.c₁ := (isPullback_specialFibre₄ c).lift_fst _ _ _
theorem d₁_fs : d₁ J ≫ c.A.fs = d₂ J ≫ c.A.fs := (isPullback_specialFibre₄ c).lift_snd _ _ _
theorem sq₁ : IsPullback (correspondenceFibreFst J) (d₁ J) J.c₁ c.ia :=
  IsPullback.of_bot (by rw [d₁_fs, J.ov]; exact sqo J) (firstLeg_comp_inclusion J).symm (isPullback_specialFibre₄ c)
end SpecialFibrePullbackSquares
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.FibreChartPullback
open GroundPointFibreDim
variable {κ : Type} [Field κ]

theorem tr_pull {X Y : SmallScheme₂} (f : Y ⟶ Sp κ) (i : X ⟶ Y) [IsPreimmersion i] {T : Set Y} {d : ℕ} (h : TrLe f T d) :
    TrLe (i ≫ f) (i ⁻¹' T) d := by
  intro Ω _ _ x hx hp hr
  refine h Ω (x ≫ i) (by rwa [Category.assoc]) inferInstance ?_
  rintro _ ⟨q, rfl⟩
  exact hr ⟨q, rfl⟩

theorem fib_pt {V U : SmallScheme₂} (f : U ⟶ Sp κ) (a : V ⟶ U) (x : RationalPointOver f) {r : ℕ}
    (h : TrLe (pullback.snd a x.1) Set.univ r) {w : V} (hw : a w = x.pt) : TrLe (a ≫ f) {w} r := by
  obtain ⟨g, hg, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := x.1) w (closedPoint κ) hw
  refine (trLe_iff _ _ _).2 ?_
  intro w' hw'
  rw [Set.mem_singleton_iff.1 hw']
  letI := residueFieldAlgebra₂ (a ≫ f) w
  letI := residueFieldAlgebra₂ (pullback.snd a x.1) g
  refine (EtaleDuality.TranscendenceDegreeSpecialization.spec_trdeg (Ω := V.residueField w) (L := (pullback a x.1).residueField g) (a ≫ f) (V.fromSpecResidueField w)
    ((pullback a x.1).fromSpecResidueField g ≫ pullback.fst a x.1) (fromSpecResidueField_comp_eq_spm _ w) ?_ ?_).trans
    ((trLe_iff _ _ _).1 h g trivial)
  · rw [Category.assoc, pullback.condition_assoc, x.2, Category.comp_id]
    exact fromSpecResidueField_comp_eq_spm _ g
  · rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, Scheme.fromSpecResidueField_apply, hg]

theorem irr_sub {S C : SmallScheme₂} (i : S ⟶ C) [IsClosedImmersion i] (hi : IsIrreducible (Set.range i)) :
    IrreducibleSpace S := by
  have hemb := i.isClosedEmbedding
  rw [irreducibleSpace_def]
  have h1 : (Set.univ : Set S).Nonempty := by obtain ⟨_, y, rfl⟩ := hi.1; exact ⟨y, trivial⟩
  refine ⟨h1, fun u v hu hv ⟨a, _, ha⟩ ⟨b, _, hb⟩ => ?_⟩
  obtain ⟨u', hu', rfl⟩ := hemb.isInducing.isOpen_iff.1 hu
  obtain ⟨v', hv', rfl⟩ := hemb.isInducing.isOpen_iff.1 hv
  obtain ⟨_, ⟨y, rfl⟩, h⟩ := hi.2 u' v' hu' hv' ⟨_, ⟨a, rfl⟩, ha⟩ ⟨_, ⟨b, rfl⟩, hb⟩
  exact ⟨y, trivial, h⟩

theorem fib_main [IsAlgClosed κ] {V U : SmallScheme₂} (f : U ⟶ Sp κ) [LocallyOfFiniteType f] (a : V ⟶ U) [LocallyOfFiniteType a]
    (S : Set U) (Z : Set V) (m r : ℕ) (hZ : IsClosed Z) (hS : TrLe f S m) (haZ : a '' Z ⊆ S)
    (exists_place_above₆ : ∀ (x : RationalPointOver f) (G₀ : SmallScheme₂) (e : G₀ ⟶ V) (p₀ : G₀ ⟶ Sp κ), x.pt ∈ a '' Z → IsPullback e p₀ a x.1 →
      TrLe p₀ Set.univ r) : TrLe (a ≫ f) Z (m + r) := by
  rw [trLe_dim]
  intro z hz
  have hTZ : closure {z} ⊆ Z := closure_minimal (Set.singleton_subset_iff.2 hz) hZ
  obtain ⟨x, hxT⟩ := exists_rationalPointOver_mem_of_isLocallyClosed (a ≫ f) (Z := closure {z}) ⟨z, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  let y : RationalPointOver f := ⟨x.1 ≫ a, by rw [Category.assoc, x.2]⟩
  have hy : y.pt = a x.pt := by simp [RationalPointOver.pt, y]
  have hr : TrLe (pullback.snd a y.1) Set.univ r :=
    exists_place_above₆ y _ _ _ ⟨_, hTZ hxT, hy.symm⟩ (IsPullback.of_hasPullback a y.1)
  obtain ⟨Sb, i, hc, hi⟩ := exists_sub (closure {z}) isClosed_closure
  have : IrreducibleSpace Sb := irr_sub i (hi ▸ isIrreducible_singleton.closure)
  obtain ⟨x', hx'⟩ : x.pt ∈ Set.range i := hi ▸ hxT
  obtain ⟨C, -, hCf, hCi, hCc, hd⟩ := exists_isIrreducible_topologicalKrullDim_le_add_of_apply_eq_of_isClosed_singleton
    (i ≫ a ≫ f) f (i ≫ a) (Category.assoc _ _ _) (pt_closed f y) (x := x') (by simp [hx', hy])
  have hg := hCi.isGenericPoint_genericPoint hCc
  have h1 := (trLe_dim (i ≫ a ≫ f) _ r).1 (tr_pull (a ≫ f) i (fib_pt f a y hr (w := i hCi.genericPoint)
    (by simpa [hy] using hCf hg.mem |>.trans hy.symm |>.trans hy))) hCi.genericPoint rfl
  rw [hg.def] at h1
  have h2 : closure (Set.range (i ≫ a)) = closure {a z} := by
    have e : Set.range (i ≫ a) = a '' closure {z} := by
      rw [← hi, ← Set.range_comp]; ext; simp
    rw [e]
    refine (closure_minimal (image_closure_subset_closure_image a.continuous) isClosed_closure).trans_eq ?_ |>.antisymm ?_
    · simp
    · exact closure_mono (Set.singleton_subset_iff.2 ⟨z, subset_closure rfl, rfl⟩)
  have h3 := (trLe_dim f S m).1 hS (a z) (haZ ⟨z, hz, rfl⟩)
  rw [← h2] at h3
  have e : topologicalKrullDim (closure {z} : Set V) = topologicalKrullDim Sb := by rw [dim_range i, hi]
  rw [e]
  refine hd.trans ((add_le_add h1 h3).trans ?_)
  rw [add_comm]
  exact_mod_cast le_rfl
end MiddleDegreeVanishing.HeckeCorrespondence.FibreChartPullback
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.FibreChartPullback
open GroundPointFibreDim
variable {κ : Type} [Field κ]

theorem tr_aff : TrLe (specMapOfRingHom₂ (algebraMap κ (MvPolynomial (Fin 1) κ))) Set.univ 1 := by
  intro Ω _ _ x hx hp _
  obtain ⟨φ, rfl⟩ := Spec.map_surjective x
  have hc : φ.hom.comp (algebraMap κ (MvPolynomial (Fin 1) κ)) = algebraMap κ Ω :=
    congrArg CommRingCat.Hom.hom (show CommRingCat.ofHom (algebraMap κ (MvPolynomial (Fin 1) κ)) ≫ φ =
      CommRingCat.ofHom (algebraMap κ Ω) from Spec.map_injective (by rw [Spec.map_comp]; exact hx))
  let ψ : MvPolynomial (Fin 1) κ →ₐ[κ] Ω := { φ.hom with commutes' := fun r => congrArg (· r) hc }
  exact trdeg_le_of_surjectiveOnStalks 1 ψ ((IsPreimmersion.SpecMap_iff φ).1 hp).2

theorem sum_two (j : Fin 2) (g : Fin 2 → κ) : ∑ i, g i = g j + g (j + 1) := by
  fin_cases j <;> simp [Fin.sum_univ_two, add_comm]

theorem two_cases (j k : Fin 2) : k = j ∨ k = j + 1 := by revert j k; decide

theorem succ_ne : ∀ j : Fin 2, j ≠ j + 1 := by decide

theorem not_all {w : Fin 2 → κ} (hw : w ≠ 0) (h : ∀ v : Fin 2 → κ, ∃ a : κ, v = a • w) : False := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
  obtain ⟨a, ha⟩ := h (Pi.single (j + 1) 1)
  have h1 := congrFun ha j
  have h2 := congrFun ha (j + 1)
  have hne : j ≠ j + 1 := succ_ne j
  have hj' : w j ≠ 0 := hj
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.smul_apply, smul_eq_mul] at h1 h2
  have : a = 0 := by simpa [hj'] using h1.symm
  simp [this] at h2

theorem line_eq {v w : Fin 2 → κ} (j : Fin 2) (τ : κ) (hv0 : v ≠ 0) (hv : v j + τ * v (j + 1) = 0)
    (hw : w j + τ * w (j + 1) = 0) : ∃ c : κ, w = c • v := by
  have hn : v (j + 1) ≠ 0 := fun h => hv0 (by
    funext k
    rcases two_cases j k with rfl | rfl
    · simpa [h] using hv
    · exact h)
  refine ⟨w (j + 1) / v (j + 1), ?_⟩
  funext k
  rcases two_cases j k with rfl | rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    have e1 : w k = -τ * w (k + 1) := by linear_combination hw
    have e2 : v k = -τ * v (k + 1) := by linear_combination hv
    rw [e1, e2]; field_simp
  · simp only [Pi.smul_apply, smul_eq_mul]; field_simp

theorem lift_pt {G₀ : SmallScheme₂} {p₀ : G₀ ⟶ Sp κ} {T : Type} [CommRing T] [Algebra κ T] (u : Sp T ⟶ G₀) [IsOpenImmersion u]
    (hu : u ≫ p₀ = specMapOfRingHom₂ (algebraMap κ T)) (z : RationalPointOver p₀) (hz : z.pt ∈ Set.range u) :
    ∃ σ : T →ₐ[κ] κ, z.1 = specMapOfRingHom₂ σ.toRingHom ≫ u := by
  have hr : Set.range z.1 ⊆ Set.range u := by
    rintro _ ⟨q, rfl⟩
    rwa [Subsingleton.elim q (closedPoint κ)]
  have hl := IsOpenImmersion.lift_fac u z.1 hr
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift u z.1 hr)
  rw [← hφ] at hl
  have h1 : Spec.map φ ≫ specMapOfRingHom₂ (algebraMap κ T) = 𝟙 _ := by rw [← hu, ← Category.assoc, hl, z.2]
  have hc : φ.hom.comp (algebraMap κ T) = RingHom.id κ :=
    congrArg CommRingCat.Hom.hom (show CommRingCat.ofHom (algebraMap κ T) ≫ φ = 𝟙 _ from
      Spec.map_injective (by rw [Spec.map_comp, h1, Spec.map_id]))
  exact ⟨{ φ.hom with commutes' := fun r => congrArg (· r) hc }, hl.symm⟩

theorem ker_row {r : ℕ} (M : Matrix (Fin r) (Fin 2) κ) (i : Fin r) (j : Fin 2) {v : Fin 2 → κ} (h : M.mulVec v = 0) :
    M i j * v j + M i (j + 1) * v (j + 1) = 0 := by
  have := congrFun h i
  rwa [Matrix.mulVec, dotProduct, sum_two j] at this

theorem chart [IsAlgClosed κ] {G₀ : SmallScheme₂} (p₀ : G₀ ⟶ Sp κ) [LocallyOfFiniteType p₀] (ln : RationalPointOver p₀ → Fin 2 → κ)
    (h0 : ∀ z, ln z ≠ 0) (hi : ∀ z z' (a : κ), ln z' = a • ln z → z = z') {T : Type} [CommRing T] [Algebra κ T]
    (u : Sp T ⟶ G₀) [IsOpenImmersion u] {r : ℕ} (N : Matrix (Fin r) (Fin 2) T) (hu : u ≫ p₀ = specMapOfRingHom₂ (algebraMap κ T))
    (hN : ∀ (σ : T →ₐ[κ] κ) (z : RationalPointOver p₀), z.1 = specMapOfRingHom₂ σ.toRingHom ≫ u → ∀ v : Fin 2 → κ,
      (N.map σ).mulVec v = 0 ↔ ∃ a : κ, v = a • ln z) (z₀ : RationalPointOver p₀) (hz : z₀.pt ∈ Set.range u) :
    ∃ W : Set G₀, IsOpen W ∧ z₀.pt ∈ W ∧ TrLe p₀ W 1 := by
  obtain ⟨σ₀, e₀⟩ := lift_pt u hu z₀ hz
  obtain ⟨i, j, hij⟩ : ∃ i j, σ₀ (N i j) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine not_all (h0 z₀) fun v => (hN σ₀ z₀ e₀ v).1 ?_
    funext i
    simp [Matrix.mulVec, dotProduct, hc]
  let s := N i j
  let T' := Localization.Away s
  let t' : T' := IsLocalization.Away.invSelf s * algebraMap T T' (N i (j + 1))
  have ht : t' * algebraMap T T' s = algebraMap T T' (N i (j + 1)) := by
    simp only [t']
    rw [mul_right_comm, mul_comm (IsLocalization.Away.invSelf s), IsLocalization.Away.mul_invSelf, one_mul]
  let ψ : MvPolynomial (Fin 1) κ →ₐ[κ] T' := MvPolynomial.aeval fun _ => t'
  let a : Sp T' ⟶ Sp (MvPolynomial (Fin 1) κ) := specMapOfRingHom₂ ψ.toRingHom
  let f : Sp (MvPolynomial (Fin 1) κ) ⟶ Sp κ := specMapOfRingHom₂ (algebraMap κ (MvPolynomial (Fin 1) κ))
  haveI : IsOpenImmersion (specMapOfRingHom₂ (algebraMap T T')) := IsOpenImmersion.of_isLocalization s
  let v : Sp T' ⟶ G₀ := specMapOfRingHom₂ (algebraMap T T') ≫ u
  have hav : a ≫ f = v ≫ p₀ := by
    simp only [v, a, f, Category.assoc, hu, ← Spec.map_comp]
    congr 1
    ext c
    exact ψ.commutes c |>.trans (IsScalarTower.algebraMap_apply κ T T' c)
  haveI : LocallyOfFiniteType f := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance)
  haveI : LocallyOfFiniteType (a ≫ f) := hav ▸ inferInstance
  haveI : LocallyOfFiniteType a := locallyOfFiniteType_of_comp a f
  have key : ∀ y : RationalPointOver (a ≫ f), ∃ (z : RationalPointOver p₀) (ρ : T' →+* κ), y.1 = specMapOfRingHom₂ ρ ∧ z.1 = y.1 ≫ v ∧
      ln z j + ρ t' * ln z (j + 1) = 0 := by
    intro y
    obtain ⟨φ, hφ⟩ := Spec.map_surjective y.1
    have hy : (y.1 ≫ v) ≫ p₀ = 𝟙 _ := by rw [Category.assoc, ← hav]; exact y.2
    let z : RationalPointOver p₀ := ⟨y.1 ≫ v, hy⟩
    obtain ⟨σ, hσ⟩ := lift_pt u hu z ⟨specMapOfRingHom₂ (algebraMap T T') (y.1 (closedPoint κ)), by simp [z, v, RationalPointOver.pt]⟩
    have h1 : y.1 ≫ specMapOfRingHom₂ (algebraMap T T') = specMapOfRingHom₂ σ.toRingHom := by
      rw [← cancel_mono u, Category.assoc]; exact hσ
    have h2 : ∀ c, φ.hom (algebraMap T T' c) = σ c := fun c =>
      congr($(show CommRingCat.ofHom (algebraMap T T') ≫ φ = CommRingCat.ofHom σ.toRingHom from
        Spec.map_injective (by rw [Spec.map_comp, hφ]; exact h1)) c)
    have h3 := ker_row (N.map σ) i j ((hN σ z hσ _).2 ⟨1, (one_smul _ _).symm⟩)
    have h4 : φ.hom t' * σ s = σ (N i (j + 1)) := by rw [← h2, ← h2, ← map_mul, ht]
    have h5 : σ s ≠ 0 := fun h => by
      have := IsLocalization.Away.algebraMap_isUnit (S := T') s
      have := this.map φ.hom
      rw [h2, h] at this
      exact not_isUnit_zero this
    refine ⟨z, φ.hom, hφ.symm, rfl, mul_left_cancel₀ h5 ?_⟩
    simp only [Matrix.map_apply] at h3
    rw [mul_zero, ← h3, ← h4]
    ring
  have hinj : ∀ y y' : RationalPointOver (a ≫ f), y.1 ≫ a = y'.1 ≫ a → y = y' := by
    intro y y' h
    obtain ⟨z, ρ, e, hz1, hz2⟩ := key y
    obtain ⟨z', ρ', e', hz1', hz2'⟩ := key y'
    have h6 : ρ t' = ρ' t' := by
      have h7 : CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom ρ = CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom ρ' :=
        Spec.map_injective (by rw [Spec.map_comp, Spec.map_comp]; rw [e, e'] at h; exact h)
      have h8 := congr($h7 (MvPolynomial.X 0))
      simpa [ψ] using h8
    obtain ⟨c, hc⟩ := line_eq j (ρ t') (h0 z) hz2 (h6 ▸ hz2')
    have h9 := hi z z' c hc
    subst h9
    exact Subtype.ext ((cancel_mono v).1 (hz1.symm.trans hz1'))
  have hq := qFin κ _ _ f a Set.univ Set.univ 1 isClosed_univ tr_aff (Set.subset_univ _) fun x _ =>
    Set.Subsingleton.finite fun y hy y' hy' => hinj y y' (hy.2.trans hy'.2.symm)
  rw [hav] at hq
  refine ⟨v '' Set.univ, v.isOpenEmbedding.isOpenMap _ isOpen_univ, ?_, (trCalc κ).1 _ _ p₀ v _ _ hq⟩
  have hu₀ : IsUnit (σ₀ s) := isUnit_iff_ne_zero.2 hij
  let ρ₀ : T' →+* κ := IsLocalization.Away.lift (g := σ₀.toRingHom) s hu₀
  have e₁ : specMapOfRingHom₂ ρ₀ ≫ specMapOfRingHom₂ (algebraMap T T') = specMapOfRingHom₂ σ₀.toRingHom := by
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact IsLocalization.Away.lift_eq s hu₀ c
  refine ⟨(specMapOfRingHom₂ ρ₀) (closedPoint κ), trivial, ?_⟩
  change (specMapOfRingHom₂ ρ₀ ≫ v) (closedPoint κ) = z₀.1 (closedPoint κ)
  rw [e₀, ← e₁, Category.assoc]
end MiddleDegreeVanishing.HeckeCorrespondence.FibreChartPullback
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open GroundPointFibreDim FibreChartPullback

theorem fibDim : FibDim := by
  intro κ _ _ V U f _ a _ S Z m r hZ hS haZ exists_place_above₆
  exact fib_main f a S Z m r hZ hS haZ exists_place_above₆

theorem lineDim : LineDim := by
  intro κ _ _ G₀ p₀ _ ln h0 hi hc
  refine (trCalc κ).2.1 G₀ p₀ Set.univ 1 fun z _ => ?_
  obtain ⟨z₀, hz₀⟩ := exists_rationalPointOver_mem_of_isLocallyClosed p₀ (Z := closure {z}) ⟨z, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  obtain ⟨T, _, _, u, _, r, N, hm, hu, hN⟩ := hc z₀
  obtain ⟨W, hW, hzW, hT⟩ := chart p₀ ln h0 hi u N hu hN z₀ hm
  obtain ⟨_, hy, rfl⟩ := mem_closure_iff.1 hz₀ W hW hzW
  exact ⟨W, hy, hT⟩
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
