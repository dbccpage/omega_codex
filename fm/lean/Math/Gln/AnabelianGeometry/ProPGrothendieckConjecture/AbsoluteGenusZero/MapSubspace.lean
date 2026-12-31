import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CompleteCurveSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Genus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField
def continuousAdditiveMapSubmodule (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (S : Set G) : Submodule ℂ_[p] (G → ℂ_[p]) where
  carrier := PadicComplexHoms p S
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun x y => by simp only [Pi.add_apply, ha.2.1, hb.2.1]; ring,
    fun x hx => by simp [ha.2.2 x hx, hb.2.2 x hx]⟩
  zero_mem' := ⟨continuous_const, by simp, by simp⟩
  smul_mem' := fun c a ha => ⟨ha.1.const_smul c, fun x y => by simp only [Pi.smul_apply, ha.2.1, smul_add],
    fun x hx => by simp [ha.2.2 x hx]⟩

theorem nonempty_linearEquiv_continuousAdditiveMapSubmodule (p : ℕ) [Fact p.Prime] {G I : Type} [Group G] [TopologicalSpace G] (S : Set G) (x : I → G)
    (h : Set.BijOn (· ∘ x) (PadicComplexHoms p S) Set.univ) : Nonempty (continuousAdditiveMapSubmodule p S ≃ₗ[ℂ_[p]] (I → ℂ_[p])) := by
  refine ⟨LinearEquiv.ofBijective ((LinearMap.funLeft ℂ_[p] ℂ_[p] x).domRestrict _) ⟨fun a b e => Subtype.ext (h.2.1 a.2 b.2 e), fun c => ?_⟩⟩
  obtain ⟨l, hl, e⟩ := h.2.2 (Set.mem_univ c)
  exact ⟨⟨l, hl⟩, e⟩

theorem bijOn_comp_padicComplexHoms (p : ℕ) [Fact p.Prime] {G G' I : Type} [Finite I] [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    (S : Set G) (S' : Set G') (x : I → G) (x' : I → G') (h : Set.BijOn (· ∘ x) (PadicComplexHoms p S) Set.univ)
    (h' : Set.BijOn (· ∘ x') (PadicComplexHoms p S') Set.univ) (r : G' →* G) (hc : Continuous r) (hs : Function.Surjective r)
    (hS : ∀ u ∈ S', r u ∈ S) : Set.BijOn (· ∘ r) (PadicComplexHoms p S) (PadicComplexHoms p S') := by
  have hm : Set.MapsTo (· ∘ r) (PadicComplexHoms p S) (PadicComplexHoms p S') := fun l hl =>
    ⟨hl.1.comp hc, fun a b => by simp only [Function.comp, map_mul, hl.2.1], fun u hu => hl.2.2 _ (hS u hu)⟩
  have hi : Function.Injective (fun l : G → ℂ_[p] => l ∘ r) := hs.injective_comp_right
  refine ⟨hm, hi.injOn, fun l hl => ?_⟩
  obtain ⟨e⟩ := nonempty_linearEquiv_continuousAdditiveMapSubmodule p S x h
  obtain ⟨e'⟩ := nonempty_linearEquiv_continuousAdditiveMapSubmodule p S' x' h'
  let R : continuousAdditiveMapSubmodule p S →ₗ[ℂ_[p]] continuousAdditiveMapSubmodule p S' := (LinearMap.funLeft ℂ_[p] ℂ_[p] r).restrict fun l hl => hm hl
  have := e.symm.finiteDimensional
  have := e'.symm.finiteDimensional
  have hR : Function.Injective R := fun a b e => Subtype.ext (hi (congrArg Subtype.val e))
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (e.trans e'.symm).finrank_eq).1 hR ⟨l, hl⟩
  exact ⟨a.1, a.2, congrArg Subtype.val ha⟩

theorem algEquiv_mem_geometricGroup_of_isAlgClosed {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] (C : IntermediateField k K) (s : K ≃ₐ[C] K) : s ∈ Ge C := by
  rintro ⟨x, hx⟩
  obtain ⟨c, rfl⟩ := (IsAlgebraic.isIntegral hx).mem_range_algebraMap_of_minpoly_splits (K := k) (IsAlgClosed.splits _)
  exact s.commutes (algebraMap k C c)

section
variable {k k' K F : Type} [Field k] [IsAlgClosed k] [Field k'] [Field K] [Algebra k K] [Field F] [Algebra k' F] (ι : k →+* k') (J : K →+* F)
theorem exists_cx_lift_of_transcendental (hJ : ∀ c, J (algebraMap k K c) = algebraMap k' F (ι c)) (E : IntermediateField k' F) (hE : E = adjoin k' (Set.range J))
    (x : K) (ha : Algebra.IsAlgebraic k⟮x⟯ K) (ht : Transcendental k' (J x)) : ∃ J' : K →+* E, Cx ι J' ∧ ∀ z, (J' z).1 = J z := by
  subst hE
  let J' : K →+* adjoin k' (Set.range J) := J.codRestrict _ fun z => subset_adjoin _ _ ⟨z, rfl⟩
  refine ⟨J', constantExtensionLinearDisjoint_holds₂ k k' ι K _ J' x (fun c => Subtype.ext (hJ c)) ?_ ha fun h => ht ?_, fun _ => rfl⟩
  · apply lift_injective
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  · exact IntermediateField.isAlgebraic_iff.1 h

theorem map_mem_maxProPUnramifiedKernel [IsAlgClosed k'] (p : ℕ) [Fact p.Prime] (hJ : ∀ c, J (algebraMap k K c) = algebraMap k' F (ι c))
    (C : IntermediateField k K) (C' : IntermediateField k' F) (r : Ge C' →* Ge C) (hc : Continuous r) (hs : Function.Surjective r)
    (hr : ∀ u z, J ((r u).1 z) = u.1 (J z)) : ∀ u ∈ MaxProPUnramifiedKernel C' ∅ p, r u ∈ MaxProPUnramifiedKernel C ∅ p := by
  intro u hu
  rw [MaxProPUnramifiedKernel, Subgroup.mem_sInf] at hu ⊢
  rintro U ⟨h1, h2, ⟨e, h3⟩, h4⟩
  refine hu (U.comap r) ⟨h1.comap r, h2.preimage hc, ⟨e, by rw [Subgroup.index_comap_of_surjective _ hs, h3]⟩, fun V hV _ s hs => ?_⟩
  have key : ∀ z, J z ∈ V → (r s).1 z - z = 0 ∨ J ((r s).1 z - z)⁻¹ ∉ V := fun z hz => by
    have := hs _ hz
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← hr, ← map_sub, map_eq_zero, ← map_inv₀] at this
    exact this
  by_cases h : V.comap J = ⊤
  · have ht : ∀ z, J z ∈ V := fun z => (h ▸ ValuationSubring.mem_top z : z ∈ V.comap J)
    have : r s = 1 := Subtype.ext (AlgEquiv.ext fun z => sub_eq_zero.1 ((key z (ht z)).resolve_right fun h => h (ht _)))
    simp [this]
  · refine h4 (V.comap J) ⟨h, fun x hx => ?_⟩ (by simp) _ fun z hz => ?_
    · obtain ⟨c, rfl⟩ := (IsAlgebraic.isIntegral hx).mem_range_algebraMap_of_minpoly_splits (K := k) (IsAlgClosed.splits _)
      change J _ ∈ V
      rw [hJ]
      exact hV.2 _ (isAlgebraic_algebraMap _)
    · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
      exact key z hz
end
theorem exists_continuous_restriction_hom {M K M' F : Type} [Field M] [Field K] [Algebra M K] [IsAlgClosed K] [Algebra.IsAlgebraic M K] [Field M'] [Field F] [Algebra M' F]
    [Algebra.IsAlgebraic M' F] (j : M →+* M') (J : K →+* F) (h : ∀ c, J (algebraMap M K c) = algebraMap M' F (j c)) :
    ∃ r : (F ≃ₐ[M'] F) →* (K ≃ₐ[M] K), Continuous r ∧ ∀ u z, J (r u z) = u (J z) := by
  let _ := j.toAlgebra
  let _ := J.toAlgebra
  let _ := (J.comp (algebraMap M K)).toAlgebra
  have : IsScalarTower M K F := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower M M' F := .of_algebraMap_eq h
  have : IsAlgClosure M K := ⟨inferInstance, inferInstance⟩
  let r : (F ≃ₐ[M'] F) →* (K ≃ₐ[M] K) := (AlgEquiv.restrictNormalHom K).comp (AlgEquiv.restrictScalarsHom M)
  have hr : ∀ u z, J (r u z) = u (J z) := fun u z => (u.restrictScalars M).restrictNormal_commutes K z
  refine ⟨r, continuous_of_continuousAt_one r fun s hs => ?_, hr⟩
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, hE, hs⟩ := hs
  let b := Module.finBasis M E
  have h1 : ∀ᶠ u in nhds (1 : F ≃ₐ[M'] F), ∀ i, u (J (b i)) = J (b i) := Filter.eventually_all.2 fun i =>
    (stabilizer_isOpen_of_isIntegral (K := M') (J (b i))).mem_nhds (Subgroup.one_mem _)
  refine h1.mono fun u hu => hs ?_
  have : (r u).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := b.ext fun i => J.injective ((hr _ _).trans (hu i))
  exact fun z => LinearMap.congr_fun this z

theorem isAlgebraic_adjoin_of_trdeg_eq_one {k K : Type} [Field k] [Field K] [Algebra k K] (h : Algebra.trdeg k K = 1) (x : K) (hx : Transcendental k x) :
    Algebra.IsAlgebraic k⟮x⟯ K := by
  have h1 : AlgebraicIndependent k fun _ : Unit => x := algebraicIndependent_unique_type_iff.2 hx
  have := (h1.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [h])).isAlgebraic_field
  rwa [Set.range_const] at this

theorem exists_algEquiv_extending {k k' K F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k'] [Field K] [Algebra k K] [Field F]
    [Algebra k' F] [IsAlgClosed F] (ι : k →+* k') (J : K →+* F) (hJ : ∀ c, J (algebraMap k K c) = algebraMap k' F (ι c))
    (C : IntermediateField k K) (C' : IntermediateField k' F) [Algebra.IsAlgebraic C' F] (hC : C' = adjoin k' (J '' C))
    (x : K) (ha : Algebra.IsAlgebraic k⟮x⟯ K) (ht : Transcendental k' (J x)) (s : K ≃ₐ[C] K) : ∃ u : F ≃ₐ[C'] F, ∀ z, J (s z) = u (J z) := by
  obtain ⟨J', c, e⟩ := exists_cx_lift_of_transcendental ι J hJ _ rfl x ha ht
  obtain ⟨t, ⟨h1, h2⟩, -⟩ := constantExtension_map k k' ι K _ J' c ι K _ J' c rfl s (.refl _) (.refl _) (fun a => s.commutes (algebraMap k C a)) fun _ => rfl
  have hle : C' ≤ adjoin k' (Set.range J) := hC ▸ adjoin.mono _ _ _ (Set.image_subset_range _ _)
  have : Algebra.IsAlgebraic (adjoin k' (Set.range J)) F :=
    ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic (R := C') z).tower_top_of_subalgebra_le (A := C'.toSubalgebra) (B := (adjoin k' (Set.range J)).toSubalgebra) hle⟩
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := k') (L := adjoin k' (Set.range J)) (M := F) (E := F)
    ((adjoin k' (Set.range J)).val.comp ⟨t, h2⟩)
  have h3 : ∀ z, f (J z) = J (s z) := fun z => by
    have := AlgHom.congr_fun hf (J' z)
    change f (J' z).1 = (t (J' z)).1 at this
    rwa [h1, e, e] at this
  have h4 : ∀ z ∈ adjoin k' (J '' C), f z = z := fun z hz => by
    induction hz using adjoin_induction with
    | mem y hy => obtain ⟨w, hw, rfl⟩ := hy; rw [h3]; exact congrArg J (s.commutes ⟨w, hw⟩)
    | algebraMap a => exact f.commutes a
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | inv x _ hx => simp only [map_inv₀, hx]
    | mul x y _ _ hx hy => simp only [map_mul, hx, hy]
  let f' : F →ₐ[C'] F := ⟨f, fun z => h4 z.1 (hC ▸ z.2)⟩
  exact ⟨.ofBijective f' (Algebra.IsAlgebraic.algHom_bijective f'), fun z => (h3 z).symm⟩

theorem homsConstantFieldExtension_of (rb : CompleteCurveMapsFreeValues) : HomsConstantFieldExtension := by
  intro p _ k K F _ _ _ _ _ _ _ _ ι J C C' hJ hC hC' e
  have : CharZero k := ι.charZero
  have := hC.2.2.2.1
  have := hC'.2.2.2.1
  obtain ⟨x, ht⟩ : ∃ x : C, Transcendental (PadicAlgCl p) (J x) := by
    by_contra hn
    have : Algebra.IsAlgebraic (PadicAlgCl p) C' := e ▸ isAlgebraic_adjoin (by
      rintro _ ⟨w, hw, rfl⟩
      exact (not_not.1 fun h => hn ⟨⟨w, hw⟩, h⟩ : IsAlgebraic _ _).isIntegral)
    exact zero_ne_one (trdeg_eq_zero.symm.trans hC'.2.1)
  have hx : Transcendental k x.1 := fun h => ht (h.ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm))
  have hK : Algebra.trdeg k K = 1 := by rw [← trdeg_add_eq k C, hC.2.1, trdeg_eq_zero, add_zero]
  obtain ⟨j, c, ej⟩ := exists_cx_lift_of_transcendental ι (J.comp (algebraMap C K)) hJ C' (by rw [e, Set.image_eq_range]; rfl) x
    (isAlgebraic_adjoin_of_trdeg_eq_one hC.2.1 x fun h => hx (IntermediateField.isAlgebraic_iff.1 h)) ht
  obtain ⟨r0, hc, hr⟩ := exists_continuous_restriction_hom j J fun a => (ej a).symm
  let r : Ge C' →* Ge C := (r0.comp (Ge C').subtype).codRestrict _ fun u => algEquiv_mem_geometricGroup_of_isAlgClosed C _
  have h1 : Continuous r := (hc.comp continuous_subtype_val).subtype_mk _
  have h2 : Function.Surjective r := fun s => by
    obtain ⟨u, hu⟩ := exists_algEquiv_extending ι J hJ C C' e x.1 (isAlgebraic_adjoin_of_trdeg_eq_one hK _ hx) ht s.1
    exact ⟨⟨u, algEquiv_mem_geometricGroup_of_isAlgClosed C' u⟩, Subtype.ext (AlgEquiv.ext fun z => J.injective ((hr u z).trans (hu z).symm))⟩
  have h3 : ∀ u z, J ((r u).1 z) = u.1 (J z) := fun u z => hr u.1 z
  obtain ⟨g, y, hg, -, hy⟩ := rb p k K C ⟨ι⟩ hC
  obtain ⟨g', y', hg', -, hy'⟩ := rb p _ F C' ⟨.id _⟩ hC'
  obtain rfl : g' = g := genus_unique₂ (constantExtension_genus k _ ι C C' j c g hg) hg'
  exact ⟨r, h1, h2, h3, bijOn_comp_padicComplexHoms p _ _ y y' hy hy' r h1 h2 (map_mem_maxProPUnramifiedKernel ι J p hJ C C' r h1 h2 h3)⟩
end ProPGrothendieck.AbsoluteGenusZero
