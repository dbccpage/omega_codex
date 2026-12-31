import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.FunctionFieldTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ProfiniteExtensionGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open AbsoluteGrothendieck AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem exists_extended_tower_action {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [Pf Q] (T : BranchedGaloisCover k Q) (L : Type) [Field L] [Algebra L k] [Algebra.IsAlgebraic L k]
    (B : Finset T.KK) (hB : adjoin k B = fx k T.af ⊤) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (j : Q →* E) (π : E →* (k ≃ₐ[L] k)) (κ : E →* MulAut Q) (Φ : E →* RingAut T.KK),
      Continuous j ∧ Function.Injective j ∧ Continuous π ∧ (∀ e, π e = 1 → ∃ q, j q = e) ∧ (∀ q, π (j q) = 1) ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ (∀ e, T.LiesOverWithActionFixing (π e) (Φ e) (κ e) B) ∧
      (∀ q, Φ (j q) = T.af q) ∧ (∀ z, IsOpen {e | Φ e z = z}) ∧ ∀ (s : k ≃ₐ[L] k) τ c, T.LiesOverWithActionFixing s τ c B → ∃ e, π e = s ∧ κ e = c ∧ Φ e = τ := by
  have : IsAlgClosure L k := ⟨inferInstance, inferInstance⟩
  let _ : Algebra L T.KK := ((algebraMap k T.KK).comp (algebraMap L k)).toAlgebra
  have : IsScalarTower L k T.KK := .of_algebraMap_eq fun _ => rfl
  let F := adjoin L (B : Set T.KK)
  have aM : ∀ z ∈ fx k T.af ⊤, z ∈ algebraicClosure F T.KK := fun z hz => by
    rw [← hB] at hz
    induction hz using adjoin_induction with
    | mem x h => exact (algebraicClosure F T.KK).algebraMap_mem ⟨x, subset_adjoin _ _ h⟩
    | algebraMap x => exact mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := L) x).algebraMap.tower_top F)
    | add _ _ _ _ a b => exact add_mem a b
    | inv _ _ a => exact inv_mem a
    | mul _ _ _ _ a b => exact mul_mem a b
  have : Algebra.IsAlgebraic F T.KK := by
    have := tower_isGalois_fixedField_top T
    exact isAlgebraic_of_mem_algebraicClosure (fx k T.af ⊤) fun z => aM z z.2
  obtain ⟨E, _, _, _, _, _, _, Φ, hi, ho, hΦ⟩ := exists_profinite_galoisGroup_ringAut F T.KK
  have hm : ∀ τ : RingAut T.KK, (∃ e, Φ e = τ) ↔ (∀ c : L, τ (algebraMap L _ c) = algebraMap L _ c) ∧ ∀ z ∈ B, τ z = z := fun τ => by
    rw [hΦ]
    refine ⟨fun h => ⟨fun c => h (algebraMap _ F c), fun z hz => h ⟨z, subset_adjoin _ _ hz⟩⟩, fun h ⟨c, hc⟩ => ?_⟩
    show τ c = c
    induction hc using adjoin_induction with
    | mem x k => exact h.2 x k
    | algebraMap x => exact h.1 x
    | add _ _ _ _ a b => rw [map_add, a, b]
    | inv _ _ a => rw [map_inv₀, a]
    | mul _ _ _ _ a b => rw [map_mul, a, b]
  have h1 := fun e => (hm (Φ e)).1 ⟨e, rfl⟩
  have ai := (algebraMap k T.KK).injective
  have : ∀ e, ∃ s : (k ≃ₐ[L] k), ∀ c, Φ e (algebraMap k _ c) = algebraMap k _ (s c) := fun e =>
    ⟨((AlgEquiv.ofRingEquiv (R := L) (f := Φ e) (h1 e).1).restrictNormal k), fun c =>
      (AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (R := L) (f := Φ e) (h1 e).1) k c).symm⟩
  choose π0 hπ using this
  let π : E →* (k ≃ₐ[L] k) := MonoidHom.mk' π0 fun a b => AlgEquiv.ext fun c => ai (by rw [AlgEquiv.mul_apply, ← hπ, ← hπ, ← hπ, map_mul, RingAut.mul_apply])
  have kM : ∀ e, ∀ z ∈ fx k T.af ⊤, Φ e z ∈ fx k T.af ⊤ := fun e z hz => by
    rw [← hB] at hz ⊢
    induction hz using adjoin_induction with
    | mem x h => rw [(h1 e).2 x h]; exact subset_adjoin _ _ h
    | algebraMap x => rw [hπ]; exact IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | inv _ _ a => rw [map_inv₀]; exact inv_mem a
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
  choose κ0 hκ using fun e => exists_mulAut_of_preserves_fixedField T.inj T.lin.2 (Φ e) fun z => by
    rw [← tower_mem_fixedField_top_iff, ← tower_mem_fixedField_top_iff]
    exact ⟨fun h => by simpa [← RingAut.mul_apply, ← map_mul] using kM e⁻¹ _ h, kM e z⟩
  have hκ' : ∀ e d, T.af (κ0 e d) = Φ e * T.af d * (Φ e)⁻¹ := fun e d => by
    rw [eq_mul_inv_iff_mul_eq]; exact RingEquiv.ext fun z => (hκ e d z).symm
  let κ : E →* MulAut Q := MonoidHom.mk' κ0 fun a b => MulEquiv.ext fun d => T.inj (by
    rw [MulAut.mul_apply, hκ', hκ', hκ', map_mul]; group)
  choose j0 hj using fun q => (hm (T.af q)).2 ⟨fun c => T.lin.1 q _, fun z hz => (tower_mem_fixedField_top_iff T z).1 (hB ▸ subset_adjoin _ _ hz) q⟩
  let j : Q →* E := MonoidHom.mk' j0 fun a b => hi (by rw [map_mul, hj, hj, hj, map_mul])
  have πj : ∀ q, π (j q) = 1 := fun q => AlgEquiv.ext fun c => ai ((hπ _ c).symm.trans (by rw [show Φ (j q) = _ from hj q]; exact T.lin.1 q c))
  refine ⟨E, _, _, {}, j, π, κ, Φ, continuous_of_isLocallyConstant_action hi ho j0 fun z => by simpa only [hj] using isLocallyConstant_orbit_map₂ T.lin.2 z, fun a b h => T.inj (by rw [← hj, ← hj]; exact congrArg Φ h),
    CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun e c => Filter.mem_of_superset (((isLocallyConstant_orbit_map₂ ho (algebraMap k _ c)).isOpen_fiber _).mem_nhds (show _ = Φ e _ from rfl)) fun y hy => ai ((hπ y c).symm.trans (hy.trans (hπ e c))),
    fun e he => ?_, πj, fun e q => hi (by
      rw [map_mul, map_mul, map_inv]
      show Φ (j0 (κ0 e q)) = Φ e * Φ (j0 q) * _
      rw [hj, hj, hκ']), fun e => ⟨hπ e, hκ e, (h1 e).2⟩, hj, ho, fun s τ c ov => ?_⟩
  · obtain ⟨d, -, hd⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ (Φ e) fun z hz => by
      rw [← tower_mem_fixedField_iff, ← hB] at hz
      induction hz using adjoin_induction with
      | mem x k => exact (h1 e).2 x k
      | algebraMap x => rw [hπ, show π0 e = 1 from he]; rfl
      | add _ _ _ _ a b => rw [map_add, a, b]
      | inv _ _ a => rw [map_inv₀, a]
      | mul _ _ _ _ a b => rw [map_mul, a, b]
    exact ⟨d, hi ((hj d).trans hd)⟩
  · obtain ⟨e, rfl⟩ := (hm τ).2 ⟨fun a => (ov.1 _).trans (congrArg _ (s.commutes a)), ov.2.2⟩
    refine ⟨e, AlgEquiv.ext fun a => ai ((hπ e a).symm.trans (ov.1 a)), MulEquiv.ext fun d => T.inj (RingEquiv.ext fun z => ?_), rfl⟩
    obtain ⟨z, rfl⟩ := (Φ e).surjective z
    exact (hκ e d z).symm.trans (ov.2.1 d z)
section
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {t : Ω} (ht : Transcendental K t) [Algebra.IsAlgebraic K⟮t⟯ Ω]
include ht
theorem b0_res (I : Algebra K (algebraicClosure K Ω)) (hI : I = IntermediateField.algebra' _) : ∃ r : (Ω ≃ₐ[K⟮t⟯] Ω) →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω),
    Continuous r ∧ Function.Surjective r ∧ ∀ γ z, (r γ z).1 = γ z.1 := by
  subst hI
  exact ⟨restrictToConstants _, continuous_restrictToConstants₂ _, restrictToConstants_surjective₂ _ (algebraicClosure_adjoin_transcendental_eq_bot ht), fun _ _ => rfl⟩
omit [CharZero K] [IsAlgClosed Ω] in
theorem b0_emb (C : Type) [Field C] [Algebra K C] [IsAlgClosed C] {x : C} (hx : Transcendental K x) : Nonempty (Ω →+* C) := by
  let ψ : K⟮t⟯ →ₐ[K] C := K⟮x⟯.val.comp ((RatFunc.algEquivOfTranscendental t ht).symm.trans (RatFunc.algEquivOfTranscendental x hx)).toAlgHom
  let _ := ψ.toRingHom.toAlgebra
  exact ⟨(IsAlgClosed.lift (R := K⟮t⟯) (M := C) (S := Ω)).toRingHom⟩
end
theorem b0_tr (p : ℕ) [Fact p.Prime] : ∃ x : PadicAlgCl p, Transcendental ℚ x := by
  have : Uncountable (PadicAlgCl p) := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
  by_contra! h
  exact Set.not_countable_univ ((Algebraic.countable ℚ (PadicAlgCl p)).mono fun x _ => not_not.1 (h x))
theorem exists_restricted_action_of_image_stable {L K KK H : Type} [Field L] [Field K] [Algebra L K] [Algebra.IsAlgebraic L K] [Field KK] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ε : K →+* KK) (Φ : H →* RingAut KK)
    (ho : ∀ z, IsOpen {e | Φ e z = z}) (a : ∀ x z, ∃ y, ε y = Φ x (ε z)) (b : ∀ x c, Φ x (ε (algebraMap L K c)) = ε (algebraMap L K c)) :
    ∃ f : H →* (K ≃ₐ[L] K), Continuous f ∧ ∀ x z, ε (f x z) = Φ x (ε z) := by
  choose g hg using fun x => exists_ringAut_restrict_of_mapsTo_range ε (Φ x) (a x) fun z => by simpa using a x⁻¹ z
  let f : H →* (K ≃ₐ[L] K) := MonoidHom.mk' (fun x => AlgEquiv.ofRingEquiv (f := g x) fun c => ε.injective ((hg x _).trans (b x c))) fun x y => AlgEquiv.ext fun z => ε.injective (by
    show ε (g _ _) = ε (g _ (g _ _))
    rw [hg, hg, hg, map_mul, RingAut.mul_apply])
  exact ⟨f, CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun e c => Filter.mem_of_superset (((isLocallyConstant_orbit_map₂ ho (ε c)).isOpen_fiber _).mem_nhds (show _ = Φ e _ from rfl)) fun y hy =>
    ε.injective ((hg y c).trans (hy.trans (hg e c).symm)), hg⟩
theorem b0_val {F : Type} [Field F] (W : ValuationSubring F) {y : F} : W.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ W :=
  W.mem_nonunits_iff.symm.trans W.mem_nonunits_iff_or
end ProPGrothendieck.FourPuncturedLine.G
