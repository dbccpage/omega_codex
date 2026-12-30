import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.Part01

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Classical
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : BranchedGaloisCover k Q)
theorem exists_group_extension_of_model {K : Type} [Field K] [Algebra K k] (A : IntermediateField K k) [al : Algebra.IsAlgebraic A k] (B : Finset T.KK) (hB : adjoin k B = fx k T.af ⊤) (hl : ∀ s : k ≃ₐ[A] k, ∃ τ κ, T.LiesOverWithActionFixing s τ κ B) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (j : Q →* E) (κ : E →* MulAut Q) (π : E →* (k ≃ₐ[A] k)),
      Continuous j ∧ Function.Injective j ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ Continuous π ∧ π.ker = j.range ∧ Function.Surjective π ∧ ∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) B := by
  have : IsAlgClosure A k := ⟨inferInstance, al⟩
  let F := adjoin A (B : Set T.KK)
  have aM : ∀ z ∈ fx k T.af ⊤, z ∈ algebraicClosure F T.KK := fun z hz => by
    rw [← hB] at hz
    induction hz using adjoin_induction with
    | mem x h => exact (algebraicClosure F T.KK).algebraMap_mem ⟨x, subset_adjoin _ _ h⟩
    | algebraMap x => exact mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := A) x).algebraMap.tower_top F)
    | add _ _ _ _ a b => exact add_mem a b
    | inv _ _ a => exact inv_mem a
    | mul _ _ _ _ a b => exact mul_mem a b
  have : Algebra.IsAlgebraic F T.KK := by
    have := tower_isGalois_fixedField_top T
    exact isAlgebraic_of_mem_algebraicClosure (fx k T.af ⊤) fun z => aM z z.2
  obtain ⟨E, _, _, _, _, _, _, Φ, hi, ho, hΦ⟩ := exists_profinite_galoisGroup_ringAut F T.KK
  have hm : ∀ τ : RingAut T.KK, (∃ e, Φ e = τ) ↔ (∀ c : A, τ (algebraMap k _ c) = algebraMap k _ c) ∧ ∀ z ∈ B, τ z = z := fun τ => by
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
  have : ∀ e, ∃ s : (k ≃ₐ[A] k), ∀ c, Φ e (algebraMap k _ c) = algebraMap k _ (s c) := fun e =>
    ⟨(AlgEquiv.ofRingEquiv (R := A) (f := Φ e) (h1 e).1).restrictNormal k, fun c =>
      (AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (R := A) (f := Φ e) (h1 e).1) k c).symm⟩
  choose π0 hπ using this
  let π : E →* (k ≃ₐ[A] k) := MonoidHom.mk' π0 fun a b => AlgEquiv.ext fun c => ai (by rw [AlgEquiv.mul_apply, ← hπ, ← hπ, ← hπ, map_mul, RingAut.mul_apply])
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
  refine ⟨E, _, _, ‹_›, ‹_›, ‹_›, j, κ, π, continuous_of_isLocallyConstant_action hi ho j0 fun z => by simpa only [hj] using isLocallyConstant_orbit_map₂ T.lin.2 z, fun a b h => T.inj (by rw [← hj, ← hj]; exact congrArg Φ h), fun e q => hi (by
      rw [map_mul, map_mul, map_inv]
      show Φ (j0 (κ0 e q)) = Φ e * Φ (j0 q) * _
      rw [hj, hj, hκ']), continuous_of_continuousAt_one π fun U h => ?_, le_antisymm (fun e he => ?_) ?_, fun s => ?_, fun e => ⟨_, hπ e, hκ e, (h1 e).2⟩⟩
  · rw [map_one, mem_nhds_one_galois_iff_exists_finset] at h
    obtain ⟨S, h⟩ := h
    exact Filter.mem_map.2 <| Filter.mem_of_superset ((Filter.eventually_all_finset S).2 fun z _ => (ho (algebraMap _ _ z)).mem_nhds (by simp))
      fun e o => h _ fun z l => ai ((hπ e z).symm.trans (o z l))
  · obtain ⟨d, -, hd⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ (Φ e) fun z hz => by
      rw [← tower_mem_fixedField_iff, ← hB] at hz
      induction hz using adjoin_induction with
      | mem x k => exact (h1 e).2 x k
      | algebraMap x => rw [hπ, show π0 e = 1 from he]; rfl
      | add _ _ _ _ a b => rw [map_add, a, b]
      | inv _ _ a => rw [map_inv₀, a]
      | mul _ _ _ _ a b => rw [map_mul, a, b]
    exact ⟨d, hi ((hj d).trans hd)⟩
  · rintro _ ⟨q, rfl⟩
    exact πj q
  · obtain ⟨τ, -, h2, -, h3⟩ := hl s
    obtain ⟨e, rfl⟩ := (hm τ).2 ⟨fun c => (h2 c).trans (congrArg _ (s.commutes c)), h3⟩
    exact ⟨e, AlgEquiv.ext fun c => ai ((hπ e c).symm.trans (h2 c))⟩
variable {T} {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] [T2Space R] {T' : BranchedGaloisCover k R} {q : Q →* R} {i : T'.KK →ₐ[k] T.KK}
  (he : ∀ d z, i (T'.af (q d) z) = T.af d (i z))
include he
omit [IsTopologicalGroup Q] in
theorem surjective_of_map_fixedField_eq (c : Continuous q) (mp : (fx k T'.af ⊤).map i = fx k T.af ⊤) : Function.Surjective q := fun d => by
  obtain ⟨_, ⟨v, rfl⟩, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T'.lin.2 q.range (isCompact_range c).isClosed (T'.af d) fun z hz => by
    obtain ⟨w, m, e⟩ := mp.ge ((tower_mem_fixedField_top_iff T (i z)).2 fun v => by rw [← he, hz _ ⟨v, rfl⟩])
    obtain rfl : w = z := i.injective e
    exact (tower_mem_fixedField_top_iff T' w).1 m d
  exact ⟨v, T'.inj e⟩
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space R] in
theorem fn_cmp (hq : ∀ z, z ∈ i.range ↔ ∀ d ∈ q.ker, T.af d z = z) {σ σ' τ τ' κ κ' B B'} (h : T.LiesOverWithActionFixing σ τ κ B) (h' : T'.LiesOverWithActionFixing σ' τ' κ' B') (hk : ∀ v, κ v ∈ q.ker ↔ v ∈ q.ker)
    (e : ∀ z ∈ fx k T'.af ⊤, i (τ' z) = τ (i z)) : ∃ d, (∀ z, τ (i z) = i (T'.af d (τ' z))) ∧ ∀ y, q (κ y) = d * κ' (q y) * d⁻¹ := by
  obtain ⟨ψ, hψ⟩ := exists_ringAut_restrict_of_mem_range_iff (i : T'.KK →+* T.KK) τ fun y => by
    show τ y ∈ i.range ↔ y ∈ i.range
    rw [hq, hq]
    refine ⟨fun H v hv => τ.injective ?_, fun H v hv => ?_⟩
    · rw [h.2.1]; exact H _ ((hk v).2 hv)
    · obtain ⟨v, rfl⟩ := κ.surjective v
      rw [← h.2.1, H v ((hk v).1 hv)]
  replace hψ : ∀ z, i (ψ z) = τ (i z) := hψ
  obtain ⟨d, -, hd⟩ := exists_mem_closed_subgroup_eq_of_fixes T'.lin.2 ⊤ isClosed_univ (τ'⁻¹ * ψ) fun z hz =>
    τ'.symm_apply_eq.2 (i.injective ((hψ z).trans (e z ((tower_mem_fixedField_iff T' ⊤ z).2 hz)).symm))
  have s : ∀ z, τ (i z) = i (T'.af (κ' d) (τ' z)) := fun z => by rw [← hψ, ← h'.2.1, hd]; exact congrArg i (τ'.apply_symm_apply _).symm
  refine ⟨κ' d, s, fun y => eq_mul_inv_of_mul_eq (T'.inj (RingEquiv.ext fun z => i.injective ?_))⟩
  obtain ⟨z, rfl⟩ := τ'.surjective z
  show i _ = i _
  rw [branchedGaloisCover_action_mul, branchedGaloisCover_action_mul, he, ← s, ← h.2.1, ← he, s, h'.2.1]
end ProPGrothendieck.MarkedSurfaceGroups
