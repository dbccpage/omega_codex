import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Homomorphisms.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.SmallLifts

noncomputable section
namespace ProPGrothendieck
open IntermediateField

theorem exists_ringHom_extension_of_isAlgebraic {N A Ω : Type} [Field N] [Field A] [Field Ω] [IsAlgClosed Ω] (a : N →+* A) (b : N →+* Ω)
    (ha : Algebra.IsAlgebraic a.fieldRange A) : ∃ θ : A →+* Ω, ∀ z, θ (a z) = b z := by
  letI : Algebra a.fieldRange Ω := (b.comp a.rangeRestrictFieldEquiv.symm.toRingHom).toAlgebra
  let θ : A →ₐ[a.fieldRange] Ω := IsAlgClosed.lift
  refine ⟨θ, fun z => (θ.commutes (a.rangeRestrictFieldEquiv z)).trans ?_⟩
  exact congrArg b (a.rangeRestrictFieldEquiv.symm_apply_apply z)

theorem exists_mor_extending_equivariant_map {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Nontrivial Q]
    {ι : k →+* k'} {T' : BranchedGaloisCover k Q} {U T : BranchedGaloisCover k' Q} {J : T'.KK →+* U.KK} (hE : T'.Ext ι U J) (w : T'.KK →+* T.KK)
    (h1 : ∀ c, w (algebraMap k _ c) = algebraMap k' _ (ι c)) (h2 : ∀ d z, w (T'.af d z) = T.af d (w z)) :
    ∃ θ, U.Mor T θ ∧ ∀ z, θ (J z) = w z := by
  obtain ⟨n, hn⟩ := T'.curveCondition
  obtain ⟨x, -, -, ha⟩ := (finiteOrbitsTranscendenceOne_holds k Q T'.KK T'.af T'.lin).2.2 n hn
  have hx : Transcendental k' (w x) := fun hx => by
    let L := algebraicClosure k' T.KK
    obtain ⟨d, hd⟩ := exists_ne (1 : Q)
    refine hd (T'.inj (RingEquiv.ext fun z => w.injective ?_))
    have hz : IsAlgebraic L (w z) := isAlgebraic_subring_map_of_adjoin (k := k) w L.toSubfield.toSubring x (fun c => by rw [h1]; exact L.algebraMap_mem _)
      (mem_algebraicClosure_iff.2 hx) ha z
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k' (w z)
      (IsAlgClosed.degree_eq_one_of_irreducible k' (minpoly.irreducible (hz.restrictScalars k').isIntegral))
    rw [h2, map_one, RingAut.one_apply, ← hc, T.lin.1]
  let M := adjoin k' (Set.range w)
  let w' : T'.KK →+* M := w.codRestrict M fun z => subset_adjoin _ _ ⟨z, rfl⟩
  have hg : adjoin k' (Set.range w') = ⊤ := by
    apply map_injective M.val
    rw [adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  have cx : Cx ι w' := constantExtensionLinearDisjoint_holds₂ k k' ι T'.KK M w' x (fun c => Subtype.ext (h1 c)) hg ha
    fun h => hx (h.algHom M.val)
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := constantExtension_map k k' ι _ _ w' cx ι _ _ J (kex_holds k k' Q ι T' U J hE) rfl (RingHom.id _) (RingEquiv.refl _)
    (RingEquiv.refl _) (fun _ => rfl) fun _ => rfl
  let θ : U.KK →ₐ[k'] T.KK := M.val.comp { toRingHom := t, commutes' := t2 }
  have hθ : ∀ z, θ (J z) = w z := fun z => congrArg Subtype.val (t1 z)
  refine ⟨θ, fun d y => ?_, hθ⟩
  refine mem_subfield_of_constants_of_tower hE ((θ.toRingHom.comp (U.af d : U.KK →+* U.KK)).eqLocusField ((T.af d : T.KK →+* T.KK).comp θ.toRingHom))
    (fun c => ?_) (fun z => ?_) y
  · show θ (U.af d _) = T.af d (θ _)
    rw [U.lin.1, θ.commutes, T.lin.1]
  · show θ (U.af d _) = T.af d (θ _)
    rw [← hE.eqv, hθ, hθ, h2]

variable {K K1 Ω Ω' E : Type} [Field K] [Field K1] [Field Ω] [Field Ω'] [Algebra K1 Ω] [Algebra K Ω'] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [T2Space E] {L : IntermediateField K1 Ω} {L' : IntermediateField K Ω'}
  [CharZero (algebraicClosure K Ω')] [IsAlgClosed (algebraicClosure K Ω')]
  [CharZero (algebraicClosure K1 Ω)] [IsAlgClosed (algebraicClosure K1 Ω)]
  {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω' ≃ₐ[L'] Ω') →* E} [CompactSpace ((Ge L).map φ)] [TotallyDisconnectedSpace ((Ge L).map φ)]
  {T U : BranchedGaloisCover (algebraicClosure K1 Ω) ((Ge L).map φ)} {T' : BranchedGaloisCover (algebraicClosure K Ω') ((Ge L).map φ)}
  {e : T.KK →ₐ[algebraicClosure K1 Ω] Ω} {e' : T'.KK →ₐ[algebraicClosure K Ω'] Ω'}
  {ι : algebraicClosure K Ω' →+* algebraicClosure K1 Ω} {J : T'.KK →+* U.KK}

theorem exists_compatible_pair_of_lifts (R : hmR φ _ T e) (R' : hmR j _ T' e') (hE : T'.Ext ι U J)
    (hc : ∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (ι y : Ω) = s (ι x))
    {s : Ω ≃ₐ[L] Ω} {t : Ω' ≃ₐ[L'] Ω'} (hst : φ s = j t) (σ : algebraicClosure K1 Ω ≃+* algebraicClosure K1 Ω)
    (hσ : ∀ x : algebraicClosure K1 Ω, s (x : Ω) = (σ x : Ω)) :
    ∃ τ τ' κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ U.LiesOverWithActionFixing σ τ' κ ∅ ∧ (∀ z, e (τ z) = s (e z)) ∧ ∀ z z', e' z' = t (e' z) → τ' (J z) = J z' := by
  obtain ⟨τ, hτ⟩ := R.tau s
  obtain ⟨τ0, hτ0⟩ := R'.tau t
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_map_geometricGroup φ s
  obtain ⟨σ0, h0⟩ := exists_algEquiv_restrict_algebraicClosure (K := K) (algebraMap (algebraicClosure K Ω') Ω') t.toRingEquiv
    fun c => (t.restrictScalars K).commutes c
  have o : T'.LiesOverWithActionFixing σ0.toRingEquiv τ0 κ ∅ :=
    ⟨fun x => tower_aut_algebraMap_const_eq hτ0 _ _ (h0 x).symm, fun d => R'.conj hτ0 d _ (by rw [hκ, hst]), by simp⟩
  obtain ⟨τ', o', h'⟩ := exists_lift_constantExtension_of_lift (glu_holds₂ _ _ _) hE σ0.toRingEquiv σ
    (fun c => Subtype.ext ((hc s t hst c _ (h0 c)).trans (hσ _))) o
  refine ⟨τ, τ', κ, ⟨fun x => tower_aut_algebraMap_const_eq hτ _ _ (hσ x), fun d => R.conj hτ d _ (hκ d), by simp⟩, o', hτ, fun z z' h => ?_⟩
  rw [h', e'.toRingHom.injective (h.trans (hτ0 z).symm)]

theorem st_of_lifts_near_one [Algebra.IsAlgebraic L Ω] [IsGalois L' Ω'] (p : ℕ) [Fact p.Prime]
    (R : hmR φ _ T e) (R' : hmR j _ T' e') (hE : T'.Ext ι U J)
    (hc : ∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (ι y : Ω) = s (ι x))
    (hφ : Continuous φ) (hj : Continuous j) (hs : Function.Surjective j)
    (hU : ∀ U : OpenSubgroup (Ω ≃ₐ[L] Ω), ∃ c : Finset (algebraicClosure K1 Ω),
      ∀ σ : algebraicClosure K1 Ω ≃ₐ[K1] algebraicClosure K1 Ω, (∀ x ∈ c, σ x = x) →
        ∃ s ∈ U, ∀ x : algebraicClosure K1 Ω, s (x : Ω) = (σ x : Ω)) : T.SmallAutomorphismsLiftToTowers p U K1 (Tr p) := by
  classical
  intro B B1
  obtain ⟨B', c', hB⟩ := exists_finsets_fixing_finset_constantExtension hE B1
  obtain ⟨W, hU1, hU2⟩ := exists_open_subgroup_fixing_finset_image (L := L) e B
  obtain ⟨W', hU1', hU2'⟩ := exists_open_subgroup_fixing_finset_image (L := L') e' B'
  have ho : IsOpenMap j := (MonoidHom.isOpenQuotientMap_of_isQuotientMap (hj.isClosedMap.isQuotientMap hj hs)).isOpenMap
  obtain ⟨c, hc'⟩ := hU ⟨W ⊓ (W'.map j).comap φ, hU1.inter ((ho _ hU1').preimage hφ)⟩
  refine ⟨c ∪ c', fun σ hσ => ?_⟩
  obtain ⟨s, ⟨h1, t, h2, h3⟩, h4⟩ := hc' σ fun x hx => hσ x (Finset.mem_union_left _ hx)
  obtain ⟨τ, τ', κ, o, o', hτ, hτ'⟩ := exists_compatible_pair_of_lifts R R' hE hc h3.symm σ.toRingEquiv h4
  refine ⟨τ, τ', κ, ⟨o.1, o.2.1, fun z hz => e.toRingHom.injective ((hτ z).trans (hU2 s h1 z hz))⟩,
    ⟨o'.1, o'.2.1, hB τ' (fun z hz => hτ' z z (hU2' t h2 z hz).symm) fun x hx => ?_⟩, trivial⟩
  rw [o'.1]; exact congrArg _ (hσ x (Finset.mem_union_right _ hx))

theorem equivariant_of_unique_mor (R : hmR φ _ T e) (R' : hmR j _ T' e') (hE : T'.Ext ι U J)
    (hc : ∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (ι y : Ω) = s (ι x))
    {θ0 : U.KK →ₐ[algebraicClosure K1 Ω] T.KK} (h0 : U.Mor T θ0) (hu : ∀ θ, U.Mor T θ → θ = θ0)
    {s : Ω ≃ₐ[L] Ω} {t : Ω' ≃ₐ[L'] Ω'} (hst : φ s = j t) (z z' : T'.KK) (hz : e' z' = t (e' z)) :
    e (θ0 (J z')) = s (e (θ0 (J z))) := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_restrict_algebraicClosure (K := K1) (algebraMap (algebraicClosure K1 Ω) Ω) s.toRingEquiv
    fun c => (s.restrictScalars K1).commutes c
  obtain ⟨τ, τ', κ, o, o', hτ, hτ'⟩ := exists_compatible_pair_of_lifts R R' hE hc hst σ.toRingEquiv fun x => (hσ x).symm
  let θ1 : U.KK →ₐ[algebraicClosure K1 Ω] T.KK :=
    { toRingHom := (τ.symm : T.KK →+* T.KK).comp (θ0.toRingHom.comp (τ' : U.KK →+* U.KK))
      commutes' := fun c => by
        change τ.symm (θ0 (τ' _)) = _
        rw [o'.1, θ0.commutes, RingEquiv.symm_apply_eq, o.1] }
  have h1 : U.Mor T θ1 := fun d y => by
    change τ.symm (θ0 (τ' _)) = T.af d (τ.symm (θ0 (τ' y)))
    rw [o'.2.1, h0, RingEquiv.symm_apply_eq, o.2.1, RingEquiv.apply_symm_apply]
  have h2 : τ.symm (θ0 (τ' (J z))) = θ0 (J z) := DFunLike.congr_fun (hu θ1 h1) _
  rw [← hτ, ← h2, RingEquiv.apply_symm_apply, hτ' z z' hz]

theorem exists_tower_mor_constant_extension [IsAlgClosed Ω'] [Algebra.IsAlgebraic L' Ω'] [Nontrivial ((Ge L).map φ)]
    (R : hmR φ _ T e) (R' : hmR j _ T' e') (hE : T'.Ext ι U J) (f : L' → L) (θ : Ω' →+* Ω)
    (h1 : ∀ x : algebraicClosure K Ω', θ x = ι x) (h2 : ∀ z : L', θ z = algebraMap L Ω (f z))
    (h3 : ∀ (s : Ω ≃ₐ[L] Ω) (t : Ω' ≃ₐ[L'] Ω'), (∀ x, θ (t x) = s (θ x)) → j t = φ s) :
    ∃ θ1, U.Mor T θ1 ∧ ∀ z, e (θ1 (J z)) = θ (e' z) := by
  have key : ∀ s ∈ Ge L, ∃ t ∈ Ge L', j t = φ s ∧ ∀ x, θ (t x) = s (θ x) := fun s hs => by
    obtain ⟨t, ht⟩ := exists_algEquiv_restrict_algebraicClosure (K := L') θ s.toRingEquiv fun z => by
      change s (θ z) = θ z
      rw [h2]; exact s.commutes _
    refine ⟨t, (hm_mem t).2 fun x hx => θ.injective ((ht x).trans ?_), h3 s t ht, ht⟩
    have := h1 ⟨x, mem_algebraicClosure_iff.2 hx⟩
    change θ x = _ at this
    rw [this]; exact (hm_mem s).1 hs _ (mem_algebraicClosure_iff.1 (ι _).2)
  obtain ⟨w, hw⟩ := exists_ringHom_factor_of_mem_range e.toRingHom (θ.comp e'.toRingHom) fun z => (R.rng _).2 fun s hs h => by
    obtain ⟨t, ht, hj, hθ⟩ := key s hs
    change s (θ (e' z)) = θ (e' z)
    rw [← hθ, (R'.rng (e' z)).1 ⟨z, rfl⟩ t ht (hj.trans h)]
  have hw' : ∀ z, e (w z) = θ (e' z) := hw
  obtain ⟨θ1, m, hm⟩ := exists_mor_extending_equivariant_map hE w (fun c => e.toRingHom.injective (by
      change e (w _) = e _
      rw [hw', e.commutes, e'.commutes]; exact h1 c)) fun d z => e.toRingHom.injective (by
      obtain ⟨s, hs, hd⟩ := R.sur d
      obtain ⟨t, ht, hj, hθ⟩ := key s hs
      change e (w _) = e (T.af d (w z))
      rw [hw', R'.act t ht d (hj.trans hd), hθ, R.act s hs d hd, hw'])
  exact ⟨θ1, m, fun z => by rw [hm, hw']⟩
end ProPGrothendieck
