import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.LocalAction.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.LocalAction.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {K κ W Ω Q : Type} [Field K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Field W] [Algebra K W] [IsAlgClosed W] [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω]
  [Group Q] [TopologicalSpace Q] [MeasureValuedCocycles.Pf Q] {X : IntermediateField K W} {hX : Ge X →* Q} {t : Finset W}
theorem mod_iso {E' : Type} [Group E'] [TopologicalSpace E'] [T2Space E'] [T2Space Q] (p2 : p ≠ 2) (Y : ClosedProPSurfaceGroup p) (mcX : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ {{1}} X ∅ hX) (ht : adjoin K (t : Set W) = X) (θ : κ →ₐ[K] W) (ι : κ →+* Qb p)
    {M : IntermediateField (Qb p) Ω} {h₁ : Ge M →* Y.Q} (G : HyperbolicCurves.IsProPCurveGroup p ∅ h₁) (j' : Y.Q →* E') (π' : E' →* (κ ≃ₐ[K] κ)) (i₀ : (W ≃ₐ[X] W) →* E') (jc : Continuous j') (ji : Function.Injective j')
    (pk : π'.ker = j'.range) (lo : Lo ι h₁ j' π') (ic : Continuous i₀) (is : Function.Surjective i₀) (ik : i₀.ker = (MaxProPUnramifiedKernel X ∅ p).map (Ge X).subtype) (iθ : ∀ s y, θ (π' (i₀ s) y) = s (θ y)) :
    ∃ J : W →+* Ω, (∀ y, J (θ y) = algebraMap _ Ω (ι y)) ∧ M = adjoin (Qb p) (J '' t) ∧ ∀ (u : Ge M) (s : Ge X), (∀ z, J (s.1 z) = u.1 (J z)) → j' (h₁ u) = i₀ s.1 := by
  classical
  have hp : p.Prime := Fact.out
  have : CharZero κ := ι.charZero
  have : CharZero K := (algebraMap K κ).charZero
  have := mcX.1.2.2.2.1
  have := compactSpace_Ge X
  have := G.1.2.2.2.1
  obtain ⟨e, he⟩ := mobius_exists_ringHom_algebraicClosure_section θ
  obtain ⟨u₀, hu⟩ := (trdeg_ne_zero_iff.1 (mcX.1.2.1 ▸ one_ne_zero : Algebra.trdeg K X ≠ 0)).transcendental
  obtain ⟨x₀, hx⟩ := (trdeg_ne_zero_iff.1 (G.1.2.1 ▸ one_ne_zero : Algebra.trdeg (Qb p) M ≠ 0)).transcendental
  have tx : Transcendental (Qb p) (x₀ : Ω) := fun o => hx (IntermediateField.isAlgebraic_iff.2 o)
  have tu : Transcendental (algebraicClosure K W) (u₀ : W) := fun o => hu (IntermediateField.isAlgebraic_iff.2 (o.restrictScalars K))
  have d1 : Algebra.trdeg K W = 1 := by rw [← trdeg_add_eq K X (A := W), mcX.1.2.1, trdeg_eq_zero, add_zero]
  have d2 : Algebra.trdeg (algebraicClosure K W) W = 1 := by rwa [← trdeg_add_eq K (algebraicClosure K W) (A := W), trdeg_eq_zero, zero_add] at d1
  have d3 : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq _ M (A := Ω), G.1.2.1, trdeg_eq_zero, add_zero]
  obtain ⟨J, hA, hJu⟩ := mobius_exists_ringHom_extending_constants_map (ι.comp e) tu (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d2 _ (mem_adjoin_simple_self _ _) tu).2 tx
  have al := IsAlgClosure.isAlgebraic (R := K) (K := κ)
  have hJ : ∀ y, J (θ y) = algebraMap _ Ω (ι y) := fun y => by
    have mem := mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ)
    have b : e ⟨θ y, mem⟩ = y := θ.toRingHom.injective (he _)
    have a := hA ⟨θ y, mem⟩
    rwa [RingHom.comp_apply, b] at a
  have mu : J u₀ ∈ adjoin (Qb p) (J '' t) := (AbsoluteGenusZero.adjoin_image_adjoin (ι.comp (algebraMap K κ)) J (fun c => by rw [← θ.commutes, hJ]; rfl) (t : Set W)).le (subset_adjoin _ _ ⟨u₀, ht.ge u₀.2, rfl⟩)
  have nt := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d3 _ mu (hJu ▸ tx)
  have cv : Cv (adjoin (Qb p) (J '' t)) ∅ := ⟨fg_adjoin_of_finite (t.finite_toSet.image _), nt.1, IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _, nt.2, Set.finite_empty⟩
  obtain ⟨R, hR, mc2⟩ := mc_base_change_of_constants p2 mcX ht θ ι J hJ cv
  have ge := map_eq_one_iff_mem_ge θ π' i₀ iθ
  let fX : Ge X →* Y.Q := (MonoidHom.ofInjective ji).symm.toMonoidHom.comp ((i₀.comp (Ge X).subtype).codRestrict j'.range fun s => pk ▸ (ge s.1).2 s.2)
  have fe : ∀ s, j' (fX s) = i₀ s.1 := fun s => congrArg Subtype.val ((MonoidHom.ofInjective ji).apply_symm_apply _)
  have fc : Continuous fX := (jc.isClosedEmbedding ji).isInducing.continuous_iff.2 (by simpa only [Function.comp_def, fe] using ic.comp continuous_subtype_val)
  have fs : Function.Surjective fX := fun y => by
    obtain ⟨s, hs⟩ := is (j' y)
    exact ⟨⟨s, (ge s).1 (hs ▸ pk.ge ⟨y, rfl⟩)⟩, ji ((fe _).trans hs)⟩
  have fk : ∀ s, fX s = 1 ↔ s ∈ MaxProPUnramifiedKernel X ∅ p := fun s => ⟨fun o => by
      obtain ⟨s', m, e'⟩ := ik.le (show i₀ s.1 = 1 by rw [← fe, o, map_one])
      exact Subtype.ext e' ▸ m, fun m => ji (by rw [fe, map_one]; exact ik.ge ⟨s, m, rfl⟩)⟩
  obtain ⟨b, bc, be⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift hX fX mcX.2.1 mcX.2.2.1 fc fun s o =>
    (fk s).2 ((sInf_le_sInf fun U o => ⟨o.1, o.2.1, fun _ _ _ => trivial, o.2.2.2⟩ : NuS X ∅ .univ ≤ MaxProPUnramifiedKernel X ∅ p) (mcX.2.2.2.1.le o))
  have hj : ∀ u, j' (b (hX (R u))) = i₀ (R u).1 := fun u => (congrArg j' (be _)).trans (fe _)
  have G₂ : HyperbolicCurves.IsProPCurveGroup p ∅ (b.comp (hX.comp R)) := ⟨cv, bc.comp mc2.2.1, (show Function.Surjective b from fun y => (fs y).elim fun s o => ⟨hX s, (be s).trans o⟩).comp mc2.2.2.1, Subgroup.ext fun u =>
    (show b (hX (R u)) = 1 ↔ _ by rw [be, fk]).trans ⟨fun m => (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp).le (mem_NuS_of_Mc_map_eq mcX mc2 rfl ((proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp).ge m)), fun m => (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp).le (mem_NuS_of_Mc_map_eq mc2 mcX rfl ((proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp).ge m))⟩⟩
  obtain ⟨S₁, lo⟩ := lo
  obtain ⟨τ, m, cmp⟩ := local_action_lemma_holds p Ω Y M _ h₁ _ G G₂ ⟨S₁ ∪ t.image J, fun s f r => by
    have f' : ∀ z ∈ (t : Set W), s (J z) = J z := fun z m => f _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))
    obtain ⟨e, ⟨g, c, d⟩, x⟩ := lo s (fun z m => f z (Finset.mem_union_left _ m)) r
    obtain ⟨w, hw, wθ⟩ := mobius_exists_algEquiv_of_fixing_curve_key ht ι θ J hJ s g c f' fun a => by rw [← d, AlgEquiv.commutes]
    have e1 : π' e = π' (i₀ w) := AlgEquiv.ext fun y => ι.injective ((d y).trans (wθ y _ (iθ w y)).symm)
    obtain ⟨q, hq⟩ : e * (i₀ w)⁻¹ ∈ j'.range := pk ▸ (show π' (e * (i₀ w)⁻¹) = 1 by rw [map_mul, map_inv, e1, mul_inv_cancel])
    refine ⟨q, fun u₁ => ?_⟩
    obtain ⟨v₁, w₁, a₁⟩ := x u₁
    refine ⟨v₁, w₁, fun u₂ => ?_⟩
    obtain ⟨v₂, w₂⟩ := exists_galois_conj_adjoin s g c (Set.forall_mem_image.2 f') u₂
    refine ⟨v₂, w₂, fun eq => ji ?_⟩
    have k : j' (b (hX (R v₂))) = i₀ w * j' (b (hX (R u₂))) * (i₀ w)⁻¹ := by
      rw [hj, hj, ← map_inv, ← map_mul, ← map_mul]
      refine congrArg i₀ (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => J.injective ?_))
      simp only [AlgEquiv.mul_apply, hR, hw]
      exact w₂ _
    rw [a₁, eq, map_mul, map_mul, map_inv]
    refine Eq.trans ?_ (congrArg (fun a => j' q * a * (j' q)⁻¹) k.symm)
    rw [hq]
    simp only [MonoidHom.comp_apply]
    group⟩
  refine ⟨(τ : Ω →+* Ω).comp J, fun y => by rw [RingHom.comp_apply, hJ]; exact τ.commutes _, ?_, fun u s a => ?_⟩
  · have : (adjoin (Qb p) (J '' t)).map τ.toAlgHom = M := by
      refine SetLike.ext fun x => ⟨?_, fun o => ?_⟩
      · rintro ⟨y, o, rfl⟩
        exact (m y).2 o
      · exact ⟨τ.symm x, (m _).1 (by rwa [τ.apply_symm_apply]), τ.apply_symm_apply x⟩
    rw [← this, adjoin_map, Set.image_image]
    rfl
  · let u' : Ge (adjoin (Qb p) (J '' t)) := ⟨AlgEquiv.ofRingEquiv (f := (τ.toRingEquiv.trans u.1.toRingEquiv).trans τ.symm.toRingEquiv) fun z =>
      τ.symm_apply_eq.2 (u.1.commutes ⟨τ z, (m z).2 z.2⟩), AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed _ _⟩
    have o : ∀ x, u'.1 x = τ.symm (u.1 (τ x)) := fun _ => rfl
    rw [cmp u u' fun x => by rw [o, τ.apply_symm_apply]]
    obtain rfl : R u' = s := Subtype.ext (AlgEquiv.ext fun z => J.injective (by
      rw [hR, o]
      exact τ.symm_apply_eq.2 (a z).symm))
    exact hj u'
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
