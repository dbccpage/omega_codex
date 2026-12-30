import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.FiniteExtensionRestriction

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open IntermediateField
theorem exists_finite_set_determining_places {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {M : IntermediateField k Ω} {C : Set (ValuationSubring M)} (c : Cv M C) :
    ∃ T : Set M, T.Finite ∧ ∀ W ∈ C, W ≠ ⊤ → ∀ W' : ValuationSubring M, (∀ a, algebraMap k M a ∈ W') → (∀ z ∈ T, z ∈ W' ↔ z ∈ W) → W' = W := by
  have := c.2.2.2.1
  have b (f : M) : {W : ValuationSubring M | (∀ c, algebraMap k M c ∈ W) ∧ f ∉ W}.Finite := by
    by_cases o : IsAlgebraic k f.1
    · obtain ⟨d, rfl⟩ := mem_bot.1 (c.2.2.1.le (mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_iff.2 o)))
      exact Set.finite_empty.subset fun W ⟨a, b⟩ => b (a d)
    · exact NodalFibres.finite_poles_of_nonconstant (by rw [← trdeg_add_eq k M, c.2.1, trdeg_eq_zero, add_zero]) c.1 f o
  have s (W W' : ValuationSubring M) : ∃ z : M, (z ∈ W' ↔ z ∈ W) → W' = W := by
    by_contra n
    push Not at n
    exact (n 0).2 (ValuationSubring.ext _ _ fun z => (n z).1)
  choose s hs using s
  refine ⟨⋃ W ∈ C, insert (s W ⊤) (s W '' {W' | (∀ c, algebraMap k M c ∈ W') ∧ s W ⊤ ∉ W'}), c.2.2.2.2.biUnion fun W _ => ((b _).image _).insert _, fun W m n W' a e => ?_⟩
  refine hs W W' (e _ (Set.mem_biUnion m (.inr ⟨W', ⟨a, fun o => n (hs W ⊤ ?_).symm⟩, rfl⟩)))
  exact iff_of_true trivial ((e _ (Set.mem_biUnion m (.inl rfl))).1 o)
variable {p : ℕ} [Fact p.Prime] {Ω Q : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [T2Space Q]
  {M : IntermediateField (PadicAlgCl p) Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Q} {𝓘 : Set (Set Q)}
theorem exists_continuous_hom_actsByRelation (G : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C h) (γ : RingAut Ω) (g : RingAut (PadicAlgCl p)) (c : ∀ c, γ.symm (algebraMap _ _ c) = algebraMap _ _ (g c)) (m' : ∀ z ∈ M, γ.symm z ∈ M)
    (hC : ∀ V, IsPlaceTrivialOnConstants (PadicAlgCl p) V → (V.comap (γ.symm : Ω →+* Ω)).comap (algebraMap M Ω) ∈ C → V.comap (algebraMap M Ω) ∈ C) :
    ∃ q : Q →* Q, Continuous q ∧ ActsByRelation h γ (q · = ·) ∧ ∀ y ∈ ⋃₀ 𝓘, q y ∈ ⋃₀ 𝓘 := by
  have := G.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨r0, hc, hr⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom (M := M) (M' := M) (((γ.symm : Ω →+* Ω).comp (algebraMap M _)).codRestrict M fun z => m' z.1 z.2) (γ.symm : Ω →+* Ω) fun _ => rfl
  let r : Ge M →* Ge M := (r0.comp (Ge M).subtype).codRestrict _ fun u => AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed M _
  have h1 : Continuous r := (hc.comp continuous_subtype_val).subtype_mk _
  have h3 : ∀ u z, γ.symm ((r u).1 z) = u.1 (γ.symm z) := fun u z => hr u.1 z
  have h4 : ∀ u z, (r u).1 (γ z) = γ (u.1 z) := fun u z => γ.symm.injective (by rw [h3]; simp)
  have pl (V) (hV : IsPlaceTrivialOnConstants (PadicAlgCl p) V) : IsPlaceTrivialOnConstants (PadicAlgCl p) (V.comap (γ.symm : Ω →+* Ω)) := by
    refine ⟨fun e => hV.1 (eq_top_iff.2 fun z _ => ?_), fun x hx => ?_⟩
    · simpa using e.ge (ValuationSubring.mem_top (γ z))
    · obtain ⟨a, rfl⟩ := (IsAlgebraic.isIntegral hx).mem_range_algebraMap_of_minpoly_splits (K := PadicAlgCl p) (IsAlgClosed.splits _)
      change γ.symm _ ∈ V
      rw [c]
      exact hV.2 _ (isAlgebraic_algebraMap _)
  have ine (V : ValuationSubring Ω) (s : Ge M) (hs : ∀ x ∈ V, V.valuation (s.1 x - x) < 1) (z) (hz : z ∈ V.comap (γ.symm : Ω →+* Ω)) :
      (V.comap (γ.symm : Ω →+* Ω)).valuation ((r s).1 z - z) < 1 := by
    have := hs (γ.symm z) hz
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
    rwa [← h3, ← map_sub, map_eq_zero, ← map_inv₀] at this
  obtain ⟨q, q1, q2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift h (h.comp r) G.2.1 G.2.2.1 (G.2.1.comp h1) fun u hu => G.2.2.2.1.ge (Subgroup.mem_sInf.2 fun U ⟨k1, k2, k3, k4⟩ =>
    Subgroup.mem_sInf.1 (G.2.2.2.1.le hu) (U.comap r) ⟨k1.comap r, k2.preimage h1, fun q a b => k3 q a (b.trans (by
      rw [Subgroup.index_comap]; exact Subgroup.relIndex_dvd_index_of_normal U _)), fun V hV n t ht => k4 _ (pl V hV) (mt (hC V hV) n) (r t) (ine V t ht)⟩)
  refine ⟨q, q1, fun u => ⟨r u, h4 u, q2 u⟩, ?_⟩
  rw [G.2.2.2.2.2]
  rintro _ ⟨_, ⟨V, hV, rfl⟩, u, hu, rfl⟩
  exact ⟨_, ⟨_, pl V hV, rfl⟩, r u, ine V u hu, (q2 u).symm⟩
open Classical in
theorem fieldMapsAct_holds : FieldMapsAct := by
  intro p _ Ω Q _ _ _ _ _ _ _ _ M C _ _ h 𝓘 _ _ G
  obtain ⟨S, e⟩ := G.1.1
  obtain ⟨T, fT, hT⟩ := exists_finite_set_determining_places G.1
  have k : ∀ (γ : RingAut Ω) (g : RingAut (PadicAlgCl p)), (∀ z ∈ S, γ z = z) → (∀ c, γ (algebraMap _ _ c) = algebraMap _ _ (g c)) → ∀ z ∈ M, γ z ∈ M := fun γ g a c z m => by
    rw [← e] at m ⊢
    induction m using adjoin_induction with
    | mem z m => rw [a z m]; exact subset_adjoin _ _ m
    | algebraMap z => exact c z ▸ IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ u v => rw [map_add]; exact add_mem u v
    | inv _ _ u => rw [map_inv₀]; exact inv_mem u
    | mul _ _ _ _ u v => rw [map_mul]; exact mul_mem u v
  have kC (γ : RingAut Ω) (a : ∀ z ∈ T, γ.symm z.1 = z.1) (m : ∀ z ∈ M, γ z ∈ M) (V) (hV : IsPlaceTrivialOnConstants (PadicAlgCl p) V)
      (o : (V.comap (γ.symm : Ω →+* Ω)).comap (algebraMap M Ω) ∈ C) : V.comap (algebraMap M Ω) ∈ C := by
    by_cases t : (V.comap (γ.symm : Ω →+* Ω)).comap (algebraMap M Ω) = ⊤
    · rwa [t, ← show V.comap (algebraMap M Ω) = ⊤ from eq_top_iff.2 fun z _ => by
        have : γ.symm (γ z) ∈ V := t.ge (ValuationSubring.mem_top (⟨_, m _ z.2⟩ : M))
        rwa [γ.symm_apply_apply] at this] at o
    · rwa [hT _ o t (V.comap (algebraMap M Ω)) (fun c => hV.2 _ (isAlgebraic_algebraMap c)) fun z hz => by
        change z.1 ∈ V ↔ γ.symm z.1 ∈ V
        rw [a z hz]]
  refine ⟨S ∪ fT.toFinset.image (↑), fun z m => ?_, fun γ g a c => ?_⟩
  · rcases Finset.mem_union.1 m with m | m
    · exact e.le (subset_adjoin _ _ m)
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 m
      exact z.2
  have a1 (z) (m : z ∈ S) := a z (Finset.mem_union_left _ m)
  have a2 (z) (m : z ∈ T) := a z.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (fT.mem_toFinset.2 m)))
  have c' : ∀ x, γ.symm (algebraMap _ _ x) = algebraMap _ _ (g.symm x) := fun x => γ.symm_apply_eq.2 (by rw [c, g.apply_symm_apply])
  have m := k γ g a1 c
  have m' := k γ.symm g.symm (fun z o => γ.symm_apply_eq.2 (a1 z o).symm) c'
  obtain ⟨q, q1, q2, q3⟩ := exists_continuous_hom_actsByRelation G γ _ c' m' (kC γ (fun z o => γ.symm_apply_eq.2 (a2 z o).symm) m)
  obtain ⟨r, -, r2, r3⟩ := exists_continuous_hom_actsByRelation G γ.symm g c m (kC γ.symm a2 m')
  have i : ∀ {γ : RingAut Ω} {q r : Q →* Q}, ActsByRelation h γ (q · = ·) → ActsByRelation h γ.symm (r · = ·) → r.comp q = .id _ := fun {γ q r} a b => MonoidHom.ext (G.2.2.1.forall.2 fun u => by
    obtain ⟨v, c, d⟩ := a u
    obtain ⟨w, c', d'⟩ := b v
    refine (congrArg r d).trans (d'.trans (congrArg h (Subtype.ext (AlgEquiv.ext fun z => ?_))))
    simpa [c] using c' (γ z))
  refine ⟨q.toMulEquiv r (i q2 r2) (i r2 q2), q1, q2, fun y => ⟨fun o => ?_, q3 y⟩⟩
  have := r3 (q y) o
  rwa [show r (q y) = y from DFunLike.congr_fun (i q2 r2) y] at this
end ProPGrothendieck.CurveTowers.A
