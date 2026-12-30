import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DeterminantReduction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.IsometricExtension

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Xr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.PointsSpecialisationsForms.Dx Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def singleFieldEtaBound (p : ℕ) [Fact p.Prime] : Prop := ∀ N : ℕ, ∃ c : ℝ, ∀ (g h h' k : ℕ) (G : GaussField₂ p g)
    (W W' W'' : Subgroup G.De) (P : G.De → Fin h → ℤ_[p]) (P' : G.De → Fin h' → ℤ_[p]),
    G.HoldsOnOpenGaussSubgroup (· ∈ W) → W.index ≤ N → G.IsContinuousHomOnOpenSubgroup P → (∀ σ ∈ W, ∀ τ ∈ W, P (σ * τ) = P σ + P τ) →
    (∀ τ, τ ∈ W'' ↔ τ ∈ W ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ P τ i) → W' ≤ W'' → G.HoldsOnOpenGaussSubgroup (· ∈ W') →
    W'.relIndex W'' ≤ N → G.IsContinuousHomOnOpenSubgroup P' → (∀ σ ∈ W', ∀ τ ∈ W', P' (σ * τ) = P' σ + P' τ) →
    ∀ i l, ‖G.hy P' i l‖ ≤ (p : ℝ) ^ ((k : ℝ) + c)

theorem map_mem_FF_of_isometric {g g' : ℕ} (G : GaussField₂ p g) (G' : GaussField₂ p g') (ι : Fin g ↪ Fin g') (φ : G.CC →+* G'.CC)
    (hn : ∀ a, ‖φ a‖ = ‖a‖) (hio : ∀ a, φ (G.io a) = G'.io a) (hθ : ∀ j, φ (G.θ j) = G'.θ (ι j)) :
    ∀ a ∈ G.FF, φ a ∈ G'.FF := by
  intro a ha
  change a ∈ (G.FF : Set G.CC) at ha
  change φ a ∈ (G'.FF : Set G'.CC)
  rw [G.FF_eq] at ha
  rw [G'.FF_eq]
  refine map_mem_closure (AddMonoidHomClass.isometry_of_norm φ hn).continuous ha fun b hb => ?_
  have : Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ) ≤
      (Subfield.closure ((G'.C' : Set G'.CC) ∪ Set.range G'.θ)).comap φ := by
    rw [Subfield.closure_le]
    rintro y (hy | ⟨j, rfl⟩)
    · obtain ⟨t, rfl⟩ := (G.memIffMemRangeEmbedding y).1 hy
      exact Subfield.subset_closure (Or.inl ((G'.memIffMemRangeEmbedding _).2 ⟨t, (hio t).symm⟩))
    · exact Subfield.subset_closure (Or.inr ⟨ι j, (hθ j).symm⟩)
  exact this hb

theorem gaussField_ev_comap {g g' : ℕ} (G : GaussField₂ p g) (G' : GaussField₂ p g') (φ : G.CC →+* G'.CC)
    (hFF : ∀ a ∈ G.FF, φ a ∈ G'.FF) (π : G'.De → G.De) (hπ : ∀ τ a, φ ((π τ).1 a) = τ.1 (φ a))
    {Q : G.De → Prop} (hQ : G.HoldsOnOpenGaussSubgroup Q) : G'.HoldsOnOpenGaussSubgroup (fun τ => Q (π τ)) := by
  classical
  obtain ⟨T, h1, h2⟩ := hQ
  refine ⟨T.image φ, fun s hs => ?_, fun τ hτ => h2 _ fun s hs => φ.injective ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨q, q0, q1, q2⟩ := h1 t ht
    exact ⟨q.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 q0, fun n => by rw [coeff_map]; exact hFF _ (q1 n),
      by rw [eval_map, eval₂_at_apply, q2, map_zero]⟩
  · rw [hπ]; exact hτ _ (Finset.mem_image_of_mem φ hs)

theorem etaComponentsExtensionBound_of_singleField (hC : InC p) (h2 : singleFieldEtaBound p) : OldEtaComponentsExtensionBound p := by
  intro N
  obtain ⟨c, hc⟩ := h2 N
  refine ⟨c, fun g g' h h' k G G' ι φ π W W' W'' P P' hn hio hθ hπ hW hN hP hPa hW'' hle hW' hN' hP' hPa' i j => ?_⟩
  have hmul : ∀ τ τ', π (τ * τ') = π τ * π τ' := fun τ τ' => Subtype.ext (RingEquiv.ext fun a => φ.injective (by
    change _ = φ ((π τ).1 ((π τ').1 a))
    rw [hπ, hπ, hπ]; rfl))
  let π' : G'.De →* G.De := MonoidHom.mk' π hmul
  have hG := ((hC.hyn g g' h G G' 1 (fun l k => if l = ι k then 1 else 0) φ hn (fun a => (hio a).trans (congrArg G'.io (one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) a).symm))
    fun k => by rw [hθ, Finset.sum_eq_single (ι k) (fun l _ hl => by simp [hl]) (by simp)]; simp).2 π hπ P hP).1
  refine hc g' h h' k G' (W.comap π') W' W'' (fun τ => P (π τ)) P'
    (gaussField_ev_comap G G' φ (map_mem_FF_of_isometric G G' ι φ hn hio hθ) π hπ hW) ?_ hG
    (fun σ hσ τ hτ => by simp only [hmul]; exact hPa _ hσ _ hτ) hW'' hle hW' hN' hP' hPa' i _
  rw [Subgroup.index_comap]
  exact (Subgroup.relIndex_le_of_le_right le_top (by
    rw [Subgroup.relIndex_top_right]; exact (hC.fld.1 g G W hW).1)).trans (by rwa [Subgroup.relIndex_top_right])

theorem natDegree_le_card_orbit {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (K : Subfield CC)
    (hKc : IsClosed (K : Set CC)) (hdK : closure {s : CC | isAlgebraicOverSubfield K s} = Set.univ) {x : CC} {F : CC[X]}
    (hF0 : F ≠ 0) (hFK : ∀ n, F.coeff n ∈ K) (hFx : F.eval x = 0)
    (hmin : ∀ q : CC[X], q ≠ 0 → (∀ n, q.coeff n ∈ K) → q.eval x = 0 → F.natDegree ≤ q.natDegree)
    (s : Finset CC) (hs : ∀ σ : isometricAutFixing K, σ.1 x ∈ s) : F.natDegree ≤ s.card := by
  classical
  let K' : Type := K
  have hal : IsAlgebraic K x := GaussFieldAbelConverse.Mx.isAlgebraic_of_isAlgebraicOverSubfield K x ⟨F, hF0, hFK, hFx⟩
  have h1 := hmin ((minpoly K x).map K.subtype) ((Polynomial.map_ne_zero_iff K.subtype.injective).2
    (minpoly.ne_zero hal.isIntegral)) (fun n => by rw [coeff_map]; exact SetLike.coe_mem _) (by
      rw [eval_map]; exact minpoly.aeval K x)
  obtain ⟨F', hF'⟩ := (mem_lifts F).1 ((lifts_iff_coeff_lifts (f := K.subtype) F).2 fun n => ⟨⟨_, hFK n⟩, rfl⟩)
  have hsep : ((minpoly K x).map K.subtype).Separable := (minpoly.irreducible hal.isIntegral).separable.map
  refine h1.trans ?_
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots.symm, ← Multiset.toFinset_card_of_nodup (nodup_roots hsep)]
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨hy0, hy1⟩ := mem_roots'.1 (Multiset.mem_toFinset.1 hy)
  obtain ⟨σ, s1, s2, s3⟩ := GaussFieldAbelConverse.Mx.exists_isometric_aut_conj_roots K hp hKc hdK _ hy0 (fun n => by rw [coeff_map]; exact SetLike.coe_mem _) x y
    (by rw [eval_map]; exact minpoly.aeval K x) (fun q q0 q1 q2 => by
      obtain ⟨q', rfl⟩ := (mem_lifts q).1 ((lifts_iff_coeff_lifts (f := K.subtype) q).2 fun n => ⟨⟨_, q1 n⟩, rfl⟩)
      rw [natDegree_map, natDegree_map]
      exact natDegree_le_of_dvd (minpoly.dvd K x (by rw [eval_map] at q2; exact q2)) (by rintro rfl; simp at q0))
    hy1
  exact s3 ▸ hs ⟨σ, s1, s2⟩

theorem exists_finset_orbit_card_le_relIndex {g : ℕ} (G : GaussField₂ p g) (W' W'' : Subgroup G.De) (hfin : W'.relIndex W'' ≠ 0)
    (x : G.CC) (hx : ∀ σ ∈ W', σ.1 x = x) :
    ∃ s : Finset G.CC, (∀ σ ∈ W'', σ.1 x ∈ s) ∧ s.card ≤ W'.relIndex W'' := by
  classical
  have : Fintype (W'' ⧸ W'.subgroupOf W'') := Subgroup.fintypeOfIndexNeZero hfin
  refine ⟨Finset.univ.image fun q : W'' ⧸ W'.subgroupOf W'' => (q.out : G.De).1 x, fun σ hσ => ?_,
    Finset.card_image_le.trans ?_⟩
  · obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul (W'.subgroupOf W'') (⟨σ, hσ⟩ : W'')
    refine Finset.mem_image.2 ⟨QuotientGroup.mk ⟨σ, hσ⟩, Finset.mem_univ _, ?_⟩
    rw [ht]
    change σ.1 (((t : W'') : G.De).1 x) = _
    exact congrArg σ.1 (hx _ t.2)
  · rw [Finset.card_univ, Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Xr
