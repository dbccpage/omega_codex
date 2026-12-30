import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FiniteIndex
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.CompleteCurves
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Localisation


noncomputable section

namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]

section
variable {Y : ClosedProPSurfaceGroupAtEveryPrime p} {Z Z' : AcAtEveryPrime Y} {A B : Subgroup Z.E} {A' : Subgroup Z'.E}

theorem continuous_kappa₂_atEveryPrime (e : Z.E) : Continuous (Z.κ e) := by
  rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff, show Z.j ∘ Z.κ e = fun q => e * Z.j q * e⁻¹ from funext fun q => (Z.inn e q).1]
  have := Z.con.1
  fun_prop

theorem lo_of_le_of_nr_mem_atEveryPrime (h : Z.Lo A) (l : B ≤ A) (j : Z.j.range ≤ B) (n : Z.HoldsNearOne A (· ∈ B)) : Z.Lo B := by
  obtain ⟨U, hU⟩ := n
  have o : IsOpen (B.subgroupOf A : Set A) := Subgroup.isOpen_mono (H₁ := U.toSubgroup.subgroupOf A) (fun e m => hU e e.2 m) (U.isOpen.preimage continuous_subtype_val)
  have : CompactSpace A := isCompact_iff_compactSpace.1 h.1.isCompact
  refine ⟨?_, j, ?_, fun e m => h.2.2.2 e (l m)⟩
  · convert h.1.isClosedMap_subtype_val _ (Subgroup.isClosed_of_isOpen (G := A) _ o) using 1
    exact Set.ext fun e => ⟨fun m => ⟨⟨e, l m⟩, m, rfl⟩, by rintro ⟨e, m, rfl⟩; exact m⟩
  · convert h.2.2.1.isOpenMap_subtype_val _ (isOpen_map_subgroup_of_surjective (Z.pr.subgroupMap A) ((Z.con.2.2.comp continuous_subtype_val).subtype_mk _) (Z.pr.subgroupMap_surjective A) _ o) using 1
    exact Set.ext fun σ => ⟨by rintro ⟨e, m, rfl⟩; exact ⟨_, ⟨⟨e, l m⟩, m, rfl⟩, rfl⟩, by rintro ⟨_, ⟨e, m, rfl⟩, rfl⟩; exact ⟨e, m, rfl⟩⟩

theorem nr_of_nr_mem_of_nr_atEveryPrime (n : Z.HoldsNearOne A (· ∈ B)) {R : Z.E → Prop} (h : Z.HoldsNearOne B R) : Z.HoldsNearOne A R := by
  obtain ⟨U, hU⟩ := n
  obtain ⟨V, hV⟩ := h
  exact ⟨U ⊓ V, fun e a m => hV e (hU e a m.1) m.2⟩

theorem le_of_subgroup_le_of_le_atEveryPrime (l : B ≤ A) (h : Z'.IsDominatedByAction A' Z B) : Z'.IsDominatedByAction A' Z A :=
  ⟨fun e m => (h.1 e m).imp fun _ k => ⟨l k.1, k.2⟩, fun U => (h.2 U).imp fun _ k e a m => (k e a m).imp fun _ k => ⟨l k.1, k.2⟩⟩

theorem nr_pr_kappa_of_le_atEveryPrime (h : Z.IsDominatedByAction A Z' A') (R : padicAbsGaloisGroup p → MulAut Y.Q → Prop) (n : Z'.HoldsNearOne A' fun e => R (Z'.pr e) (Z'.κ e)) : Z.HoldsNearOne A fun e => R (Z.pr e) (Z.κ e) := by
  obtain ⟨U, hU⟩ := n
  obtain ⟨V, hV⟩ := h.2 U
  refine ⟨V, fun e a m => ?_⟩
  obtain ⟨e', a', m', b, c⟩ := hV e a m
  have : R _ _ := hU e' a' m'
  rwa [b, c] at this

theorem wk_le_of_le_atEveryPrime (h : Z.IsDominatedByAction A Z' A') (O : Subgroup Y.Q) (k : ℕ) : Z'.WeightHomSpan₂ A' O k ≤ Z.WeightHomSpan₂ A O k :=
  Submodule.span_mono fun l m => ⟨m.1, nr_pr_kappa_of_le_atEveryPrime h (fun σ c => ∀ u ∈ O, c u ∈ O ∧ l (c u) = zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) ^ k * σ • l u) m.2⟩

theorem we_of_le_atEveryPrime (h : Z.IsDominatedByAction A Z' A') (w : Z'.HasWeightsZeroOne₂ A') : Z.HasWeightsZeroOne₂ A := fun O l m => sup_le_sup (wk_le_of_le_atEveryPrime h _ 0) (wk_le_of_le_atEveryPrime h _ 1) (w O l m)

theorem fi_of_le_atEveryPrime (h : Z'.IsDominatedByAction A' Z A) {X : ClosedCurveField p} {t : X.Ω} {S : NodalCurveWithGroup p Y.Q Y.g} (f : Z'.IsBoundedFibreOverLine A' X t S) : Z.IsBoundedFibreOverLine A X t S := by
  refine ⟨f.1, fun v U => ?_, f.2.2⟩
  obtain ⟨V, hV⟩ := h.2 U
  obtain ⟨T, a, b⟩ := f.2.1 v V
  refine ⟨T, a, fun s m => ?_⟩
  obtain ⟨e', a', m', c, d⟩ := b s m
  obtain ⟨e, x, y, z, w⟩ := hV e' a' m'
  exact ⟨e, x, y, z.trans c, w ▸ d⟩

theorem h2_mul₂_atEveryPrime {e f : Z.E} (a : Z.H2 e) (b : Z.H2 f) : Z.H2 (e * f) := by
  have := NodalSurfaceGroup.CircleWithSection.sh_comp (continuous_kappa₂_atEveryPrime e) a b
  simpa [AcAtEveryPrime.H2] using this

end

theorem fibreOfWeightsZeroOne_of_fibreOfStableClass_atEveryPrime : SystemsCocyclesSecondHomologyAtEveryPrime → SystemActionOnSecondHomologyAtEveryPrime → ExactQuotientActionAtEveryPrime → ExtensionDictionaryAtEveryPrime → NoStableClassDictionaryAtEveryPrime → SmoothFibreOfCurveAtEveryPrime → FibreOfStableClassAtEveryPrime → FibreOfWeightsZeroOneAtEveryPrime := by
  intro sy sh qu di dn sm nd p _ Y Z A lo we nr X t ht
  have hj : ∀ q, Z.H2 (Z.j q) := fun q => by
    obtain ⟨h, x, s⟩ := (sy p Y ⊤).1 isOpen_univ
    simpa [AcAtEveryPrime.H2, kappa_j_eq_mulAut_conj_atEveryPrime, (Z.inn 1 q).2] using (sh p Y ⊤ h x s).1 q
  let H : Subgroup Z.E :=
    { carrier := {e | Z.H2 e ∧ Z.H2 e⁻¹}
      mul_mem' := fun a b => ⟨h2_mul₂_atEveryPrime a.1 b.1, by rw [mul_inv_rev]; exact h2_mul₂_atEveryPrime b.2 a.2⟩
      one_mem' := by simpa using hj 1
      inv_mem' := fun a => ⟨a.2, by rw [inv_inv]; exact a.1⟩ }
  have n : Z.HoldsNearOne A (· ∈ A ⊓ H) := nr.imp fun U h e a m => ⟨a, h e a m, h _ (inv_mem a) (inv_mem m)⟩
  obtain ⟨Z', ex, l1, l2⟩ := qu p Y Z _ (lo_of_le_of_nr_mem_atEveryPrime lo inf_le_left (le_inf lo.2.1 (by rintro _ ⟨q, rfl⟩; exact ⟨hj q, map_inv Z.j q ▸ hj _⟩)) n)
  have l3 := le_of_subgroup_le_of_le_atEveryPrime inf_le_left l2
  let φ : Y.Q ≃* Z'.pr.rangeRestrict.ker := (MonoidHom.ofInjective Z'.con.2.1).trans (MulEquiv.subgroupCongr (by rw [MonoidHom.ker_rangeRestrict, ex.1]))
  have hφ : ∀ q, (φ q : Z'.E) = Z'.j q := fun _ => rfl
  have h2 : ∀ e, Z'.H2 e := fun e => by
    obtain ⟨e', m, a, b⟩ := l2.1 e trivial
    have := m.2.1
    rwa [AcAtEveryPrime.H2, a, b] at this
  have w := we_of_le_atEveryPrime l3 we
  by_cases ns : Z'.HasNoStableCyclicClass ⊤
  · obtain ⟨-, -, d1, d2, d3, d4⟩ := di p Y Z' φ ex hφ
    have c : Continuous Z'.pr.rangeRestrict := Z'.con.2.2.subtype_mk _
    have s := Z'.pr.rangeRestrict_surjective
    obtain ⟨S, f, k⟩ := sm p Y Z' φ ex hφ ((CharacterOnH2FromWeights.completeCurveLocalTheorem_holds_atEveryPrime p Y.odd _ _ _ _ _ _ ex.2 c s d1 d2).1 ⟨d3.1 w,
      (CharacterOnH2FromWeights.inertiaChiOnH2Iff_holds_atEveryPrime p Y.odd _ _ _ _ _ _ ⟨ex.2, c, s, d1, d2, d3.1 w⟩).1.2 ⟨⊤, isOpen_univ, fun e _ _ => (d4 e).1 (h2 e)⟩, (dn p Y Z' φ ex hφ).1 ns⟩) X t ht
    exact ⟨S, fi_of_le_atEveryPrime l3 f, fun _ => k⟩
  · obtain ⟨S, f⟩ := nd p Y Z' φ ex hφ w h2 ns X t ht
    exact ⟨S, fi_of_le_atEveryPrime l3 f, fun h => (ns fun x o k => h x o (nr_of_nr_mem_of_nr_atEveryPrime n (nr_pr_kappa_of_le_atEveryPrime l1 (fun _ c => ∃ q, c x ∈ ProcyclicUniformWeights.Cyc (q * x * q⁻¹)) k))).elim⟩

end ProPGrothendieck.SurfaceActionWeightCriterion
