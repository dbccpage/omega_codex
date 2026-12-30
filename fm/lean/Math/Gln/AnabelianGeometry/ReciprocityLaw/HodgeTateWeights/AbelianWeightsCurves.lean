import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.AbelianWeightsFamily
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.AbelianWeightsDuality
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Scalars
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part10

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.AbelianWeights
open Module Filter Topology Motives ProPGrothendieck
open ProPGrothendieck.AbsoluteGenusZero.N (PadicH1OfSubfield CarriesFunctionTo ConstantPreservingAutomorphisms)

theorem exists_common_closure {k k' : Type} [Field k] [IsAlgClosed k] [Field k'] (τ : k' ≃+* k) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω), ∀ (F : Type) [Field F]
      [Algebra k' F] (J : Finset F), IntermediateField.adjoin k' (J : Set F) = ⊤ →
      Algebra.trdeg k' F = 1 →
      ∃ (C : IntermediateField k Ω) (e : F ≃+* C) (t : FW.To k' F ≃+ FW.To k C), Cv C ∅ ∧
        (∀ c, e (algebraMap k' F c) = algebraMap k C (τ c)) ∧
        IntermediateField.adjoin k (e '' J) = ⊤ ∧
        ∀ (s : RingAut F) (x y : FW.To k' F), FW.Ph s.symm.toRingHom x y →
          FW.Ph (e.symm.trans (s.trans e)).symm.toRingHom (t x) (t y) := by
  obtain ⟨Ω, _, _, _, hΩ⟩ := MonodromyTensorLemmas.V.exists_algClosed_trdeg_eq_one k
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, fun F _ _ J hJ hF => ?_⟩
  obtain ⟨_, hτ, hJ, trdeg⟩ := exists_algebra τ hJ
  rw [hF] at trdeg
  obtain ⟨t, ht⟩ := exists_torsionEquiv (k := k') (k' := k) (F := F)
    (by rw [← τ.surjective.range_comp (algebraMap k F)]; exact congrArg _ (funext hτ).symm)
  have closure : Algebra.trdeg k (AlgebraicClosure F) = 1 := by
    rw [← trdeg_add_eq k F, trdeg, trdeg_eq_zero, add_zero]
  obtain ⟨φ⟩ := MonodromyTensorLemmas.V.nonempty_algEquiv_of_trdeg_eq_one closure (hΩ _ closure)
  obtain ⟨C, e, hC⟩ : ∃ (C : IntermediateField k Ω) (_ : F ≃ₐ[k] C), Algebra.IsAlgebraic C Ω :=
    let ι := φ.toAlgHom.comp (IsScalarTower.toAlgHom k F _)
    ⟨_, ι.equivFieldRange,
      .ringHom_of_comp_eq ι.equivFieldRange φ ι.equivFieldRange.injective φ.surjective rfl⟩
  have generate : IntermediateField.adjoin k (e '' J) = ⊤ := by
    rw [← e.fieldRange_eq_top, AlgHom.fieldRange_eq_map, ← hJ, IntermediateField.adjoin_map]
    rfl
  have fg : C.FG := IntermediateField.essFiniteType_iff.1 <| IntermediateField.fg_top_iff.1 <|
    IntermediateField.fg_def.2 ⟨_, J.finite_toSet.image e, generate⟩
  exact ⟨C, e.toRingEquiv, t.trans (Embed.torsionEquiv e),
    ⟨fg, e.trdeg_eq.symm.trans trdeg, IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _, hC,
      Set.finite_empty⟩, fun c => hτ c ▸ e.commutes (τ c), generate, fun s x y h =>
    Embed.pushforward_congr_target e (fun _ => by rfl) (Embed.pushforward_congr_source e (ht _ x y h))⟩

theorem exists_coefficient_of_ringHom {k K V : Type} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {w : ℕ} (L : End k (Fin w → k) →+* End K V)
    (hL : ∀ M, (L M).trace K V = algebraMap k K (M.trace k _)) (B : Matrix (Fin w) (Fin w) K) :
    ∃ B' : End K V, ∀ (c : k) (M : End k (Fin w → k)),
      algebraMap k K c * (B * (LinearMap.toMatrix' M).map (algebraMap k K)).trace =
        (B' * L (c • M)).trace K V := by
  induction B using Matrix.induction_on' with
  | h_zero => exact ⟨0, by simp⟩
  | h_add A B hA hB =>
    obtain ⟨⟨A', hA⟩, B', hB⟩ := And.intro hA hB
    exact ⟨A' + B', fun c M => by simp only [add_mul, mul_add, Matrix.trace_add, map_add, hA, hB]⟩
  | h_std_basis i j x =>
    refine ⟨x • L (Matrix.single i j 1).toLin', fun c => Matrix.toLin'.surjective.forall.2 fun M => ?_⟩
    rw [smul_mul_assoc, map_smul, ← map_mul, hL, mul_smul_comm, map_smul, End.mul_eq_comp,
      ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq, LinearMap.toMatrix'_toLin']
    simp [Matrix.trace_single_mul, mul_left_comm]

variable {p : ℕ} [Fact p.Prime]

theorem exists_equiv_cohomology (kummer : FreeCase.TorsionBasesCyclotomicTwist) {k F : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] [IsAlgClosed F] (m : Nonempty (k →+* PadicAlgCl p)) {r w : ℕ}
    {C : Fin r → IntermediateField k F} (cv : ∀ i, Cv (C i) ∅) {T : Fin r → Type}
    [∀ i, AddCommGroup (T i)] (t : ∀ i, T i ≃+ FW.To k (C i)) {b : (Fin w → ℚ_[p]) →+ ∀ i, T i}
    (hb : IsTorsionBasis b) :
    ∃ E : (Fin w → ℚ_[p]) ≃ₗ[ℚ_[p]] ∀ i, PadicH1OfSubfield p (C i),
      ∀ i (a : ConstantPreservingAutomorphisms k F) (s : RingAut (C i)) (M : End ℚ_[p] (Fin w → ℚ_[p])),
        (∀ z : C i, a.1.1 z = s z) → (∀ v, FW.Ph s.symm.toRingHom (t i (b v i)) (t i (b (M v) i))) →
        ∀ v, CarriesFunctionTo a.1.1 (E v i).1
          (E (((cyclotomicCharacter k p a.1.2 : ℤ_[p]) : ℚ_[p])⁻¹ • M v) i).1 := by
  have H i := kummer p k F (C i) (fun _ b => IsTorsionBasis b) m (cv i) fun _ _ => Iff.rfl
  choose n c hc using fun i => (H i).1
  choose e he using fun i => (H i).2 _ _ (hc i)
  obtain ⟨E, hE⟩ := hb.exists_equiv_pi t hc
  refine ⟨E.trans (.piCongrRight e), fun i a s M ha hM v => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R : End ℚ_[p] (Fin (n i) → ℚ_[p]), ∀ x, CarriesFunctionTo a.1.1 (e i x).1 (e i (R x)).1 := by
    obtain ⟨R, hR⟩ := FreeCase.exists_linearMap_moving_classes (p := p) (cv i) (cv i) a fun z hz => ha ⟨z, hz⟩ ▸ Subtype.prop _
    exact ⟨(e i).symm.toLinearMap ∘ₗ R ∘ₗ (e i).toLinearMap, fun x =>
      (congrArg (CarriesFunctionTo a.1.1 (e i x).1 ·.1) ((e i).apply_symm_apply _)).mpr (hR _)⟩
  have key : E (M v) i = ((cyclotomicCharacter k p a.1.2 : ℤ_[p]) : ℚ_[p]) • R (E v i) :=
    LinearMap.congr_fun (linearMap_eq_of_torsion (c i) (hc i).1 (M := .proj i ∘ₗ E.toLinearMap ∘ₗ M)
      (M' := ((cyclotomicCharacter k p a.1.2 : ℤ_[p]) : ℚ_[p]) • R ∘ₗ .proj i ∘ₗ E.toLinearMap)
      fun v => he i a s ha (E v i) _ (c i (E (M v) i)) (hR _) (by rw [hE, hE]; exact hM v)) v
  change CarriesFunctionTo a.1.1 (e i (E v i)).1 (e i (E _ i)).1
  rw [E.map_smul, Pi.smul_apply, key, inv_smul_smul₀ (PadicInt.coe_ne_zero.2 (Units.ne_zero _))]
  exact hR _

set_option maxHeartbeats 800000 in
theorem exists_cohomology_coefficient (kummer : FreeCase.TorsionBasesCyclotomicTwist) {K k k' Γ : Type} [Field K] [NumberField K]
    [Field k] [Algebra K k] [IsAlgClosure K k] [Field k'] (τ : k' ≃+* k) [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] {π : Γ →* k ≃ₐ[K] k} (hπ : Continuous π)
    {g : Γ → RingAut k'} (hg : ∀ γ c, τ (g γ c) = π γ (τ c)) {X : FW.Fam k'} {w : ℕ}
    {b : (Fin w → ℚ_[p]) →+ X.T} (hb : FW.Fam.Bs b) {u : Γ → X.T →+ X.T}
    (hu : ∀ γ, X.Ga (g γ) (u γ)) {M : Γ → End ℚ_[p] (Fin w → ℚ_[p])}
    (hM : ∀ γ, FW.Fam.On b b (u γ) (M γ)) (B : Matrix (Fin w) (Fin w) ℂ_[p]) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : IsAlgClosed F)
      (C : Fin X.r → IntermediateField k F) (ρ : Γ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C))
      (B' : End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)), MonodromyTensorLemmas.IsSmoothCurveAction C (π ·) ρ ∧ ∀ᶠ γ in 𝓝 1,
        (B * (LinearMap.toMatrix' (M γ)).map (algebraMap _ _)).trace = (B' * ρ γ⁻¹).trace _ _ := by
  have := IsAlgClosure.isAlgClosed K (K := k)
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have := Algebra.IsAlgebraic.trans ℚ K k
  have m : Nonempty (k →+* PadicAlgCl p) := ⟨(IsAlgClosed.lift : k →ₐ[ℚ] _).toRingHom⟩
  obtain ⟨F, _, _, _, embed⟩ := exists_common_closure τ
  choose C e t cv he hJ ht using fun i => embed (X.F i) (X.J i) (X.gen i).1 (X.gen i).2
  have lift (γ i) : ∃ s : RingAut (C i), (∀ c, s (algebraMap k _ c) = algebraMap k _ (π γ c)) ∧
      (∀ z ∈ e i '' X.J i, s z = z) ∧
      ∀ v, FW.Ph s.symm.toRingHom (t i (b v i)) (t i (b (M γ v) i)) := by
    obtain ⟨s, hs, fix, push⟩ := (hu γ).2 i
    have h (z) : (e i).symm.trans (s.trans (e i)) (e i z) = e i (s z) := by simp
    exact ⟨(e i).symm.trans (s.trans (e i)), τ.surjective.forall.2 fun c => by rw [← he, h, hs, he, hg],
      Set.forall_mem_image.2 fun z hz => by rw [h, fix z hz], fun v => ht i s _ _ (hM γ v ▸ push _)⟩
  choose s hs fix push using lift
  have algebraic (i) : Algebra.IsAlgebraic (C i) F := (cv i).2.2.2.1
  choose a ha using fun γ i => FreeCase.exists_ringAut_extending₂ (cv i) (s γ i)
  have constants (γ i c) : a γ i (algebraMap k F c) = algebraMap k F (π γ c) :=
    (ha γ i (algebraMap k _ c)).trans (congrArg Subtype.val (hs γ i c))
  obtain ⟨E, hE⟩ := exists_equiv_cohomology kummer m cv t hb
  obtain ⟨L, -, trace, -, move⟩ := exists_baseChange (p := p) cv m
  let χ (γ : Γ) : ℚ_[p] := (MeasureValuedCocycles.cy p K k (π γ) : ℤ_[p])
  obtain ⟨L, trace, move⟩ : ∃ L : End ℚ_[p] (Fin w → ℚ_[p]) →+* End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C),
      (∀ M, (L M).trace _ _ = algebraMap ℚ_[p] ℂ_[p] (M.trace _ _)) ∧
      ∀ γ i l, CarriesFunctionTo (a γ i) (l i).1 (L ((χ γ)⁻¹ • M γ) l i).1 := by
    refine ⟨L.comp E.conjRingEquiv.toRingHom,
      fun M => (trace _).trans (congrArg _ (LinearMap.trace_conj' M E)),
      fun γ i => move _ i _ fun v => ?_⟩
    have := hE i ⟨(a γ i, (π γ).toRingEquiv), constants γ i⟩ _ _ (ha γ i) (push γ i) (E.symm v)
    rwa [E.apply_symm_apply] at this
  have action : MonodromyTensorLemmas.IsSmoothCurveAction C (π ·) fun γ => L ((χ γ)⁻¹ • M γ) := by
    refine ⟨1, a, fun i => ⟨cv i, fun z hz => ?_⟩, fun γ i => ⟨constants γ i, fun z => ?_, move γ i⟩⟩
    · obtain ⟨z, rfl⟩ : ∃ z' : C i, z' = z := ⟨⟨z, hz⟩, rfl⟩
      simpa [ha] using smooth_of_fixes_generators hπ (hJ i) (hs · i) (fix · i) z
    · change a γ i z ∈ C i ↔ _
      refine ⟨fun hz => ?_, fun hz => ha γ i ⟨z, hz⟩ ▸ Subtype.prop _⟩
      obtain ⟨y, hy⟩ := (s γ i).surjective ⟨_, hz⟩
      exact (a γ i).injective ((ha γ i y).trans (congrArg Subtype.val hy)) ▸ y.2
  obtain ⟨B₀, hB₀⟩ := exists_coefficient_of_ringHom L trace B
  obtain ⟨B', hB'⟩ := exists_dual_coefficient action B₀
  refine ⟨F, _, _, ‹_›, C, _, B', action, hB'.mono fun γ h => .trans ?_ h⟩
  refine .trans ?_ (congrArg (algebraMap ℚ_[p] ℂ_[p] (χ γ) * ·) (hB₀ (χ γ)⁻¹ (M γ)))
  have hχ : χ γ ≠ 0 := PadicInt.coe_ne_zero.2 (Units.ne_zero _)
  rw [map_inv₀]
  exact (mul_inv_cancel_left₀ ((map_ne_zero _).2 hχ) _).symm

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.AbelianWeights
