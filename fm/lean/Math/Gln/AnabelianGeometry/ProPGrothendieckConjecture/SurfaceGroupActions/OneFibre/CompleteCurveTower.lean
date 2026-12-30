import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.GeometricPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.InnerAutomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M

theorem exists_completeCurve_tower_lifts {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {F k : Type} [Field F] [CharZero F] [Field k] [CharZero k] [IsAlgClosed k] [Algebra F k] [Algebra.IsAlgebraic F k]
    (η : k →+* Qb p) {R : (k ≃ₐ[F] k) → (Y.Q → Y.Q) → Prop} (hR : SurfaceActionLimitTower.IsCompleteCurveOuterAction p R) : ∃ (T : BranchedGaloisCover k Y.Q) (B : Finset T.KK), T.IsFreeOnPlacesWithGenus Y.g ∧ adjoin k B = fx k T.af ⊤ ∧
      ∃ c : Finset k, ∀ σ : k ≃ₐ[F] k, (∀ a ∈ c, σ a = a) → ∀ κ : MulAut Y.Q, R σ κ → ∃ τ, T.LiesOverWithActionFixing σ τ κ B := by
  obtain ⟨Ω, _, _, _, M, θ, h, hC, h1, h2, h3, h4⟩ := hR
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have hn := Ge_normal₃ M
  have hq : IsStableUnramifiedProPQuotient M ∅ p h := ⟨h1, h2, h3.ge, h3 ▸ normal_map_Nu M ∅ p⟩
  obtain ⟨ι, hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  obtain ⟨T, ε, t1, t2, t3, t4⟩ := exists_tower_embedding_compatible_with_automorphisms Y η ι.toRingEquiv hC hq h3
  replace t2 : ∀ c, ε (algebraMap _ _ c) = θ c := fun c => (t2 c).trans (hι c)
  obtain ⟨B, hB, -⟩ := liftsDifferByInner_of_towerGaloisCorrespondence p k Y.Q (tp Y.a) (tp Y.b) (ga_holds₂ k Y.Q) T
  have hf : ∀ z ∈ B, ∀ d, T.af d z = z := fun z hz d => ((ga_holds₂ k Y.Q T).1 _ _).1 (hB ▸ subset_adjoin _ _ hz) d (Subgroup.mem_top _)
  have c2 : IsOpen {s : Ω ≃ₐ[M] Ω | ∀ z ∈ B, s (ε z) = ε z} := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun z _ => isOpen_stabilizer_algEquiv M _
  obtain ⟨c, hc⟩ := c2.isClosed_compl.isCompact.elim_finite_subcover (fun y : k => {s : Ω ≃ₐ[M] Ω | s (θ y) ≠ θ y})
    (fun y => isLocallyConstant_algEquiv_apply₄ (θ y) {w | w ≠ θ y}) fun s hs => by
      by_contra a1
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at a1
      have a4 : s ∈ ProPGrothendieck.Ge M := (mem_Ge_iff_fixes_algebraic M s).2 fun x hx => by
        have := a1 (ι.symm ⟨x, mem_algebraicClosure_iff.2 hx⟩)
        simpa [← hι] using this
      exact hs fun z hz => (t3 ⟨s, a4⟩ z).symm.trans (by rw [hf z hz])
  refine ⟨T, B, t1, hB, c, fun σ hσ κ hκ => ?_⟩
  let cj : (Ω ≃ₐ[M] Ω) → ProPGrothendieck.Ge M → ProPGrothendieck.Ge M := fun s u => ⟨s * u.1 * s⁻¹, hn.conj_mem _ u.2 s⟩
  obtain ⟨s, hs⟩ := restrictToConstants_surjective₂ M hC.2.2.1 ((ι.symm.trans σ).trans ι)
  have b3 : ∀ y, θ (σ y) = s (θ y) := fun y => by
    rw [← hι, ← hι, ← restrictToConstants_apply, hs]
    simp
  obtain ⟨q, b4⟩ := h4 s σ _ b3 hκ
  obtain ⟨u, rfl⟩ := h2 q
  have b5 : (∀ y, (u⁻¹.1 * s) (θ y) = θ (σ y)) ∧ ∀ v, h (cj (u⁻¹.1 * s) v) = κ (h v) := ⟨fun y => by
    show u⁻¹.1 (s (θ y)) = θ (σ y)
    rw [← b3]
    exact (mem_Ge_iff_fixes_algebraic M _).1 u⁻¹.2 _ ((Algebra.IsAlgebraic.isAlgebraic _).algHom θ), fun v => by
    have : cj (u⁻¹.1 * s) v = u⁻¹ * cj s v * u := Subtype.ext (by simp [cj, mul_assoc])
    rw [this, map_mul, map_mul, b4 v (cj s v) rfl, map_inv]
    group⟩
  generalize u⁻¹.1 * s = s' at b5
  obtain ⟨τ, hτ⟩ := t4 s'
  refine ⟨τ, fun c => ε.injective ?_, fun d z => ε.injective ?_, fun z hz => ε.injective ?_⟩
  · rw [hτ, t2, t2]
    exact b5.1 c
  · obtain ⟨v, rfl⟩ := h2 d
    rw [hτ, t3, ← b5.2 v, t3, hτ]
    simp [cj]
  · rw [hτ]
    by_contra hz'
    obtain ⟨y, hy, a⟩ := Set.mem_iUnion₂.1 (hc (show s' ∈ _ᶜ from fun a => hz' (a z hz)))
    exact a ((b5.1 y).trans (by rw [hσ y hy]))
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
