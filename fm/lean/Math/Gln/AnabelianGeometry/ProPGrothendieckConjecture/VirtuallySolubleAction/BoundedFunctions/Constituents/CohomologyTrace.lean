import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology Classical
open Matrix in
theorem exists_series_eq_trace_on_cohomology {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
    (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) (k : MulAut O) (kc : Continuous k) (kχ : ∀ y, χ (k y) = χ y) : ∃ t, ∀ (R : Type) [CommRing R] [Nontrivial R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
      (ev : SurfacePowerSeriesRing p h →+* R) ψ, Continuous ev → ψ = ev.toMonoidHom.comp χ → (∃ i, IsUnit (ev (X i))) → ∃ A, IsActionOnCohomology ψ k A ∧ LinearMap.trace _ _ A = ev t := by
  have f2 (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : SurfacePowerSeriesRing p h →+* R) (c : Continuous ev) w : mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w := by
    rw [← mu_eq_zero_iff_exists_cocycle p2 hQ u c, show ev.toMonoidHom.comp χ ∘ x - 1 = ev ∘ X from funext fun i => by simp [u.2.2.2]]
  have kz : ∀ {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ev : SurfacePowerSeriesRing p h →+* R} {c}, c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) → c ∘ k ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) :=
    fun m => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp kc, fun y z => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2, kχ]⟩
  choose α a1 a2 using exists_foxVector p2 hQ u
  let J := of fun i => α (k (x i))
  have cx : ∀ s t (f : SurfacePowerSeriesRing p h), coeff (.single s 1) (f * X t) = if t = s then constantCoeff f else 0 := fun s t f => by
    split_ifs with e
    · simpa [e, X_def] using coeff_add_mul_monomial 0 (.single s 1) f 1
    · exact X_dvd_iff.1 (dvd_mul_left _ _) _ (by simp [e])
  obtain ⟨m, -, m2⟩ := exists_symplecticForm_mulVec_eq_mul (zero_lt_two.trans_le u.2.1.1) J (by
    ext i j
    have := congrArg (coeff (.single j 1)) (a2 (k (x i)))
    rw [kχ, u.2.2.2, add_sub_cancel_left, ← one_mul (X i), cx] at this
    simpa [cx, one_apply, J, -Fintype.sum_sum_type] using this) fun w hw => by
      obtain ⟨c, m, rfl⟩ := (f2 _ (.id _) continuous_id w).1 hw
      exact (f2 _ (.id _) continuous_id _).2 ⟨_, kz m, funext fun i => a1 _ _ _ continuous_id c m⟩
  refine ⟨J.trace - 1 - m, ?_⟩
  rintro R _ _ _ _ _ ev _ ce rfl hu
  have vx : ((fun y => (ev.toMonoidHom.comp χ) y - 1) ∘ x) = ev ∘ X := funext fun i => by simp [u.2.2.2]
  have jk : ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), (c ∘ k) ∘ x = J.map ev *ᵥ (c ∘ x) := fun c m => funext fun i => a1 _ _ _ ce c m
  have mb := character_sub_one_mem_Zc (ψ := ev.toMonoidHom.comp χ) (ce.comp u.2.2.1)
  obtain ⟨-, hA⟩ := koszulMiddleHomologyFree_holds R h (ev ∘ X) hu
  obtain ⟨A, A1, A2, -⟩ := hA (J.map ev) (ev m) (by rw [← vx, ← jk _ mb]; exact funext fun i => by simp [kχ]) fun w => by
    refine LinearMap.congr_fun (f := kaPhi _ ∘ₗ toLin' (J.map ev)) (g := ev m • kaPhi _) ((Pi.basisFun R _).ext fun i => ?_) w
    have := congrArg ev (m2 (Pi.single i 1))
    rw [map_mul, ← symplecticForm_comp_ringHom, ← symplecticForm_comp_ringHom] at this
    convert this using 1
    · exact congrArg (mu _) (funext fun j => by simp)
    · exact congrArg (ev m * mu (ev ∘ X) ·) (funext fun j => by simp [Pi.single_apply, apply_ite ev])
  let r : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) →ₗ[R] SymplecticOrthogonal (ev ∘ X) := ((LinearMap.funLeft R R x).domRestrict _).codRestrict _ fun c => (mem_symplecticOrthogonal_iff _ _).2 ((f2 _ _ ce _).2 ⟨_, c.2, rfl⟩)
  have ri : Function.Injective r := fun c c' e => Subtype.ext (funext fun y => by
    have : ∀ i, c.1 (x i) = c'.1 (x i) := congrFun (congrArg Subtype.val e)
    simp only [a1 y _ _ ce _ c.2, a1 y _ _ ce _ c'.2, this])
  let E := LinearEquiv.ofBijective r ⟨ri, fun w => by
    obtain ⟨c, m, e⟩ := (f2 _ _ ce _).1 ((mem_symplecticOrthogonal_iff _ _).1 w.2)
    exact ⟨⟨c, m⟩, Subtype.ext e⟩⟩
  let F : IR.TwistedFirstCohomology (ev.toMonoidHom.comp χ) ≃ₗ[R] OrthogonalModSpan (ev ∘ X) := Submodule.Quotient.equiv _ _ E (by
    ext w
    simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap, TwistedCoboundaries, Submodule.mem_span_singleton, Submodule.subtype_apply]
    constructor
    · rintro ⟨c, ⟨s, e⟩, rfl⟩
      exact ⟨s, (congrArg (s • ·) vx).symm.trans (congrArg (· ∘ x) e)⟩
    · rintro ⟨s, e⟩
      exact ⟨s • ⟨_, mb⟩, ⟨s, rfl⟩, Subtype.ext ((congrArg (s • ·) vx).trans e)⟩)
  refine ⟨F.symm.conj A, fun c => ⟨⟨_, kz c.2⟩, rfl, ?_⟩, ?_⟩
  · obtain ⟨w, w1, w2⟩ := A1 (r c)
    refine F.symm_apply_eq.2 (w2.trans (congrArg Submodule.Quotient.mk (Subtype.ext (w1.trans (jk _ c.2).symm))))
  · rw [LinearMap.trace_conj', A2, map_sub, map_sub, map_one, AddMonoidHom.map_trace ev]
end ProPGrothendieck.VirtuallySolubleAction
