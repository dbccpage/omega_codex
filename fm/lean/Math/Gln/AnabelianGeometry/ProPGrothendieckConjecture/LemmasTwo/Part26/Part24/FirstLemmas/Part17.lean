import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv LL)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {k : Type} [Field k] {ρ : Qb p → k} {z : Qb p}
theorem exists_algEquiv_over_fixedField_eq_action (km : Z.TowerLayersStatement) (V : OpenSubgroup X.P) {g : X.P} (hg : g ∈ V) : ∃ σ : X.T.KK ≃ₐ[fx (Qb p) X.T.af V.toSubgroup] X.T.KK, ∀ a, σ a = X.T.af g a :=
  ⟨AlgEquiv.ofRingEquiv (f := X.T.af g) fun a => ((km p X V _ rfl).2.2.2.2.2.1 a.1).1 a.2 g hg, fun _ => rfl⟩
theorem mem_openSubgroup_of_fix_fixedField (km : Z.TowerLayersStatement) (V : OpenSubgroup X.P) {e : X.P} (h : ∀ a ∈ fx (Qb p) X.T.af V.toSubgroup, X.T.af e a = a) : e ∈ V := by
  obtain ⟨d, dV, hd⟩ := (km p X V _ rfl).2.2.2.2.1 (AlgEquiv.ofRingEquiv (f := X.T.af e) fun a => h a.1 a.2)
  rwa [X.T.inj (RingEquiv.ext hd : X.T.af e = X.T.af d)]
theorem exists_orderOf_eq_in_deck_group (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (V V' : OpenSubgroup X.P) {n : ℕ} (n0 : n ≠ 0) (e : V'.toSubgroup = Lw V.toSubgroup n) {G : Type} [Group G] (γ : (X.T.KK ≃ₐ[fx (Qb p) X.T.af V.toSubgroup] X.T.KK) →* G)
    (hγ : ∀ σ, γ σ = 1 ↔ ∀ a ∈ fx (Qb p) X.T.af V'.toSubgroup, σ a = a) : ∃ σ, orderOf (γ σ) = n := by
  obtain ⟨d, dV, hd⟩ := (ly p X V n _ n0 rfl).2.2.1
  obtain ⟨σ, hσ⟩ := exists_algEquiv_over_fixedField_eq_action km V dV
  have pw : ∀ (i : ℕ) a, (σ ^ i) a = X.T.af (d ^ i) a := fun i => by
    induction i with
    | zero => intro a; simp
    | succ i ih => intro a; rw [pow_succ, pow_succ, AlgEquiv.mul_apply, ih, hσ, map_mul]; rfl
  have key : ∀ i : ℕ, γ σ ^ i = 1 ↔ n ∣ i := fun i => by
    rw [← map_pow, hγ]
    exact ⟨fun h => (hd i).1 (e ▸ mem_openSubgroup_of_fix_fixedField km V' fun a ma => (pw i a) ▸ h a ma), fun h a ma => by
      rw [pw]; exact ((km p X V' _ rfl).2.2.2.2.2.1 a).1 ma _ (e ▸ (hd i).2 h : d ^ i ∈ V'.toSubgroup)⟩
  exact ⟨σ, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((key n).2 dvd_rfl)) ((key _).1 (pow_orderOf_eq_one _))⟩
section
variable {V V' : OpenNormalSubgroup X.P} {Y T : CurvesPositiveChar.Fn k} {d : Derivation k Y.F Y.F} {r : X.T.KK → Y.F} {K : Dv k Y.F} {d' : Derivation k T.F T.F} {r' : X.T.KK → T.F} {K' : Dv k T.F}
theorem algHom_unique_of_reduction_compat (D : levelReductionData X ρ V.toSubgroup Y d r K) {ψ ψ' : Y.F →ₐ[k] T.F} (h : ∀ a ∈ fx (Qb p) X.T.af V.toSubgroup, X.v a ≤ 1 → ψ (r a) = r' a) (h' : ∀ a ∈ fx (Qb p) X.T.af V.toSubgroup, X.v a ≤ 1 → ψ' (r a) = r' a) : ψ = ψ' :=
  AlgHom.ext fun y => by
    obtain ⟨a, m, l, rfl⟩ := D.1.2.2 y
    rw [h a m l, h' a m l]
theorem exists_algHom_between_level_reductions [IsAlgClosed k] (km : Z.TowerLayersStatement) (tl : LayersOverTameLayer) (rg : CurvesPositiveChar.DeckGroupsReduce) (rc : CurvesPositiveChar.IsConstantResidueMap ρ) (hz : IsPrimitiveRoot z p) (hV : ¬ p ∣ V.toSubgroup.index) (hV' : ¬ p ∣ V'.toSubgroup.index) (le : V'.toSubgroup ≤ V.toSubgroup)
    (D : levelReductionData X ρ V.toSubgroup Y d r K) (D' : levelReductionData X ρ V'.toSubgroup T d' r' K') : ∃ (ψ : Y.F →ₐ[k] T.F) (γ : (X.T.KK ≃ₐ[fx (Qb p) X.T.af V.toSubgroup] X.T.KK) →* T.F ≃ₐ[k] T.F),
      (∀ a ∈ fx (Qb p) X.T.af V.toSubgroup, X.v a ≤ 1 → ψ (r a) = r' a) ∧ CurvesPositiveChar.DerivationExtends (d := d) ψ d' K' ∧ CurvesPositiveChar.IsGaloisCovering ψ ∧ (∀ δ, δ ∈ γ.range ↔ ∀ a, δ (ψ a) = ψ a) ∧
      ∀ σ, CurvesPositiveChar.Fr (γ σ) ∧ (γ σ = 1 ↔ ∀ a ∈ fx (Qb p) X.T.af V'.toSubgroup, σ a = a) ∧ ∀ a ∈ fx (Qb p) X.T.af V'.toSubgroup, X.v a ≤ 1 → γ σ (r' a) = r' (σ a) :=
  let ⟨_, _, gn, _⟩ := km p X V'.toOpenSubgroup _ rfl
  reduction_property_of_levelReductionData rg km tl rc hz V hV D _ T d' r' K' _ gn ((tl p X z V' hz hV').2 _ le_rfl).1 ((tl p X z V' hz hV').2 _ le).2 D'.1 D'.2.1
theorem preservesOrders_of_level_step [IsAlgClosed k] (tx : LevelReducesToLevel) (kM : CurvesPositiveChar.LevelCoveringStatement) (rc : CurvesPositiveChar.IsConstantResidueMap ρ) (hz : IsPrimitiveRoot z p) (hV : ¬ p ∣ V.toSubgroup.index) {n : ℕ} (hn : ¬ p ∣ n) (nk : (n : k) ≠ 0) (e : V'.toSubgroup = Lw V.toSubgroup n)
    (D : levelReductionData X ρ V.toSubgroup Y d r K) (D' : levelReductionData X ρ V'.toSubgroup T d' r' K') {ψ : Y.F →ₐ[k] T.F} (h : ∀ a ∈ fx (Qb p) X.T.af V.toSubgroup, X.v a ≤ 1 → ψ (r a) = r' a) : CurvesPositiveChar.CoveringFullnessCondition ψ n ∧ preservesOrders ψ :=
  have f : CurvesPositiveChar.CoveringFullnessCondition ψ n := tx p X z V hz hV k ρ rc n hn Y d r K D.1 D.2.1 T d' r' K' (e ▸ D'.1) D'.2.1 ψ h
  ⟨f, preservesOrders_of_Fu kM nk f⟩
variable {Kk : Subgroup X.P} {N₁ : Subfield X.T.KK} {Λ : Submodule ℤ_[p] (V.toSubgroup → ℤ_[p])} {Λ' : Submodule ℤ_[p] (V'.toSubgroup → ℤ_[p])}
theorem map_forms_mem_of_level_le (le : V'.toSubgroup ≤ V.toSubgroup) (D : levelReductionData X ρ V.toSubgroup Y d r K) {ψ : Y.F →ₐ[k] T.F} (h : ∀ a ∈ fx (Qb p) X.T.af V.toSubgroup, X.v a ≤ 1 → ψ (r a) = r' a) {M : AddSubgroup Y.F} {M' : AddSubgroup T.F}
    (eM : (M : Set Y.F) = r '' LatticeFormSet X z V.toSubgroup Λ) (eM' : (M' : Set T.F) = r' '' LatticeFormSet X z V'.toSubgroup Λ') (i : ∀ E ∈ Λ, E ∘ Subgroup.inclusion le ∈ Λ') : ∀ m ∈ M, ψ m ∈ M' := fun m hm => by
  obtain ⟨ξ, ⟨E, hE, y, y0, hy, e⟩, rfl⟩ := (Set.ext_iff.1 eM m).1 hm
  by_cases b : ξ ∈ fx (Qb p) X.T.af V.toSubgroup ∧ X.v ξ ≤ 1
  · rw [h _ b.1 b.2]
    exact (Set.ext_iff.1 eM' _).2 ⟨ξ, ⟨_, i E hE, y, y0, fun d => hy (Subgroup.inclusion le d), e⟩, rfl⟩
  · rw [D.2.2.2 _ b, map_zero]; exact M'.zero_mem
theorem deck_map_preserves_forms (km : Z.TowerLayersStatement) (D' : levelReductionData X ρ V'.toSubgroup T d' r' K') (la : IsLogarithmicClassLattice X z Kk N₁ V'.toSubgroup Λ') {M' : AddSubgroup T.F} (eM' : (M' : Set T.F) = r' '' LatticeFormSet X z V'.toSubgroup Λ')
    {σ : X.T.KK ≃ₐ[fx (Qb p) X.T.af V.toSubgroup] X.T.KK} {δ : T.F ≃ₐ[k] T.F} (hδ : ∀ a ∈ fx (Qb p) X.T.af V'.toSubgroup, X.v a ≤ 1 → δ (r' a) = r' (σ a)) : ∀ m ∈ M', δ m ∈ M' := fun m hm => by
  obtain ⟨ξ, ⟨E, hE, y, y0, hy, rfl⟩, rfl⟩ := (Set.ext_iff.1 eM' m).1 hm
  by_cases b : p * X.D y / y ∈ fx (Qb p) X.T.af V'.toSubgroup ∧ X.v (p * X.D y / y) ≤ 1
  · rw [hδ _ b.1 b.2]
    obtain ⟨g, -, hg⟩ := (km p X V.toOpenSubgroup _ rfl).2.2.2.2.1 σ
    have nV' : V'.toSubgroup.Normal := V'.isNormal'
    have mg : ∀ c : V'.toSubgroup, g⁻¹ * c.1 * g ∈ V'.toSubgroup := fun c => by simpa using nV'.conj_mem c.1 c.2 g⁻¹
    have hE' : (fun c : V'.toSubgroup => E ⟨g⁻¹ * c.1 * g, mg c⟩) ∈ Λ' := (la.2 E hE).1 g⁻¹ _ fun c c' h => congrArg E (Subtype.ext (by rw [h, inv_inv]))
    refine (Set.ext_iff.1 eM' _).2 ⟨_, ⟨_, hE', σ y, (map_ne_zero σ).2 y0, fun c => ?_, ?_⟩, rfl⟩
    · have t : X.T.af c.1 (X.T.af g y) = X.T.af g (X.T.af (g⁻¹ * c.1 * g) y) := by
        rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]; congr 2; group
      rw [hg, t, hy ⟨_, mg c⟩, ← hg, ← hg y]
      exact map_smul (σ.restrictScalars (Qb p)) (z ^ (E ⟨_, mg c⟩).appr 1) y
    · rw [map_div₀, map_mul, map_natCast, hg (X.D y), ← H.derivation_action_comm₂, ← hg]
  · rw [D'.2.2.2 _ b, map_zero]; exact M'.zero_mem
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
