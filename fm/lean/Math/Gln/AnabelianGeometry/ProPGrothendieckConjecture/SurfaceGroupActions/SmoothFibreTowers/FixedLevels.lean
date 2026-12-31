import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SharpCountStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalLayerStatements

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField

theorem fix_rel {P : Type} [CommGroup P] {g : ℕ} (α β : Fin g → P) : rel α β = 1 := by
  unfold rel
  apply List.prod_eq_one
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  simp

theorem fix_den {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (t : Multiplicative ℤ_[p] →* G) (ht : IsOpen (t.ker : Set (Multiplicative ℤ_[p]))) (a : Multiplicative ℤ_[p]) :
    t a ∈ Subgroup.zpowers (t (.ofAdd 1)) := by
  let U := (Subgroup.zpowers (t (.ofAdd 1))).comap t
  have hU : IsOpen (U : Set (Multiplicative ℤ_[p])) := Subgroup.isOpen_mono (H₁ := t.ker) (Subgroup.ker_le_comap _ _) ht
  have hc : IsClosed {z : ℤ_[p] | Multiplicative.ofAdd z ∈ U} := (U.isClosed_of_isOpen hU).preimage continuous_ofAdd
  have := PadicInt.denseRange_intCast.induction_on (p := fun z : ℤ_[p] => Multiplicative.ofAdd z ∈ U) a.toAdd hc fun n => by
    refine ⟨n, ?_⟩
    show _ ^ n = _
    rw [← map_zpow, ← ofAdd_zsmul]; simp
  exact this

theorem fix_card {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {h : ℕ} (x : Ix h → O) (hx : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) (N : Subgroup O)
    (hN : ∀ q, q ∈ N ↔ ∀ φ : O →* Multiplicative (ZMod p), IsLocallyConstant φ → φ q = 1) : N.index = p ^ (2 * h) := by
  have hc : Nat.card (Multiplicative (Ix h → ZMod p)) = p ^ (2 * h) := by
    simp [two_mul]
  obtain ⟨t, ⟨hl, ha, hb⟩, -⟩ := hx.2.2 (Multiplicative (Ix h → ZMod p)) (IsPGroup.of_card hc) (fun i => .ofAdd (Pi.single (.inl i) 1)) (fun i => .ofAdd (Pi.single (.inr i) 1)) (fix_rel _ _)
  have ht : ∀ i, t (x i) = .ofAdd (Pi.single i 1) := by
    rintro (i | i)
    · exact congrFun ha i
    · exact congrFun hb i
  let ψ : (Ix h → ZMod p) → (O →* Multiplicative (ZMod p)) := fun c =>
    (AddMonoidHom.toMultiplicative (dotProductBilin (ZMod p) (ZMod p) c).toAddMonoidHom).comp t
  have hψ : ∀ c q, ψ c q = .ofAdd (c ⬝ᵥ (t q).toAdd) := fun _ _ => rfl
  have hψl : ∀ c, IsLocallyConstant (ψ c) := fun c => hl.comp fun v => Multiplicative.ofAdd (c ⬝ᵥ v.toAdd)
  have hk : N = t.ker := by
    ext q
    rw [hN, MonoidHom.mem_ker]
    constructor
    · intro H
      apply Multiplicative.toAdd.injective
      funext i
      have := H _ (hψl (Pi.single i 1))
      rw [hψ] at this
      simpa using this
    · intro H φ hφ
      have hp : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
      have : φ = ψ fun i => (φ (x i)).toAdd := (hx.2.2 _ hp (φ ∘ x ∘ .inl) (φ ∘ x ∘ .inr) (fix_rel _ _)).unique ⟨hφ, rfl, rfl⟩
        ⟨hψl _, by funext i; simp [hψ, ht], by funext i; simp [hψ, ht]⟩
      rw [this, hψ, H]; simp
  have hs : t.range = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    have : v = ∏ i, t (x i) ^ (v.toAdd i).val := by
      apply Multiplicative.toAdd.injective
      funext j
      simp only [ht, toAdd_prod, toAdd_pow, toAdd_ofAdd, Finset.sum_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [this]
    exact Subgroup.prod_mem _ fun i _ => t.range.pow_mem ⟨_, rfl⟩ _
  rw [hk, Subgroup.index_ker, hs, Subgroup.card_top, hc]

theorem fix_lev (h1 : NodalCurveReduction.DeepLayerStatement) (h2 : NodalCurveReduction.InertiaAtMarkedPoint) (h3 : NodalCurveReduction.NodalLayerExists) (h4 : NodalCurveReduction.NodalLayerPointsFunctions) (h5 : NodalCurveReduction.NodalLayerDegrees) (h6 : NodalCurveReduction.NodalLayerChowForm) {p : ℕ} [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {G : Type} [Group G] [Fintype G] {h : ℕ}
    (r : Y.Q →* G) (x : Ix h → Y.Q) (hL : IsDeepLayerWithGenerators p Y.g r x) (S : NodalCurveWithGroup p Y.Q Y.g) (ω' : _) (ρ : G →* _) (F : _) (hz : IsLayerChowData (h := h) S r ω' ρ F) :
    ∃ (X : NodalCurveReduction.NodalCurve (Qb p)) (A : X.Ac G) (ω : Fin h → X.Fn), X.G.IsConnectedGraph ∧ X.G.IsConnectedWithoutBridges ∧ NodalCurveReduction.NodalCurve.FormTupleCondition ω ∧ NodalCurveReduction.NodalCurve.IsChowForm₂ ω F ∧ X.G.eu = 2 * h - 2 ∧ (∀ v, 0 < X.G.dg v) ∧
      (∀ γ i, A.F γ (ω i) = ∑ j, ρ γ j i • ω j) ∧ (∀ i, ∃ η, A.H (r (S.y (i, true) (.ofAdd 1))) η = η) ∧
      ∀ δ η, A.H δ η = η → ∃ i u, δ ∈ Subgroup.zpowers (r (u * S.y (i, true) (.ofAdd 1) * u⁻¹)) := by
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  obtain ⟨L⟩ := h3 p Y.Q G Y.g h r x Y.pro hL S
  obtain ⟨-, -, -, d1⟩ := h4 p Y.Q G Y.g h r x Y.pro hL S L
  obtain ⟨⟨cn, -, eu, -⟩, -, d2⟩ := h5 p Y.Q G Y.g h r x Y.pro hL S L
  obtain ⟨ω, rfl, bs, ch⟩ := (h6 p Y.Q G Y.g h r x Y.pro hL S L).2 _ ρ F hz
  obtain ⟨hs, ho, -, -, dp⟩ := hL
  have pl : ∀ b, IsPlaceTrivialOnConstants ℚ_[p] (S.P b) := fun b => (S.marking₂ b).1.1
  refine ⟨L.X, L.A, ω, cn, (h1 _ p L.X G L.A cn (eu ▸ dp)).1, bs, ch, eu, fun w => ?_, fun γ i => ?_, fun i => ?_, fun δ η hη => ?_⟩
  · obtain ⟨f, v, rfl⟩ := L.sur w
    rw [d2]
    have := S.stb v
    have h0 : 0 < {γ | L.A.V γ (L.cm f v) = L.cm f v}.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨1, by rw [Set.mem_ofPred_eq, map_one]; rfl⟩
    exact mul_pos (by exact_mod_cast h0) (by omega)
  · obtain ⟨q, rfl⟩ := hs γ
    funext w
    obtain ⟨f, v, rfl⟩ := L.sur w
    apply (L.em f v).toRingHom.injective
    have e := congrFun (hz.ac q i f) v
    have hu : algebraMap ℚ_[p] S.X.Ω (S.u v : ℤ_[p]) ≠ 0 := by
      rw [map_ne_zero, PadicInt.coe_ne_zero]; exact (S.u v).ne_zero
    apply mul_left_cancel₀ hu
    show _ * L.em f v _ = _ * L.em f v _
    rw [L.ac]
    refine e.trans ?_
    simp [Finset.sum_apply, NodalCurveReduction.NodalLayer.sc, NodalCurveReduction.NodalLayer.fn, Finset.mul_sum]
  · obtain ⟨η, hη, -⟩ := (L.nd _ _).2 ⟨1, i, Sym2.eq_swap⟩
    refine ⟨η, L.X.inj ?_⟩
    obtain ⟨s, hs1, hs2, hs3⟩ := ((h2 p Y.Q Y.g S (i, true) Y.pro).2 _).2 ⟨.ofAdd 1, rfl⟩
    refine (L.A.ph _ η).trans ?_
    rw [hη, (d1 _ _ _ (pl _)).2.1, (d1 _ _ _ (pl _)).2.2.1 _ _ _ (pl _)]
    exact ⟨rfl, s, hs1, by rw [hs3]; simp, hs2⟩
  · obtain ⟨f, i, e⟩ := (L.nd _ _).1 ⟨η, rfl, rfl⟩
    have hP : L.A.P δ (L.pt f (S.vx (i, true)) (S.P (i, true))) = L.pt f (S.vx (i, true)) (S.P (i, true)) := by
      rcases Sym2.eq_iff.1 e with ⟨-, e⟩ | ⟨e, -⟩
      · have := L.A.ι δ η
        rw [hη] at this
        rw [← e]
        exact (L.A.ph δ _).symm.trans (congrArg L.X.nd this.symm)
      · rw [← e]
        exact (L.A.ph δ _).symm.trans (congrArg L.X.nd hη)
    obtain ⟨q, rfl⟩ := hs δ
    rw [(d1 _ _ _ (pl _)).2.1, (d1 _ _ _ (pl _)).2.2.1 _ _ _ (pl _)] at hP
    obtain ⟨-, s, hs1, hs2, hs3⟩ := hP
    obtain ⟨a, ha⟩ := ((h2 p Y.Q Y.g S (i, true) Y.pro).2 _).1 ⟨s, hs1, hs3, rfl⟩
    refine ⟨i, f, ?_⟩
    let t : Multiplicative ℤ_[p] →* G := r.comp ((MulAut.conj f).toMonoidHom.comp (S.y (i, true)))
    have hc : Continuous fun a => f * S.y (i, true) a * f⁻¹ := (continuous_const.mul (S.marking₂ _).2.1).mul continuous_const
    have := fix_den t (ho.preimage hc) a
    have e2 : r q = t a := by
      show _ = r (f * S.y (i, true) a * f⁻¹)
      rw [ha, map_mul, ← hs2]; simp
    rw [e2]; exact this

theorem j_fix : FixedPointElementsNodalImage → NodalCurveFixedElements → NodalCurveReduction.DeepLayerStatement → NodalCurveReduction.InertiaAtMarkedPoint → NodalCurveReduction.NodalLayerExists → NodalCurveReduction.NodalLayerPointsFunctions → NodalCurveReduction.NodalLayerDegrees → NodalCurveReduction.NodalLayerChowForm → ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p), FrattiniSeriesNonzeroCase p Y.Q (tp Y.a) (tp Y.b) := by
  intro ha hn h1 h2 h3 h4 h5 h6 p _ Y _ G _ _ r h x S ρ F hF hz hk
  have H := fun l => (hz l).2.elim fun ω hω => fix_lev h1 h2 h3 h4 h5 h6 Y (r l) (x l) (hF.2 l).1 S ω (ρ l) (F l) hω
  have h2h : ∀ l, 2 ≤ h l := fun l => (hF.2 l).1.2.2.1.elim fun _ e => e.2.1
  refine ⟨S.k, fun i => S.y (i, true) (.ofAdd 1), ⟨⟨0, Nat.pos_of_ne_zero hk⟩, fun e => ?_⟩, Eventually.of_forall fun l => ⟨fun i => ?_, fun q hq => ?_⟩⟩
  · have := (S.marking₂ _).2.2.1 (e.trans (map_one _).symm)
    simp at this
  · obtain ⟨X, A, ω, cn, cq, bs, ch, -, -, ac, fx, -⟩ := H l
    obtain ⟨η, hη⟩ := fx i
    exact (ha _ X _ ω cn cq (h2h l) bs _ A _ _ _ ch ac).1 η hη
  · obtain ⟨X, A, ω, cn, cq, bs, ch, eu, dg, ac, -, st⟩ := H (l + 1)
    obtain ⟨⟨s0, -, ⟨x', -, sf⟩, e0, d0⟩, -, fr⟩ := hF.2 l
    obtain ⟨s1, -, -, e1, d1⟩ := (hF.2 (l + 1)).1
    let φ : G (l + 1) →* G l := (r (l + 1)).liftOfSurjective s1 ⟨r l, (hz l).1⟩
    have hφ : ∀ q, φ (r (l + 1) q) = r l q := fun q => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
    have sφ : Function.Surjective φ := fun γ => (s0 γ).elim fun q e => ⟨_, (hφ q).trans e⟩
    let t : (r l).ker →* G (l + 1) := (r (l + 1)).comp (r l).ker.subtype
    have hr : φ.ker = t.range := by
      ext γ
      obtain ⟨q, rfl⟩ := s1 γ
      rw [MonoidHom.mem_ker]
      exact ⟨fun e => ⟨⟨q, (hφ q).symm.trans e⟩, rfl⟩, fun ⟨o, e⟩ => e ▸ (hφ o).trans o.2⟩
    have hc : Nat.card φ.ker = p ^ (2 * h l) := by
      rw [hr, ← Subgroup.index_ker]
      exact fix_card x' sf _ fr
    have el : NodalCurveReduction.IsElementaryAbelianQuotient p ⊥ φ.ker := by
      rw [hr]
      rintro _ ⟨a, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← map_pow]
        refine Subgroup.mem_bot.2 ((fr (a ^ p)).2 fun χ _ => ?_)
        rw [map_pow]
        apply Multiplicative.toAdd.injective
        simp
      · rintro _ ⟨b, rfl⟩
        rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
        refine Subgroup.mem_bot.2 ((fr (a * b * a⁻¹ * b⁻¹)).2 fun χ _ => ?_)
        simp
    have hi : (r (l + 1)).ker.index = p ^ (2 * h l) * (r l).ker.index := by
      rw [Subgroup.index_ker, Subgroup.index_ker, MonoidHom.range_eq_top.2 s1, MonoidHom.range_eq_top.2 s0, Subgroup.card_top, ← hc, ← MonoidHom.range_eq_top.2 sφ,
        ← Subgroup.index_ker, Subgroup.card_mul_index]
    have eu' : X.G.eu = p ^ (2 * h l) * ((2 * h l : ℕ) - 2) := by
      rw [eu, e1, hi]
      generalize Y.g - 1 = n at e0
      have : (h l : ℤ) = (r l).ker.index * n + 1 := by exact_mod_cast e0
      push_cast
      rw [this]; ring
    rcases hn _ X _ ω cn cq (h2h _) bs p (2 * h l) _ _ φ A _ _ d1.2.2.2.1 sφ el hc (by exact_mod_cast d0) eu' dg ch ac _ hq with e | ⟨η, δ, hη, e⟩
    · exact ⟨⟨0, Nat.pos_of_ne_zero hk⟩, 1, by rw [← hφ q, e, φ.map_one]; exact one_mem _⟩
    · obtain ⟨i, u, n, rfl⟩ := st δ η hη
      exact ⟨i, u, n, by rw [← hφ q, ← e]; simp only [map_zpow, hφ]⟩
end ProPGrothendieck.SurfaceActionLimitTower.J
