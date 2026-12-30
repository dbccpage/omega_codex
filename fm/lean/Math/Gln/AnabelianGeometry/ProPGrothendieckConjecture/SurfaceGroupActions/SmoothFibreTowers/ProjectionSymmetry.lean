import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.Pullback

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
theorem eval_pair_smul_of_isHomogeneous {D J : Type} [Field D] {F : MvPolynomial (J ⊕ J) D} {n : ℕ} (h : F.IsHomogeneous n) (c : D) (a b : J → D) : NodalCurveReduction.e2 F (c • a) (c • b) = c ^ n * NodalCurveReduction.e2 F a b := by
  have : Sum.elim (c • a) (c • b) = c • Sum.elim a b := funext fun i => by cases i <;> rfl
  rw [NodalCurveReduction.e2, NodalCurveReduction.e2, this, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (mem_support_iff.1 hd)
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem transcendental_fibre_parameter {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {A X t S} (f : Z.IsBoundedFibreOverLine A X t S) : Transcendental (Qb p) t := by
  have := S.tr
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 f.1
  rwa [← eq_of_heq h]
theorem sy_ker_of_ly {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {G : Type} [Group G] {h : ℕ} {r : Y.Q →* G} {x : Ix h → Y.Q} (ly : IsDeepLayerWithGenerators p Y.g r x) : Y.IsSurfaceSystemOf r.ker x := ⟨ly.2.1, ly.2.2.1⟩
theorem normalisedFormsMoved_of_inputs : SurfaceActionWeightCriterion.SystemsCocyclesSecondHomology → SurfaceActionWeightCriterion.DecompositionLocalConj → SurfaceActionWeightCriterion.FibreAtEachPlace → PeriodMatrixExists → PeriodRigidity → DeepLayerFormTransport → NormalisedFormsMoved := by
  intro sy' lo br amx rig trn p _ Y Z W _ G _ _ h r x t c ly _ we _ _ X t₀ V hV e S S' F F' e1 e2 f f' cs cs'
  obtain ⟨ω, ρ, F₀, -, cz, -⟩ := id cs
  obtain ⟨_, -, am⟩ := amx p Y.Q G Y.g h r x Y.pro ly ⟨_, _, Y.sf⟩
  obtain ⟨A, F₁, a1, a2, a3, a4, -⟩ := am S ω ρ F₀ cz
  have hV' := (W.plc V).2 hV e
  have b := ((br p Y Z W V hV (we V hV).1 (we V hV).2 X t₀ (transcendental_fibre_parameter f)).2 S f _ h x (sy_ker_of_ly ly)).2.1
  have b' := fun S f => ((br p Y Z W _ hV' (we _ hV').1 (we _ hV').2 X t₀ (transcendental_fibre_parameter f)).2 S f _ h x (sy_ker_of_ly ly))
  obtain ⟨u, u0, hu⟩ := rig p Y.Q G Y.g h r x Y.pro ly S S F F₁ b (fun _ _ _ => rfl) cs ⟨_, _, _, _, cz, a1, a2⟩
  obtain ⟨T, ω', ρ', M, k, k0, g, -, cz', m1, m2⟩ := trn p Y Z _ (lo p Y Z W V hV).1 G h r x X t₀ S e 1 ω ρ F₀ A ly f e2 cz a1
  rw [← (lo p Y Z W V hV).2] at g
  have o : ∀ a : ℂ_[p], Z.pr e • a = a := fun a => by rw [e1]; exact one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) a
  have o' : map (Z.pr e : Qb p →+* Qb p) F₀ = F₀ := by rw [e1]; exact map_id F₀
  simp only [o] at m2
  rw [o'] at cz'
  have m3 : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l → (M *ᵥ fun j => l (Z.κ e⁻¹ (x j))) = A *ᵥ (k • l ∘ x) := fun l z => funext fun i => by rw [m2 l z, Matrix.mulVec_smul]; rfl
  have sM : Function.Surjective M.mulVec := fun y => by
    obtain ⟨w, rfl⟩ := a4 y
    obtain ⟨-, s1, s2, -⟩ := (sy' p Y r.ker).2 h x (sy_ker_of_ly ly)
    obtain ⟨ψ, l, z, z1, z2⟩ := (s1 1 0 (by simp) (k⁻¹ • w)).1 (by simp [SeriesGrowthTranscendence.sy])
    have z0 : NodalCurveWithGroup.IsCharacterCocyclePair r.ker (1 : Y.Q → ℂ_[p]) 0 := ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩
    have q := (s2 _ _ _ _ z z0 z1).1
    refine ⟨_, (m3 l ⟨continuousOn_const, z.2.1, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩).trans (by rw [z2, smul_inv_smul₀ k0])⟩
    rw [(z.2.2.2 a ha b hb).2, q ha]
  obtain ⟨-, ⟨F₂, n1⟩, n2⟩ := normalisedPullbacksExist_holds p h _ F₀ M cz.bi sM
  obtain ⟨-, v, -, hv⟩ := n2 F₂ n1
  obtain ⟨-, w, w0, hw⟩ := (normalisedPullbacksExist_holds p h _ F₀ A cz.bi a4).2.2 F₁ a2
  obtain ⟨y, -, hy⟩ := rig p Y.Q G Y.g h r x Y.pro ly T S' F₂ F' (b' T g).2.1 (fun m ζ z => ((b' T g).1 m ζ z).trans ((b' S' f').1 m ζ z).symm) ⟨_, _, _, _, cz', m1, n1⟩ cs'
  refine ⟨y * v * w⁻¹ * k ^ (4 * h - 4) * u, fun l m zl zm => ?_⟩
  rw [hy, eval_pair_smul, hv, m3 l zl, m3 m zm, ← inv_mul_cancel_left₀ w0 (NodalCurveReduction.e2 _ _ _), ← hw, eval_pair_smul_of_isHomogeneous a3, hu, eval_pair_smul]
  ring
end ProPGrothendieck.SurfaceActionLimitTower.J
