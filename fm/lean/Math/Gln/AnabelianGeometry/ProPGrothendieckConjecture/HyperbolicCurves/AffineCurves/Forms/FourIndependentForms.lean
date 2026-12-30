import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.KernelLemma.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Descent

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q}

theorem vanishes_at_trivial_character (wa : RingLawsAndGerms) (vn : SmallGrowthVanishing) (cn : FreeLineConnected) (hp : p ≠ 2) (hr : 1 ≤ r) (fr : Fr p O x) {l : Q → ℂ_[p]} (hb : IsBoundedHom O l) (fe : HasMinimalKernel O l) {θ : ℝ} (hθ : θ < 1)
    {ρ : CharacterSpace₂ p O → ℂ_[p]} (w : IsAnalyticAlongLineWithGrowth l θ ρ) (h : HoldsOffThinTorsionSet fun ζ => ρ ζ = 0) (ζ : CharacterSpace₂ p O) (e : ∀ u ∈ O, ζ.1 u = 1) : ρ ζ = 0 := by
  obtain ⟨δ, dl, d0, h⟩ := h
  obtain ⟨a, b⟩ := (wa p Q O r x hp hr fr).2 l hb
  have tr : Tr ζ := ⟨0, fun u hu => by simp [e u hu]⟩
  have w' : IsAnalyticAlongLineWithGrowth l (0 + θ) (δ * ρ) := ((b 0 δ (a δ dl)).1 θ ρ w).1
  have z := vn p Q O r x hp hr fr l _ _ hb (by rwa [zero_add]) w' fun ξ t => by
    by_cases c : δ ξ = 0
    · simp [c]
    · simp [h ξ t c]
  obtain ⟨f, hf, -⟩ := ((b 0 δ (a δ dl)).2.2 ζ tr).1
  obtain ⟨g, hg, -⟩ := ((b θ ρ w).2.2 ζ tr).1
  have m := ((((b 0 δ (a δ dl)).2.2 ζ tr).2 f hf).2.2 ρ g hg).2
  have p1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have o : IsGermAt l ζ (δ * ρ) 0 := ⟨⟨0, fun k => by simp⟩, fun y ψ hy hψ => by
    rw [z 0 y ψ ⟨by simpa using hy.le.trans p1, fun u hu => ?_⟩]
    · simp [sv]
    · have n : ‖y * l u‖ ≤ (p : ℝ)⁻¹ := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hb.2 u hu)).trans hy.le
      have := exp_mul_intCast_eq_zpow ex_holds₂ hp n ((p ^ (0 + 2) : ℕ) : ℤ)
      rw [hψ u hu, e u hu, one_mul, ← zpow_natCast, ← this]
      congr 1
      push_cast
      ring⟩
  have q := (((b _ _ w').2.2 ζ tr).1).unique m o
  have f0 : f ≠ 0 := fun c => d0 ((cn p Q O r x hp hr fr).2.2 l hb fe δ dl ζ tr (c ▸ hf))
  have := (((b θ ρ w).2.2 ζ tr).2 g hg).2.1
  rw [← this, (mul_eq_zero.1 q).resolve_left f0, map_zero]

theorem holdsOffThinTorsionSet_and (cn : FreeLineConnected) (hp : p ≠ 2) (hr : 1 ≤ r) (fr : Fr p O x) {R S : CharacterSpace₂ p O → Prop} (a : HoldsOffThinTorsionSet R) (b : HoldsOffThinTorsionSet S) : HoldsOffThinTorsionSet fun ζ => R ζ ∧ S ζ := by
  obtain ⟨δ, d1, d2, d3⟩ := a
  obtain ⟨ε, e1, e2, e3⟩ := b
  have := (cn p Q O r x hp hr fr).1
  refine ⟨δ * ε, mul_mem d1 e1, fun c => ?_, fun ζ t h => ⟨d3 ζ t (left_ne_zero_of_mul h), e3 ζ t (right_ne_zero_of_mul h)⟩⟩
  rcases mul_eq_zero.1 (show (⟨δ, d1⟩ * ⟨ε, e1⟩ : AnalyticFunctionAlgebra₂ p O) = 0 from Subtype.ext c) with h | h
  · exact d2 (congrArg Subtype.val h)
  · exact e2 (congrArg Subtype.val h)

omit [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem exists_character_inversion : ∃ i : CharacterSpace₂ p O → CharacterSpace₂ p O, ∀ ψ, (i ψ).1 = ψ.1⁻¹ ∧ ∀ u, (i ψ).1 u = ψ.1 u⁻¹ := by
  have e : ∀ (ψ : CharacterSpace₂ p O) u, ψ.1 u⁻¹ = (ψ.1 u)⁻¹ := fun ψ u => by
    by_cases h : u ∈ O
    · have := (ψ.2.1.2.2.2 u h _ (inv_mem h)).1
      rw [mul_inv_cancel, ψ.2.1.2.2.1] at this
      exact eq_inv_of_mul_eq_one_right this.symm
    · rw [ψ.2.2 u h, ψ.2.2 u⁻¹ (by simpa using h), inv_zero]
  refine ⟨fun ψ => ⟨fun u => ψ.1 u⁻¹, ⟨ψ.2.1.1.comp continuous_inv.continuousOn fun u hu => inv_mem hu, continuousOn_const, by simpa using ψ.2.1.2.2.1,
    fun a ha b hb => ⟨?_, by simp⟩⟩, fun u hu => ψ.2.2 _ (by simpa using hu)⟩, fun ψ => ⟨funext (e ψ), fun _ => rfl⟩⟩
  simp only [mul_inv_rev]
  rw [(ψ.2.1.2.2.2 _ (inv_mem hb) _ (inv_mem ha)).1, mul_comm]

theorem four_independent_forms (co : RestrictionCompositionFormRules) (zz : InfiniteZerosVanishing) (we : WeightsZeroAndOne₂) (hp : p ≠ 2) {X : ClosedCurveField p} (A : Cu X Q) (tg : A.IsProPGroupOfCurve₂) (O : OpenNormalSubgroup Q)
    (h : ∀ (V : Fin 4 → A.P) (a : Fin 4 → Qb p), (∀ i j, A.AreConjugatePlaces₂ O.toSubgroup (V i) (V j) → a i = a j) → ∃ G, A.Lw O.toSubgroup G ∧ ∀ i, X.ev (V i) G = a i) : A.HasRank₂ O.toSubgroup 4 := by
  classical
  obtain ⟨m, n, e, l, G, -, sp, -, hl, -⟩ := we p X hp Q A tg O
  have C := (co p X hp A.t A.B A.J Q A.π A.mp O.toOpenSubgroup).2
  have b0 : A.bz 1 0 = 0 := by simpa using (C 1 0 (d1_zero _)).2.1 1 0 (d1_zero _)
  have K : ∀ f ∈ Submodule.span (Qb p) (Set.range G), ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 c ∧ ∀ V, A.bz 1 c V = X.ev V f := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨i, rfl⟩ := hf; exact ⟨l i, (hl i).1.1, (hl i).2⟩
    | zero => exact ⟨0, d1_zero _, fun V => by rw [b0, bas_ev_zero ev_holds₂ hp V.2.1]; simp⟩
    | add f g hf hg a b =>
      obtain ⟨c, c1, c2⟩ := a
      obtain ⟨d, d1, d2⟩ := b
      refine ⟨(1 : ℂ_[p]) • c + d, d1_lin 1 c1 d1, fun V => ?_⟩
      rw [bas_ev_add ev_holds₂ hp V.2.1 (((sp f).2 hf).2.1 V) (((sp g).2 hg).2.1 V)]
      have := congrFun ((C 1 c c1).2.1 1 d d1) V
      refine this.trans ?_
      have a := c2 V
      have b := d2 V
      simp only [Cu.bz] at a b
      simp [a, b, UniformSpace.Completion.coe_add]
    | smul s f hf a =>
      obtain ⟨c, c1, c2⟩ := a
      refine ⟨(s : ℂ_[p]) • c + 0, d1_lin _ c1 (d1_zero _), fun V => ?_⟩
      have k := bas_ev_c_mul ev_holds₂ hp V.2.1 s (((sp f).2 hf).2.1 V)
      rw [Algebra.smul_def s f]
      refine (congrFun ((C 1 c c1).2.1 s 0 (d1_zero _)) V).trans (Eq.trans ?_ (congrArg _ k.symm))
      have a := c2 V
      simp only [Cu.bz] at a b0
      simp [a, b0, UniformSpace.Completion.coe_mul]
  have I := (zz p X hp A.t A.B A.mp.rc.1 A.mp.rc.2.1).2.1
  let z := I.natEmbedding
  choose W _ hW using fun k : Fin 4 => (z k).2
  have nc : ∀ i j, A.AreConjugatePlaces₂ O.toSubgroup (W i) (W j) → i = j := by
    rintro i j ⟨s, hs, e⟩
    have a := bas_ev_smul ev_holds₂ hp (W i).2.1 s (W i).2.2.1
    rw [e, bas_res_eq_one.2 (A.mp.rc.2.2.1 hs.1), mem_pointwiseFixer_iff₂.1 (A.mp.ft hs.1) _ rfl, hW, hW] at a
    exact Fin.ext (z.injective (Subtype.ext a.symm))
  choose g g1 g2 using fun k : Fin 4 => h W (Pi.single k 1) fun i j c => by rw [nc i j c]
  choose c c1 c2 using fun k => K (g k) ((sp _).1 (g1 k))
  refine ⟨c, c1, Fintype.linearIndependent_iff.2 fun a ha i => ?_⟩
  have := congrFun ha (W i)
  simp only [Finset.sum_apply, Pi.smul_apply, c2, g2, smul_eq_mul, Pi.zero_apply] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj.symm]) (by simp)] at this
  simpa using this
end

theorem independentForms_statement_of_curveDuality (hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (ri : RowsStatement) (we : WeightsZeroAndOne₂) (i4 : I4) (du : CurveDuality) (fa : FreeLinesZeroAndDoubleZero) : PP := by
  obtain ⟨ec', wa, -, vn, cn, -, -, co, zz, -⟩ := hP
  intro p _ X hp Q _ _ _ _ _ _ A tg na cs
  obtain ⟨N₁, h₁⟩ := i4 p X hp Q A tg na cs
  obtain ⟨N₂, h₂⟩ := du p X hp Q A tg na cs
  refine ⟨N₁ ⊓ N₂, fun O hO r x ch hr fr A₀ rk th => ?_⟩
  obtain ⟨M, dt, ds⟩ := h₂ O (fun u hu => (hO hu).2) r x ch hr fr
  have nm : O.Normal := ⟨fun u hu g => (ch (MulAut.conj g) (by
    show Continuous fun u => g * u * g⁻¹
    fun_prop) u).2 hu⟩
  have r4 : A.HasRank₂ O 4 := four_independent_forms co zz we hp A tg ⟨⟨O, fr.1⟩, nm⟩ (h₁ O (fun u hu => (hO hu).1) r x ch hr fr).2
  obtain ⟨E1, -, -, E, -⟩ := ec' p Q O r x hp hr fr
  have z1 : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 0 := d1_zero O
  obtain ⟨ι, hι⟩ := (E1 1).1 (by simp)
  have e1 : Set.EqOn ι.1 1 O := ((E 1 0 z1).2.2.2 ι.1 0 ι.2.1 hι rfl).1
  obtain ⟨i, hi⟩ := exists_character_inversion (p := p) (O := O)
  have hx : ∀ j, x j ∈ O := fun j => by
    obtain ⟨z, hz, -⟩ := fr.2.2
    exact hz j ▸ (z j).2
  have C := fun B : Cu X Q => (co p X hp B.t B.B B.J Q B.π B.mp ⟨O, fr.1⟩).2
  have R := fun B : Cu X Q => ri p X hp Q B O r x hr fr
  have Y : ∀ (B : Cu X Q) (ψ : CharacterSpace₂ p O) V, Set.EqOn ψ.1 1 O → B.yv O x ψ.1 V = B.yv O x 1 V := fun B ψ V h => funext fun j => by
    have a := E ψ.1 (Pi.single j 1) ψ.2.1
    exact congrFun ((C B _ _ a.1).1 _ _ h ((E 1 _ z1).2.2.2 _ _ a.1 (funext fun k => h (hx k)) a.2.1).2) V
  have D : ∀ (B : Cu X Q) ψ w V, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → B.bz ψ (ec O x ψ w) V = B.yv O x ψ V ⬝ᵥ w := fun B ψ w V h => by
    rw [(R B).2.1 ψ _ V (E ψ w h).1, (E ψ w h).2.1]
  have F : ∀ (B : Cu X Q) ψ V, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → ∀ w ∈ B.Fi O x ψ, B.yv O x ψ V ⬝ᵥ w = 0 := fun B ψ V h w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw => rw [← D B ψ w V h, hw]; rfl
    | zero => simp
    | add _ _ _ _ a b => rw [dotProduct_add, a, b, add_zero]
    | smul _ _ _ a => rw [dotProduct_smul, a, smul_zero]
  have Z : ∀ (B : Cu X Q) w, InfinitelyManyParameterValues X B.t B.B (fun V => B.yv O x 1 V ⬝ᵥ w = 0) → B.bz 1 (ec O x 1 w) = 0 := fun B w h =>
    (zz p X hp B.t B.B B.mp.rc.1 B.mp.rc.2.1).1 _ ((C B _ _ (E 1 w z1).1).2.2.1 rfl) (Set.Infinite.mono (by
      rintro z ⟨V, a, b⟩
      exact ⟨V, (D B 1 w V z1).trans a, b⟩) h)
  have key : ∀ V W l, IsBoundedHom O l → HasMinimalKernel O l → A₀.HasZeroOfOrderAtLeast O l V 1 → A.HasZeroOfOrderAtLeast O (-l) W 2 → A₀.yv O x 1 V ⬝ᵥ (M.map (·.1 ι) *ᵥ A.yv O x 1 W) = 0 := fun V W l hb fe a b => by
    have hb' : IsBoundedHom O (-l) := ⟨by simpa using d1_lin (-1) hb.1 z1, fun u hu => by simpa using hb.2 u hu⟩
    obtain ⟨w1, w2⟩ := (wa p Q O r x hp hr fr).2 l hb
    have u1 := fun j => ((R A₀).2.2.2 l hb).2 V 1 j one_pos a
    have u2 := fun j => (((wa p Q O r x hp hr fr).2 _ hb').2 _ _ (((R A).2.2.2 _ hb').2 W 2 j two_pos b)).2.1 i fun ψ => (hi ψ).2
    rw [neg_neg] at u2
    have S : ∀ θ (f : Fin (r + 1) → CharacterSpace₂ p O → ℂ_[p]), (∀ j, IsAnalyticAlongLineWithGrowth l θ (f j)) → IsAnalyticAlongLineWithGrowth l θ (∑ j, f j) := fun θ f h =>
      Finset.sum_induction_nonempty _ _ (fun a b ha hb => ((w2 θ a ha).1 θ b hb).2 le_rfl) Finset.univ_nonempty fun j _ => h j
    have w := S _ _ fun j => ((w2 _ _ (u1 j)).1 _ _ (S _ _ fun k => ((w2 _ _ (w1 _ (M j k).2)).1 _ _ (u2 k)).1)).1
    have := vanishes_at_trivial_character wa vn cn hp hr fr hb fe (by norm_num) w (by
      obtain ⟨δ, d1, d2, d3⟩ := holdsOffThinTorsionSet_and cn hp hr fr dt th
      refine ⟨δ, d1, d2, fun ζ t h => ?_⟩
      have := F A₀ _ V ζ.2.1 _ ((d3 ζ t h).2 ((d3 ζ t h).1 W))
      simpa [dotProduct, Matrix.mulVec, (hi ζ).1] using this) ι e1
    rw [← Y A₀ ι V e1, ← Y A (i ι) W fun u hu => by rw [(hi ι).2, e1 (inv_mem hu)]; rfl]
    simpa [dotProduct, Matrix.mulVec] using this
  intro w hw
  refine Submodule.subset_span (Z A₀ w (Set.Infinite.mono ?_ (fa p X hp Q A O r x hr fr A₀ rk r4)))
  rintro z ⟨V, hV, rfl⟩
  refine ⟨V, ?_, rfl⟩
  have a := Z A (A₀.yv O x 1 V ᵥ* M.map (·.1 ι)) (Set.Infinite.mono (by
    rintro z ⟨W, ⟨l, a, b, c, d⟩, rfl⟩
    refine ⟨W, ?_, rfl⟩
    have := key V W l a b c d
    rwa [Matrix.dotProduct_mulVec, dotProduct_comm] at this) hV)
  replace hw := ds ι e1 hw
  show _ ⬝ᵥ _ = 0
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨W, rfl⟩ := h
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← D A 1 _ W z1, a]; rfl
  | zero => simp
  | add _ _ _ _ a b => rw [dotProduct_add, a, b, add_zero]
  | smul _ _ _ a => rw [dotProduct_smul, a, smul_zero]
end ProPGrothendieck.HyperbolicCurves
