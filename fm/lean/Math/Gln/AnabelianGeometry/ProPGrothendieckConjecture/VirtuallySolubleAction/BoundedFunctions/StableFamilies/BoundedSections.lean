import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.Coordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule LinearMap Module Matrix
open scoped Classical
theorem mu_eq_elim_dotProduct {A : Type} [CommRing A] {g : ℕ} (Y Z : Fin g ⊕ Fin g → A) : SurfaceGroupOuterActions.mu Y Z = Sum.elim (fun i => -Y (.inr i)) (fun i => Y (.inl i)) ⬝ᵥ Z := by simp [SurfaceGroupOuterActions.mu, dotProduct, Finset.sum_sub_distrib, neg_add_eq_sub]
theorem functionCoordinates_spec {p : ℕ} [Fact p.Prime] {W O I X : Type} [Fintype I] {g : ℕ} {z : I → W} {x : Fin g ⊕ Fin g → O} {α β μ κ P P'} {Ψ : X} {ω : O → ℂ_[p]} (h : ∀ i, μ (.inl i) Ψ = -(ω (x (.inr i)) - 1) ∧ μ (.inr i) Ψ = ω (x (.inl i)) - 1) (v c : O → ℂ_[p]) :
    (∀ b : O → ℂ_[p], (∀ y, b y = ∑ i, α y i Ψ * b (x i) + ∑ i, ∑ j, β y i j Ψ * v (x i) * c (x j)) → b = (functionCoordinates z x α β μ κ P P' Ψ).L (b ∘ x) + (functionCoordinates z x α β μ κ P P' Ψ).Q v c) ∧
      ∀ w, SurfaceGroupOuterActions.mu (ω ∘ x - 1) w = ∑ i, ∑ j, κ i j Ψ * v (x i) * c (x j) ↔ (functionCoordinates z x α β μ κ P P' Ψ).μ w = (functionCoordinates z x α β μ κ P P' Ψ).κ v c :=
  ⟨fun b o => funext fun y => by rw [Pi.add_apply, functionCoordinates_Q_apply, o]; rfl, fun w => by rw [functionCoordinates_kappa_apply, mu_eq_elim_dotProduct]; simp [functionCoordinates, dotProduct, h]⟩
theorem finrank_coboundaries_of_ne_one {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {ψ : Pt p O} (h : ψ ≠ 1) : finrank ℂ_[p] (TwistedCoboundaries ψ) = 1 := finrank_span_singleton fun o => h (DFunLike.ext' (sub_eq_zero.1 o))
set_option maxHeartbeats 800000 in
theorem stableFamilies_of_noetherianFactorial (kr : BoundedRingNoetherianFactorial) (kp : PrimitivesFromValuesAndPairing) (ke : DeepGroupProperties) : YK' := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ₀ h6 h7 U₀ h8 h9 O le op W U U' h₀ h h' K ω ψ χ A₀ A C' C D n F s u hK hΨ sA s' sC sD l ⟨φ₀, f1, ⟨z₀, _, f2, f3⟩, f4⟩
  have oW := Subgroup.isOpen_mono h₀ op
  have fv := (kf_holds p Q g a b G₀ h1 h2 h3 h4 h5 U U' (Subgroup.isOpen_mono h oW) (Subgroup.isOpen_mono h' op)).2.1
  obtain ⟨-, ⟨dm, uf⟩, -, bf, pd, -⟩ := kr p _ fv
  obtain ⟨g₁, x, ξ, ux⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 O op
  obtain ⟨g₂, z, ξ', uz⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 W oW
  have ct : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup (⊤ : Subgroup Q) := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  obtain ⟨N, nO, cN⟩ : ∃ N ≤ O, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup N := let ⟨_, _, _, w⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 ⊤ isOpen_univ; exists_le_cr_of_ub (ub_of_uv h2 w) op
  obtain ⟨r, r1, r2⟩ := ((ke p Q g a b G₀ h1 h2 h3 h4 h5 E κ₀ h6 h7 ⊤ h8 ct O le_top op).2 N nO cN).2.2 K (hK.trans inf_le_left)
  obtain ⟨q, q1, q2⟩ := ((ke p Q g a b G₀ h1 h2 h3 h4 h5 E κ₀ h6 h7 ⊤ h8 ct W le_top oW).2 N (nO.trans h₀) cN).2.2 K (hK.trans inf_le_right)
  choose e1 e2 e3 e4 e5 e6 e7 using hΨ
  let j := Subgroup.inclusion h₀
  have cj : ∀ {A B : Subgroup Q} (h : A ≤ B), Continuous (Subgroup.inclusion h) := fun h => continuous_inclusion h
  obtain ⟨θ₀, t₀⟩ := exists_monoidHom_vl_eq_apply (p := p) ((MonoidHom.inl U U').comp (Subgroup.inclusion h))
  obtain ⟨θ', t'⟩ := exists_monoidHom_vl_eq_apply (p := p) ((MonoidHom.inr U U').comp (Subgroup.inclusion h'))
  have m1 : ∀ y, (fun Ψ : ContinuousCharacterPoint p (U × U') => ω Ψ.1 y) ∈ Br p _ := fun y => Set.mem_of_eq_of_mem (funext fun Ψ => (e1 _ y).trans (t₀ Ψ y).symm) (θ₀ y).2
  have m2 : ∀ y, (fun Ψ : ContinuousCharacterPoint p (U × U') => χ Ψ.1 y) ∈ Br p _ := fun y => Set.mem_of_eq_of_mem (funext fun Ψ => (e2 _ y).trans (t' Ψ y).symm) (θ' y).2
  have m3 : ∀ y, (fun Ψ : ContinuousCharacterPoint p (U × U') => (ψ * χ) Ψ.1 y) ∈ Br p _ := fun y => Set.mem_of_eq_of_mem (funext fun Ψ => congrArg (· y * _) (e3 _)) (mul_mem (m1 (j y)) (m2 y))
  have c1 : ∀ Ψ : ContinuousCharacterPoint p (U × U'), Continuous (ω Ψ.1) := fun Ψ => (Ψ.2.comp ((cj h).prodMk continuous_const)).congr fun y => (e1 _ y).symm
  have c2 : ∀ Ψ : ContinuousCharacterPoint p (U × U'), Continuous (χ Ψ.1) := fun Ψ => (Ψ.2.comp (continuous_const.prodMk (cj h'))).congr fun y => (e2 _ y).symm
  obtain ⟨κ, k1, k2⟩ := kp p Q g a b G₀ h1 h2 h3 h4 h5 O g₁ x ξ _ ux fv (θ₀.comp j) θ' ⟨_, 1, ((cj h).comp (cj h₀)).prodMk continuous_const, IsLocallyConstant.const 1, fun Ψ y => (t₀ Ψ _).trans (mul_one _).symm⟩
    ⟨_, 1, continuous_const.prodMk (cj h'), IsLocallyConstant.const 1, fun Ψ y => (t' Ψ _).trans (mul_one _).symm⟩
  choose α β k1 using k1
  obtain ⟨_, a1, a2, a3⟩ := exists_bounded_sections_span_eq sA m1
  obtain ⟨_, b1, b2, b3⟩ := exists_bounded_sections_span_eq s' m2
  obtain ⟨_, d1, d2, d3⟩ := exists_bounded_sections_span_eq sC m2
  obtain ⟨_, i1, i2, i3⟩ := exists_bounded_sections_span_eq sD m3
  replace sA := fun Ψ : ContinuousCharacterPoint p _ => (sA.choose_spec.2 _ Ψ.2).2
  replace s' := fun Ψ : ContinuousCharacterPoint p _ => (s'.choose_spec.2 _ Ψ.2).2
  replace sC := fun Ψ : ContinuousCharacterPoint p _ => (sC.choose_spec.2 _ Ψ.2).2
  replace sD := fun Ψ : ContinuousCharacterPoint p _ => (sD.choose_spec.2 _ Ψ.2).2
  let R := (Br p (U × U')).toSubring
  have : IsDomain R := dm
  let φ : R := ⟨_, (bf φ₀).1 f1⟩
  have fF := fun (Ψ : ContinuousCharacterPoint p _) (o : φ.1 Ψ ≠ 0) => (e7 _).1 (f4 _ trivial Ψ.2 o)
  have n0 : φ.1 ⟨z₀, f2⟩ ≠ 0 := f3
  have ix := fun {ψ : Pt p O} => cocycle_eq_zero_of_comp_eq_zero (ψ := ψ) (ub_of_uv h2 ux)
  have iz := fun {ψ : Pt p W} => cocycle_eq_zero_of_comp_eq_zero (ψ := ψ) (ub_of_uv h2 uz)
  have : j.range.FiniteIndex := by
    have := (ub_of_uv h2 uz).1
    rw [Subgroup.inclusion_range]
    have := (O.subgroupOf W).quotient_finite_of_isOpen (op.preimage continuous_subtype_val)
    exact Subgroup.finiteIndex_of_finite_quotient
  have jq : ∀ k, q k ∘ j = j ∘ r k := fun k => funext fun y => Subtype.ext (((q2 k).2.1 _).trans ((r2 k).2.1 y).symm)
  have eN : rs ⁅K, K⁆ O = Set.range fun k : commutator K => ⇑(r k).toMonoidHom := by
    rw [← Subgroup.map_subtype_commutator]
    exact Set.ext fun f => ⟨fun ⟨_, ⟨k, m, e⟩, w⟩ => ⟨⟨k, m⟩, funext fun y => Subtype.ext (((r2 k).2.1 y).trans ((DFunLike.congr_fun e _).trans (w y).symm))⟩, fun ⟨k, e⟩ => ⟨_, ⟨k, k.2, rfl⟩, fun y => e ▸ (r2 k).2.1 y⟩⟩
  have st : ∀ {V : Subgroup Q} {r : K →* MulAut V} {ψ : Pt p V} {T}, rs K V = Set.range (fun k => ⇑(r k)) → IsStableCocycleSubmodule (rs K V) ψ T → IsStableCocycleSubmodule (Set.range fun k : commutator K => ⇑(r k).toMonoidHom) ψ T :=
    fun e t => ⟨t.1, t.2.1, fun _ ⟨k, w⟩ => t.2.2 _ (e.ge ⟨k, w⟩)⟩
  have loc : ∀ y : ContinuousCharacterPoint p (U × U'), F y.1 → ∃ d : R, d.1 y ≠ 0 ∧ (∃ (φ : R) (z : _), φ.1 z ≠ 0 ∧ ((∀ x, φ.1 x ≠ 0 → s x.1) ∨ ∀ x, φ.1 x ≠ 0 → ¬ s x.1)) ∧ (u y.1 → ∃ φ : R, φ.1 y ≠ 0 ∧ ∀ x, φ.1 x ≠ 0 → u x.1) ∧
      ∀ (φ : R) z, φ.1 z ≠ 0 → (∀ x, φ.1 x ≠ 0 → s x.1) → (∀ f : R, Prime f → f.1 y = 0 → ∃ x, f.1 x = 0 ∧ d.1 x ≠ 0 ∧ u x.1) → s y.1 := fun y o => by
    obtain ⟨o1, o2, o3, o4, o5⟩ := (e7 _).1 o
    obtain ⟨w1, u1⟩ := DFunLike.ne_iff.1 o1
    obtain ⟨w2, u2⟩ := DFunLike.ne_iff.1 o2
    obtain ⟨c0, P0, v0, y0, p0⟩ := exists_matrix_pj_mem_rd (R := R) z (s := fun (_ : Unit) Ψ => ⇑(ω Ψ.1) - 1) (fun _ y => sub_mem (m1 y) (one_mem _)) (A := fun Ψ => TwistedCoboundaries (ω Ψ.1)) (fun Ψ => congrArg _ Set.range_const.symm) (fun Ψ c m => iz c ((sA Ψ).2.1 ((sA Ψ).1 m))) n0
      (fun Ψ o => (finrank_coboundaries_of_ne_one (fF Ψ o).1).trans (finrank_coboundaries_of_ne_one o1).symm) (d := (⟨_, m1 w1⟩ - 1) * (⟨_, m2 w2⟩ - 1)) (mul_ne_zero (sub_ne_zero.2 u1) (sub_ne_zero.2 u2))
    obtain ⟨c1', P1, v1, y1, p1⟩ := exists_matrix_pj_mem_rd (R := R) z a2 a3 (fun Ψ c m => iz c ((sA Ψ).2.1 m)) n0 (fun Ψ o => (fF Ψ o).2.2.2.1.trans o4.symm) y0
    obtain ⟨c2', P2, v2, y2, p2⟩ := exists_matrix_pj_mem_rd (R := R) x b2 b3 (fun Ψ c m => ix c ((s' Ψ).2.1 m)) n0 (fun Ψ o => ((fF Ψ o).2.2.2.2 0).trans (o5 0).symm) y1
    obtain ⟨c3, P3, v3, y3, p3⟩ := exists_matrix_pj_mem_rd (R := R) x d2 d3 (fun Ψ c m => ix c ((sC Ψ).2.1 m)) n0 (fun Ψ o => ((fF Ψ o).2.2.2.2 1).trans (o5 1).symm) y2
    obtain ⟨c4, P4, v4, y4, p4⟩ := exists_matrix_pj_mem_rd (R := R) x (s := fun (_ : Unit) Ψ => ⇑((ψ * χ) Ψ.1) - 1) (fun _ y => sub_mem (m3 y) (one_mem _)) (A := fun Ψ => TwistedCoboundaries ((ψ * χ) Ψ.1)) (fun Ψ => congrArg _ Set.range_const.symm) (fun Ψ c m => ix c ((sD Ψ).2.1 ((sD Ψ).1 m))) n0
      (fun Ψ o => (finrank_coboundaries_of_ne_one (fF Ψ o).2.2.1).trans (finrank_coboundaries_of_ne_one o3).symm) y3
    obtain ⟨d, P5, v5, y5, p5⟩ := exists_matrix_pj_mem_rd (R := R) x i2 i3 (fun Ψ c m => ix c ((sD Ψ).2.1 m)) n0 (fun Ψ o => ((fF Ψ o).2.2.2.2 2).trans (o5 2).symm) y4
    replace v4 := v4.trans v5
    replace v3 := v3.trans v4
    replace v2 := v2.trans v3
    replace v1 := v1.trans v2
    obtain ⟨c, hc⟩ := v0.trans v1
    refine ⟨d, y5, coordinates_linear_system_spread (R := R) (S := (s ·.1)) (U := (u ·.1)) z x (fun y i => (α y i).1) (fun y i j => (β y i j).1) (fun i Ψ => Sum.elim (fun i => -((ψ * χ) Ψ.1 (x (.inr i)) - 1)) (fun i => (ψ * χ) Ψ.1 (x (.inl i)) - 1) i) (fun i j => (κ i j).1) ![P0, P1] ![P2, P3, P4, P5] uf j
      (fun k : commutator K => (q k).toMonoidHom) (fun k => (r k).toMonoidHom) (ω ·.1) (χ ·.1) a1 b1 d1 (fun y i => le_localisedSubring (α y i).2) (fun y i j => le_localisedSubring (β y i j).2) (fun i => le_localisedSubring ?_) (fun i j => le_localisedSubring (κ i j).2)
      (Fin.forall_fin_two.2 ⟨(p0 d v1).1, (p1 d v2).1⟩) (fun n => ?_) (fun y => le_localisedSubring (m1 y)) (fun y => le_localisedSubring (m2 y)) (fun b y => le_localisedSubring (a2 b y)) (fun b y => le_localisedSubring (b2 b y)) (fun b y => le_localisedSubring (d2 b y)) (fun Ψ o => ?_) y5⟩
    · cases i
      exacts [neg_mem (sub_mem (m3 _) (one_mem _)), sub_mem (m3 _) (one_mem _)]
    · fin_cases n
      exacts [(p2 d v3).1, (p3 d v4).1, (p4 d v5).1, (p5 d dvd_rfl).1]
    obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 (left_ne_zero_of_mul (show _ * c.1 Ψ ≠ 0 from (congrFun (congrArg Subtype.val hc) Ψ).symm.trans_ne o))
    have eψ : ψ Ψ.1 = (vl Ψ).toMonoidHom.comp (θ₀.comp j) := (e3 _).trans (MonoidHom.ext fun y => (e1 _ _).trans (t₀ Ψ _).symm)
    have eχ : χ Ψ.1 = (vl Ψ).toMonoidHom.comp θ' := MonoidHom.ext fun y => (e2 _ _).trans (t' Ψ _).symm
    let Y : SplittingPointData p W O (commutator K) := ⟨j, fun k => (q k).toMonoidHom, fun k => (r k).toMonoidHom, ω Ψ.1, ψ Ψ.1, χ Ψ.1, A₀ Ψ.1, C' Ψ.1, C Ψ.1, D Ψ.1, cj h₀, fun k => (r2 k).1, fun k => jq k, e3 _,
      fun k y => ⟨(r2 k).2.2 _ (e3 _ ▸ (c1 Ψ).comp (cj h₀)) y, (r2 k).2.2 _ (c2 Ψ) y⟩, DFunLike.ne_iff.2 ⟨w1, sub_ne_zero.1 n1⟩, DFunLike.ne_iff.2 ⟨w2, sub_ne_zero.1 n2⟩, st q1 (sA Ψ), st r1 (s' Ψ), st r1 (sC Ψ), st r1 (sD Ψ), l _, mem_coboundaries_of_comp_eq_zero_of_finiteIndex j,
      fun e k v m => comp_eq_self_of_mem_commutator q (fun k => (q2 k).2.2 _ (c1 Ψ)) (fun k => have t := mem_continuousTwistedCocycles_iff₂.1 m; mem_coboundaries_of_comp_eq_zero_of_finiteIndex j _ (sub_mem (mem_continuousTwistedCocycles_iff₂.2 ⟨t.1.comp (q2 k).1, fun a b => by simp [t.2, (q2 k).2.2 _ (c1 Ψ)]⟩) m) (funext fun y => sub_eq_zero.2
        ((congrArg v (congrFun (jq k) y)).trans (cocycle_one_apply_eq_of_mem_nn op (hK k.2).1 (f := v ∘ j) (mem_continuousTwistedCocycles_iff₂.2 ⟨t.1.comp (cj h₀), fun a b => by rw [← e, e3]; simp [t.2, j]⟩) y _ ((r2 k).2.1 y))))) _ k.2⟩
    refine ⟨Y, ⟨fun v m c n => (functionCoordinates_spec (ω := ψ Ψ.1 * χ Ψ.1) (fun _ => ⟨rfl, rfl⟩) v c).imp (fun t b o => t b fun y => k1 y Ψ _ _ v c b eψ eχ m n o) fun t w => ((k2 Ψ _ _ eψ eχ).1 v m c n w).trans (t w), iz, ix,
      (p0 d v1).2 Ψ o, (p1 d v2).2 Ψ o, (p2 d v3).2 Ψ o, (p3 d v4).2 Ψ o, (p4 d v5).2 Ψ o, (p5 d dvd_rfl).2 Ψ o⟩, rfl, rfl, rfl, rfl, rfl, c2 Ψ, a3 Ψ, b3 Ψ, d3 Ψ, ?_, ?_⟩
    · rw [e5, e4, eN]; exact Y.sq
    · rw [e6, e4, eN]; exact Y.uq
  have ex : ∀ f : R, ∃ φ ∈ BoundedCharacterFunctions p (U × U'), ∀ Ψ : ContinuousCharacterPoint p _, φ Ψ.1 = f.1 Ψ := fun f => have e := Subtype.val_injective.extend_apply f.1 0; ⟨Function.extend Subtype.val f.1 0, (bf _).2 (Set.mem_of_eq_of_mem (funext e) f.2), e⟩
  refine ⟨?_, fun Ψ c o => ?_⟩
  · obtain ⟨-, -, ⟨f, z, t, w⟩, -⟩ := loc ⟨z₀, f2⟩ (f4 _ trivial f2 f3)
    obtain ⟨φ, m, e⟩ := ex f
    exact w.imp (fun w => ⟨φ, m, ⟨z, trivial, z.2, (e z).trans_ne t⟩, fun Ψ _ c o => w ⟨Ψ, c⟩ ((e ⟨Ψ, c⟩).symm.trans_ne o)⟩) fun w => ⟨φ, m, ⟨z, trivial, z.2, (e z).trans_ne t⟩, fun Ψ _ c o => w ⟨Ψ, c⟩ ((e ⟨Ψ, c⟩).symm.trans_ne o)⟩
  obtain ⟨d, y, -, t, w⟩ := loc ⟨Ψ, c⟩ o
  refine ⟨fun v => ?_, fun ⟨φ, m, ⟨z, _, z1, z2⟩, v⟩ hS => w ⟨_, (bf φ).1 m⟩ ⟨z, z1⟩ z2 (fun x o => v _ trivial x.2 o) fun f pf f0 => ?_⟩
  · obtain ⟨f, t, w⟩ := t v
    obtain ⟨φ, m, e⟩ := ex f
    exact ⟨φ, m, (e ⟨Ψ, c⟩).trans_ne t, fun Ψ c o => w ⟨Ψ, c⟩ ((e ⟨Ψ, c⟩).symm.trans_ne o)⟩
  have pS := (pd _).2 ⟨f, pf, rfl⟩
  obtain ⟨φ', m', ⟨z', z3, -, z4⟩, v'⟩ := hS _ pS ⟨⟨Ψ, c⟩, f0, rfl⟩
  obtain ⟨δ, m'', e⟩ := ex d
  by_contra! k
  refine (pS.2.2.2 φ' m' δ m'' ?_).elim (z4 <| · z' z3) fun o => y ((e ⟨Ψ, c⟩).symm.trans (o _ ⟨⟨Ψ, c⟩, f0, rfl⟩))
  rintro _ ⟨x, x0, rfl⟩
  exact by_contra fun o => k x x0 ((e x).symm.trans_ne (right_ne_zero_of_mul o)) (v' _ ⟨x, x0, rfl⟩ x.2 (left_ne_zero_of_mul o))
end ProPGrothendieck.VirtuallySolubleAction
