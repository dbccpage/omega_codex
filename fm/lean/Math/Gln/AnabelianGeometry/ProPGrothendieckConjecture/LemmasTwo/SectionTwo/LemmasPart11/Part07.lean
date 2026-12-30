import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions MulAut
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles mem_Zc_iff_continuous_cocycle)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
set_option maxHeartbeats 800000 in
theorem fourthTripodClaim_of_lemmas (tu : RatioOftenRootOfUnity) (ku : TwoKummerClasses) (pi : PI) (kb : SingleTripodScalar) : FourthTripodClaim := by
  intro p hp g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 gn ι Y db lx
  obtain ⟨Z⟩ := nonempty_tailLayer_of_isFreeTailCase p2 db
  obtain ⟨l, L⟩ := Z.el
  obtain ⟨χ, u⟩ := exists_character_ub (p := p) 3
  obtain ⟨V, v⟩ := VirtuallySolubleAction.exists_evaluation_universalCharacter u
  replace v := fun ω (o : ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _) => v ω o.continuous
  obtain ⟨f, m, w⟩ := exists_crossedHom_mvPowerSeries_with_values Z.pO Z.fv (ψ := χ.comp l) (u.2.2.2.1.comp L.1) fun j => if j = some (1, 0) then 1 else 0
  obtain ⟨cf, hf⟩ := mem_Zc_iff_continuous_cocycle.1 m
  have f1 : f Z.x = 1 := by simpa using congrFun w (some (1, 0))
  have f0 := (Z.cr cf hf).1 fun j o => (congrFun w j).trans (if_neg o)
  have z (ω) (o : ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _) (a b) : V ω (f (a * b)) = V ω (f a) + ω (l a) * V ω (f b) := by rw [hf, map_add, map_mul, ← (v ω o).2]; rfl
  have zc (ω) (o : ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _) : V ω ∘ f ∈ ContinuousTwistedCocycles (ω.comp l) := mem_Zc_iff_continuous_cocycle.2 ⟨(v ω o).1.comp cf, z ω o⟩
  have z0 (ω k) (y : Z.O) (o : y.1 ∈ Z.R k) : (V ω ∘ f) y = 0 := (congrArg (V ω) (f0 k y o)).trans (map_zero _)
  have c0 : f (Z.i (Y.c 0)) = 0 := f0 0 _ (Z.tr 0 (Z.hi _ ▸ Z.cT 1) (Z.i _).2)
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.1
  have n2 : ¬ (p : ℤ) ∣ 2 := fun o => p2 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 (Int.natCast_dvd_natCast.1 o))
  obtain ⟨𝓖, ⟨_, g1, g2⟩, kb⟩ := kb p g n K Ω P E X p2 gn ι Y _ _ _ _ _ (Z.fr L ku p2 fun ω o => ⟨_, zc ω o, (congrArg (V ω) f1).trans (map_one _), z0 ω⟩) lx (((eventually_ne_atTop 0).mono fun v o => ⟨![2, p ^ v, 1],
    Fin.forall_fin_two.2 ⟨by simpa [Fin.sum_univ_three] using n2, by simpa [Fin.sum_univ_three, dvd_add_left (dvd_pow_self (p : ℤ) o)] using n2⟩, by simpa [Fin.sum_univ_three] using emultiplicity_pow_self_of_prime pp v⟩).frequently)
  have T (a b) (h : ∀ᶠ ω in 𝓖, ∃ n ≠ 0, V ω a ^ n = V ω b ^ n) : ∃ n ≠ 0, ∃ y, a ^ n = χ y * b ^ n := by_contra fun o => by
    obtain ⟨S, s, t⟩ := tu p 3 χ a b ⟨u.2.2.2.1, u.2.2.2.2.1⟩ fun n a y e => o ⟨n, a, y, e⟩
    obtain ⟨ω, ⟨n, n0, e⟩, c, d⟩ := (h.and (g1.and ((eventually_all_finset S).2 fun y o => g2 y (s y o)))).exists
    exact t ω c (by simp) d _ (v ω c).1 (MonoidHom.ext (v ω c).2) n n0 e
  obtain ⟨η, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ 1)
  obtain ⟨ε, e1, -, e2⟩ := VirtuallySolubleAction.exists_padicInt_character_apply_one_eq h.pow_eq_one
  obtain ⟨ω₀, o, k⟩ : ∃ ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p (PadicCoordinateGroup p 3), ∀ y, ω y = 1 ↔ (p : ℤ_[p]) ∣ y.toAdd 0 := ⟨ε.comp (Pi.evalAddMonoidHom _ 0).toMultiplicative, e1.comp_continuous (continuous_apply 0), fun y => pow_one (p : ℤ_[p]) ▸ ⟨(e2 _).2 h, (e2 _).1⟩⟩
  have n1 := (PadicInt.prime_p (p := p)).not_dvd_one
  have x1 : ω₀ (l Z.x) ≠ 1 := by simpa [k, L.2.2.1] using n1
  obtain ⟨r, r0, r1⟩ : ∃ r, f r = 0 ∧ (l r).toAdd 0 = -1 := ⟨_, by simpa using (congrFun w (some (1, ⟨1, by have := Z.q3; omega⟩))).trans (if_neg (by simp [Fin.ext_iff])), L.2.2.2.1⟩
  have r2 : ω₀ (l r) - 1 ≠ 0 := by simpa [sub_eq_zero, k, r1] using n1
  have D (d) (e : ω₀ (l (Z.i d)) = ω₀ (l Z.x)) : V ω₀ (f (Z.i d)) = 1 := by
    have := ((Z.cr (ψ := ω₀.comp l) (f := fun y => (ω₀ (l Z.x) - 1) * V ω₀ (f y) - (ω₀ (l y) - 1)) ((continuous_const.mul ((v _ o).1.comp cf)).sub ((o.continuous.comp L.1).sub continuous_const))
      fun a b => by simp only [z _ o, map_mul, MonoidHom.comp_apply]; ring).2 (by simp [f1])).2 (by simp [c0, sub_eq_zero, eq_comm (a := (1 : ℂ_[p])), k, L.2.1]) d
    exact mul_left_cancel₀ (sub_ne_zero.2 x1) ((sub_eq_zero.1 this).trans (by rw [e, mul_one]))
  have kp {e} (h : Z.PreservesLayerAndMarks e) (y) : ω₀ (l (TailLayer.κ h y)) = ω₀ (l y) := by
    rw [← inv_mul_cancel_right (l (TailLayer.κ h y)) (l y), map_mul, (k _).2 (by simpa [L.2.2.2.2.2, ← sub_eq_add_neg, ← sub_one_mul] using h.2.1.mul_right _), one_mul]
  have N {e} (h : Z.PreservesLayerAndMarks e) (c : cy p K Ω (X.π e) = 1) : ∃ ξ, IsOfFinOrder ξ ∧ ∀ y, ω₀ (l y) = 1 → V ω₀ (f (TailLayer.κ h y)) = ξ * V ω₀ (f y) := by
    have fx := fun y => (Z.fx L h c).2 y _ ((TailLayer.cj h).2 rfl)
    obtain ⟨κ, k0, k1, kb⟩ := kb e c (Z.fx L h c)
    have kl : ∀ d, l (Z.i (κ d)) = l (Z.i d) := mem_of_isClosed_of_two_cusp_generators_mem 2 1 (((l.comp Z.i).comp κ.toMonoidHom).eqLocus (l.comp Z.i)) (isClosed_eq ((L.1.comp Z.ci).comp κ.continuous) (L.1.comp Z.ci))
      (Fin.forall_fin_two.2 ⟨congrArg (l <| Z.i ·) k0, (isConj_iff_eq.1 ((l.comp Z.i).map_isConj k1)).symm⟩)
    obtain ⟨U, hU⟩ : ∃ U : Z.O → _, ∀ ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _, ∀ y, V ω (U y) = (ω (l r) - 1) * V ω (f (TailLayer.κ h y)) - (ω (l y) - 1) * V ω (f (TailLayer.κ h r)) :=
      ⟨fun y => (χ (l r) - 1) * f (TailLayer.κ h y) - (χ (l y) - 1) * f (TailLayer.κ h r), fun ω o y => by simp only [map_sub, map_mul, map_one, (v ω o).2]⟩
    have S : ∀ᶠ ω in 𝓖, ∃ ξ, IsOfFinOrder ξ ∧ ∀ y, V ω (U y) = ξ * V ω ((χ (l r) - 1) * f (Z.i (κ (Y.c 1)))) * V ω (f y) := by
      filter_upwards [kb, g1, eventually_all.2 fun k => g2 _ (Z.ne L k).1] with ω a o n
      obtain ⟨μ, ξ, a, b, c⟩ := a _ (Z.hz (zc ω o) (z0 ω) fun k _ => n k)
      have q := crossedHom_commutator_eq_zero_relation (ψ := (ω.comp l).comp Z.i) (f := fun d => V ω (f (Z.i (κ d))) - μ * V ω (f (Z.i d))) (fun a b => by simp only [map_mul, z ω o, kl, MonoidHom.comp_apply]; ring) (r := Y.c 0) (y := Y.c 1)
        (sub_eq_zero.2 (c _ _ _ (Z.hi _) (Z.hi _) (by simp [← map_mul ω])))
      simp only [k0, c0, f1, map_zero, map_one, mul_zero, sub_self, mul_one, mul_eq_zero, sub_eq_zero] at q
      refine ⟨ξ, a, fun y => ?_⟩
      have := crossedHom_commutator_eq_zero_relation (ψ := ω.comp l) (f := fun y => V ω (f (TailLayer.κ h y)) - ξ * μ * V ω (f y)) (fun a b => by simp only [map_mul, z ω o, fx, MonoidHom.comp_apply]; ring) (r := r) (y := y)
        (sub_eq_zero.2 (b _ _ ((TailLayer.cj h).2 rfl) (by simp [MonoidHom.comp_apply, ← map_mul ω])))
      simp only [hU ω o, map_mul, map_sub, map_one, (v ω o).2, q.resolve_left (n 0), r0, map_zero, MonoidHom.comp_apply] at this ⊢
      linear_combination this
    obtain ⟨j, j0, s, q⟩ := T (U Z.x) ((χ (l r) - 1) * f (Z.i (κ (Y.c 1)))) (S.mono fun ω ⟨ξ, a, b⟩ => ⟨_, a.orderOf_pos.ne', by rw [b, f1, map_one, mul_one, mul_pow, pow_orderOf_eq_one, one_mul]⟩)
    replace q := congrArg (V ω₀) q
    simp only [map_mul, map_pow, map_sub, map_one, (v _ o).2, D _ (congrArg ω₀ (kl _)), mul_one] at q
    refine ⟨V ω₀ (U Z.x) / (ω₀ (l r) - 1), isOfFinOrder_iff_pow_eq_one.2 ⟨j * p, Nat.mul_pos j0.bot_lt hp.1.pos, by
      rw [pow_mul, div_pow, q, mul_div_cancel_right₀ _ (pow_ne_zero _ r2), ← map_pow, k]; simp⟩, fun y e => ?_⟩
    obtain ⟨j, j0, s, q⟩ := T (U y - U Z.x * f y) 0 (S.mono fun ω ⟨ξ, _, b⟩ => ⟨1, one_ne_zero, by simp only [map_sub (V ω) (U y), map_mul (V ω) (U _), b, f1, map_one, map_zero]; ring⟩)
    rw [zero_pow j0, mul_zero, pow_eq_zero_iff j0, sub_eq_zero] at q
    rw [div_mul_eq_mul_div, eq_div_iff r2, ← map_mul, ← q, hU _ o, e]; ring
  obtain ⟨G, g0, go, lo⟩ := Z.gw L
  have y0 : ω₀ (l (Z.x * r)) = 1 := (k _).2 (by simp [r1, L.2.2.1])
  have y1 : V ω₀ (f (Z.x * r)) = 1 := by simp [z _ o, f1, r0]
  let O : OpenSubgroup P := ⟨(ω₀.comp l).ker.map Z.O.subtype, Z.op.isOpenMap_subtype_val _ ((o.comp_continuous L.1).isOpen_fiber 1)⟩
  let j : O →* Z.O := Subgroup.inclusion (Subgroup.map_subtype_le _)
  have j1 (y) : ω₀ (l (j y)) = 1 := (Subgroup.mem_map_iff_mem (x := j y) Subtype.val_injective).1 y.2
  refine one_ne_zero (y1.symm.trans (congrFun ((pi p g n K Ω P E X p2 gn lx O).1 (V ω₀ ∘ f ∘ j) ⟨(v _ o).1.comp (cf.comp (continuous_inclusion (Subgroup.map_subtype_le _))), fun a b => by simp only [comp_apply, map_mul, z _ o, j1, one_mul],
    fun y m => (Z.hz (zc _ o) (z0 _) fun i n => by fin_cases i; exacts [(n rfl).elim, x1, by simpa [k, (Z.ne L 0).2] using n1]).2 (j y) (.inr m) (j1 y)⟩ ?_) ⟨_, _, y0, rfl⟩))
  filter_upwards [g0, X.π.continuous.continuousAt.eventually (map_one X.π ▸ eventually_exists_local_with_same_cy p2 ι lo), (continuous_kernelConj_apply X continuous_id (continuous_const (y := (Z.x * r).1))).continuousAt.preimage_mem_nhds
    (by simpa only [id, map_one, MulAut.one_apply] using Z.op.isOpenMap_subtype_val.image_mem_nhds (((v _ o).1.comp cf).continuousAt.eventually (show ∀ᶠ ξ in 𝓝 (V ω₀ (f (Z.x * r))), _ from y1 ▸ eventually_not_isOfFinOrder_near_one)))] with e m ⟨σ, ⟨e₁, m₁, a, b, c⟩, d⟩ ⟨y, s, t⟩ x x' q
  obtain ⟨ξ, a1, a2⟩ := N (go _ (mul_mem (inv_mem m₁) m)) (by rw [map_mul, map_inv, map_mul, map_inv]; exact inv_mul_eq_one.2 (d _ a))
  obtain ⟨i, a3⟩ := (b _ _ ((conj_relation_iff_eq_action X).2 rfl)).1 ⟨Y.c 1, rfl⟩
  replace a3 : TailLayer.κ (go _ m₁) Z.x = Z.i i := Subtype.ext ((congrArg _ (Z.hi _)).trans (a3.symm.trans (Z.hi _).symm))
  have a4 := ((Z.cr (ψ := ω₀.comp l) (f := fun y => V ω₀ (f (TailLayer.κ (go _ m₁) y)) - V ω₀ (f y)) (((v _ o).1.comp (cf.comp (TailLayer.ck _))).sub ((v _ o).1.comp cf)) fun a b => by
    simp only [z _ o, map_mul, kp, MonoidHom.comp_apply]; ring).2 (by simp only [a3, D i (a3 ▸ kp _ _), f1, map_one, sub_self])).1 fun i y u => by rw [f0 i y u, f0 i _ ((c i _ _ ((conj_relation_iff_eq_action X).2 rfl)).1 u), sub_self]
  have a5 (y) (u : ω₀ (l y) = 1) : V ω₀ (f (TailLayer.κ (go e m) y)) = ξ * V ω₀ (f y) := by
    rw [← a2 y u, ← sub_eq_zero.1 (a4 (TailLayer.κ (go _ (mul_mem (inv_mem m₁) m)) y))]; exact congrArg (V ω₀ <| f ·) (Subtype.ext (by simp [TailLayer.κ]))
  obtain rfl : y = TailLayer.κ (go e m) (Z.x * r) := Subtype.ext t
  replace s : IsOfFinOrder (V ω₀ (f (TailLayer.κ (go e m) (Z.x * r)))) → V ω₀ (f (TailLayer.κ (go e m) (Z.x * r))) = 1 := fun o => (s o).trans y1
  rw [a5 _ y0, y1, mul_one] at s
  rw [comp_apply, comp_apply, (TailLayer.cj (go e m) (x := j x) (y := j x')).1 q, a5 _ (j1 x), s a1, one_mul]; rfl
end ProPGrothendieck.MotivicMarkedExtensions.G
