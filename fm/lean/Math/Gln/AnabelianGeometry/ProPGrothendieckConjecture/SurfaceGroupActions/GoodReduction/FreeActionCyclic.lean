import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.InertiaElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.InertiaGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Classical
theorem continuous_padicInt_toZModPow (p : ℕ) [Fact p.Prime] (E : ℕ) : Continuous (PadicInt.toZModPow (p := p) E) := by
  rw [continuous_discrete_rng]
  intro c
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨Metric.closedBall x ((p : ℝ) ^ (-E : ℤ)), fun y hy => ?_, IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne',
    Metric.mem_closedBall_self (by positivity)⟩
  have : y - x ∈ RingHom.ker (PadicInt.toZModPow (p := p) E) := by
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    simpa [dist_eq_norm] using hy
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  exact this.trans hx
theorem exists_locallyConstant_character_pow_eq_one {p : ℕ} [Fact p.Prime] {G k : Type} [Group G] [TopologicalSpace G] [Field k] [CharZero k] [IsAlgClosed k] (l : G →* Multiplicative ℤ_[p]) (hl : Continuous l) (n : ℕ) :
    ∃ χ : G →* kˣ, IsLocallyConstant χ ∧ (∀ d, χ d ^ p ^ n = 1) ∧ ∀ d (c : ℤ), χ d ^ c = 1 → PadicInt.toZModPow n ((c : ℤ_[p]) * (l d).toAdd) = 0 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (p ^ n)
  have h1 := hζ.isUnit_unit (NeZero.ne _)
  let ψ := AddChar.zmodChar (p ^ n) h1.pow_eq_one
  refine ⟨ψ.toMonoidHom.comp ((AddMonoidHom.toMultiplicative (PadicInt.toZModPow n).toAddMonoidHom).comp l), ?_, fun d => ?_, fun d c h => ?_⟩
  · have : IsLocallyConstant fun d => PadicInt.toZModPow n (l d).toAdd :=
      (IsLocallyConstant.iff_continuous _).2 ((continuous_padicInt_toZModPow p n).comp (continuous_toAdd.comp hl))
    exact this.comp ψ
  · change ψ (PadicInt.toZModPow n (l d).toAdd) ^ _ = 1
    rw [AddChar.zmodChar_apply, ← pow_mul, mul_comm, pow_mul, h1.pow_eq_one, one_pow]
  · change ψ (PadicInt.toZModPow n (l d).toAdd) ^ c = 1 at h
    rw [← AddChar.map_zsmul_eq_zpow, AddChar.zmodChar_apply, h1.pow_eq_one_iff_dvd] at h
    rw [map_mul, map_intCast, ← zsmul_eq_mul, ← ZMod.val_eq_zero]
    exact Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)
theorem zpow_mem_and_residue_zpow {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) {a : K} (ha : a ∈ O) (h0 : π a ≠ 0) (n : ℤ) : a ^ n ∈ O ∧ π (a ^ n) = π a ^ n := by
  rcases n with n | n
  · simpa using ⟨pow_mem ha n, h.pow ha n⟩
  · rw [zpow_negSucc, zpow_negSucc, ← h.pow ha]
    exact h.inv (pow_mem ha _) (by rw [h.pow ha]; exact pow_ne_zero _ h0)
theorem tower_ov_pow {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] {T : BranchedGaloisCover k Q} {σ : RingAut k} {τ : RingAut T.KK} (o : T.LiesOverWithActionFixing σ τ 1 ∅) (n : ℕ) :
    T.LiesOverWithActionFixing (σ ^ n : RingAut k) (τ ^ n) 1 ∅ := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun _ _ => rfl, by simp⟩
  | succ n ih =>
    refine ⟨fun a => ?_, fun d z => ?_, by simp⟩
    · rw [pow_succ, pow_succ, RingAut.mul_apply, RingAut.mul_apply, o.1, ih.1]
    · rw [pow_succ, RingAut.mul_apply, RingAut.mul_apply, o.2.1, ih.2.1]; rfl
theorem exists_ringAut_restrict_pow_apply {F L : Type} [Field F] [Field L] (i : F →+* L) (τ : RingAut L) (h : ∀ w, (∃ f, i f = τ w) ↔ ∃ f, i f = w) : ∃ θ : RingAut F, ∀ (n : ℕ) f, i ((θ ^ n) f) = (τ ^ n) (i f) := by
  choose g hg using fun f => (h (i f)).2 ⟨f, rfl⟩
  have hj := i.injective
  let γ : F →+* F := { toFun := g, map_one' := hj (by simp [hg]), map_zero' := hj (by simp [hg]), map_mul' := fun a b => hj (by simp [hg]), map_add' := fun a b => hj (by simp [hg]) }
  refine ⟨RingEquiv.ofBijective γ ⟨γ.injective, fun f => ?_⟩, fun n => ?_⟩
  · obtain ⟨e, he⟩ := (h (τ.symm (i f))).1 ⟨f, by simp⟩
    exact ⟨e, hj ((hg e).trans (by simp [he]))⟩
  · induction n with
    | zero => intro f; rfl
    | succ n ih => intro f; rw [pow_succ, pow_succ, RingAut.mul_apply, RingAut.mul_apply, ih, ← hg]; rfl
theorem valuation_eq_one_of_mem_of_inv_mem₆ {L : Type} [Field L] {W : ValuationSubring L} {z : L} (h0 : z ≠ 0) (h : z ∈ W) (h' : z⁻¹ ∈ W) : W.valuation z = 1 := by
  refine le_antisymm ((W.valuation_le_one_iff _).2 h) ?_
  have := (W.valuation_le_one_iff _).2 h'
  rwa [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))] at this
theorem commutingBaseInertia_of_existsPowInertial : G0 → SurfaceActionWeightCriterion.TowerLevelFields → InertiaGeneratorPowers → ExistsPowInertial → InertiaEigenfunctionBound → SurfaceGroupQuotientExists → TowerLevelUnramified → FixedResolvent → TowerLevelDirections → CommutingBaseInertia := by
  intro ⟨_, g0, g1, _⟩ lv dkp inp az gq unr res dir p _ Y k _ _ _ T hF k₀ _ _ _ O π x hπ hx 𝒯 B hT hE σ₀ ν₀ τ₀ D₀ o₀ L₀ j R W d hR hW hd
  by_contra d1
  obtain ⟨N, dN, l, lc, l1⟩ := (gq p Y).2 d d1
  obtain ⟨M, i, hi, hix, -, -, -, hB⟩ := lv p Y k T hF x hx hE.1 N
  have hM := hB B hE
  have ρ0 := fun j => (hT.ne j).1
  obtain ⟨Φ⟩ := g0 k k₀ O π hπ M _ 𝒯.c 𝒯.ρ ρ0
  have hm : ∀ w, (∃ f, i f = w) ↔ ∀ c ∈ N, T.af c w = w := fun w => (hi ▸ tower_mem_fixedField_iff T N.toSubgroup w :)
  have hj : Function.Injective i := i.toRingHom.injective
  obtain ⟨θ₀, hθ⟩ := exists_ringAut_restrict_pow_apply (i : M.F →+* T.KK) τ₀ fun w => by
    refine (hm _).trans (Iff.trans (forall₂_congr fun c _ => ?_) (hm w).symm)
    rw [← τ₀.injective.eq_iff (b := w), o₀.2.1]; rfl
  simp only [RingHom.coe_coe] at hθ
  have Lθ : HasFiniteOrbits₂ θ₀ := fun f => (L₀ (i f)).imp fun n a => ⟨a.1, hj (by rw [hθ, a.2])⟩
  obtain ⟨n, n0, hn⟩ := L₀ x
  have o1 : LiesOverFixingCoordinate (σ₀ ^ n : RingAut k) (θ₀ ^ n : RingAut M.F) :=
    ⟨fun a => hj (by rw [hθ, i.commutes, i.commutes, (tower_ov_pow o₀ n).1]), hj (by rw [hθ, hix, hn])⟩
  have D₁ := (dkp k k₀ O π hπ σ₀ ν₀ D₀).1 n n0
  obtain ⟨c, c0, hc, hc'⟩ := inp k k₀ O π hπ 𝒯 B M Φ hT hM _ _ _ D₁ o1 (Lθ.pow n)
  have D₂ := (dkp k k₀ O π hπ _ _ D₁).1 c c0
  obtain ⟨e, e0, he⟩ := az k k₀ O π hπ 𝒯 B M Φ hT hM _ _ _ D₂ (ov_pow_functionField o1 c) ((Lθ.pow n).pow c) hc hc'
  obtain ⟨⟨δ, -, hδ⟩, hO, -⟩ := (dir p Y k T hF k₀ O π x hπ hx 𝒯 B hT hE N M i Φ hi hix).2 j R W hR hW
  obtain ⟨t, ht⟩ := exists_isUnif_thm δ.2
  have rs := Φ.rs δ.1
  obtain ⟨u, hu, rfl⟩ := rs.sur t
  have u0 : u ≠ 0 := fun h => ht.1 (by rw [h, rs.zero])
  refine l1 (toAdd_eq_zero.1 ((mul_eq_zero.1 (PadicInt.ext_of_toZModPow.1 fun m => ?_)).resolve_left (Int.cast_ne_zero.2 e0)))
  obtain ⟨χ, χ1, χ2, χ3⟩ := exists_locallyConstant_character_pow_eq_one (k := k) l lc m
  rw [map_zero]
  refine χ3 _ _ ?_
  have q0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  generalize p ^ m = q at χ2 q0
  obtain ⟨r, r0, r1, r2⟩ := res p Y k T hF k₀ O π x hπ hx _ _ _ N χ D₂ (tower_ov_pow (tower_ov_pow o₀ n) c) ((L₀.pow n).pow c) χ1
  obtain ⟨f, hf⟩ := (hm (r ^ q)).2 fun a ha => by
    rw [map_pow, r2 ⟨a, ha⟩, mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, χ2]; simp
  have f0 : f ≠ 0 := fun h => pow_ne_zero q r0 (by rw [← hf, h, map_zero])
  obtain ⟨s, hs⟩ := (g1 k k₀ O π hπ M _ _ _ Φ ρ0).2.1 δ.1 f f0
  obtain ⟨b, hb⟩ := he q f s δ q0 (hj (by rw [← pow_mul, hθ, pow_mul, hf, map_pow, r1]))
    (fun P => (unr p Y k T hF N M i hi P).1 q r f hf.symm) hs
  obtain ⟨S, rfl⟩ := IsAlgClosed.exists_pow_nat_eq s (Nat.pos_of_ne_zero q0)
  have m1 := ((Φ.R δ.1).valuation_le_one_iff _).1 hs.le
  have m2 := (rs.ne_zero_iff m1).2 hs
  have m0 : M.κ (S ^ q) * f ≠ 0 := fun h => m2 (by rw [h, rs.zero])
  obtain ⟨a1, a2⟩ := zpow_mem_and_residue_zpow rs m1 m2 e
  obtain ⟨b1, b2⟩ := zpow_mem_and_residue_zpow rs hu ht.1 (-b * q)
  have a3 := rs.mul _ a1 _ b1
  have a4 : Φ.r δ.1 ((M.κ (S ^ q) * f) ^ e * u ^ (-b * q)) ≠ 0 := by rw [a3, a2, b2]; exact mul_ne_zero (zpow_ne_zero _ m2) (zpow_ne_zero _ ht.1)
  have a5 : ord δ.2 (Φ.r δ.1 ((M.κ (S ^ q) * f) ^ e * u ^ (-b * q))) = 0 := by
    rw [a3, a2, b2, ord_mul _ (zpow_ne_zero _ m2) (zpow_ne_zero _ ht.1), ord_zpow, ord_zpow, ord_unif _ ht, hb]; ring
  have a6 := rs.inv (mul_mem a1 b1) a4
  have a7 : W.valuation (i ((M.κ (S ^ q) * f) ^ e * u ^ (-b * q))) = 1 :=
    valuation_eq_one_of_mem_of_inv_mem₆ ((map_ne_zero i).2 (mul_ne_zero (zpow_ne_zero _ m0) (zpow_ne_zero _ u0))) ((hδ _).2.2 ⟨mul_mem a1 b1, (mem_place_iff_ord_nonneg₂ _ _).2 (.inr a5.ge)⟩)
      (by rw [← map_inv₀]; exact (hδ _).2.2 ⟨a6.1, (mem_place_iff_ord_nonneg₂ _ _).2 (.inr (by rw [a6.2, ord_inv, a5, neg_zero]))⟩)
  set z := (algebraMap k T.KK S * r) ^ e * i u ^ (-b) with hz
  have z1 : W.valuation z = 1 := by
    rw [← pow_eq_one_iff_of_nonneg zero_le q0, ← map_pow, ← a7, hz, map_mul i, map_zpow₀ i, map_zpow₀ i, map_mul i, i.commutes, hf, map_pow (algebraMap k T.KK), ← mul_pow, mul_pow (_ ^ e), zpow_mul,
      zpow_natCast, ← zpow_natCast (_ ^ e), ← zpow_mul, mul_comm e, zpow_mul, zpow_natCast]
  have z2 : T.af d z = algebraMap k T.KK (χ ⟨d, dN⟩ ^ e : kˣ) * z := by
    rw [hz, map_mul, map_zpow₀, map_zpow₀, map_mul, T.lin.1, r2 ⟨d, dN⟩, (hm _).1 ⟨u, rfl⟩ d dN, Units.val_zpow_eq_zpow_val, map_zpow₀, mul_left_comm (algebraMap k T.KK S), mul_zpow _ (_ * _), mul_assoc]
  obtain ⟨a, -, ha⟩ := hO z ((W.valuation_le_one_iff _).1 z1.le)
  have z3 := W.valuation.map_sub_lt ((valuation_ringEquiv_lt_one_iff₂ (T.af d) hd _).2 ha) ha
  rw [map_sub (T.af d), T.lin.1, sub_sub_sub_cancel_right, z2, ← sub_one_mul, map_mul, z1, mul_one] at z3
  have q1 : (q : k)⁻¹ ∈ O := (hπ.inv (natCast_mem O q) (by rw [hπ.nat]; exact Nat.cast_ne_zero.2 q0)).1
  have q2 : W.valuation (q : T.KK) = 1 := valuation_eq_one_of_mem_of_inv_mem₆ (by rw [← map_natCast (algebraMap k T.KK)]; exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 q0)) (natCast_mem W q) (by simpa using hW.2 _ q1)
  have := eq_one_of_pow_eq_one_of_valuation_sub_one_lt₄ W q2 (by rw [← map_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, χ2]; simp) z3
  exact Units.ext ((algebraMap k T.KK).injective (by simpa using this))
end ProPGrothendieck.CurveFamilyReduction
