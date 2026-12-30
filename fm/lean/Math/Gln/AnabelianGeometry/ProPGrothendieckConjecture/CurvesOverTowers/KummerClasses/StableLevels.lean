import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.OpenKernel.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.KummerExponents
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.PadicCurves.ConjugationMinusIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A₁ A₂ : CurveWithCusps X} {t : X.Ω} {V : X.ValuationRings}
theorem h1_up (sw : SheetWeierstrassFactorization) (l1 : L1) (l2 : L2) (p2 : p ≠ 2) (l : A₁.IsCoveringWithSameCusps A₂) (i : ∀ s ∈ A₁.J, s • V = V → s ∈ A₂.J) {e a} (h : A₁.HasValueAtPlace₅ t V e a) : ∃ e', A₂.HasValueAtPlace₅ t V e' a := by
  obtain ⟨ρ, b, φ, o, q⟩ := h
  obtain ⟨r, c, s⟩ := go_sh sw p2 o.2.1 l i
  have it : ∀ n : ℕ, A₂.IsDiscSheet₂ t V ((p ^ 2) ^ n * r) c := fun n => by
    induction n with
    | zero => simpa using s
    | succ n ih => rw [pow_succ', mul_assoc]; exact (l1 p X p2 A₂ t V _ c ih).1.1
  have pl : ‖((p : Qb p) ^ 2)‖ < 1 := by
    rw [norm_pow, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
    exact pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one two_ne_zero
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one pl).mul_const r).norm
  rw [zero_mul, norm_zero] at this
  obtain ⟨n, hn⟩ := (this.eventually (ge_mem_nhds (norm_pos_iff.2 o.2.1.2.2.2.1.1))).exists
  exact ⟨_, _, _, φ, (l2 p X p2 A₁ t V ρ b e 0 φ o).2.2.1 A₂ _ c l hn (it n), q⟩
theorem h1_st (lv : LevelsRanksParameters) (p2 : p ≠ 2) (ht : Transcendental (Qb p) t) (l : A₁.IsCoveringWithSameCusps A₂) (i : ∀ s ∈ A₁.J, s • V = V → s ∈ A₂.J) {g} (nm : A₁.NormalisesGroupAndCusps g) (gV : g • V = V) (gt : g t = t) :
    ∃ A₃, A₁.IsCoveringWithSameCusps A₃ ∧ A₂.IsCoveringWithSameCusps A₃ ∧ (∀ s ∈ A₁.J, s • V = V → s ∈ A₃.J) ∧ A₃.NormalisesGroupAndCusps g := by
  let G : Subgroup X.Au :=
    { carrier := {g | A₁.NormalisesGroupAndCusps g ∧ g • V = V ∧ g t = t}
      mul_mem' := fun {a b} x y => ⟨⟨fun s => by rw [← y.1.1 s, ← x.1.1 (b * s * b⁻¹)]; simp [mul_assoc], fun W => by rw [mul_smul, x.1.2, y.1.2]⟩, by rw [mul_smul, y.2.1, x.2.1], by rw [AlgEquiv.mul_apply, y.2.2, x.2.2]⟩
      one_mem' := ⟨⟨by simp, by simp⟩, by simp, rfl⟩
      inv_mem' := fun {a} x => ⟨⟨fun s => by rw [← x.1.1]; simp [mul_assoc], fun W => by rw [← x.1.2, smul_inv_smul]⟩, inv_smul_eq_iff.2 x.2.1.symm, a.symm_apply_eq.2 x.2.2.symm⟩ }
  let H : Subgroup X.Au := ⨅ u : G, A₂.J.comap (MulAut.conj u.1).toMonoidHom
  have mH : ∀ s, s ∈ H ↔ ∀ u ∈ G, u * s * u⁻¹ ∈ A₂.J := fun s => by simp [H]
  have le : H ≤ A₂.J := fun s m => by simpa using (mH s).1 m 1 (one_mem _)
  have fx : ∀ (u s : X.Au) (W : X.ValuationRings), s • W = W → (u * s * u⁻¹) • u • W = u • W := fun u s W e => by rw [mul_smul, inv_smul_smul, mul_smul, e]
  obtain ⟨S, fS, hS⟩ := l.1.2.1
  have op : A₁.IsCoveringGroup H := by
    refine ⟨le.trans l.1.1, ⟨_, fS.biUnion fun f _ => finite_orbit_Fx_singleton ev_holds₂ p2 ht f, fun s m => (mH s).2 fun u w => hS _ (mem_Fx_iff_forall_apply_eq.2 fun x o => ?_)⟩,
      fun W w c s m e => (mH s).2 fun u x => l.1.2.2 _ (Pl_smul_valuationSubring w u) (mt (x.1.2 W).1 c) _ ((x.1.1 s).2 m) (fx u s W e)⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 m (u⁻¹ x) (o.imp (fun o => Set.mem_biUnion o ⟨u⁻¹, mem_Fx_iff_forall_apply_eq.2 fun y e => e ▸ (inv_mem w).2.2, rfl⟩) fun ⟨c, e⟩ => ⟨_, e ▸ c_res_eq_apply_c _ c⟩)]
    exact u.apply_symm_apply x
  obtain ⟨A₃, l3, e3⟩ := (lv p X p2 A₁).1 H op
  have gG : g ∈ G := ⟨nm, gV, gt⟩
  refine ⟨A₃, l3, ⟨(((lv p X p2 A₁).2.1 A₂ l).2.2.2.2 _).2 ⟨l3.1, e3.le.trans le⟩, l3.2.trans l.2.symm⟩, fun s m e => e3.ge ((mH s).2 fun u x => i _ ((x.1.1 s).2 m) ?_), fun s => ?_, fun W => by rw [l3.2]; exact nm.2 W⟩
  · simpa only [x.2.1] using fx u s V e
  rw [e3, mH, mH]
  exact ⟨fun o u x => by simpa [mul_assoc] using o _ (mul_mem x (inv_mem gG)), fun o u x => by simpa [mul_assoc] using o _ (mul_mem x gG)⟩
theorem h1_of (k : LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetFunctionsSeriesZerosUnits ∧ SheetWeierstrassFactorization ∧ KummerExponentsExist ∧ KummerClosedFieldProperty ∧ WildInertiaAndTameGroup ∧ HenselSimpleZeros) (l1 : L1) (l2 : L2) (go : PointValuesInfiniteOrbits) : H1 := by
  obtain ⟨lv, -, -, sw, -⟩ := k
  intro p hp X p2 A hy V hV
  refine (go p X p2 A hy V hV).imp fun A₀ ⟨a0, h⟩ => ⟨a0, fun A₁ t ρ b σ a1 sh rt => ?_⟩
  have on : ∀ a : ℂ_[p], (1 : padicAbsGaloisGroup p) • a = a := instMulSemiringActionAbsGaloisPadicComplex.one_smul
  let H : Subgroup (padicAbsGaloisGroup p) :=
    { carrier := {σ | ∀ A₂, A₁.IsCoveringWithSameCusps A₂ → (∀ s ∈ A₁.J, s • V = V → s ∈ A₂.J) → A₂.FixesValueRatios t V σ}
      mul_mem' := fun {σ τ} x y A₂ l i e e' a a' u u' => by
        have x := x A₂ l i e e' a a' u u'
        have y := congrArg (σ • ·) (y A₂ l i e e' a a' u u')
        simp only [padicComplex_galois_smul_mul₂, ← padicGalois_mul_smul] at y
        by_cases z : a' = 0
        · rw [z, mul_zero, padicAbsGalois_smul_def, map_zero, mul_zero]
        refine mul_right_cancel₀ (b := σ • a') (by rwa [← norm_ne_zero_iff, norm_padicAbsGalois_smul, norm_ne_zero_iff]) ?_
        linear_combination a' * y + (σ * τ) • a' * x
      one_mem' := fun A₂ l i e e' a a' u u' => by rw [on, on]
      inv_mem' := fun {σ} x A₂ l i e e' a a' u u' => by
        have y := congrArg (σ⁻¹ • ·) (x A₂ l i e e' a a' u u')
        simp only [padicComplex_galois_smul_mul₂, ← padicGalois_mul_smul, inv_mul_cancel, on] at y
        exact y.symm }
  have cH : IsClosed (H : Set (padicAbsGaloisGroup p)) := isClosed_of_closure_subset fun τ m A₂ l i e e' a a' u u' => closure_minimal (s := (H : Set (padicAbsGaloisGroup p))) (t := {τ | τ • a * a' = a * τ • a'}) (fun τ o => (show τ ∈ H from o) A₂ l i e e' a a' u u')
    (isClosed_eq ((continuous_padicAbsGalois_orbit a).mul continuous_const) (continuous_const.mul (continuous_padicAbsGalois_orbit a'))) m
  obtain ⟨S, fS, hS⟩ := (lv p X p2 A₁).2.2.1
  obtain ⟨U, hU⟩ := exists_openSubgroup_res_lift_stabilizer (A.st V hV).1 (fS.insert t)
  have cj : ∀ γ ∈ U, ∀ τ ∈ H, γ⁻¹ * τ * γ ∈ H := fun γ m τ x A₂ l i e e' a a' u u' => by
    obtain ⟨g, g1, g2, rfl⟩ := hU γ m
    have gt := mem_Fx_iff_forall_apply_eq.1 g1 t (.inl rfl)
    obtain ⟨A₃, l3, l3', i3, nm⟩ := h1_st lv p2 sh.1 l i (hS g (Fx_le_Fx_of_subset (Set.subset_insert _ _) g1)) g2 gt
    have mv : ∀ e a, A₂.HasValueAtPlace₅ t V e a → ∃ e', A₃.HasValueAtPlace₅ t V e' (X.res g • a) := fun e a u => by
      obtain ⟨e', r, d, φ, o, q⟩ := h1_up sw l1 l2 p2 l3' (fun s m => i3 s (l.1.1 m)) u
      have := (l2 p X p2 A₃ t V r d _ 0 φ o).2.2.2.1 _ nm
      rw [gt, g2] at this
      exact ⟨_, _, _, _, this, congrArg _ q⟩
    obtain ⟨_, w⟩ := mv e a u
    obtain ⟨_, w'⟩ := mv e' a' u'
    have y := congrArg ((X.res g)⁻¹ • ·) (x A₃ l3 i3 _ _ _ _ w w')
    simp only [padicComplex_galois_smul_mul₂, ← padicGalois_mul_smul, inv_mul_cancel, on, ← mul_assoc] at y
    exact y
  let N := U.toSubgroup.normalCore
  have cN : IsClosed (N : Set (padicAbsGaloisGroup p)) := U.toSubgroup.normalCore_isClosed U.isClosed
  have sN : Birational₂.IsSubnormalUpToFiniteIndex 1 N := ⟨cN, ⊤, le_top, .inr inferInstance, rfl⟩
  have NU : ∀ γ ∈ N, γ⁻¹ ∈ U := fun γ m => U.toSubgroup.normalCore_le (inv_mem m)
  have e0 : H ⊓ N = ⊥ := by
    by_contra n
    obtain ⟨A₂, l, i, z⟩ := h A₁ t ρ b 2 (H ⊓ N) a1 sh ⟨cH.inter cN, N, inf_le_right, .inr ⟨fun τ m γ => ⟨by simpa using cj _ (NU γ γ.2) τ m.1, (γ * τ * γ⁻¹).2⟩⟩, sN⟩ n
    exact one_ne_zero ((Subgroup.relIndex_eq_one.2 inf_le_left).symm.trans (z H fun τ m => m A₂ l i))
  by_contra n
  refine n (Birational₂.subnormalCentralizerTrivial_holds p ℚ_[p] (Qb p) (.inr ⟨.refl _⟩) 1 N σ sN (fun e => ?_) fun γ m => ?_)
  · obtain ⟨A₂, l, i, z⟩ := h A₁ t ρ b 0 ⊤ a1 sh rfl fun o => n (Subgroup.mem_bot.1 (o.le trivial))
    have := compactSpace_padicAbsGaloisGroup (p := p)
    have : Finite (_ ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
    have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    refine Subgroup.FiniteIndex.index_ne_zero (H := N) ?_
    rw [← Subgroup.relIndex_top_right]
    exact z N fun τ m => Subgroup.mem_bot.1 (e.le m) ▸ H.one_mem A₂ l i
  · have : γ * σ * γ⁻¹ * σ⁻¹ ∈ H ⊓ N := ⟨mul_mem (by simpa using cj _ (NU γ m) σ rt) (H.inv_mem rt), show _ ∈ N by
      simpa only [mul_assoc] using mul_mem m (U.toSubgroup.normalCore_normal.conj_mem _ (inv_mem m) σ)⟩
    rw [e0, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    exact this.symm
end ProPGrothendieck.CurvesOverTowers
