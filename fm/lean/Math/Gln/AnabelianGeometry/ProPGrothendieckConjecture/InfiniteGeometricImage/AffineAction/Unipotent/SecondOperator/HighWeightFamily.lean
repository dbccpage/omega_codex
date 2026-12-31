import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.NilpotentDefect

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.SO.F ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
attribute [local instance 2000] tR
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {G : Subgroup (MulAut Q)} {U : Subgroup Q} {θ d : MulAut Q →₀ ℂ_[p]} {x : Q → ℂ_[p]} {a : Q → Polynomial ℂ_[p]}
  {h : ℕ} {z : Fin h ⊕ Fin h → U}
omit [IsTopologicalGroup Q] in
theorem fs_t1 {Φ : (Fin h ⊕ Fin h → ℂ_[p]) →ₗ[ℂ_[p]] Q → ℂ_[p]} {T : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℂ_[p]} {L : (Q → ℂ_[p]) → Q → ℂ_[p]} (f : ∀ v, IsZeroExtendedHom U (Φ v) ∧ ∀ i, Φ v (z i) = v i) (l : ∀ v, L (Φ v) = Φ (T *ᵥ v))
    {M} (r : t4R x a 1 z L M) : (of (M ∘ z)).map (cf 0 0 0) = T := toLin'.injective (LinearMap.ext fun v => funext fun i => by
  have := (r (z i)).2.1 (Φ v ∘ Subtype.val) (Submodule.subset_span ⟨(f v).1.1.comp continuous_subtype_val, fun y w => by simpa using (f v).1.2.2 _ y.2 _ w.2⟩)
  rw [show Function.extend Subtype.val (Φ v ∘ Subtype.val) 0 = Φ v from funext fun y => (em (y ∈ U)).elim (fun o => Subtype.val_injective.extend_apply _ _ (⟨y, o⟩ : U)) fun o =>
    (Function.extend_apply' _ _ _ fun ⟨w, e⟩ => o (e ▸ w.2)).trans ((f v).1.2.1 y o).symm, l, (f _).2] at this
  simp only [Function.comp, (f v).2] at this
  exact this.symm)
set_option maxHeartbeats 1600000 in
theorem fs_co {κ e : ℂ_[p]} (φ : ℂ_[p] →+ ℝ) (f1 : φ κ = 1) (he : 2 < φ e) (K : cocyclePointHypotheses p G z) (n : t4P U x a) (m : ∀ k ∈ θ.support ∪ d.support, k ∈ G)
    (x1 : lw θ x = κ • x) (x2 : lw d x = 0) (a1 : ∀ n, lw θ (fun y => (a y).coeff n) = fun y => ((2 * κ) • a y + (a y).derivative).coeff n) (a2 : ∀ n, lw d (fun y => (a y).coeff n) = fun y => (Polynomial.C (x y)).coeff n)
    (inj : ∀ c ∈ PlaneCocycles (PlaneCharacter x a (1 : U →* ℂ_[p])), c ∘ z = 0 → c = 0)
    (Φ : (Fin h ⊕ Fin h → ℂ_[p]) →ₗ[ℂ_[p]] Q → ℂ_[p]) (T : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℂ_[p]) (f : ∀ v, IsZeroExtendedHom U (Φ v) ∧ ∀ i, Φ v (z i) = v i) (l : ∀ v, lw θ (Φ v) = Φ (T *ᵥ v))
    (c2 : ∀ u v, SurfaceGroupOuterActions.mu (T *ᵥ u) v + SurfaceGroupOuterActions.mu u (T *ᵥ v) = e * SurfaceGroupOuterActions.mu u v) (xz : ∃ i, x (z i) ≠ 0) (az : ∃ i, (a (z i)).coeff 0 ≠ 0)
    (FLh : ∀ (J L : Type) [Fintype J] [Fintype L] (c : J → U → PolynomialPowerSeries ℂ_[p]⟦X⟧) (ν : J → ℂ_[p]) (u : L → Q → ℂ_[p]) (ω : L → ℂ_[p]) (N : ℕ),
      (∀ b, c b ∈ PlaneCocycles (PlaneCharacter x a (1 : U →* ℂ_[p])) ∧ ActsOnCoefficients (lw θ) (c b) (D0 κ (2 * κ) ∘ c b - ν b • c b) ∧ φ e ≤ φ (-ν b)) → (∀ a, IsZeroExtendedHom U (u a) ∧ (∃ m : ℕ, (fun f => lw θ f - ω a • f)^[m] (u a) = 0) ∧ φ (ω a) < φ e) → LinearIndependent ℂ_[p] u →
      ∃ Λ : L → Fin h ⊕ Fin h → PolynomialPowerSeries ℂ_[p]⟦X⟧, (∀ a n i, cf 0 (n + 1) 0 (Λ a i) = 0) ∧ (∀ a a', ∑ i, cf 0 0 0 (Λ a i) * u a' (z i) = if a = a' then 1 else 0) ∧ (∀ a b, ProPGrothendieck.SO.P.HasOrderAtLeast N (∑ i, Λ a i * c b (z i))) ∧
        ∀ b d', d' ∈ PlaneCocycles (PlaneCharacter x a (1 : U →* ℂ_[p])) → ActsOnCoefficients (lw d) (c b) ((fun y => X * dw (c b y)) - d') → ∀ v v', ProPGrothendieck.SO.P.HasOrderAtLeast N ((∑ i, Λ v i * (PlaneCharacter x a (1 : U →* ℂ_[p]) (z i) - 1)) * (∑ i, Λ v' i * d' (z i)) - (∑ i, Λ v' i * (PlaneCharacter x a (1 : U →* ℂ_[p]) (z i) - 1)) * ∑ i, Λ v i * d' (z i))) :
    ∃ (m : ℕ) (c : Fin (m + 1) → U → PolynomialPowerSeries ℂ_[p]⟦X⟧) (ν : Fin (m + 1) → ℂ_[p]) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) (PolynomialPowerSeries ℂ_[p]⟦X⟧)) (W : Multiset ℂ_[p]),
      LinearIndependent (PolynomialPowerSeries ℂ_[p]⟦X⟧) c ∧ c 0 = PlaneCharacter x a (1 : U →* ℂ_[p]) - 1 ∧ (∀ j : ℕ, (T ^ j).trace = (W.map (· ^ j)).sum) ∧ Finset.univ.val.map (-ν ·) = 0 ::ₘ W.filter (φ e ≤ φ ·) ∧
      ∀ i, c i ∈ PlaneCocycles (PlaneCharacter x a (1 : U →* ℂ_[p])) ∧ ActsOnCoefficients (lw θ) (c i) (D0 κ (2 * κ) ∘ c i - ν i • c i) ∧ ActsOnCoefficients (lw d) (c i) ((fun y => X * dw (c i y)) - ∑ j, B j i • c j) := by
  have h1 : (1 : U →* ℂ_[p]) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
  have k0 : κ ≠ 0 := fun o => by rw [o, map_zero] at f1; exact zero_ne_one f1
  have m1 := fun k o => m k (Finset.mem_union_left _ o)
  have m2 := fun k o => m k (Finset.mem_union_right _ o)
  obtain ⟨A, B0, rA, rB, s1, s2, s3, s4⟩ := exists_operator_matrices_preserving_cocycles (α := κ) (β := 2 * κ) K n h1 m x1 x2 a1 a2
  obtain ⟨e1, e2, e3, -⟩ := K.2.2.2.2.2 x a n 1 h1
  have TA : (of (A ∘ z)).map (cf 0 0 0) = T := fs_t1 f l rA
  have X0 : ∀ i, cf 0 0 0 ((PlaneCharacter x a (1 : U →* ℂ_[p]) ∘ z - 1) i) = 0 := fun i => by simp [cf_Ex_eq, show cf 0 0 0 (1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) = 1 by simp [cf]]
  have X1 : ∀ i, cf 1 0 0 ((PlaneCharacter x a (1 : U →* ℂ_[p]) ∘ z - 1) i) = x (z i) := fun i => by simp [cf_Ex_eq, show cf 1 0 0 (1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) = 0 by simp [cf, coeff_one]]
  have X2 : ∀ i, cf 0 0 1 ((PlaneCharacter x a (1 : U →* ℂ_[p]) ∘ z - 1) i) = (a (z i)).coeff 0 := fun i => by simp [cf_Ex_eq, show cf 0 0 1 (1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) = 0 by simp [cf, coeff_one]]
  have X3 : ∀ i j m, cf j (m + 1) 0 ((PlaneCharacter x a (1 : U →* ℂ_[p]) ∘ z - 1) i) = 0 := fun i j m => by simp [cf_Ex_eq, show cf j (m + 1) 0 (1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) = 0 by simp [cf, Polynomial.coeff_one], Polynomial.coeff_one]
  generalize hE : PlaneCharacter x a (1 : U →* ℂ_[p]) = E at *
  have p1 : ∀ c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧, fs_th κ (2 * κ) (of (A ∘ z)) (c ∘ z) = (a0 κ (2 * κ) ∘ c - fun y => ∑ e, A y e * c (z e)) ∘ z := fun c => rfl
  obtain ⟨μ, g, Gi, η, gG, Gg, hg, tr, gη, η1, ⟨i1, hi1⟩, ⟨i2, hi2⟩, hi⟩ := fs_hi k0 φ f1 (E ∘ z - 1) (of (A ∘ z)) (fun a b i m => (rA _).1 _ _ _) X3 ((p1 (E - 1)).trans (congrArg (· ∘ z) s1)) (fun v o' => by
      obtain ⟨c, o, rfl⟩ := (e1 v).1 o'
      exact (e1 _).2 ⟨_, s2 c o, rfl⟩) X0 (fun o => xz.elim fun i w => w ((X1 i).symm.trans (congrFun o i))) (fun o => az.elim fun i w => w ((X2 i).symm.trans (congrFun o i))) (TA.symm ▸ c2)
  choose cb cb1 cb2 using fun b : {b // φ e ≤ φ (-μ b)} => (e1 _).1 (hi b.1 b.2)
  have cv : ∀ b i, cb b (z i) = g i b.1 := fun b i => congrFun (cb2 b) i
  have ij : ∀ c c', c ∈ PlaneCocycles E → c' ∈ PlaneCocycles E → c ∘ z = c' ∘ z → c = c' := fun c c' u v o => sub_eq_zero.1 (inj _ (sub_mem u v) (sub_eq_zero.2 o))
  have ts : ∀ b, (a0 κ (2 * κ) ∘ cb b - fun y => ∑ e, A y e * cb b (z e)) = μ b.1 • cb b := fun b => ij _ _ (s2 _ (cb1 b)) (Submodule.smul_of_tower_mem _ _ (cb1 b)) (by
    rw [← p1]
    show _ = μ b.1 • (cb b ∘ z)
    rw [cb2]
    exact funext fun i => hg i b.1)
  have as : ∀ b, ActsOnCoefficients (lw θ) (cb b) (D0 κ (2 * κ) ∘ cb b - μ b.1 • cb b) := fun b => by
    rw [← ts b]
    exact (sub_sub_cancel (a0 κ (2 * κ) ∘ cb b) _).symm ▸ (t4_ax K n h1 m1 rA (hE ▸ cb1 b)).ac
  obtain ⟨db, hdb⟩ : ∃ db : {b // φ e ≤ φ (-μ b)} → U → PolynomialPowerSeries ℂ_[p]⟦X⟧, ∀ b, db b = aw ∘ cb b - fun y => ∑ e, B0 y e * cb b (z e) := ⟨_, fun _ => rfl⟩
  have db1 : ∀ b, db b ∈ PlaneCocycles E := fun b => hdb b ▸ s4 _ (cb1 b)
  have ad' : ∀ b, ActsOnCoefficients (lw d) (cb b) ((fun y => X * dw (cb b y)) - db b) := fun b => by
    rw [hdb]
    exact (sub_sub_cancel (aw ∘ cb b) _).symm ▸ (t4_ax K n h1 m2 rB (hE ▸ cb1 b)).ac
  have gw : ∀ (l' : ℂ_[p]) b, ∃ m : ℕ, (fun f => lw θ f - (-μ b) • f)^[m] (Φ fun i => cf 0 0 0 (fs_e l' (g i b))) = 0 := fun l' b => by
    obtain ⟨dd, hd⟩ := constant_column_generalized_eigenvector (of (A ∘ z)) g μ (fun a b n => (rA _).1 _ _ _) hg l' b
    rw [TA] at hd
    have it : ∀ (n : ℕ) v, (fun f => lw θ f - (-μ b) • f)^[n] (Φ v) = Φ (((T.mulVecLin + μ b • 1 : Module.End ℂ_[p] _) ^ n) v) := fun n => n.rec (fun v => by simp) fun n ih v => by
      rw [Function.iterate_succ_apply', ih, l, pow_succ', Module.End.mul_apply]
      simp only [LinearMap.add_apply, mulVecLin_apply, LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul, neg_smul, sub_neg_eq_add]
    exact ⟨dd, by rw [it, hd, map_zero]⟩
  have li : ∀ l' : ℂ_[p], LinearIndependent ℂ_[p] fun a : {b // ¬ φ e ≤ φ (-μ b)} => Φ fun i => cf 0 0 0 (fs_e l' (g i a.1)) := fun l' => by
    have h0 := congrArg (fs_c0.comp (fs_e l')).mapMatrix Gg
    rw [map_mul, map_one] at h0
    have := (fs_in h0 (ι := fun a : {b // ¬ φ e ≤ φ (-μ b)} => a.1) Subtype.val_injective).map' Φ (LinearMap.ker_eq_bot'.2 fun v o => funext fun i => ((f v).2 i).symm.trans (by rw [o]; rfl))
    exact (funext fun a => congrArg Φ (funext fun i => constant_term_eq_coeff_zero.symm) : (fun a : {b // ¬ φ e ≤ φ (-μ b)} => Φ fun i => cf 0 0 0 (fs_e l' (g i a.1))) = _) ▸ this
  have mi : ∀ b0 (a b : {b // ¬ φ e ≤ φ (-μ b)}), η a.1 * (Gi *ᵥ (db b0 ∘ z)) b.1 - η b.1 * (Gi *ᵥ (db b0 ∘ z)) a.1 = 0 := fun b0 => low_minors_eq_zero_of_dual_rows (Equiv.sumCompl fun b => φ e ≤ φ (-μ b)) g η (Gi *ᵥ (db b0 ∘ z)) fun N l' => by
    obtain ⟨Λ, q1, q2, q3, q4⟩ := FLh _ _ cb (fun b => μ b.1) (fun a : {b // ¬ φ e ≤ φ (-μ b)} => Φ fun i => cf 0 0 0 (fs_e l' (g i a.1))) (fun a => -μ a.1) N (fun b => ⟨cb1 b, as b, b.2⟩) (fun a => ⟨(f _).1, gw l' a.1, lt_of_not_ge a.2⟩) (li l')
    refine ⟨Λ, q1, fun a a' => ?_, fun a b => ?_, fun a a' => ?_⟩
    · have := q2 a a'
      simp only [(f _).2] at this
      exact this
    · have := q3 a b
      simp only [cv] at this
      exact this
    · rw [gη, mulVec_mulVec, gG, one_mulVec]
      exact q4 b0 _ (db1 b0) (ad' b0) a a'
  have w1 : -μ i1 = κ := by have := (weight_eq_of_euler_eigenvector_coeff_ne_zero (η1 i1) hi1).1; push_cast at this; linear_combination -this
  have w2 : -μ i2 = 2 * κ := by have := (weight_eq_of_euler_eigenvector_coeff_ne_zero (η1 i2) hi2).1; push_cast at this; linear_combination -this
  have lo1 : ¬ φ e ≤ φ (-μ i1) := by rw [w1, f1]; linarith
  have lo2 : ¬ φ e ≤ φ (-μ i2) := by rw [w2, two_mul, map_add, f1]; linarith
  choose lam hl using fun b0 => exists_proportional_on_low_indices k0 (fun a => ¬ φ e ≤ φ (-μ a)) μ η (Gi *ᵥ (db b0 ∘ z)) η1 lo1 lo2 hi1 hi2 fun a b ha hb => mi b0 ⟨a, ha⟩ ⟨b, hb⟩
  have dc : ∀ b0, db b0 = lam b0 • (E - 1) + ∑ b, ((Gi *ᵥ (db b0 ∘ z)) b.1 - lam b0 * η b.1) • cb b := fun b0 => ij _ _ (db1 b0) (add_mem (Submodule.smul_mem _ _ e3) (sum_mem fun b _ => Submodule.smul_mem _ _ (cb1 b))) (by
    refine (eq_smul_add_sum_high_weight_columns gG (fun b => φ e ≤ φ (-μ b)) η (db b0 ∘ z) (lam b0) (hl b0)).trans ?_
    rw [gη]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply, cv])
  obtain ⟨ej⟩ : Nonempty (Fin (Fintype.card {b // φ e ≤ φ (-μ b)}) ≃ {b // φ e ≤ φ (-μ b)}) := ⟨(Fintype.equivFin _).symm⟩
  obtain ⟨c, hc0, hcs⟩ : ∃ c : Fin (Fintype.card {b // φ e ≤ φ (-μ b)} + 1) → U → PolynomialPowerSeries ℂ_[p]⟦X⟧, c 0 = E - 1 ∧ ∀ i : Fin _, c i.succ = cb (ej i) := ⟨Fin.cons (E - 1) fun i => cb (ej i), rfl, fun _ => rfl⟩
  obtain ⟨B, hB0, hB1, hB2⟩ : ∃ B : Matrix (Fin (Fintype.card {b // φ e ≤ φ (-μ b)} + 1)) (Fin (Fintype.card {b // φ e ≤ φ (-μ b)} + 1)) (PolynomialPowerSeries ℂ_[p]⟦X⟧), (∀ j, B j 0 = 0) ∧ (∀ i : Fin _, B 0 i.succ = lam (ej i)) ∧
      ∀ j i : Fin _, B j.succ i.succ = (Gi *ᵥ (db (ej i) ∘ z)) (ej j).1 - lam (ej i) * η (ej j).1 :=
    ⟨of fun j i => Fin.cases 0 (fun i' => Fin.cases (lam (ej i')) (fun j' => (Gi *ᵥ (db (ej i') ∘ z)) (ej j').1 - lam (ej i') * η (ej j').1) j) i, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨_, c, Fin.cons 0 fun i => μ (ej i).1, B, Finset.univ.val.map fun b => -μ b, Fintype.linearIndependent_iff.2 fun y o => ?_, hc0, fun j => ?_, fs_mu μ (fun w => φ e ≤ φ w) ej, Fin.cases ⟨hc0 ▸ e3, ?_, ?_⟩ fun i => ⟨hcs i ▸ cb1 _, ?_, ?_⟩⟩
  · refine coeffs_eq_zero_of_column_relation Gg η (ι := fun i => (ej i).1) (a1 := i1) (fun i j w => ej.injective (Subtype.ext w)) (fun w => hi1 (by rw [w]; exact polynomialPowerSeries_coeff_zero)) (fun i (w : (ej i).1 = i1) => lo1 (w ▸ (ej i).2)) y ?_
    rw [gη]
    funext i
    have w := congrFun o (z i)
    rw [Fin.sum_univ_succ] at w
    simp only [hc0, hcs, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply, Pi.one_apply, cv] at w
    simpa only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply, Pi.one_apply, Function.comp_apply] using w
  · rw [Multiset.map_map, ← TA]
    exact (tr j).symm
  · rw [hc0, Fin.cons_zero, zero_smul, sub_zero]
    have q := (t4_ax K n h1 m1 rA (hE ▸ e3)).ac
    rw [hE, ← sub_eq_zero.1 s1] at q
    exact q
  · rw [hc0, Finset.sum_eq_zero fun j _ => by rw [hB0, zero_smul], sub_zero]
    have q := (t4_ax K n h1 m2 rB (hE ▸ e3)).ac
    rw [hE, ← sub_eq_zero.1 s3] at q
    exact q
  · rw [hcs, Fin.cons_succ]
    exact as _
  · rw [Fin.sum_univ_succ, hc0, hB1]
    simp only [hcs, hB2]
    rw [ej.sum_comp fun b => ((Gi *ᵥ (db (ej i) ∘ z)) b.1 - lam (ej i) * η b.1) • cb b, ← dc]
    exact ad' _
end ProPGrothendieck.SO.A.U
