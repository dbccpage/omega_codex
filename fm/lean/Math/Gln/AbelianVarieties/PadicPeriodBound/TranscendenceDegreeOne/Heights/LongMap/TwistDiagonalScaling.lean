import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.FlatFrames.LowerBound
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.FlatFrames.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.CentralMaps
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ExtensionAndOrthogonality
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.CentralMaps

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
open MumfordTateTateForms.LU (JGr)
open JetTheory (FunOf)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {X Y Z X' Z' : Type*} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] [MetricSpace Z] [Hadamard Z] [HCone Z]
  [MetricSpace X'] [Hadamard X'] [HCone X'] [MetricSpace Z'] [Hadamard Z'] [HCone Z'] {L : Set X} {L' : Set X'}
theorem see_comp_on_preimage {T : Set Y} {f : X → Y} {g : Y → Z} (a : See L f) (b : See T g) : See {x | x ∈ L ∧ f x ∈ T} fun x => g (f x) :=
  ⟨(a.pre (.of b.cl b.cn)).1, ⟨⟨a.cn.zero, (a.isoOn.zero a.cn).symm ▸ b.cn.zero⟩, fun t x m => ⟨a.cn.smul t m.1, (a.isoOn.1 t x m.1).symm ▸ b.cn.smul t m.2⟩,
    fun x m y m' => ⟨a.cn.box m.1 m'.1, (a.isoOn.2 x m.1 y m'.1).2.symm ▸ b.cn.box m.2 m'.2⟩⟩,
    fun x m => (b.nrm _ m.2).trans (a.nrm x m.1), fun x m y m' => (b.iso _ m.2 _ m'.2).trans (a.iso x m.1 y m'.1)⟩
theorem exists_see_leftInverse {r : X → Z} (a : See L r) : ∃ i : Z → X, See (r '' L) i ∧ ∀ x ∈ L, i (r x) = x := by
  have : Nonempty X := ⟨0⟩
  have e : ∀ x ∈ L, invFunOn r L (r x) = x := fun x m => Set.InjOn.leftInvOn_invFunOn (fun _ p _ q => a.inj p q) m
  refine ⟨_, ⟨a.image.1, a.image.2, ?_, ?_⟩, e⟩
  · rintro _ ⟨x, m, rfl⟩; rw [e x m, a.nrm x m]
  · rintro _ ⟨x, m, rfl⟩ _ ⟨y, m', rfl⟩; rw [e x m, e y m', a.iso x m y m']
theorem tw_abs {r₁ r₂ : X → Z} {r₁' r₂' : X' → Z'} {U : X → X'} (a : See L r₁) (b : See L r₂) (u : Iso U) (a' : See L' r₁') (b' : See L' r₂') :
    ∃ (𝒟 : Set X) (ρ : X → X'), See 𝒟 ρ ∧ ∀ y z, y ∈ 𝒟 ∧ ρ y = z ↔ ∃ y', (y ∈ L ∧ y' ∈ L ∧ r₁ y = r₂ y') ∧ z ∈ L' ∧ U y' ∈ L' ∧ r₁' z = r₂' (U y') := by
  obtain ⟨i, p, e⟩ := exists_see_leftInverse b
  obtain ⟨i', p', e'⟩ := exists_see_leftInverse a'
  refine ⟨_, _, see_comp_on_preimage (see_comp_on_preimage ((see_comp_on_preimage a p).comp u) b') p', fun y z => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨⟨⟨m, y', m', q⟩, k⟩, x, n, q'⟩, rfl⟩
    simp only [← q, e y' m'] at k q' ⊢
    exact ⟨y', ⟨m, m', rfl⟩, by rwa [← q', e' x n], k, by rw [← q', e' x n]⟩
  · rintro ⟨y', ⟨m, m', q⟩, n, k, q'⟩
    simp only [Set.mem_setOf_eq, q, e y' m', ← q', e' z n]
    exact ⟨⟨⟨⟨m, y', m', rfl⟩, k⟩, z, n, rfl⟩, trivial⟩
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {j : ℕ} {R : Type} [CommRing R]
def diagonalScalingOn (X : Set (c.LevelRowIndex j)) (r : R) : LevelMatrix₂ c j R := diagonal fun y => if y ∈ X then r else 1
theorem diagonalScalingOn_mul_eq_one (X : Set (c.LevelRowIndex j)) {r r' : R} (e : r * r' = 1) : diagonalScalingOn X r * diagonalScalingOn X r' = 1 := by
  rw [diagonalScalingOn, diagonalScalingOn, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext y; split_ifs <;> simp [e]
theorem pattern_diagonalScalingOn (X : Set (c.LevelRowIndex j)) {r r' : R} (e : r * r' = 1) : Pat X X (diagonalScalingOn X r) := ⟨.of_mul_eq_one _ (diagonalScalingOn_mul_eq_one X e), fun y y' z => by
  obtain rfl : y = y' := by_contra fun q => z (by simp [diagonalScalingOn, q])
  exact and_self_iff.2 (by_contra fun q => z (by simp [diagonalScalingOn, q]))⟩
theorem diagonalScalingOn_mul_compl (X : Set (c.LevelRowIndex j)) (r : R) : diagonalScalingOn X r * diagonalScalingOn Xᶜ r = diagonalScalingOn Set.univ r := by
  rw [diagonalScalingOn, diagonalScalingOn, diagonalScalingOn, diagonal_mul_diagonal]; congr 1; funext y; by_cases q : y ∈ X <;> simp [q]
theorem diagonalScalingOn_univ (r : R) : diagonalScalingOn (Set.univ : Set (c.LevelRowIndex j)) r = r • 1 := by simp [diagonalScalingOn, smul_one_eq_diagonal]
theorem mul_diagonalScalingOn_univ_comm (r : R) (t : LevelMatrix₂ c j R) : t * diagonalScalingOn Set.univ r = diagonalScalingOn Set.univ r * t := by simp [diagonalScalingOn_univ]
theorem jetGrowth_diagonalScalingOn (X : Set (c.LevelRowIndex j)) {u : ℂ} {B : ℝ} (p : 1 ≤ B) (q : ‖u‖ ≤ B) (W y y') : JGr B W (diagonalScalingOn X (.C u : PS n ℂ) y y') := fun β _ => by
  refine le_trans ?_ (le_self_pow₀ p (Nat.succ_ne_zero _))
  rw [diagonalScalingOn, diagonal_apply]
  split_ifs
  · rw [MvPowerSeries.coeff_C]; split_ifs; exacts [q, by simp; linarith]
  · rw [MvPowerSeries.coeff_one]; split_ifs <;> simp <;> linarith
  · simp; linarith
theorem diagonalScalingOn_univ_commute_map (r : R) (m : SignedMove) (B M) (a) : tq v j (.lin (diagonalScalingOn Set.univ r)) * (Cx.Tm v m j B M).map (pr a) = (Cx.Tm v m j B M).map (pr a) * tq v j (.lin (diagonalScalingOn Set.univ r)) := by
  let L := (MvPolynomial.basisMonomials (Fin (g + g)) R).constr R a
  have z : ∀ P, pr a P = L (P.map (Int.castRingHom R)) := fun P => by
    induction P using MvPolynomial.induction_on' with
    | add P P' p q => simp only [map_add, p, q]
    | monomial d x =>
      rw [pairing_monomial₂, MvPolynomial.map_monomial, ← mul_one (Int.castRingHom R x), ← smul_eq_mul, ← MvPolynomial.smul_monomial, map_smul]
      exact (zsmul_eq_mul _ _).trans (congrArg _ ((MvPolynomial.basisMonomials _ R).constr_basis R a d).symm)
  have e : (tq v j (.lin (diagonalScalingOn Set.univ r))).map MvPolynomial.C * (Cx.Tm v m j B M).map (MvPolynomial.map (Int.castRingHom R)) =
      (Cx.Tm v m j B M).map (MvPolynomial.map (Int.castRingHom R)) * (tq v j (.lin (diagonalScalingOn Set.univ r))).map MvPolynomial.C := by
    rw [shearPolynomialMatrix_map, map_linear_action, ← affineActionMatrix_mul, ← affineActionMatrix_mul, SignedMove.sh, ← map_mul, ← map_mul, show (diagonalScalingOn Set.univ r).map MvPolynomial.C = diagonalScalingOn Set.univ (MvPolynomial.C r) by
      simp [diagonalScalingOn], mul_diagonalScalingOn_univ_comm]
  ext y x
  have := congrArg L (congrFun (congrFun e y) x)
  simp only [Matrix.mul_apply, map_apply, map_sum, mul_comm _ (MvPolynomial.C _), MvPolynomial.C_mul', map_smul, smul_eq_mul] at this
  simp only [Matrix.mul_apply, map_apply, z, mul_comm _ (tq v j _ _ _)]
  exact this
theorem sc_hat {s : c.Zn j} (u : IsUnit (diagonalScalingOn (Set.univ : Set (c.LevelRowIndex j)) s)) (r : R) (f : c.cov.S j →+* R) (m W a) :
    Commute (pq v (diagonalScalingOn Set.univ s) (diagonalScalingOn Set.univ r)) ((moveMonomialMatrix v m W a j).map f) := by
  rw [hat_map]
  refine .sum_right _ _ _ fun x _ => ?_
  have : Commute (c.pm R (.lin (diagonalScalingOn Set.univ s))) (CharacterBlockMatrix (f (c.em j fun _ => c.zN j)) (c.E8 j) (fun μ => c.pm R (m.sh Φ.E μ)) x) :=
    .sum_right _ _ _ fun μ _ => .smul_right (by exact permutationMatrix_conj (u.map _) (by rw [SignedMove.sh, ← map_mul, ← map_mul, mul_diagonalScalingOn_univ_comm])) _
  rw [Commute, SemiconjBy, pq, ← mul_kronecker_mul, ← mul_kronecker_mul, this.eq, diagonalScalingOn_univ_commute_map]
variable (c) in
def χd (b : Bool) (j : ℕ) (σ : c.Gx.ι j) : c.Zn j := (c.X j).χ (cond b (c.eG j σ) (c.eG j σ)⁻¹) ^ δ
def ud (δ : ℕ) (b : Bool) : ℂ := cond b (2 * Real.pi * Complex.I)⁻¹ (2 * Real.pi * Complex.I) ^ δ
theorem χd_mul (b σ) : χd c b j σ * χd c (!b) j σ = 1 := by cases b <;> simp [χd, ← mul_pow, ← map_mul]
theorem C_mul_C_not_eq_one (b) : (.C (ud δ b) * .C (ud δ (!b)) : PS n ℂ) = 1 := by
  have := Complex.two_pi_I_ne_zero
  rw [← map_mul, ud, ud, ← mul_pow]
  cases b
  · rw [Bool.not_false, cond_false, cond_true, mul_inv_cancel₀ this, one_pow, map_one]
  · rw [Bool.not_true, cond_false, cond_true, inv_mul_cancel₀ this, one_pow, map_one]
abbrev sN (b : Bool) (X : ∀ j, Set (c.LevelRowIndex j)) (j : ℕ) (σ : c.Gx.ι j) := diagonalScalingOn (X j) (χd c b j σ)
abbrev sR (b : Bool) (X : ∀ j, Set (c.LevelRowIndex j)) (j : ℕ) := diagonalScalingOn (X j) (.C (ud δ b) : PS n ℂ)
abbrev LetterSubset (c : Cx A Φ K l k δ Ax) (j : ℕ) : Set (c.LevelRowIndex j) := Set.univ
theorem isUnit_twist_scaling {b} {X : ∀ j, Set (c.LevelRowIndex j)} (σ) : IsUnit (sN b X j σ) := (pattern_diagonalScalingOn _ (χd_mul b σ)).1
variable {e e' : BoxSides c.b c.V} {s s' M D : ℕ → ℕ} {y y' : CarrierSpace v e} {α : At (c := c) s M} {m : SignedMove} {a : ℕ → Fin c.gens.κ → ℕ}
theorem Fr.sc {b a B} (F : Fr v α b a B) (u X) : Tame α.et (ρ v α.o (sN u X) (sR u X)) :=
  F.tw _ (le_max_left 1 (max ‖ud δ u‖ ‖ud δ (!u)‖)) (t' := sR (!u) X) fun _ => ⟨diagonalScalingOn_mul_eq_one _ (C_mul_C_not_eq_one u), fun _ _ _ =>
    ⟨jetGrowth_diagonalScalingOn _ (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)) _ _ _, jetGrowth_diagonalScalingOn _ (le_max_left _ _) (le_max_of_le_right (le_max_right _ _)) _ _ _⟩⟩
variable (v α) in
abbrev Sc := ρ v α.o (sN true (LetterSubset c)) (sR true (LetterSubset c))
variable (α y y') in
def ScalingRelation : Prop := y ∈ Lo s e ∧ y' ∈ Lo s e ∧ α.E.act (Sc v α) (α.see y) = α.see y'
variable (hC : 2 * c.h ≤ c.C) (I : c.WindowInRange v) (T : Thin v e s) (L : Le' (c := c) 0 (M ·) (c.Q · ^ c.lam))
include hC
theorem sc_ρ {h t} (u : ∀ σ, IsUnit (h j σ)) : Commute (Sc v α j) (ρ v α.o h t j) := by
  rw [Commute, SemiconjBy, ← ρ_mul (jets hC) u isUnit_twist_scaling, ← ρ_mul (jets hC) isUnit_twist_scaling u]
  congr 1
  · exact funext₂ fun _ _ => mul_diagonalScalingOn_univ_comm _ _
  · exact funext fun _ => mul_diagonalScalingOn_univ_comm _ _
include I T L
theorem exF (α : At (c := c) s M) : ∃ b a B, Fr v α b a B ∧ ∀ (y : CarrierSpace v e) x, c.bk.Val α.Ψ y x →
    α.see y = α.E.act (ρ v α.o (θa c) (aΩ c α.z)) (α.E.act (S₁ (FrameProductIndex v) α.z α.o) (α.E.red x)) := ex_fr (jets hC)
  ⟨fun O L L' B h _ p _ _ u => tameness_of_order O L L' B (fun j σ => .lin (h j σ)) p u, fun z => (c.Ω_gr z).2, θ_unit, fun _ _ _ y t u => (unimodular_action_mem_low_iff hC I t u y).2⟩ I T L α
theorem sc_tame : Tame α.et (Sc v α) := let ⟨_, _, _, F, _⟩ := exF hC I T L α; F.sc _ _
theorem gr_iff {f : CarrierSpace v e → CarrierSpace v e} {t' W : ComplexMatrixFamily _ _} (p : Tame α.et t') (q : ∀ᶠ j in c.UU, Commute (Sc v α j) (W j) ∧
    t' j * rd v α.z α.o j = ρ v α.o (θa c) (aΩ c α.z) j * W j * S₁ (FrameProductIndex v) α.z α.o j) (r : ∀ y, Fam e y → (f y ∈ Lo s e ↔ y ∈ Lo s e) ∧ α.see (f y) = α.E.act t' (α.see y))
    (F : Fam e y) (F' : Fam e y') : ScalingRelation (f y) (f y') α ↔ ScalingRelation y y' α := by
  have z := tame' (v := v) α.mem (α.ord hC I T L) α.ok.2.2.2.1 (wt_et T α (by omega)) α.ok.2.2.2.2.2.2.1
  have w := sc_tame hC I T L (α := α)
  rw [ScalingRelation, ScalingRelation, (r y F).1, (r y' F').1, (r y F).2, (r y' F').2, act_act_eq_of_mul_eq α.E w p p w ?_, (α.E.act_iso _ p).1.1.injective.eq_iff]
  filter_upwards [q, (z.1 (FrameProductIndex v)).2.2, z.2.1.2.2] with j q u u'
  have k := sc_ρ (α := α) (v := v) (h := θa c) (t := aΩ c α.z) hC fun σ => .of_mul_eq_one _ (congrArg Aff.a (θ_unit (c := c) j σ).mul_val_inv)
  have q' : t' j * ρ v α.o (θa c) (aΩ c α.z) j = ρ v α.o (θa c) (aΩ c α.z) j * W j := u.mul_right_cancel (by
    rw [← q.2, (jets hC).rd_eq, mul_assoc]; rfl)
  refine IsUnit.mul_right_cancel (b := ρ v α.o (θa c) (aΩ c α.z) j) u' ?_
  rw [mul_assoc, q', (k.mul_right q.1).eq, ← q', mul_assoc, mul_assoc, k.eq]
theorem scalingRelation_transform {h : c.IntegralMapPair} (u : IntegralMapPairCondition h) (G : ScalingRelation y y' α) : ScalingRelation (Tm v e h y) (Tm v e h y') α := by
  have w := α.tw hC I T L
  have p := (w.1.mul (α.bt hC I T u (c.Gx.mul α.o.ix))).mul w.2.1
  have q := w.2.2.mono fun j a => nonsing_inv_mul_cancel_right _ (rd v α.z α.o j * both v ℂ h j ⊗ₖ (1 : Matrix ((c.Gx.mul α.o.ix).ι j) _ ℂ)) ((isUnit_iff_isUnit_det _).1 a)
  refine (gr_iff hC I T L (W := fun j => both v ℂ h j ⊗ₖ (1 : Matrix ((c.Gx.mul α.o.ix).ι j) _ ℂ)) p ((q.and u).mono fun j a => ⟨?_, a.1.trans ?_⟩)
    (fun y f => ⟨unimodular_action_mem_low_iff hC I T u y, ?_⟩) G.1.1 G.2.1.1).2 G
  · rw [← ρ_int]; exact sc_ρ hC fun _ => (a.2 true).1.map (Int.castRingHom _).mapMatrix
  · rw [(jets hC).rd_eq, mul_assoc, mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]; rfl
  · obtain ⟨x, -, V, -⟩ := α.val hC I T f f
    rw [α.see_eq_act_reduction V, α.see_eq_act_reduction (((jets hC).cst _ _ _ y f.1 (quasiInvertible_both_of_unimodular u)).2 x V)]
    exact α.read hC I T L p (q.mono fun j a => a.trans (congrArg _ (both_kron _ j).symm)) x
variable (ok : m.IsAdmissibleMove δ) (l₀ : Le' (c := c) 0 (c.wt (Rc.pw v 1) ·) (D ·)) (l₄ : Le' (c := c) 4 (D ·) (s ·)) (ha : ∀ j i, a j i ≤ D j)
include ok l₀ l₄ ha
theorem hat_tame : ∃ t', Tame α.et t' ∧ ∀ᶠ j in c.UU, t' j * rd v α.z α.o j = rd v α.z α.o j * (onM α.Ψ (moveMonomialMatrix v m (c.τ * D) a) j).map (algebraMap K ℂ) := by
  have s0 : Φ.sec α.z 0 = α.z := (c.std.2.1.chart.2 _ α.z.2).2.1
  have : ∀ᶠ j in c.UU, ∃ q : (FlatFrameLevelType c j →+* Matrix ((FrameJetIndex v α.o).ι j) ((FrameJetIndex v α.o).ι j) ℂ) × FlatFrameLevelType c j, ∃ (F : Flt v m α.o j) (ε : _ → ℂ), F.β = q.1 ∧
      q.1 q.2 * Cx.rd v α.z α.o j = Cx.rd v α.z α.o j * (onM α.Ψ (moveMonomialMatrix v m (c.τ * D) a) j).map (algebraMap K ℂ) ∧
      ∀ b, ‖ε b‖ = 1 ∧ (Φ.Ψ Φ.o (px b.2) (Φ.sec α.z 0) 0 ≠ 0 → q.2 b = bi (px b.2) (quo c α.z (ε b) b.2 (c.τ j * D j) (a j))) :=
    (flats (jets hC) v I m ok _ α.mem α.o 0 _ D α.ok.2.1 l₀).mono fun j ⟨F, ε, e, h⟩ => let ⟨G, h⟩ := h a (ha j)
      ⟨(F.β, G), F, ε, rfl, h.1.symm, fun b => ⟨e b, fun k => h.2 b (s0 ▸ k)⟩⟩
  obtain ⟨q, hq⟩ := HeightLimitLattices.ev_choice (fun j => ((algebraMap ℂ _).comp (MvPowerSeries.constantCoeff.comp (MvPowerSeries.constantCoeff.comp
    (Pi.evalRingHom _ (Classical.arbitrary _)))), 0)) this
  have Dm : ∀ᶠ j in c.UU, D j ≤ α.m j := (l₄.nat.and α.ok.2.2.1.nat).mono fun _ a => a.1.2.trans a.2.2
  have L : E.Lw m α.z (fun j => (q j).1) α.m D α.et := ⟨α.mem, hq.mono fun j ⟨F, _, f, _⟩ => ⟨F, f⟩, α.ord hC I T L, α.ok.2.2.2.1, α.ok.2.2.2.2.2.2.1,
    (l₀.nat.and Dm).mono fun _ a => a.1.2.trans a.2, Dm⟩
  exact ⟨_, L.tame_of_quotient_series (G := fun j => (q j).2) (fun j => (Finset.sum_le_card_nsmul _ _ _ fun s _ => ha j s).trans_eq (by simp))
    (hq.mono fun j ⟨_, ε, _, k⟩ => ⟨ε, k.2⟩), hq.mono fun j ⟨_, _, _, k⟩ => k.1⟩
theorem gr_mv (F : Fam e y) (F' : Fam e y') : ScalingRelation (mv e (moveMonomialMatrix v m (c.τ * D) a) y) (mv e (moveMonomialMatrix v m (c.τ * D) a) y') α ↔ ScalingRelation y y' α := by
  obtain ⟨t', p, q⟩ := hat_tame (α := α) hC I T L ok l₀ l₄ ha
  obtain ⟨θ, r⟩ := hat_rep I T ok l₀ l₄ ha
  have r := r e s T (.of_forall fun _ => le_rfl)
  have J := jets hC
  obtain ⟨E⟩ := J.ex _ α.mem 0
  refine gr_iff hC I T L (W := shM α.o fun j σ => (moveMonomialMatrix v m (c.τ * D) a j).map (E.T j σ)) p ((q.and ((J.jet E α.o).2 _ α.ok.2.1)).mono fun j q => ⟨?_, q.1.trans ?_⟩)
    (fun y f => ⟨r.2.2 y f, (α.mv_eq hC I T L _ _ ⟨θ, r.2.1⟩ p (q.mono fun j q => ⟨1, one_ne_zero, q.trans (by rw [OneMemClass.coe_one, one_smul])⟩) y f).2⟩) F F'
  · rw [Commute, SemiconjBy, Sc, ρ, ← J.shM_mul, ← J.shM_mul]
    exact sheetMatrix_congr fun σ => (sc_hat (isUnit_twist_scaling (X := LetterSubset c) σ) _ _ _ _ _).eq
  · rw [J.rd_eq, mul_assoc, mul_assoc, ← J.sheet, onM, onM, q.2]; rfl

end TranscendenceDegreeOne.E.Ca
