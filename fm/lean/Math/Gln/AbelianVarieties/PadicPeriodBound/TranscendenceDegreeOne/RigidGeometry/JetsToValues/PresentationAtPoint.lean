import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.TiesFromSpanningClasses
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.RigidGeometry.JetsToValues.SeriesTranslation
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.TensorTransport
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.CoordinateIndependence

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open MumfordTateTateForms.AS (hd)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
namespace Lg
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open MvPowerSeries (coeff)
theorem hom_aeval {R S V : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S] (φ : R →+* S) (v : V → R) (Q : PolynomialsIn V) : φ (MvPolynomial.aeval v Q) = MvPolynomial.aeval (fun i => φ (v i)) Q := by
  rw [MvPolynomial.map_aeval, RingHom.ext_int (φ.comp _) (algebraMap ℤ S)]; rfl
theorem ev_map {O : Type} [CommRing O] (φ : O →+* ℂ_[p]) (x : Fin n → ℂ_[p]) (b : MvPolynomial (Fin n) O) : ev x (b.map φ) = b.eval₂ (MvPowerSeries.C.comp φ) fun i => .C (x i) + .X i := by
  rw [ev, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
theorem cen {O : Type} [CommRing O] {φ : O →+* ℂ_[p]} {x : Fin n → ℂ_[p]} {b : MvPolynomial (Fin n) O} {d : ℂ_[p]} {w : MvPowerSeries (Fin n) ℂ_[p]} (z : d ≠ 0) :
    d • w = MvPolynomial.eval₂ (MvPowerSeries.C.comp φ) (fun i => .C (x i) + .X i) b ↔ w = ev x (d⁻¹ • b.map φ) := by
  rw [map_smul, ev_map, eq_inv_smul_iff₀ z]
variable {s : c.NodeClassWithJet} {W : Set Ax} {m m' h : ℕ → ℕ} {io : ℂ →+* ℂ_[p]} {io' : K →+* ℂ_[p]} {x : Fin n → ℂ_[p]}
variable (s io x) in
abbrev tf : c.σU → MvPowerSeries (Fin n) ℂ_[p] := tn fun t β => Φ.val io s.z x (ext Φ (dy Φ β fun τ => Φ.deRhamFormOfTensor s.e t τ)) / (∏ i, (β i).factorial : ℕ)
theorem ser_f (G : Φ.Good io s.z) (N : Φ.Near io s.z x) (e : ∀ t : K, io' t = io t) (α) : HasPolynomialGrowthCoeff ((s.f α).map io') ∧ ∀ β γ : Fin n →₀ ℕ,
    HasSum (fun a => (∏ i, (a i + γ i).choose (γ i) : ℕ) * coeff (a + γ) ((s.f α).map io') * ch (fun i => x i - io (Φ.y s.z i)) a β)
      ((∏ i, (β i + γ i).choose (γ i) : ℕ) * coeff (β + γ) (tf s io x α)) := by
  have F := c.std.2.1
  rw [show (s.f α).map io' = ((s.f α).map (algebraMap K ℂ)).map io from MvPowerSeries.ext fun _ => e _, s.eq.2, tf, tn, tn]
  split_ifs with u
  swap
  · exact ⟨⟨0, 0, by simp⟩, fun _ _ => by simpa using hasSum_zero⟩
  obtain ⟨C, S⟩ := G.2.2.2
  have g := fun t => (mem_admissible_iff.1 (F.value_deRham_eq_tensorPower s.z.2 S N s.e t).1).2
  refine ⟨g _, fun β γ => has (g _) N β γ fun d => ?_⟩
  have := congrArg io (congrFun (coordinateDeriv_coordinateDeriv F d (β + γ) (isAnalytic_restrict F (F := Φ.deRhamFormOfTensor s.e fun t => (α.1.1 t.castSucc).get (u t)) fun τ a => analyticAt_const.mul
    (Finset.analyticAt_fun_sum _ fun _ _ => (Finset.analyticAt_fun_prod _ fun _ _ => F.an.2.1 _ _ τ a).mul analyticAt_const))) s.z)
  rwa [coordDeriv_eq_factorial_mul_coeff, coordDeriv_eq_factorial_mul_coeff (d + _), ser_res F _ s.z.2, map_mul, map_mul, map_natCast, map_natCast] at this
variable (r : s.JetGridPresentation W m m' h)
variable (io') in
def cB (j : ℕ) (u : Ax) : MvPolynomial (Fin n) ℂ_[p] := (io' (r.d j))⁻¹ • (r.b j u).map (io'.comp (algebraMap _ K))
theorem eventually_mem_coeffFiltrationSubgroup (I : r.Int io') : ∀ᶠ j in c.UU, io' (r.d j) ≠ 0 ∧ ∀ u, cB io' r j u ∈ MumfordTateTateForms.AW.coeffFiltrationSubgroup _ (nb p (c.τ j ^ 2)) 1 := (I.and r.ok).mono fun j ab => by
  obtain ⟨a, b⟩ := ab
  have z : io' (r.d j) ≠ 0 := (map_ne_zero _).2 (RingOfIntegers.coe_ne_zero_iff.2 b.1)
  refine ⟨z, fun u y => show ‖_‖ ≤ _ from ?_⟩
  have := a u y
  have q : (0 : ℝ) < p := one_pos.trans_le one_p
  rw [norm_mul, norm_pow, show ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p], inv_pow,
    inv_mul_le_iff₀ (by positivity)] at this
  rwa [cB, MvPolynomial.coeff_smul, MvPolynomial.coeff_map, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 z), mul_one, mul_comm]
theorem num {ρ : ℝ} {a N N' T M R m b : ℕ} (z : 0 < ρ) (o : ρ < 1) (ha : ρ ^ a < (p : ℝ)⁻¹) (n0 : N ≤ N') (v : b ≤ M) (L : (a * (N' + 1) + 2) * (M + R + T + 1) ≤ m) :
    (p : ℝ) ^ (N + T) * ρ ^ m / ρ ^ (2 * b) ≤ ((p : ℝ) ^ R)⁻¹ := by
  have q : (0 : ℝ) < p := one_pos.trans_le one_p
  have u : a * (N + T + R) + 2 * b ≤ m := by nlinarith [Nat.mul_le_mul_left a n0, Nat.zero_le (a * N' * (M + R + T)), Nat.zero_le (a * M)]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (p : ℝ) ^ (N + T) * ρ ^ (a * (N + T + R) + 2 * b) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z.le o.le u) (by positivity)
    _ ≤ (p : ℝ) ^ (N + T) * ((p : ℝ)⁻¹ ^ (N + T + R) * ρ ^ (2 * b)) := by rw [pow_add ρ, pow_mul]; gcongr
    _ = _ := by rw [pow_add _ _ R, inv_pow, inv_pow]; field_simp
omit [Fintype Ax] [DecidableEq Ax] in
theorem core {ρ M : ℝ} (z : 0 < ρ) (o : ρ ≤ 1) {y : Fin n → ℂ_[p]} (t : ∀ i, ‖x i - y i‖ ≤ ρ ^ 2) (hy : ∀ i, ‖y i‖ ≤ 1) {T m : ℕ} {B : Ax → MvPolynomial (Fin n) ℂ_[p]}
    (hB : ∀ u, B u ∈ MumfordTateTateForms.AW.coeffFiltrationSubgroup _ (nb p T) 1) (F : PolynomialsIn (VariableIndexType n Ax)) (γ) (l : (p : ℝ) ^ (T * F.totalDegree) ≤ M) {H : (Fin n →₀ ℕ) → ℂ_[p]} {β v}
    (e : ∀ a, a.degree ≤ m → coeff a (MvPolynomial.aeval (σ := VariableIndexType n Ax) (Sum.elim (fun i => .C (y i) + .X i) fun u => ev y (B u)) (hd γ F)) = H a)
    (b : ∀ a, ‖H a‖ * ρ ^ a.degree ≤ M) (S : HasSum (fun a => H a * ch (fun i => x i - y i) a β) v) :
    ‖coeff β (MvPolynomial.aeval (σ := VariableIndexType n Ax) (Sum.elim (fun i => .C (x i) + .X i) fun u => ev x (B u)) (hd γ F)) - v‖ ≤ M * ρ ^ m / ρ ^ (2 * β.degree) := by
  have f := filtration_normBall (p := p) T
  have u := sh_mem f (y := y) (fun i => (hy i).trans_eq (by simp)) (aeval_hasseDeriv_mem_filtration (MumfordTateTateForms.AW.isFiltration_coeffFiltrationSubgroup _ f) F (y := Sum.elim .X B)
    (fun i => by cases i; exacts [MumfordTateTateForms.AW.monomial_mem_coeffFiltrationSubgroup (f.1 zero_le_one f.2.1) _, hB _]) γ)
  have E : ∀ y, ev y (MvPolynomial.aeval (σ := VariableIndexType n Ax) (Sum.elim .X B) (hd γ F)) =
      MvPolynomial.aeval (σ := VariableIndexType n Ax) (Sum.elim (fun i => .C (y i) + .X i) fun u => ev y (B u)) (hd γ F) := fun y =>
    (hom_aeval (ev y).toRingHom _ _).trans (aeval_hasseDerivative_congr (fun i _ => by cases i; exacts [MvPolynomial.aeval_X _ _, rfl]) _)
  simp only [← E] at e ⊢
  generalize MvPolynomial.aeval (σ := VariableIndexType n Ax) (Sum.elim .X B) (hd γ F) = Q at u e
  rw [show ev x Q = ev (fun i => x i - y i) (sh y Q) from (congrArg (ev · Q) (funext fun i => (add_sub_cancel _ _).symm)).trans (ev_sh _ _ _).symm]
  exact tail z o t (fun a w => by rw [← e a w, ev_coe, MvPolynomial.coeff_coe]) (fun a => ⟨le_trans (u a) l, b a⟩) S
theorem map_w (e : ∀ t : K, io' t = io t) {j} (d0 : io' (r.d j) ≠ 0) (h : ∀ u, (r.d j : K) • r.w j u = (r.b j u).eval₂ (MvPowerSeries.C.comp (algebraMap _ K)) fun i => .C (s.y i) + .X i) (i : VariableIndexType n Ax) :
    Sum.elim (fun i => .C (io (Φ.y s.z i)) + .X i) (fun u => ev (fun i => io (Φ.y s.z i)) (cB io' r j u)) i = MvPowerSeries.map io' (Sum.elim (fun i => .C (s.y i) + .X i) (r.w j) i) := by
  have y : ∀ i, MvPowerSeries.map io' (.C (s.y i) + .X i) = .C (io (Φ.y s.z i)) + .X i := fun i => by simp [e, s.eq.1]
  cases i with
  | inl i => exact (y i).symm
  | inr i =>
    refine ((cen d0).1 ?_).symm
    have := congrArg (MvPowerSeries.map io') (h i)
    rw [MvPolynomial.eval₂_comp_left, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C, ← MvPowerSeries.smul_eq_C_mul] at this
    exact this.trans (congr(MvPolynomial.eval₂ $(RingHom.ext fun _ => MvPowerSeries.map_C _ _) $(funext y) _))
theorem jets (G : Φ.Good io s.z) (N : Φ.Near io s.z x) (e : ∀ t : K, io' t = io t) (I : r.Int io') : ∃ C : ℕ, ∀ᶠ j in c.UU,
    ∀ (w : Ax → MvPowerSeries (Fin n) ℂ_[p]) (M R : ℕ), (∀ u ∈ W, io' (r.d j) • w u = (r.b j u).eval₂ (MvPowerSeries.C.comp (io'.comp (algebraMap _ K))) fun i => .C (x i) + .X i) →
    C * (M + R + c.τ j ^ 2 * c.κ j ^ 5 + 1) ≤ m' j → ∀ α (γ : Fin n →₀ ℕ) (γ' : Ax →₀ ℕ) (β : Fin n →₀ ℕ), γ.degree + γ'.degree < 2 * k → β.degree ≤ M →
      ‖coeff β (MvPolynomial.aeval (σ := c.V) (Sum.elim (fun i => .C (x i) + .X i) w) (hd (Finsupp.sumElim γ γ') (r.F j α))) -
        if γ' = 0 then (∏ i, (β i + γ i).choose (γ i) : ℕ) * coeff (β + γ) (tf s io x α) else 0‖ ≤ ((p : ℝ) ^ R)⁻¹ := by
  obtain ⟨ρ₀, z₀, o₀, t⟩ := exists_radius_lt_one_norm_le N
  obtain ⟨ρ, z, o, l⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ρ₀ ≤ ρ ^ 2 := ⟨(1 + ρ₀) / 2, by positivity, by linarith, by nlinarith [sq_nonneg (1 - ρ₀)]⟩
  have q : (0 : ℝ) < p := one_pos.trans_le one_p
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (inv_pos.2 q) o
  choose N₀ hN using fun α => geo (ser_f G N e α).1 z o (2 * k)
  refine ⟨a * (Finset.univ.sup N₀ + 1) + 2, ((eventually_mem_coeffFiltrationSubgroup r I).and r.ok).mono fun j ab w M R hw L α γ γ' β u v => ?_⟩
  obtain ⟨⟨d0, B⟩, ok⟩ := ab
  obtain ⟨lo, off, jet⟩ := ok.2.2 α
  have mw := map_w r e d0 fun u => (ok.2.1 u).1
  rw [aeval_hasseDerivative_congr (g := r.F j α) (y' := Sum.elim (fun i => .C (x i) + .X i) fun u => ev x (cB io' r j u))
    (fun i a => by cases i; exacts [rfl, (cen d0).1 (hw _ (by_contra fun n => a (off _ n)))])]
  refine (core z o.le (fun i => (t i).trans l) G.2.1 B _ _ (pow_le_pow_right₀ one_p ((Nat.mul_le_mul_left _ lo.1).trans (Nat.le_add_left _ _)))
    (H := fun a => if γ' = 0 then (∏ i, (a i + γ i).choose (γ i) : ℕ) * coeff (a + γ) ((s.f α).map io') else 0) (fun a w => ?_) (fun a => ?_) ?_).trans
    (num z o ha (Finset.le_sup (f := N₀) (Finset.mem_univ α)) v L)
  · have := congrArg io' (jet γ γ' a u w)
    rw [apply_ite io', map_mul, map_natCast, map_zero, ← MvPowerSeries.coeff_map, ← MvPowerSeries.coeff_map, hom_aeval] at this
    exact (congrArg _ (aeval_hasseDerivative_congr (fun i _ => mw i) _)).trans this
  · beta_reduce; split_ifs
    · exact le_trans (mul_le_mul_of_nonneg_right ((norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))) (pow_pos z _).le)
        ((hN α a γ (by omega)).trans (pow_le_pow_right₀ one_p (Nat.le_add_right _ _)))
    · rw [norm_zero, zero_mul]; positivity
  · split_ifs; exacts [(ser_f G N e α).2 β γ, by simpa using hasSum_zero]
end Lg

end TranscendenceDegreeOne.E
