import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.MatricesOfFunctions
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.Blocks
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.TorsionPoints.FewZeros
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.TorsionPoints.Numerators
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.TorsionPoints.CoordinateBounds

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem MvPolynomial MumfordTateTateForms.LU
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
theorem mulCoeff_map_and_entry {O L V ι κ : Type} [CommRing O] [CommRing L] [Fintype V] [DecidableEq V] (f : O →+* L) {e e' : V → ℕ} (t : Matrix κ ι (MvPolynomial V O)) :
    truncatedMulMatrix e' e (t.map (MvPolynomial.map f)) = (truncatedMulMatrix e' e t).map f ∧ ∀ y x, truncatedMulMatrix e' e t y x = 0 ∨ ∃ μ, truncatedMulMatrix e' e t y x = (t y.1 x.1).coeff μ := by
  refine ⟨Matrix.ext fun y x => by rw [map_apply, truncatedMulMatrix, truncatedMulMatrix, ← coeff_map, map_mul, map_monomial, map_one f]; rfl, fun y x => ?_⟩
  rw [truncatedMulMatrix, coeff_mul_monomial']
  split_ifs; exacts [.inr ⟨_, mul_one _⟩, .inl rfl]
theorem degreeOf_map_ringHom_le {O L V : Type} [CommRing O] [CommRing L] (f : O →+* L) (p : MvPolynomial V O) (i) : (p.map f).degreeOf i ≤ p.degreeOf i :=
  degreeOf_le_iff.2 fun _ o => monomial_le_degreeOf i (support_map_subset _ _ o)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
namespace Cx
variable {c : Cx A Φ K l k δ Ax} {ι κ ν : ExponentialSizeIndexSets c.b} {e : BoxSides c.b c.V} {v : Win c.F} {m : SignedMove} {j : ℕ} {u D : ℕ → ℕ} {t : Mat c.cov.S κ ι}
variable (c j) in
def frS (a : c.β.ι j) : (c.X j).S := c.bS j ^ (c.C₀ * c.ν j ^ 2 + c.C₀) * (c.fr j).b (c.eβ j a).1 * c.aS j ^ ((c.eβ j a).2 : ℕ)
theorem fr_eq (a) : c.cov.fr j a = c.emM j (c.frS j a) := (((c.iso_eq j).2 (c.inM j (c.frS j a))).2.2 a rfl).symm
def SmP (B : ℕ) (p : MvPolynomial c.V (𝓞 K)) : Prop := (∀ i, p.degreeOf (Sum.inl i) ≤ B) ∧ (∀ i, p.degreeOf (Sum.inr i) ≤ 0) ∧
  ∀ μ (φ : K →+* ℂ), ‖φ (p.coeff μ : 𝓞 K)‖ ≤ 2 ^ B
theorem smP {B B' : ℕ} {p : MvPolynomial (Fin n) (𝓞 K)} (a : p.totalDegree ≤ B) (b : ∀ μ (φ : K →+* ℂ), ‖φ (p.coeff μ : 𝓞 K)‖ ≤ 2 ^ B) (h : B ≤ B') :
    SmP (c := c) B' (renameInlRingHom _ _ Ax p) := ⟨fun _ => ((renameInlRingHom_degree_coeff p).1 _).trans (a.trans h), (renameInlRingHom_degree_coeff p).2.1, fun μ φ =>
  ((renameInlRingHom_degree_coeff p).2.2 μ).elim (fun w => (congrArg (fun x : 𝓞 K => ‖φ x‖) w).trans_le (by simp)) fun ⟨x, w⟩ =>
    (congrArg (fun x : 𝓞 K => ‖φ x‖) w).trans_le ((b x φ).trans (pow_le_pow_right₀ one_le_two h))⟩
abbrev mK (c : Cx A Φ K l k δ Ax) : MvPolynomial c.V (𝓞 K) →+* MvPolynomial c.V K := MvPolynomial.map (algebraMap _ K)
theorem co_lev (c : Cx A Φ K l k δ Ax) : ∃ C₂ C₃ : ℕ, ∀ j u F, (c.X j).HasIntegralSize u F → ∀ B ≥ C₃ * (u + c.C₀ * c.ν j ^ 2 + 1), ∀ x, ∃ P : c.β.ι j → MvPolynomial c.V (𝓞 K),
    (∀ x', SmP B (P x')) ∧ c.emM j (c.bS j ^ (u + 2 * (c.C₀ * c.ν j ^ 2) + C₂) * (c.fr j).h * F) * c.cov.fr j x = ∑ x', c.cov.y j (c.mK (P x')) * c.cov.fr j x' := by
  obtain ⟨C₁, C', hb⟩ := c.base
  obtain ⟨C₂, C₃, h⟩ := co_ex c.stM c.d₀ C₁ C'
  refine ⟨C₂, C₃, fun j u F z B o x => ?_⟩
  obtain ⟨P, a, b⟩ := h _ _ _ _ (c.fr j) (hb j) u F z (c.eβ j x)
  choose q q₁ q₂ using fun x' => exists_lift_renameInlRingHom (W := Ax) (algebraMap _ K) (fun τ : Φ.T => Φ.y τ) (c.isC j) (c.cov.y j) (fun r => ⟨_, rfl, c.isC_C j r⟩)
    (fun i => ⟨_, rfl, c.embedHom_coord_eq_X j i⟩) (P (c.eβ j x'))
  refine ⟨fun x' => renameInlRingHom _ _ Ax (P (c.eβ j x')), fun x' => smP (b _).1 (b _).2 o, ?_⟩
  have w : c.inM j (c.bS j ^ (u + 2 * (c.C₀ * c.ν j ^ 2) + C₂) * (c.fr j).h * F) * c.inM j (c.frS j x) = ∑ x', q x' * c.inM j (c.frS j x') := Subtype.ext (funext fun τ => by
    have f : ∀ x, (c.inM j (c.frS j x)).1 τ = bd Φ τ ^ (c.C₀ * c.ν j ^ 2 + c.C₀) * (((c.fr j).b (c.eβ j x).1).1 τ * Φ.a τ ^ ((c.eβ j x).2 : ℕ)) := fun x => mul_assoc _ _ _
    rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
    simp only [Subring.coe_mul, Pi.mul_apply, f, q₁, mul_left_comm _ (bd Φ τ ^ (c.C₀ * c.ν j ^ 2 + c.C₀)), ← Finset.mul_sum]
    exact congrArg _ ((a τ).trans ((c.eβ j).sum_comp _).symm))
  have := congrArg (c.isC j) w
  rw [map_mul, map_sum] at this
  rw [fr_eq]
  refine this.trans (Finset.sum_congr rfl fun x' _ => ?_)
  rw [map_mul, fr_eq]
  exact congrArg (· * _) (q₂ x')
def HasMultipleOfEntrySize (u : ℕ → ℕ) (t : Mat c.cov.S κ ι) : Prop := ∀ᶠ j in c.UU, c.τ j ^ 3 ≤ u j ∧ ∃ N ≠ 0, ∀ a i, ∃ F, (c.X j).HasIntegralSize (u j) F ∧ N * t j a i = c.emM j F
def IsNearlyInvertibleOffDivisor (t : Mat c.cov.S κ ι) : Prop := ∃ f : ∀ j, c.cov.S j, (∀ j, f j ≠ 0) ∧ ∀ (ν : ExponentialSizeIndexSets c.b) (Ψ : c.cov.CoverModuleFamily ν), (∀ j, IsUnit (Ψ.ψ j (f j))) → c.S.AsymptoticMatrixCondition (onM Ψ t)
theorem HasMultipleOfEntrySize.co (z : HasMultipleOfEntrySize u t) : ∃ (C : ℕ) (θ : PM (fun _ => 𝓞 K) c.V (κ.mul c.β) (ι.mul c.β)) (f : ∀ j, c.cov.S j), (∀ j, f j ≠ 0) ∧
    ∀ᶠ j in c.UU, Co (f j • t j) ((θ j).map c.mK) ∧ ∀ p q, SmP (C * u j) (θ j p q) := by
  obtain ⟨C₂, C₃, h⟩ := c.co_lev
  have := c.dom
  haveI : ∀ j, Nonempty {f : c.cov.S j // f ≠ 0} := fun j => ⟨⟨1, one_ne_zero⟩⟩
  obtain ⟨x, w⟩ := (Filter.skolem (α := fun j => Matrix ((κ.mul c.β).ι j) ((ι.mul c.β).ι j) (MvPolynomial c.V (𝓞 K)) × {f : c.cov.S j // f ≠ 0}) (F := c.UU)
      (P := fun j x => Co (x.2.1 • t j) (x.1.map c.mK) ∧ ∀ p q, SmP (C₃ * (2 + c.C₀ * (4 * (3 * c.lam)) ^ 2) * u j) (x.1 p q))).1 (by
    filter_upwards [z, c.eventually_level_le_two_pow, c.τ_pos] with j a p q
    obtain ⟨a, N, b, d⟩ := a
    choose F F₁ F₂ using d
    have r : c.τ j ^ 2 ≤ u j := (Nat.pow_le_pow_right q (by omega)).trans a
    choose P P₁ P₂ using fun a i => h j _ _ (F₁ a i) (C₃ * (2 + c.C₀ * (4 * (3 * c.lam)) ^ 2) * u j) (by
      have := Nat.mul_le_mul_left c.C₀ ((Nat.pow_le_pow_left p.2 2).trans ((mul_pow _ _ _).trans_le (Nat.mul_le_mul_left _ r)))
      have := (pow_pos q 2).trans_le r
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by rw [add_mul, mul_assoc]; omega))
    refine ⟨(fun p q => P p.1 q.1 q.2 p.2, ⟨c.emM j (c.bS j ^ (u j + 2 * (c.C₀ * c.ν j ^ 2) + C₂) * (c.fr j).h) * N, mul_ne_zero ?_ b⟩), fun a i x => ?_, fun p q => P₁ _ _ _ _⟩
    · rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ (c.b_ne j)) (c.h_ne j)
    · refine .trans ?_ (P₂ a i x)
      rw [map_mul _ _ (F a i), ← F₂, ← mul_assoc _ N]; rfl)
  exact ⟨_, fun j => (x j).1, fun j => (x j).2.1, fun j => (x j).2.2, w⟩
section
variable {C : ℕ} {θ : PM (fun _ => 𝓞 K) c.V κ ι} (h : ∀ᶠ j in c.UU, ∀ p q, SmP (C * u j) (θ j p q))
include h
theorem small_of_smallPolynomial (s : ∀ᶠ j in c.UU, ∀ i, u j * c.τ j ≤ e.e j (Sum.inl i)) : e.HasLittleODegrees (R := fun _ => K) (ι := ι) (κ := κ) fun j => (θ j).map c.mK := fun ε p => by
  filter_upwards [h, s, (tendsto_natCast_atTop_atTop.comp c.τ_top).eventually_ge_atTop (C / ε)] with j a s b y x i
  refine (Nat.cast_le.2 (degreeOf_map_ringHom_le _ (θ j y x) i)).trans ?_
  obtain i | i := i
  · refine (Nat.cast_le.2 ((a y x).1 i)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (s i)) p.le))
    rw [Nat.cast_mul, Nat.cast_mul, mul_comm (u j : ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' p).1 b) (Nat.cast_nonneg _)
  · exact (Nat.cast_le.2 ((a y x).2.1 i)).trans (Nat.cast_zero.trans_le (mul_nonneg p.le (Nat.cast_nonneg _)))
theorem op_mulCoeff_mem_iff_of_smallPolynomial (q : c.S.AsymptoticMatrixCondition (mc e fun j => (θ j).map c.mK)) {H} (o : ∀ᶠ j in c.UU, u j ≤ H j) (y) :
    c.S.op (mc e fun j => (θ j).map c.mK) y ∈ c.BoundedElements₂ H (κ.mul e.ix) ↔ y ∈ c.BoundedElements₂ H (ι.mul e.ix) := by
  have p : mc (ι := ι) (κ := κ) e (fun j => (θ j).map c.mK) = fun j => PeriodBoundConeSystems.up (truncatedMulMatrix (e.e j) (e.e j) (θ j)) := _root_.funext fun j => (mulCoeff_map_and_entry _ _).1
  rw [p] at q ⊢
  refine c.g.toGlobalLocalConeSystem.int_mem (c.hb H) (ι.mul e.ix) (κ.mul e.ix) (fun j => truncatedMulMatrix (e.e j) (e.e j) (θ j)) C (c.heightBound_admissible H) q ((h.and o).mono fun j a y x φ => ?_) y
  obtain w | ⟨μ, w⟩ := (mulCoeff_map_and_entry (RingHom.id _) (θ j)).2 y x
  · exact (congrArg (fun x : 𝓞 K => ‖φ x‖) w).trans_le (by simpa using (Real.exp_pos _).le)
  · refine (congrArg (fun x : 𝓞 K => ‖φ x‖) w).trans_le (((a.1 _ _).2.2 _ φ).trans
      ((pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1) _).trans ?_))
    rw [Real.exp_one_pow, Nat.cast_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((Nat.cast_le.2 a.2).trans (le_max_right _ _)) (Nat.cast_nonneg _))
end
theorem quasiInvertible_onModule_smul {Ψ : c.cov.CoverModuleFamily ν} {f : ∀ j, c.cov.S j} (q : c.S.AsymptoticMatrixCondition (onM Ψ t)) (w : ∀ j, IsUnit (Ψ.ψ j (f j))) : c.S.AsymptoticMatrixCondition (onM Ψ fun j => f j • t j) :=
  (q.mul (UltrafilterModuleSystem.AsymptoticMatrixCondition.left (θ := fun j => oneKronecker (ι.ι j) (Ψ.ψ j (f j))) (.refl (ι.mul ν)) (.of_forall fun j =>
    ((isUnit_one (M := Matrix (ι.ι j) (ι.ι j) K)).kronecker (w j)).exists_left_inv))).nr (UltrafilterModuleSystem.AreNearMatrices.of_eq (.of_forall fun j => (via_smul' (Ψ.ψ j) (f j) (t j)).symm))
theorem HasMultipleOfEntrySize.rep (z : HasMultipleOfEntrySize u t) (q : IsNearlyInvertibleOffDivisor t) : ∃ θ, ∀ e : BoxSides c.b c.V, (∀ᶠ j in c.UU, ∀ i, u j * c.τ j ≤ e.e j (Sum.inl i)) → c.cov.Good e ∧ Rep e t θ ∧
    ∀ H, (∀ᶠ j in c.UU, u j ≤ H j) → ∀ y, c.S.op (mc e θ) y ∈ c.BoundedElements₂ H _ ↔ y ∈ c.BoundedElements₂ H _ := by
  obtain ⟨C, θ, f, f0, h⟩ := z.co
  obtain ⟨f', f1, q⟩ := q
  have := c.dom
  refine ⟨fun j => (θ j).map c.mK, fun e s => ?_⟩
  have G := c.good e ((z.and (s.and c.τ_pos)).mono fun j a i => a.1.1.trans ((Nat.le_mul_of_pos_right _ a.2.2).trans (a.2.1 i)))
  obtain ⟨Ψ, -, w⟩ := full_ex G (fun j => f j * f' j) fun j => mul_ne_zero (f0 j) (f1 j)
  replace w : ∀ j, IsUnit (Ψ.ψ j (f j)) ∧ IsUnit (Ψ.ψ j (f' j)) := fun j => ((Commute.all (f j) (f' j)).map (Ψ.ψ j)).isUnit_mul_iff.1 (by rw [← map_mul]; exact w j)
  have b := h.mono fun _ a => a.2
  have r := (co_val (Ψ := Ψ) (θ := fun j => (θ j).map c.mK) G (small_of_smallPolynomial b s) (h.mono fun _ a => a.1) (quasiInvertible_onModule_smul (q _ Ψ fun j => (w j).2) fun j => (w j).1)).1
  exact ⟨G, r, fun H => op_mulCoeff_mem_iff_of_smallPolynomial b r.2.1⟩

def nF (W : ℕ) (a : Fin c.gens.κ → ℕ) (j : ℕ) (x : Fin (g + g) → c.Zn j) (d : Fin (g + g) →₀ ℕ) : BaseFunction Φ := fun τ =>
  Φ.Y (l ^ c.ν j) (fun i => (x i).val) Φ.o τ ^ W * (∏ i, (d i).factorial : ℕ) *
    MvPowerSeries.coeff d (hat Φ (fun x τ => ∏ s, c.gens.fn s x τ ^ a s) (l ^ c.ν j) (fun i => (x i).val) τ)
theorem tendsto_level_pow_atTop₂ (c : Cx A Φ K l k δ Ax) : Tendsto (fun j => l ^ c.ν j) c.UU atTop := tendsto_atTop_mono' _ ((c.ν_eq.and (c.Q_top.eventually_ge_atTop 1)).mono fun j a =>
  (Nat.pow_le_pow_iff_left two_ne_zero).1 (((Nat.pow_le_pow_right a.2 (by have := c.lam_ge; omega)).trans a.1.1).trans_eq (pow_mul' _ _ _))) c.Q_top
theorem num_rep (c : Cx A Φ K l k δ Ax) : ∃ C, ∀ᶠ j in c.UU, ∀ D ≠ 0, ∃ N₀ : ℕ, N₀ ≠ 0 ∧ ∀ a d x, (∀ s, a s ≤ D) → d.degree ≤ D → ∃ f : (c.X j).S,
    (c.X j).HasIntegralSize (C * c.ν j * D * (c.τ j + Nat.log 2 D)) f ∧ (∀ τ, f.1 τ = N₀ * nF (c.τ j * D) a j x d τ) ∧ nF (c.τ j * D) a j x d ∈ TowerFunctionSubring (c.X j) ∧
    (N₀ : c.cov.S j) * num' (c.τ j * D) a j x d = c.emM j f ∧ ∀ (σ : (c.X j).G) (τ : Φ.T), (σ.1 f).1 τ = N₀ * ((σ.1 ⟨_, (c.X j).fibreDerivative_mem (fun i => (x i).val) Φ.o 0⟩).1 τ ^ (c.τ j * D) *
      (∏ i, (d i).factorial : ℕ) * MvPowerSeries.coeff d (hat Φ (fun x τ => ∏ s, c.gens.fn s x τ ^ a s) (l ^ c.ν j) (fun i => (((c.X j).r σ *ᵥ x) i).val) τ)) := by
  haveI := Fact.mk c.std.1
  obtain ⟨C, h⟩ := num_ex K₀ n g l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 c.Z c.gens c.C₀
  refine ⟨C, ?_⟩
  filter_upwards [c.tendsto_level_pow_atTop₂.eventually_gt_atTop 1, c.τ_top.eventually_ge_atTop C] with j p q D o
  obtain ⟨N₀, z, h⟩ := h _ (fun w => by simp [w] at p) (c.X j) (c.nice j).1 D o _ q
  refine ⟨N₀, z, fun a d x r s => ?_⟩
  obtain ⟨f, b, h⟩ := h a d x r s
  have w : ∀ τ, f.1 τ = N₀ * nF (c.τ j * D) a j x d τ := fun τ => (h 1 τ).trans (by
    rw [map_one, one_mulVec]; exact congrArg (fun y => (N₀ : ℂ) * (y ^ _ * _ * _)) (congrFun (thetaJet_zero _ _) τ))
  have i : nF (c.τ j * D) a j x d ∈ TowerFunctionSubring (c.X j) := (funext fun τ => by
    change ((N₀ : K)⁻¹ : K) * f.1 τ = _
    rw [w]; simp [z] : (c.cM j (N₀ : K)⁻¹ * c.inM j f).1 = nF (c.τ j * D) a j x d) ▸ Subtype.prop _
  refine ⟨f, b, w, i, ?_, h⟩
  rw [show num' (c.τ j * D) a j x d = (c.isC j) ⟨_, i⟩ from dif_pos i, ← map_natCast (c.isC j), ← map_mul]
  exact congrArg _ (Subtype.ext (funext fun τ => (w τ).symm))
theorem nat_unit {N : ℕ} (z : N ≠ 0) : c.oK j (N : K)⁻¹ * N = 1 := by rw [← map_natCast (c.oK j), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 z), map_one]
theorem nat_ne {N : ℕ} (z : N ≠ 0) : (N : c.cov.S j) ≠ 0 := have := c.dom j; right_ne_zero_of_mul_eq_one (nat_unit z)
variable {a : ℕ → Fin c.gens.κ → ℕ}
theorem hat_sz (m : SignedMove) (h : ∀ᶠ j in c.UU, 1 ≤ D j ∧ c.wt (Rc.pw v 1) j ≤ D j ∧ D j ≤ c.Q j ^ (2 * k)) (b : ∀ j i, a j i ≤ D j) :
    HasMultipleOfEntrySize (fun j => c.τ j ^ 3 * D j) (moveMonomialMatrix v m (c.τ * D) a) := by
  obtain ⟨C, r⟩ := c.num_rep
  filter_upwards [h, r, c.eventually_level_le_two_pow, c.eventually_scale_pow_le_two_pow (2 * k), l1Norm_movePolynomial_le_two_pow v m (StandardIntegerMatrix g) (-StandardIntegerMatrix g), c.τ_pos,
    c.τ_top.eventually_ge_atTop (C * (4 * (3 * c.lam)) * (1 + 4 * (2 * k)) + 1 + 2 * (4 * (3 * c.lam) * (g + g)))] with j h r p q s o w
  obtain ⟨N₀, z, r⟩ := r _ (Nat.one_le_iff_ne_zero.1 h.1)
  choose! f f₁ f₂ f₃ f₄ f₅ using fun x d => r (a j) d x (b j)
  have Z := (c.X j).isSz c.stM
  have n : (Finset.univ : Finset (Fin (g + g) → c.Zn j)).card ≤ 2 ^ (4 * (3 * c.lam) * c.τ j * (g + g)) := by
    rw [Finset.card_univ, card_fun, ZMod.card, Fintype.card_fin, pow_mul]; exact Nat.pow_le_pow_left p.1 _
  refine ⟨Nat.le_mul_of_pos_right _ h.1, N₀, nat_ne z, fun y y' => ?_⟩
  have d : ∀ d ∈ (TT j v m (StandardIntegerMatrix g) (-StandardIntegerMatrix g) y.2 y'.2).support, d.degree ≤ D j := fun d i => le_trans (le_totalDegree i) ((totalDegree_movePolynomial_le_weight _ _ _).trans h.2.1)
  refine ⟨∑ x, c.ScaledIdempotent j m (c.blockLevelElement j) x y.1 y'.1 * ∑ d ∈ (TT j v m (StandardIntegerMatrix g) (-StandardIntegerMatrix g) y.2 y'.2).support, (TT j v m (StandardIntegerMatrix g) (-StandardIntegerMatrix g) y.2 y'.2).coeff d • f x d,
    Z.mono (Z.sum' _ _ _ _ (fun x _ => Z.mul (s := 0 + 4 * (3 * c.lam) * c.τ j * (g + g)) ?_ (Z.sum _ _ _ _ _ (fun i e => f₁ x i (d i e)) (s _ _))) n) ?_, ?_⟩
  · rw [ScaledIdempotent, CharacterBlockMatrix, Matrix.sum_apply]
    refine Z.sum' _ _ _ _ (fun μ _ => ?_) n
    refine Z.mul (s := 0) (s' := 0) (Z.mono (Z.pow ((c.X j).sz_root (NeZero.ne _) isPrimitiveRoot_zeta_level.1) _) (zero_mul _).le) ?_
    rw [pm, mx]; split_ifs; exacts [Z.one, Z.zero 0]
  · have l₁ : Nat.log 2 (D j) ≤ 4 * (2 * k) * c.τ j := (Nat.log_mono_right (h.2.2.trans q)).trans_eq (Nat.log_pow one_lt_two _)
    have l₂ := Nat.mul_le_mul (Nat.mul_le_mul_right (D j) (Nat.mul_le_mul_left C p.2)) (Nat.add_le_add_left l₁ (c.τ j))
    have l₃ := Nat.mul_le_mul (Nat.le_self_pow two_ne_zero (c.τ j)) h.2.1
    have l₄ := Nat.mul_le_mul_left (4 * (3 * c.lam) * (g + g)) (Nat.mul_le_mul (Nat.le_self_pow two_ne_zero (c.τ j)) h.1)
    have l₅ := Nat.mul_le_mul_right (c.τ j ^ 2 * D j) w
    linarith
  · rw [moveMonomialMatrix_eq_sum_kronecker, Matrix.sum_apply, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [kroneckerMap_apply, map_mul, ← scaledIdempotent_map, map_apply, map_apply, mul_left_comm, coeffSum_eq_sum_support, Finset.mul_sum, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i e => by rw [map_zsmul, mul_smul_comm, ← f₄ x i (d i e)]; rfl)
end Cx

end TranscendenceDegreeOne.E
