import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.NumberFields.Window.PrimePowerModel
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.NumberFields.Window.KernelLengths
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.DualBasis

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PP ValLat PeriodBoundConeSystems.Gw JetModuleSystems.Ww
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
open MumfordTateTateForms.LU (Fr Red)
open scoped ENNReal
namespace LowDistanceReduction
section
variable {R O ι κ γ : Type} [CommRing R] [CommRing O] [Algebra R O] [Fintype ι] [Fintype κ] [Fintype γ] [DecidableEq γ]
  (β : Module.Basis γ R O) {M : FiniteLengthSystem.{0} R}
def rr : O →+* Matrix γ γ R := (Algebra.leftMulMatrix β).toRingHom
def co (a : Matrix κ ι O) : Matrix (κ × γ) ι R := fun p i => β.repr (a p.1 i) p.2
omit [Fintype ι] [Fintype κ] in
theorem restrictScalarsMatrix_apply₂ (a : Matrix κ ι O) (p q) : Ov.mm (rr β) a p q = β.repr (a p.1 q.1 * β q.2) p.2 := Algebra.leftMulMatrix_eq_repr_mul _ _ _ _
omit [Fintype κ] [DecidableEq γ] [Fintype γ] in
theorem co_vec (a : Matrix κ ι O) (y : ι → R) (p) : (co β a *ᵥ y) p = β.repr ((a *ᵥ fun i => algebraMap R O (y i)) p.1) p.2 := by
  simp only [mulVec, dotProduct, map_sum, Finsupp.finset_sum_apply, co, mul_comm (a _ _), ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
    mul_comm (y _)]
def bc (X : M.Sub ι) : (Ov.P M (rr β)).Sub ι := Ov.lift (S := Sub.pi fun _ => X) fun c => pi_map_pi fun q q' => by
  rw [show (Matrix.of fun a' a => Ov.mm (rr β) (diagonal fun _ : ι => c) (a', q) (a, q')) = rr β c q q' • 1 from by
    ext a' a; by_cases e : a' = a <;> simp [Ov.mm, e]]
  exact (sub_map_smul_le _ _ _).trans (Sub.map_one _).le
theorem baseChange_eq_pi (X : M.Sub ι) : Ov.ep (bc β X) = Sub.pi fun _ => X := Ov.underlying_lift_of_stable _
theorem baseChange_map_submodule (t : Matrix κ ι R) (X : M.Sub ι) : (bc β X).map (t.map (algebraMap R O)) = bc β (X.map t) := Ov.underlyingSub_injective (by
  have e : ∀ (x : ι × γ → M.W) c, (fun k => act M.W (Ov.mm (rr β) (t.map (algebraMap R O))) x (k, c)) = act M.W t fun i => x (i, c) := fun x c => by
    ext k; simp [act_apply, restrictScalarsMatrix_apply₂, Fintype.sum_prod_type, ← Algebra.smul_def, Finsupp.single_apply, ite_smul]
  rw [Ov.underlying_map_matrix, baseChange_eq_pi, baseChange_eq_pi]
  refine Sub.ext fun y => Iff.trans ⟨?_, fun h => ?_⟩ Sub.mem_pi.symm
  · rintro ⟨x, hx, rfl⟩ c
    exact ⟨_, Sub.mem_pi.1 hx c, (e x c).symm⟩
  · choose z hz ez using h
    exact ⟨fun p => z p.2 p.1, Sub.mem_pi.2 hz, funext fun p => congrFun ((e (fun p => z p.2 p.1) p.2).trans (ez p.2)) p.1⟩)
theorem map_coords_le_baseChange_map (a : Matrix κ ι O) (y : O) (X : M.Sub ι) : X.map (co β (y • a)) ≤ Ov.ep ((bc β X).map a) := by
  rw [Ov.underlying_map_matrix, baseChange_eq_pi, show co β (y • a) = Ov.mm (rr β) a * co β (diagonal fun _ : ι => y) from ?_, ← Sub.map_map]
  · refine Sub.map_mono _ (map_le_pi fun q => ?_)
    rw [show (Matrix.of fun a' a => co β (diagonal fun _ : ι => y) (a', q) a) = β.repr y q • 1 from by
      ext a' a; by_cases e : a' = a <;> simp [co, e]]
    exact (sub_map_smul_le _ _ _).trans (Sub.map_one _).le
  · ext p i
    rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ n => by simp [co, n]) (by simp), co, Matrix.smul_apply, smul_eq_mul, mul_comm]
    simp only [co, diagonal_apply_eq]
    exact (congrFun (Algebra.leftMulMatrix_mulVec_repr β (a p.1 i) y) p.2).symm
theorem baseChange_map_le_of_forall {a : Matrix κ ι O} {X : M.Sub ι} {Y} (h : ∀ y : O, X.map (co β (y • a)) ≤ Y) : Ov.ep ((bc β X).map a) ≤ Y := by
  rw [Ov.underlying_map_matrix, baseChange_eq_pi]
  exact pi_map_le fun c => le_of_eq_of_le (congrArg (Sub.map · X) (by ext p i; simp [co, restrictScalarsMatrix_apply₂, mul_comm])) (h (β c))
theorem baseChange_pow_submodule (U : M.Sub Unit) : Ov.ep ((bc β U).pow ι) = U.pow _ := Ov.underlyingSub_eq_of_mem_iff fun x => by
  rw [Sub.mem_pow, Sub.mem_pow, Prod.forall]
  exact forall_congr' fun i => (Ov.mem_iff_mem_underlying _ _).trans (by rw [baseChange_eq_pi]; exact Sub.mem_pi)
theorem imageLength_restrictScalars_eq (θ : Matrix κ ι O) : cr (Ov.mm (rr β) θ) = cr θ := by
  let e : ∀ μ : Type, (μ → O) ≃ (μ × γ → R) := fun μ => (Equiv.piCongrRight fun _ => β.equivFun.toEquiv).trans (Equiv.curry _ _ _).symm
  have h : ∀ y, Ov.mm (rr β) θ *ᵥ e _ y = e _ (θ *ᵥ y) := fun y => funext fun p => by
    change ∑ q : ι × γ, _ * β.repr (y q.1) q.2 = β.repr (∑ i, θ p.1 i * y i) p.2
    rw [Fintype.sum_prod_type, map_sum, Finsupp.finset_sum_apply]
    exact Finset.sum_congr rfl fun i _ => congrFun (Algebra.leftMulMatrix_mulVec_repr β (θ p.1 i) (y i)) p.2
  exact (Nat.card_congr ((e κ).subtypeEquiv fun z => ⟨fun ⟨y, k⟩ => ⟨_, (h y).trans (congrArg _ k)⟩, fun ⟨y, k⟩ =>
    ⟨(e ι).symm y, (e κ).injective ((h _).symm.trans (by rw [Equiv.apply_symm_apply]; exact k))⟩⟩)).symm
end
variable {A : Arith} {L O ι κ : Type} [Field L] [NumberField L] [CommRing O] [Fintype ι] [Fintype κ] {P : Nat.Primes} {d : ℕ}
theorem evalMatrix_mul_castMatrix (ρ : 𝓞 L →+* O) (θ : Matrix κ ι (𝓞 L)) : eL ρ κ * intCastMatrix₂ O (zM θ) = θ.map ρ * eL ρ ι := by
  ext k ⟨i, c⟩
  rw [mul_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k (fun j _ n => by simp [eL, n]) (by simp),
    Finset.sum_eq_single i (fun j _ n => by simp [eL, n.symm]) (by simp), eL, if_pos rfl, Matrix.map_apply, ← map_mul,
    ← (RingOfIntegers.basis L).sum_repr (θ k i * _), map_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [eL, intCastMatrix₂, zM, mul_comm]
theorem tau_fr (dg : Degree A) {ρ : 𝓞 L →+* O} (h : Fr (P.1 ^ d) ρ) (p : 0 < d) : ∃ a a' : 𝓞 L, ρ a' = 1 ∧ (∀ x, ρ x = 0 → ((P.1 ^ d : ℕ) : 𝓞 L) ∣ a' * x) ∧
    ((P.1 ^ d : ℕ) : 𝓞 L) ∣ a' * a ∧ a ≠ 0 ∧ a' ≠ 0 ∧ ∀ S : A.M.Sub (ι × B L), Stable S → A.Word S →
      A.tauAt P (Gw.sc ι a) S + A.tauAt P (Gw.sc ι a') S = d * lg S ∧
      A.tauAt P (Gw.sc ι a) S * (Real.log P.1 * card (B L)) = Real.log (Nat.card (𝓞 L ⧸ RingHom.ker ρ)) * lg S := by
  haveI := Fact.mk P.2
  have q0 := pow_ne_zero d P.2.ne_zero
  obtain ⟨a, a', u', π, π', u, n, h0, e₀, a'I, e₁, c₁, e₂, c₂, e₃, nm⟩ := MumfordTateTateForms.LU.exists_pow_factorization_norm_eq_card_pow q0 h
  have p0 : ((P.1 ^ d : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 q0
  rw [Nat.cast_pow, IsCoprime.pow_right_iff p] at c₁ c₂
  have nu : ∀ x : 𝓞 L, IsCoprime x P.1 → x ≠ 0 := fun x c z => by
    have := (isCoprime_zero_left.1 (z ▸ c) : IsUnit (P.1 : 𝓞 L)).map (Algebra.norm ℤ)
    rw [← map_natCast (algebraMap ℤ (𝓞 L)), Algebra.norm_algebraMap, isUnit_pow_iff Module.finrank_pos.ne', Int.ofNat_isUnit] at this
    exact P.2.not_isUnit this
  have n₁ := mul_ne_zero_iff.1 (e₁.trans_ne (mul_ne_zero p0 (nu _ c₁)))
  have n₂ := mul_ne_zero_iff.1 (e₃.trans_ne (pow_ne_zero _ p0))
  refine ⟨a, a', e₀, a'I, ⟨u', (mul_comm _ _).trans e₁⟩, n₁.1, n₁.2, fun S s w => ?_⟩
  obtain ⟨Ta, ⟨C, -, Fl⟩, -⟩ := HeightLimitLattices.head.2.2.2 A dg
  have t₁ := tau_mul dg s w P n₁.1 n₁.2
  rw [e₁, tau_mul dg s w P p0 (nu _ c₁), tau_cop dg s w P (nu _ c₁) c₁, tau_nat _ q0, padicValNat.prime_pow] at t₁
  have t₂ := tau_pow dg s w P n₁.1 n
  rw [e₂, tau_mul dg s w P n₂.1 (nu _ c₂), tau_cop dg s w P (nu _ c₂) c₂] at t₂
  have t₃ := (Fl L).index ι S π w s (RingOfIntegers.coe_ne_zero_iff.2 n₂.1)
  rw [← sc_cast, (Ta.int _ S w).1, Arith.tau, tsum_eq_single P fun l hl => by
    rw [tau_dvd dg s w l (e₃.trans (Nat.cast_pow _ _).symm) fun d =>
      hl (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l.2 P.2).1 (l.2.dvd_of_dvd_pow (l.2.dvd_of_dvd_pow d)))), mul_zero], ← Rat.cast_abs, nm,
    eq_div_iff (Nat.cast_ne_zero.2 card_ne_zero)] at t₃
  push_cast at t₃
  rw [add_zero] at t₂
  rw [Real.log_pow, t₂] at t₃
  exact ⟨by linarith, mul_left_cancel₀ (Nat.cast_ne_zero.2 h0.ne' : (n : ℝ) ≠ 0) (by linarith)⟩
end LowDistanceReduction

end TranscendenceDegreeOne.E
