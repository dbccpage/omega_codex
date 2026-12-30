import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.ProductSubmodules

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP MvPolynomial
namespace Vl
variable {k G V ι κ σ ν ν' μ : Type} [CommRing k] [Group G] [Fintype V] [DecidableEq V] [Fintype ι] [Fintype κ] [Fintype σ] [Fintype μ]
  [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] [DecidableEq ι] [DecidableEq κ] [DecidableEq σ] [DecidableEq μ] {M : FiniteLengthSystem.{0} k} {α : FiniteLengthSystem.Act G M}
  {e n N : V → ℕ}
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {r : V → ℕ} {ψ : PolynomialModuleStructure V k ν} {u : M.Sub (ι × ExponentBox₅ e)}
theorem atM_wp (θ : Matrix ι σ (MvPolynomial V k)) (p : μ → MvPolynomial V k) (y s) :
    (atM (J k n) θ * oneKronecker σ (wp n p)) y s = (θ y.1 s.1 * p s.2).coeff (mon y.2) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s.1 (fun _ _ z => by simp [one_apply_ne z]) (by simp)]
  simpa [atM, J_apply, wp] using cut_sum (θ y.1 s.1) (p s.2) (s := mon y.2) fun v => (y.2 v).2
theorem le_values_cyclicModule (p : ∀ v, 0 < e v) : u ≤ Val (gen k ι e) u (CyclicPolynomialModule k e) := by
  refine le_trans ((Sub.map_one _).ge.trans (congrArg (Sub.map · u) ?_).le) (le_pi_map (S := fun _ => u) _ fun v => ⟨0, p v⟩)
  ext ⟨i, c⟩ ⟨i', a⟩
  have : rot (mon a) (fun v => ⟨0, p v⟩) = a := _root_.funext fun v => Fin.ext (by simp [rot, Nat.mod_eq_of_lt])
  by_cases h : i = i' <;> simp [atM, gen, h, cyclicModule_monomial, mx, this, one_apply]
theorem Fm.map_select_rotation_le (p : ∀ v, 0 < e v) (F : Fm V ι M) (s) : (F.Φ (CyclicPolynomialModule k e)).map (sel k fun y => (y.1, rot s y.2)) ≤ F.Φ (CyclicPolynomialModule k e) := by
  refine (congrArg (Sub.map · _) ?_).trans_le (F.hom _ _ (CyclicPolynomialModule k e (monomial (sm (e - 1) s) 1)) fun p => by rw [← map_mul, ← map_mul, mul_comm])
  have a : sel k (fun y : ι × ExponentBox₅ e => (y.1, rot s y.2)) * oneKronecker ι (CyclicPolynomialModule k e (monomial s 1)) = 1 := by
    have i : (rot (n := e) s).Injective := fun x y h => by
      have := congrArg (rot (sm (e - 1) s)) h
      rwa [← rot_add, ← rot_add, rot_id, rot_id] at this <;> exact fun v => ⟨s v, by simp [← Nat.succ_mul]; exact .inl (Nat.sub_add_cancel (p v))⟩
    rw [cyclicModule_monomial, kronecker_one_functionMatrix]; ext y x; rw [mul_functionMatrix]; simp [sel, one_apply, i.eq_iff, Prod.ext_iff, eq_comm]
  rw [← Matrix.mul_one (sel _ _), ← one_kronecker_one, ← (show CyclicPolynomialModule k e (monomial s 1) * CyclicPolynomialModule k e (monomial (sm (e - 1) s) 1) = 1 by rw [← map_mul, mul_comm, map_mul, cyclicModule_monomial_inv p]), ← Matrix.one_mul (1 : Matrix ι ι k), mul_kronecker_mul,
    ← Matrix.mul_assoc, a, Matrix.one_mul]
theorem dn_le (p : ∀ v, 0 < n v) {t : Matrix (ι × ExponentBox₅ e) ((ι × ExponentBox₅ n) × ExponentBox₅ r) k} (h : ∀ y s, t y s = if y.1 = s.1.1 ∧ mon y.2 = sm n (mon s.2) + mon s.1.2 then 1 else 0) :
    (u ⊓ (cpS (ExponentBox₅ r) u).comap (sel k fun x => (x.1.1, rot (sm n (mon x.2)) x.1.2))) ⊓ vanishingOnSubmodule M (fun y => ∀ s, t y s = 0) ≤
      (cpS (ExponentBox₅ r) (Val (gen k ι e) u (J k n))).map t := by
  rintro z ⟨⟨-, hz⟩, z₀⟩
  let o : ExponentBox₅ n := fun v => ⟨0, p v⟩
  refine ⟨fun s => act M.W (.of fun y x => atM (J k n) (gen k ι e) y (x, o)) (fun x => z (x.1, rot (sm n (mon s.2)) x.2)) s.1,
    Sub.mem_pi.2 fun c => le_pi_map (S := fun _ => u) _ o ⟨_, Sub.mem_pi.1 (Sub.mem_comap_selection_iff.1 hz) c, rfl⟩, _root_.funext fun y => ?_⟩
  by_cases b : ∀ s, t y s = 0
  · exact (Finset.sum_eq_zero fun s _ => by rw [b, _root_.zero_smul]).trans (mem_vanishingOnSubmodule.1 z₀ y b).symm
  obtain ⟨s, b⟩ := not_forall.1 b
  obtain ⟨b₁, b₂⟩ : _ ∧ _ := by_contra fun a => b ((h _ _).trans (if_neg a))
  have b₃ := fun v => DFunLike.congr_fun b₂ v
  simp only [mon_apply, Finsupp.add_apply, scaledExponent_apply] at b₃
  rw [act_apply, Finset.sum_eq_single s (fun s' _ a => by
    rw [h, if_neg fun c => a (boxTiling_injective (ι := ι) (n := fun v => r v * n v) (fun _ => rfl) (Prod.ext (c.1.symm.trans b₁) (_root_.funext fun v => Fin.ext (by
      have := DFunLike.congr_fun (c.2.symm.trans b₂) v
      simpa [tl, add_comm] using this)))), _root_.zero_smul]) (by simp), h, if_pos ⟨b₁, b₂⟩, _root_.one_smul]
  obtain ⟨a, ha⟩ := ex_mon (e := e) (s := mon s.1.2) fun v => by have := (y.2 v).2; have := b₃ v; simp; omega
  have ho : mon o = 0 := Finsupp.ext fun _ => rfl
  rw [act_apply, Finset.sum_eq_single (s.1.1, a) (fun x _ u => ?_) (by simp)]
  · have : rot (sm n (mon s.2)) a = y.2 := _root_.funext fun v => Fin.ext (by
      have := DFunLike.congr_fun ha v
      simp only [mon_apply] at this
      simp only [rot, scaledExponent_apply, mon_apply, this]; rw [add_comm, ← b₃, Nat.mod_eq_of_lt (y.2 v).2])
    simp [atM, gen, J_apply, ho, ha, this, ← b₁]
  · by_cases w : s.1.1 = x.1
    · have : mon x.2 ≠ mon s.1.2 := fun c => u (Prod.ext w.symm (mon_inj.1 (c.trans ha.symm)))
      simp [atM, gen, J_apply, ho, w, coeff_monomial, this]
    · simp [atM, gen, w]
end Vl

end JetModuleSystems
