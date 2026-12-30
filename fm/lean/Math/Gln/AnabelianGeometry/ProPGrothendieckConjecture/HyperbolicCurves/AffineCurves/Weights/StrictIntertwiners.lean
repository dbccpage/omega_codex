import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [Fintype J]
def weightedGaloisAction (k : I → ℤ) (σ : padicAbsGaloisGroup p) (a : I → ℂ_[p]) (i : I) : ℂ_[p] := zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) ^ k i * σ • a i
theorem padicCyclotomicChar_inv_mul_self (σ : padicAbsGaloisGroup p) : zC p (padicCyclotomicChar σ⁻¹ : ℤ_[p]ˣ) * zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) = 1 := by
  rw [← map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, map_one]
omit [Fintype J] in
theorem weightedGaloisAction_vecMul (k : I → ℤ) (k' : J → ℤ) (σ : padicAbsGaloisGroup p) (a : I → ℂ_[p]) (M : I × J → ℂ_[p]) :
    weightedGaloisAction k σ⁻¹ a ᵥ* .of M.curry = weightedGaloisAction k' σ⁻¹ (a ᵥ* .of (weightedGaloisAction (fun i : I × J => k' i.2 - k i.1) σ M).curry) := by
  have h := padicCyclotomicChar_inv_mul_self σ
  obtain ⟨τ, t⟩ : ∃ τ : ℂ_[p] →+* ℂ_[p], ∀ z, σ⁻¹ • z = τ z := ⟨MulSemiringAction.toRingHom _ _ σ⁻¹, fun _ => rfl⟩
  have t1 := fun z => (t _).symm.trans (galois_smul_zC σ⁻¹ z)
  have t2 : ∀ z : ℂ_[p], τ (σ • z) = z := fun z => (t _).symm.trans (inv_smul_smul σ z)
  funext j
  simp only [weightedGaloisAction, Matrix.vecMul, dotProduct, Matrix.of_apply, Function.curry, t, map_sum, map_mul, map_zpow₀, t1, t2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have n := right_ne_zero_of_mul_eq_one h
  rw [eq_inv_of_mul_eq_one_left h, zpow_sub₀ n, inv_zpow, inv_zpow]
  have := zpow_ne_zero (k' j) n
  field_simp
theorem intertwiner_strict_of_irreducible (sl : SL) (hp : p ≠ 2) (U : OpenSubgroup (padicAbsGaloisGroup p)) (k : I → ℤ) (k' : J → ℤ) (hk : ∀ i, k i = 0 ∨ k i = -1) (hk' : ∀ j, k' j = 0 ∨ k' j = -1) (H : Submodule ℂ_[p] (I → ℂ_[p]))
    {ι : Type} (R : ι → (I → ℂ_[p]) → (I → ℂ_[p]) → Prop) (R' : ι → Submodule ℂ_[p] ((J → ℂ_[p]) × (J → ℂ_[p]))) (hH : ∀ σ ∈ U, ∀ a ∈ H, weightedGaloisAction k σ a ∈ H)
    (hR : ∀ σ ∈ U, ∀ n, ∃ n', (∀ a a', R n a a' → R n' (weightedGaloisAction k σ a) (weightedGaloisAction k σ a')) ∧ ∀ b b', (weightedGaloisAction k' σ b, weightedGaloisAction k' σ b') ∈ R' n' → (b, b') ∈ R' n) (h0 : ∀ n b, (0, b) ∈ R' n → b = 0)
    (ir : ∀ S ≤ H, (∀ n, ∀ a ∈ S, ∀ a' ∈ H, R n a a' → a' ∈ S) → S = ⊥ ∨ H ≤ S) (M : Matrix I J ℂ_[p]) (hM : ∀ n a a', R n a a' → (a ᵥ* M, a' ᵥ* M) ∈ R' n) (nz : ∃ a ∈ H, a ᵥ* M ≠ 0)
    (z0 : ∃ a ∈ H, a ≠ 0 ∧ ∀ i, k i ≠ 0 → a i = 0) (z1 : ∃ a ∈ H, ¬ ∀ i, k i ≠ 0 → a i = 0) : ∀ a ∈ H, (∀ i, k i ≠ 0 → a i = 0) ↔ ∀ j, k' j ≠ 0 → (a ᵥ* M) j = 0 := by
  classical
  let W : Submodule ℂ_[p] (I × J → ℂ_[p]) := ⟨⟨⟨{T | ∀ n, ∀ a ∈ H, ∀ a', R n a a' → (a ᵥ* .of T.curry, a' ᵥ* .of T.curry) ∈ R' n}, fun {T T'} h h' n a m a' r => by
    have := add_mem (h n a m a' r) (h' n a m a' r)
    rwa [Prod.mk_add_mk, ← Matrix.vecMul_add, ← Matrix.vecMul_add] at this⟩, fun n a _ a' _ => by
    convert zero_mem (R' n) using 2 <;> exact Matrix.vecMul_zero _⟩, fun c T h n a m a' r => by
    have := (R' n).smul_mem c (h n a m a' r)
    rwa [Prod.smul_mk, ← Matrix.vecMul_smul, ← Matrix.vecMul_smul] at this⟩
  have di : ∀ T ∈ W, ∀ a ∈ H, a ≠ 0 → a ᵥ* .of T.curry = 0 → ∀ b ∈ H, b ᵥ* .of T.curry = 0 := fun T h a m n e b mb =>
    (((ir (H ⊓ LinearMap.ker (Matrix.of T.curry).vecMulLinear) inf_le_left fun n a m a' m' r => ⟨m', h0 n _ (by
      have := h n a m.1 a' r
      rwa [show a ᵥ* _ = 0 from m.2] at this)⟩).resolve_left fun q => n ((Submodule.eq_bot_iff _).1 q a ⟨m, e⟩)) mb).2
  have mW : (fun i => M i.1 i.2) ∈ W := fun n a _ => hM n a
  have gW := fun d => sl p _ U (fun i : I × J => k' i.2 - k i.1) W hp (fun σ s T h n a m a' r => by
    obtain ⟨n', r1, r2⟩ := hR σ⁻¹ (inv_mem s) n
    have := h n' _ (hH _ (inv_mem s) a m) _ (r1 a a' r)
    rw [weightedGaloisAction_vecMul k k', weightedGaloisAction_vecMul k k'] at this
    exact r2 _ _ this) d _ mW
  have gH := sl p _ U k H hp hH (-1)
  have pz : ∀ a : I → ℂ_[p], (fun i => if k i = -1 then a i else 0) = 0 ↔ ∀ i, k i ≠ 0 → a i = 0 := fun a => funext_iff.trans (forall_congr' fun i => by
    rcases hk i with h | h <;> simp [h])
  obtain ⟨a₀, m₀, n₀, e₀⟩ := z0
  obtain ⟨a₁, m₁, n₁⟩ := z1
  obtain ⟨a₂, m₂, n₂⟩ := nz
  have u := di _ (gW 1) a₀ m₀ n₀ (funext fun j => Finset.sum_eq_zero fun i _ => by
    rcases hk i with h | h <;> rcases hk' j with h' | h' <;> simp [Function.curry, h, h', e₀ i])
  have v := di _ (gW (-1)) _ (gH a₁ m₁) (mt (pz a₁).1 n₁) (funext fun j => Finset.sum_eq_zero fun i _ => by
    rcases hk i with h | h <;> rcases hk' j with h' | h' <;> simp [Function.curry, h, h'])
  have w : ∀ a ∈ H, ∀ j, (a ᵥ* M) j = ∑ i, if k i = k' j then a i * M i j else 0 := fun a m j => by
    rw [← add_zero (∑ _, _), ← add_zero (∑ _, _)]
    refine Eq.trans ?_ (congrArg₂ _ (congrArg _ (congrFun (u a m) j)) (congrFun (v a m) j))
    simp only [Matrix.vecMul, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hk i with h | h <;> rcases hk' j with h' | h' <;> simp [Function.curry, h, h']
  intro a m
  refine ⟨fun h j n => (w a m j).trans (Finset.sum_eq_zero fun i _ => ?_), fun h => (pz a).1 (by_contra fun n => n₂ (di _ mW _ (gH a m) n (funext fun j => ?_) a₂ m₂))⟩
  · split_ifs with e
    · rw [h i (e ▸ n), zero_mul]
    · rfl
  · refine (w _ (gH a m) j).trans ?_
    rcases hk' j with h' | h'
    · exact Finset.sum_eq_zero fun i _ => by rcases hk i with e | e <;> simp [e, h']
    · exact Eq.trans (Finset.sum_congr rfl fun i _ => by rcases hk i with e | e <;> simp [e, h']) ((w a m j).symm.trans (h j (by simp [h'])))
end ProPGrothendieck.HyperbolicCurves
