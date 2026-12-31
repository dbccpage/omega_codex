import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.Families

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
variable {r : V → ℕ}
theorem mul_functionMatrix (t : Matrix κ σ k) (f : μ → σ) (y x) : (t * mx k f) y x = t y (f x) := by simp [Matrix.mul_apply, mx]
theorem functionMatrix_mul₂ (g : σ → κ) (f : μ → σ) : mx k g * mx k f = mx k fun x => g (f x) := by ext; rw [mul_functionMatrix]; rfl
theorem kronecker_one_functionMatrix (f : μ → σ) : oneKronecker ι (mx k f) = mx k fun x => (x.1, f x.2) := by
  ext ⟨i, q⟩ ⟨i', q'⟩; by_cases h : i = i' <;> simp [mx, h]
variable (n) in
def wp (p : μ → MvPolynomial V k) : Matrix (ExponentBox₅ n) μ k := fun c m => (p m).coeff (mon c)
theorem J_wp (q) (p : μ → MvPolynomial V k) : J k n q * wp n p = wp n fun m => q * p m := by ext c m; exact cut_sum q _ fun v => (c v).2
theorem wp_mon (f : μ → ExponentBox₅ n) : (wp n fun m => monomial (mon (f m)) (1 : k)) = mx k f := by ext c m; simp [wp, mx, coeff_monomial, mon_inj, eq_comm]
theorem cyclic_eq_functionMatrix {ψ : PolynomialModuleStructure V k ν} {w : Matrix ν μ k} {f : ExponentBox₅ e → μ → ν} (h : ∀ a, ψ (monomial (mon a) 1) * w = mx k (f a)) :
    cyc ι e ψ w = mx k fun x => (x.1.1, f x.1.2 x.2) := by
  ext ⟨i, q⟩ ⟨⟨i', a⟩, m⟩
  refine (if_congr Iff.rfl (congrFun (congrFun (h a) q) m) rfl).trans ?_
  by_cases u : i = i' <;> simp [mx, u]
def rot (s : V →₀ ℕ) (y : ExponentBox₅ n) : ExponentBox₅ n := fun v => ⟨(y v + s v) % n v, Nat.mod_lt _ (y v).pos⟩
theorem rot_add (s t : V →₀ ℕ) (y : ExponentBox₅ n) : rot (s + t) y = rot s (rot t y) := _root_.funext fun v => Fin.ext (by simp [rot, add_assoc, add_comm (s v)])
theorem rot_id {s : V →₀ ℕ} (h : ∀ v, n v ∣ s v) (y : ExponentBox₅ n) : rot s y = y := _root_.funext fun v => Fin.ext (by
  obtain ⟨c, h⟩ := h v; simp [rot, h, Nat.mod_eq_of_lt])
theorem functionMatrix_id₃ : (mx k fun x : σ => x) = 1 := by ext; simp [mx, one_apply]
variable (k n) in
def CyclicPolynomialModule : PolynomialModuleStructure V k (ExponentBox₅ n) := AddMonoidAlgebra.lift k _ _
  { toFun := fun s => mx k (rot s.toAdd)
    map_one' := (congrArg _ (_root_.funext (rot_id fun _ => dvd_zero _))).trans functionMatrix_id₃
    map_mul' := fun s t => by rw [functionMatrix_mul₂]; exact congrArg _ (_root_.funext (rot_add _ _)) }
theorem cyclicModule_monomial (s) : CyclicPolynomialModule k n (monomial s 1) = mx k (rot s) := (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
def sm (e s : V → ℕ) : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => e v * s v
@[simp] theorem scaledExponent_apply (s : V → ℕ) (v) : sm e s v = e v * s v := rfl
theorem cyclicModule_monomial_inv (p : ∀ v, 0 < n v) (s : V →₀ ℕ) : CyclicPolynomialModule k n (monomial (sm (n - 1) s) 1) * CyclicPolynomialModule k n (monomial s 1) = 1 := by
  rw [← map_mul, monomial_mul_monomial, one_mul, cyclicModule_monomial]
  exact (congrArg _ (_root_.funext (rot_id fun v => ⟨s v, by simp [← Nat.succ_mul]; exact .inl (Nat.sub_add_cancel (p v))⟩))).trans functionMatrix_id₃
theorem prod_X_pow_eq_monomial_scaledExponent (s : V → ℕ) : ∏ v, X v ^ (e v * s v) = monomial (sm e s) (1 : k) := by simp [monomial_eq, Finsupp.prod_fintype]
variable (k e) in
def ex : MvPolynomial V k →ₐ[k] MvPolynomial V k := aeval fun v => X v ^ e v
theorem expand_monomial_one (s : V →₀ ℕ) : ex k e (monomial s 1) = monomial (sm e s) 1 := by
  rw [ex, aeval_monomial]; simp [Finsupp.prod_fintype, ← prod_X_pow_eq_monomial_scaledExponent, pow_mul]
def tl (h : ∀ v, n v = r v * e v) (a : ExponentBox₅ e) (c : ExponentBox₅ r) : ExponentBox₅ n := fun v => ⟨a v + e v * c v, by
  have := Nat.mul_le_mul_left (e v) (Nat.succ_le_of_lt (c v).2); have := (a v).2; rw [h, mul_comm (r v)]; rw [Nat.mul_succ] at *; omega⟩
theorem boxTiling_injective (h : ∀ v, n v = r v * e v) : Function.Injective fun x : (ι × ExponentBox₅ e) × ExponentBox₅ r => (x.1.1, tl h x.1.2 x.2) := fun x y l => by
  have : ∀ v, (x.2 v, x.1.2 v) = (y.2 v, y.1.2 v) := fun v => finProdFinEquiv.injective (Fin.ext (congrArg (fun z => (z.2 v : ℕ)) l))
  exact Prod.ext (Prod.ext (Prod.ext_iff.1 l).1 (_root_.funext fun v => congrArg Prod.snd (this v))) (_root_.funext fun v => congrArg Prod.fst (this v))
variable (k e n r) in
abbrev bw : Matrix (ExponentBox₅ n) (ExponentBox₅ r) k := wp n fun c => monomial (sm e (mon c)) 1
theorem jet_monomial_mul_blockMatrix (h : ∀ v, n v = r v * e v) (a : ExponentBox₅ e) : J k n (monomial (mon a) 1) * bw k e n r = mx k (tl h a) := by
  rw [J_wp, ← wp_mon]; simp only [monomial_mul_monomial, one_mul]; exact congrArg _ (_root_.funext fun c => congrArg (monomial · 1) (Finsupp.ext fun _ => rfl))
theorem blockMatrix_eq_functionMatrix (h : ∀ v, n v = r v * e v) (p : ∀ v, 0 < e v) : bw k e n r = mx k (tl h fun v => ⟨0, p v⟩) := by
  rw [← jet_monomial_mul_blockMatrix, show mon (e := e) (fun v => ⟨0, p v⟩) = 0 from Finsupp.ext fun _ => rfl, ← one_def, map_one, Matrix.one_mul]
theorem cyclic_monomial_mul_blockMatrix (h : ∀ v, n v = r v * e v) (a : ExponentBox₅ e) : CyclicPolynomialModule k n (monomial (mon a) 1) * bw k e n r = mx k (tl h a) := by
  rw [blockMatrix_eq_functionMatrix h fun v => (a v).pos, cyclicModule_monomial, functionMatrix_mul₂]
  exact congrArg _ (_root_.funext fun c => _root_.funext fun v => Fin.ext ((congrArg (· % n v) (by simp [tl, add_comm])).trans (Nat.mod_eq_of_lt (tl h a c v).2)))
theorem blockMatrix_mul_jet_eq_expand (h : ∀ v, n v = r v * e v) (p) : bw k e n r * J k r p = (J k n).comp (ex k e) p * bw k e n r := by
  rw [AlgHom.comp_apply, J_wp]
  ext c' c
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) ((box_sum (e := r) (lcoeff k (mon c') ∘ₗ (ex k e).toLinearMap) (p * monomial (mon c) 1) fun s _ =>
    or_iff_not_imp_right.2 fun z v => ?_).trans ?_)
  · simp [expand_monomial_one, wp, J_apply, mul_comm]
  · have : sm e s = mon c' := by_contra fun u => z (by simp [expand_monomial_one, coeff_monomial, u])
    exact lt_of_mul_lt_mul_left ((DFunLike.congr_fun this v).trans_lt ((c' v).2.trans_eq ((h v).trans (mul_comm _ _)))) (Nat.zero_le _)
  · simp [expand_monomial_one, wp]
theorem blockMatrix_mul_cyclic_eq_expand (h : ∀ v, n v = r v * e v) (p₀ : ∀ v, 0 < e v) (p) : bw k e n r * CyclicPolynomialModule k r p = (CyclicPolynomialModule k n).comp (ex k e) p * bw k e n r := by
  induction p using induction_on' with
  | monomial s a =>
    rw [← mul_one a, ← smul_eq_mul, ← smul_monomial, map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, AlgHom.comp_apply, expand_monomial_one, cyclicModule_monomial, cyclicModule_monomial,
      blockMatrix_eq_functionMatrix h p₀, functionMatrix_mul₂, functionMatrix_mul₂]
    exact congrArg (a • mx k ·) (_root_.funext fun c => _root_.funext fun v => Fin.ext (by simp [rot, tl, h, ← mul_add, mul_comm (r v), Nat.mul_mod_mul_left]))
  | add p q a c => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, c]
variable (k ι e) in
def auxiliaryTransform (v : V) (a : ℕ) : Matrix (ι × ExponentBox₅ e) (ι × ExponentBox₅ e) (MvPolynomial V k) := fun y x =>
  if y = (x.1, rot (.single v a) x.2) then X v ^ ((x.2 v + a) / e v) else 0
theorem deg_X (v v' : V) (a : ℕ) : (X v ^ a : MvPolynomial V k).degreeOf v' ≤ if v = v' then a else 0 := degreeOf_le_iff.2 fun s h => by
  rw [X_pow_eq_monomial] at h
  rw [Finset.mem_singleton.1 (support_monomial_subset h), Finsupp.single_apply]
theorem degreeOf_shift_le_one {v a} (l : a ≤ e v) (y x v') : (auxiliaryTransform k ι e v a y x).degreeOf v' ≤ 1 := by
  rw [auxiliaryTransform]; split_ifs
  · refine (deg_X _ _ _).trans ?_
    have := (x.2 v).2
    have := (Nat.div_lt_iff_lt_mul (x.2 v).pos).2 (show x.2 v + a < 2 * e v by omega)
    split_ifs <;> omega
  · simp
theorem cyclic_mul_shift_eq_kronecker_mul {ψ : PolynomialModuleStructure V k ν} {χ : PolynomialModuleStructure V k μ} {w : Matrix ν μ k} (h : ∀ p, w * χ p = ψ.comp (ex k e) p * w) (v a) :
    cyc ι e ψ w * atM χ (auxiliaryTransform k ι e v a) = oneKronecker ι (ψ (X v ^ a)) * cyc ι e ψ w := by
  have : gen k ι e * (auxiliaryTransform k ι e v a).map (ex k e) = (diagonal fun _ : ι => X v ^ a) * gen k ι e := by
    ext1 i x
    rw [diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single (x.1, rot (.single v a) x.2) (fun _ _ z => by simp [auxiliaryTransform, z]) (by simp)]
    by_cases u : i = x.1
    · simp only [gen, auxiliaryTransform, map_apply, u, if_true, X_pow_eq_monomial, expand_monomial_one, monomial_mul_monomial]
      refine congrArg (monomial · _) (Finsupp.ext fun v' => ?_)
      by_cases z : v = v'
      · subst z; simp [rot, Nat.mod_add_div, add_comm a]
      · simp [rot, z, Nat.mod_eq_of_lt]
    · simp [gen, u]
  rw [cyc_eq, Matrix.mul_assoc, atM_hom _ _ h, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * _) ((atM_mul ψ _ ((auxiliaryTransform k ι e v a).map (ex k e))).symm.trans (by rw [this, atM_mul, atM_diag]))
theorem gen_deg (i s v) : (gen k ι e i s).degreeOf v ≤ e v := by
  rw [gen]; split_ifs
  · exact degreeOf_le_iff.2 fun t h => by rw [Finset.mem_singleton.1 (support_monomial_subset h)]; exact (s.2 v).2.le
  · simp
theorem rk_of_stable (α : FiniteLengthSystem.Act G M) {U : M.Sub (ι × ExponentBox₅ N)} (l : n + e ≤ N) (l' : e ≤ N) (h : ∀ s, U.map (oneKronecker ι (CyclicPolynomialModule k N (monomial s 1))) ≤ U)
    {u : M.Sub (ι × ExponentBox₅ e)} (i : u.map (mx k fun x => (x.1, fun v => (x.2 v).castLE (l' v))) ≤ U) (ψ : PolynomialModuleStructure V k ν) :
    (∏ v, n v : ℕ) * lg (Val (gen k ι e) u ψ) ≤ card ν * lg U := by
  refine (val_le α gen_deg l).trans (mul_le_mul_of_nonneg_left (sub_length_mono (pi_map_le fun a => le_trans ?_ ((Sub.map_mono _ i).trans (h (mon a))))) (Nat.cast_nonneg _))
  rw [Sub.map_map, cyclicModule_monomial, kronecker_one_functionMatrix, functionMatrix_mul₂]
  refine (congrArg (Sub.map · u) ?_).le
  ext ⟨i', c⟩ x
  have : mon x.2 + mon a = mon (rot (mon a) fun v => (x.2 v).castLE (l' v)) := Finsupp.ext fun v => (Nat.mod_eq_of_lt (by
    have := (a v).2; have := (x.2 v).2; have : n v + e v ≤ N v := l v; simp; omega)).symm
  by_cases z : i' = x.1 <;> simp [truncatedMulMatrix, gen, mx, z, this, coeff_monomial, mon_inj, eq_comm]
end Vl

end JetModuleSystems
