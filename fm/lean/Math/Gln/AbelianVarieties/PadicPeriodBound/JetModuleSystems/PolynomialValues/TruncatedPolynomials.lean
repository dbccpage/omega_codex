import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.Statement
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.NearMatrices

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
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
@[simp] theorem mon_apply (a : ExponentBox₅ e) (v) : mon a v = a v := rfl
theorem mon_inj {a c : ExponentBox₅ e} : mon a = mon c ↔ a = c := ⟨fun h => funext fun v => Fin.ext (DFunLike.congr_fun h v), congrArg _⟩
theorem ex_mon {s : V →₀ ℕ} (h : ∀ v, s v < e v) : ∃ a : ExponentBox₅ e, mon a = s := ⟨fun v => ⟨_, h v⟩, Finsupp.ext fun _ => rfl⟩
theorem box_sum {A : Type} [AddCommGroup A] [Module k A] (L : MvPolynomial V k →ₗ[k] A) (p : MvPolynomial V k)
    (h : ∀ s, p.coeff s ≠ 0 → (∀ v, s v < e v) ∨ L (monomial s 1) = 0) : ∑ c : ExponentBox₅ e, p.coeff (mon c) • L (monomial (mon c) 1) = L p := by
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_bij_ne_zero (fun c _ _ => mon c) (fun c _ z => mem_support_iff.2 fun a => z (by rw [a, zero_smul]))
    (fun _ _ _ _ _ _ => mon_inj.1) (fun s hs z => ?_) fun c _ _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have q : L (monomial s (p.coeff s)) = p.coeff s • L (monomial s 1) := by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  obtain ⟨c, rfl⟩ := ex_mon ((h s (mem_support_iff.1 hs)).resolve_right fun a => z (by rw [q, a, _root_.smul_zero]))
  exact ⟨c, Finset.mem_univ _, q ▸ z, rfl⟩
theorem le_of_coeff {p : MvPolynomial V k} {s a : V →₀ ℕ} (h : (p * monomial a 1).coeff s ≠ 0) : a ≤ s ∧ p.coeff (s - a) ≠ 0 := by
  rw [coeff_mul_monomial'] at h
  split_ifs at h with l
  exacts [⟨l, by simpa using h⟩, (h rfl).elim]
theorem lt_of_coeff {p : MvPolynomial V k} {s a : V →₀ ℕ} (d : ∀ v, p.degreeOf v + a v < N v) (h : (p * monomial a 1).coeff s ≠ 0) (v) : s v < N v := by
  have c := monomial_le_degreeOf v (mem_support_iff.2 (le_of_coeff h).2)
  have := d v
  rw [Finsupp.tsub_apply] at c; omega
theorem cut_sum (p q : MvPolynomial V k) {s : V →₀ ℕ} (h : ∀ v, s v < e v) :
    ∑ c : ExponentBox₅ e, (p * monomial (mon c) 1).coeff s * q.coeff (mon c) = (p * q).coeff s :=
  (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (box_sum (lcoeff k s ∘ₗ LinearMap.mulLeft k p) q fun t _ =>
    or_iff_not_imp_right.2 fun z v => ((le_of_coeff z).1 v).trans_lt (h v))
variable (k n) in
def J : PolynomialModuleStructure V k (ExponentBox₅ n) := AlgHom.ofLinearMap
  { toFun := fun p => .of fun c a => (p * monomial (mon a) 1).coeff (mon c)
    map_add' := fun p q => by ext; simp [add_mul]
    map_smul' := fun c p => by ext; simp }
  (by ext c a; simp [coeff_monomial, mon_inj, one_apply, eq_comm])
  fun p q => by ext c a; exact Eq.trans (by rw [← mul_assoc]; rfl) (cut_sum p (q * monomial (mon a) 1) (s := mon c) fun v => (c v).2).symm
theorem J_apply (p : MvPolynomial V k) (c a : ExponentBox₅ n) : J k n p c a = (p * monomial (mon a) 1).coeff (mon c) := rfl
theorem atM_J (θ : Matrix κ ι (MvPolynomial V k)) : atM (J k n) θ = truncatedMulMatrix n n θ := rfl
variable (ψ : PolynomialModuleStructure V k ν) (ψ' : PolynomialModuleStructure V k ν')
theorem atM_mul (θ' : Matrix σ κ (MvPolynomial V k)) (θ : Matrix κ ι (MvPolynomial V k)) : atM ψ (θ' * θ) = atM ψ θ' * atM ψ θ := by
  ext y x; simp [atM, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
theorem atM_diag (p) : atM ψ (diagonal fun _ : ι => p) = (1 : Matrix ι ι k) ⊗ₖ ψ p := by
  ext ⟨i, q⟩ ⟨i', q'⟩; by_cases h : i = i' <;> simp [atM, h]
theorem atM_one : atM ψ (1 : Matrix ι ι (MvPolynomial V k)) = 1 := by rw [← diagonal_one, atM_diag, map_one, one_kronecker_one]
theorem atM_hom {c : Matrix ν' ν k} (h : ∀ p, c * ψ p = ψ' p * c) (θ : Matrix κ ι (MvPolynomial V k)) :
    (1 : Matrix κ κ k) ⊗ₖ c * atM ψ θ = atM ψ' θ * (1 : Matrix ι ι k) ⊗ₖ c := by
  ext ⟨i, q⟩ ⟨i', q'⟩
  simpa [atM, mul_apply, Fintype.sum_prod_type, one_apply] using congrFun (congrFun (h (θ i i')) q) q'
def cmp (f : MvPolynomial V k →ₐ[k] Matrix μ μ (MvPolynomial V k)) : PolynomialModuleStructure V k (μ × ν) := AlgHom.ofLinearMap
  { toFun := fun p => atM ψ (f p)
    map_add' := fun p q => by ext; simp [atM]
    map_smul' := fun c p => by ext; simp [atM] }
  (by simp [atM_one]) fun p q => by simp [atM_mul]
def sh : MvPolynomial V k →ₐ[k] MvPolynomial V (MvPolynomial V k) := aeval fun v => X v + C (X v)
theorem sh_zero (p : MvPolynomial V k) : (sh p).coeff 0 = p := by
  have : (constantCoeff.comp (sh (V := V) (k := k)).toRingHom) = RingHom.id _ := by ext1 <;> [ext1; skip] <;> simp [sh]
  exact DFunLike.congr_fun this p
theorem sh_mon (a s : V →₀ ℕ) : (sh (monomial a (1 : k))).coeff s = monomial (a - s) (∏ v, ((a v).choose (s v) : k)) := by
  have q : ∀ f : V → ℕ, ∏ v, (X v ^ f v * C (X v) ^ (a v - f v) * ((a v).choose (f v) : MvPolynomial V (MvPolynomial V k))) =
      monomial (Finsupp.equivFunOnFinite.symm f) (monomial (a - Finsupp.equivFunOnFinite.symm f) (∏ v, ((a v).choose (f v) : k))) := fun f => by
    simp [monomial_eq, Finsupp.prod_fintype, Finset.prod_mul_distrib]; ring
  rw [sh, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [add_pow, Finset.prod_univ_sum, q, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single (⇑s) (fun f _ z => if_neg fun h => z (by rw [← h]; rfl)) fun z => ?_]
  · simp
  · simp only [Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at z
    obtain ⟨v, z⟩ := z
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by rw [Nat.choose_eq_zero_of_lt z, Nat.cast_zero])]; simp
variable (N) in
def T : PolynomialModuleStructure V k (ExponentBox₅ N × ν) := cmp ψ (((J (MvPolynomial V k) N).restrictScalars k).comp sh)
theorem T_apply (p y x) : T N ψ p y x = ψ ((sh p * monomial (mon x.1) 1).coeff (mon y.1)) y.2 x.2 := rfl
variable (μ) in
def T0 : PolynomialModuleStructure V k (μ × ν) := cmp ψ (IsScalarTower.toAlgHom k _ _)
theorem T0_apply (p y x) : T0 μ ψ p y x = if y.1 = x.1 then ψ p y.2 x.2 else 0 := by
  change ψ (algebraMap (MvPolynomial V k) (Matrix μ μ _) p y.1 x.1) y.2 x.2 = _
  rw [algebraMap_matrix_apply]; split_ifs <;> simp
theorem finPiFinEquiv_digit_lt : ∀ (m : ℕ) (n n' : Fin m → ℕ) (f g : ∀ i, Fin (n i)) (f' g' : ∀ i, Fin (n' i)), (∀ i, (f i < g i → f' i < g' i) ∧ (f i = g i → f' i = g' i)) →
    finPiFinEquiv f < finPiFinEquiv g → finPiFinEquiv f' < finPiFinEquiv g'
  | 0, _, _, f, g, _, _, _, l => (l.ne (congrArg _ (Subsingleton.elim _ _))).elim
  | m + 1, n, n', f, g, f', g', h, l => by
    have s : ∀ (n : Fin (m + 1) → ℕ) (f : ∀ i, Fin (n i)), (finPiFinEquiv f : ℕ) =
        finPiFinEquiv (fun i : Fin m => f i.castSucc) + f (.last m) * ∏ i : Fin m, n i.castSucc := fun n f => by
      rw [finPiFinEquiv_apply, Fin.sum_univ_castSucc]; rfl
    have ih := finPiFinEquiv_digit_lt m _ _ (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => f' i.castSucc) (fun i => g' i.castSucc) fun _ => h _
    rw [Fin.lt_def, s, s] at l ⊢
    rcases lt_trichotomy (f (.last m)) (g (.last m)) with u | u | u
    · have := (finPiFinEquiv fun i : Fin m => f' i.castSucc).2
      have := Nat.mul_le_mul_right (∏ i : Fin m, n' i.castSucc) (Nat.succ_le_of_lt ((h _).1 u))
      rw [Nat.succ_mul] at this; omega
    · rw [u] at l; rw [(h _).2 u]; exact Nat.add_lt_add_right (ih (Nat.lt_of_add_lt_add_right l)) _
    · have := (finPiFinEquiv fun i : Fin m => g i.castSucc).2
      have := Nat.mul_le_mul_right (∏ i : Fin m, n i.castSucc) (Nat.succ_le_of_lt u)
      rw [Nat.succ_mul] at this; omega
theorem lex_lt {a a' : ExponentBox₅ e} {c c' : ExponentBox₅ N} (h : ∀ v, (c v : ℕ) + a' v = c' v + a v) (l : lex a < lex a') : lex c < lex c' :=
  finPiFinEquiv_digit_lt _ _ _ _ _ _ _ (fun i => by have := h ((equivFin V).symm i); simp only [Fin.lt_def, Fin.ext_iff]; omega) l
theorem lex_inj {a c : ExponentBox₅ e} : lex a = lex c ↔ a = c := ⟨fun h => funext fun v => by
  obtain ⟨i, rfl⟩ := (equivFin V).symm.surjective v
  exact congrFun (finPiFinEquiv.injective (Fin.ext h)) i, congrArg _⟩
theorem lex_le {a c : ExponentBox₅ e} (h : mon a ≤ mon c) : lex a ≤ lex c := by
  rw [lex, lex, finPiFinEquiv_apply, finPiFinEquiv_apply]; exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_right _ (h _)
theorem T_tri (p) : Tri (fun y => lex y.1) (fun x => lex x.1) (T N ψ p) (T0 (ExponentBox₅ N) ψ p) := fun y x => by
  rw [T_apply, T0_apply]
  refine ⟨fun l => by rw [by_contra fun z => l.not_ge (lex_le (le_of_coeff z).1)]; simp, ?_⟩
  simp only [lex_inj]
  split_ifs with h
  exacts [by rw [coeff_mul_monomial', h]; simp [sh_zero], rfl]
theorem atM_tri {ψ ψ₀ : PolynomialModuleStructure V k ν} {d : ν → ℕ} (h : ∀ p, Tri d d (ψ p) (ψ₀ p)) (θ : Matrix κ ι (MvPolynomial V k)) :
    Tri (fun y => d y.2) (fun x => d x.2) (atM ψ θ) (atM ψ₀ θ) := fun _ _ => h _ _ _
variable (k N n) in
def bin : Matrix (ExponentBox₅ N) (ExponentBox₅ n) (MvPolynomial V k) := fun c a => (sh (monomial (mon a) 1)).coeff (mon c)
theorem bin_le {c : ExponentBox₅ N} {a : ExponentBox₅ n} (h : bin k n N c a ≠ 0) : mon c ≤ mon a := fun v => not_lt.1 fun l => h (by
  rw [bin, sh_mon, Finset.prod_eq_zero (Finset.mem_univ v) (by rw [Nat.choose_eq_zero_of_lt l, Nat.cast_zero]), map_zero])
theorem bin_unit : IsUnit (bin k n n).det := by
  letI := LinearOrder.lift' (lex (e := n)) fun _ _ => lex_inj.1
  have := det_of_upperTriangular (M := bin k n n) fun c a l => by_contra fun z => (lex_le (bin_le z)).not_gt l
  rw [show (bin k n n).det = 1 from by convert this using 1; simp [bin, sh_mon]]
  exact isUnit_one
end Vl

end JetModuleSystems
