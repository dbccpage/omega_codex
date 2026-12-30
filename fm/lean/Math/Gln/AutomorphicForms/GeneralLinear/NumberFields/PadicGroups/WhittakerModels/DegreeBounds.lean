import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.Spaces

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties lastRow₄ up)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
open GeneralLinearForms.Pairs
namespace UniformDegreeBounds

def mulEul : List ℂ → (ℤ → ℂ) → ℤ → ℂ
  | [], a => a
  | z :: l, a => fun k => mulEul l a k - z * mulEul l a (k - 1)

theorem hasSum_mulEul {a : ℤ → ℂ} {x y : ℂ} (hx : x ≠ 0) (h : HasSum (fun k => a k * x ^ k) y) (l : List ℂ) : HasSum (fun k => mulEul l a k * x ^ k) (eulerFactorPolynomial l x * y) := by
  induction l with
  | nil => simpa [eulerFactorPolynomial, mulEul] using h
  | cons z l ih =>
    convert ih.sub ((Equiv.subRight 1).hasSum_iff.2 (ih.mul_left (z * x))) using 1
    · funext k
      simp only [mulEul, Function.comp, Equiv.subRight_apply, zpow_sub_one₀ hx]; field_simp
    · simp [eulerFactorPolynomial]; ring

theorem norm_mulEul {a : ℤ → ℂ} {D : ℤ} {M : ℝ} {l : List ℂ} (hl : ∀ z ∈ l, ‖z‖ ≤ 1) (h : ∀ k ≤ D, ‖a k‖ ≤ M) : ∀ k ≤ D, ‖mulEul l a k‖ ≤ 2 ^ l.length * M := by
  induction l with
  | nil => simpa [mulEul] using h
  | cons z l ih =>
    have ih := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
    intro k hk
    have := (mul_le_of_le_one_left (norm_nonneg _) (hl z List.mem_cons_self)).trans (ih (k - 1) (by omega))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, List.length_cons, pow_succ]
    linarith [ih k hk]

theorem tendsto_mulEul {ι : Type} {U : Filter ι} {a : ι → ℤ → ℂ} {a' : ℤ → ℂ} (ha : ∀ k, Tendsto (a · k) U (𝓝 (a' k))) {d : ℕ} {z : ι → Fin d → ℂ} {z' : Fin d → ℂ}
    (hz : ∀ j, Tendsto (z · j) U (𝓝 (z' j))) (k : ℤ) : Tendsto (fun i => mulEul (List.ofFn (z i)) (a i) k) U (𝓝 (mulEul (List.ofFn z') a' k)) := by
  induction d generalizing k with
  | zero => simpa [mulEul] using ha k
  | succ d ih => simpa only [List.ofFn_succ, mulEul] using (ih (fun j => hz j.succ) k).sub ((hz 0).mul (ih (fun j => hz j.succ) (k - 1)))

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {L : Place v} {n m : ℕ}

theorem sum_eq {X : GLv v m → ℂ} (h : Converges L.μ L.ϖ n X) {l : List ℂ} {T : Finset ℤ} (hT : ∀ k ∉ T, mulEul l (Zeta.coeff L n X) k = 0) {s : ℂ} (hs : 0 < s.re) :
    eulerFactorPolynomial l (qs v s) * zeta L.μ L.ϖ n X s = ∑ k ∈ T, mulEul l (Zeta.coeff L n X) k * qs v s ^ k :=
  (hasSum_mulEul (Equation.residueCardCpow_ne s) (Zeta.hasSum h hs) l).unique (hasSum_sum_of_ne_finset_zero fun k hk => by rw [hT k hk, zero_mul])

theorem degrees {le : m ≤ n} {A : Space L n} {B : Space L m} {l : List ℂ} {w a} (h : A.Equation B le l w a) {d} (hd : d ∈ A.pairData B) {C : ℤ}
    (hC : ∀ k < -C, Zeta.coeff L n (d.left le) k = 0 ∧ Zeta.coeff L n (d.right L.μ L.ψ) k = 0) :
    ∀ k ∉ Finset.Icc (-C) (C - a), mulEul l (Zeta.coeff L n (d.left le)) k = 0 ∧ mulEul (l.map conj) (Zeta.coeff L n (d.right L.μ L.ψ)) k = 0 := by
  have low {l : List ℂ} {c : ℤ → ℂ} (hl : ∀ z ∈ l, ‖z‖ ≤ 1) (hc : ∀ k < -C, c k = 0) k (hk : k < -C) : mulEul l c k = 0 :=
    norm_le_zero_iff.1 (by simpa using norm_mulEul (M := 0) hl (fun j hj => by rw [hc j (hj.trans_lt hk), norm_zero]) k le_rfl)
  have l1 := low (l := l) h.2.1.norm_le fun k hk => (hC k hk).1
  have l2 := low (l := l.map conj) (by simpa using h.2.1.norm_le) fun k hk => (hC k hk).2
  have e := congrFun <| Zeta.series_unique (v := v) (c := fun k => mulEul (l.map conj) (Zeta.coeff L n (d.right L.μ L.ψ)) (-k) * (q v : ℂ) ^ k)
    (c' := fun k => w * qs v (-(1 / 2)) ^ (a : ℤ) * mulEul l (Zeta.coeff L n (d.left le)) (k - a)) (1 / 2) fun s hs => by
      have s0 : 0 < s.re := by rw [hs]; norm_num
      have s1 : s.re < 1 := by rw [hs]; norm_num
      have h1 := (Equiv.neg ℤ).hasSum_iff.2 (hasSum_mulEul (Equation.residueCardCpow_ne _) (Zeta.hasSum (Space.converges_right le hd).2 (s := 1 - s) (by simpa using s1)) (l.map conj))
      have h2 := (Equiv.subRight (a : ℤ)).hasSum_iff.2 ((hasSum_mulEul (Equation.residueCardCpow_ne _) (Zeta.hasSum (Space.converges_left le hd).2 s0) l).mul_left (w * qs v (-(1 / 2)) ^ (a : ℤ) * qs v s ^ (a : ℤ)))
      rw [← Multiset.map_coe, ((Space.equation_iff le).1 h).2.2 d hd s s0 s1, Zeta.eps_eq] at h1
      refine ⟨_, by convert h1 using 2; simp [Laurent.qs_one_sub, mul_zpow, mul_assoc], ?_⟩
      convert h2 using 2 with k
      have := zpow_ne_zero a (Equation.residueCardCpow_ne (v := v) s)
      simp only [Function.comp, Equiv.subRight_apply, zpow_sub₀ (Equation.residueCardCpow_ne (v := v) s)]; field_simp
  intro k hk
  by_cases h1 : k < -C
  · exact ⟨l1 k h1, l2 k h1⟩
  rw [Finset.mem_Icc] at hk
  have e1 := e (k + a)
  have e2 := e (-k)
  rw [l2 _ (by omega), zero_mul, add_sub_cancel_right] at e1
  rw [l1 _ (by omega), mul_zero, neg_neg] at e2
  exact ⟨(mul_eq_zero.1 e1.symm).resolve_left (mul_ne_zero (norm_ne_zero_iff.1 (h.1.trans_ne one_ne_zero)) (zpow_ne_zero _ (Equation.residueCardCpow_ne _))),
    (mul_eq_zero.1 e2).resolve_right (zpow_ne_zero _ Cell.q0)⟩

end UniformDegreeBounds
end GeneralLinearForms.LocalBijection
