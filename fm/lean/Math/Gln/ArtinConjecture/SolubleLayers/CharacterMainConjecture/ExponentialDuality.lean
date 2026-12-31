import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDuality.DualExponential
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDuality.GammaFunctionalEquation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LocalDuality.CauchyBinet
namespace ArtinSoluble.C.Loc10
open PadicHodge (Qp Γ)
open Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K) {m m' : ℕ}
  {s : Fin m → Γ p} {s' : Fin m' → Γ p}

theorem reg_of_den {a b χ} (h : den A a b χ ≠ 0) : A.Reg χ := ⟨fun e => h (by simp [den, e]), fun e => h (by simp [den, e])⟩

variable {A z U} in
theorem Crit.dual {χ k h γ} (c : Crit A z U s s' χ k h γ) : ∃ h', A.IsExps z (A.eps / χ) (1 - k) s' h' := by
  choose h' e using fun i => A.exists_isExp z (hasWts_eps_div A c.exps.wts) (s := s' i) (by simpa using c.off i)
  exact ⟨h', hasWts_eps_div A c.exps.wts, e⟩

theorem neg_one_sum (k : Fin m → ℤ) : (-1 : ℂ_[p]) ^ (∑ i, k i) = ∏ i, (-1) ^ k i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_succ, Fin.prod_univ_succ, zpow_add₀ (by simp), ih]

theorem det_expand {R T : Type} [CommRing R] [Fintype T] (d : R) (u : Fin m → R) (M : Fin m → Fin m → R) (e h : Fin m → T → R)
    (H : ∀ i j, d * M i j = u i * ∑ t, e j t * h i t) :
    d ^ m * (Matrix.of M).det = (∏ i, u i) * ∑ t : Fin m → T, (∏ j, e j (t j)) * (Matrix.of fun i j => h i (t j)).det := by
  rw [← Fin.prod_const, ← Matrix.det_mul_column]
  simp only [Matrix.of_apply, H]
  refine (Matrix.det_mul_column u (.of fun i j => ∑ t, e j t * h i t)).trans (congrArg _ ?_)
  simp only [Matrix.det_apply', Matrix.of_apply, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]; congr! 2; ring

variable (hm : 0 < m) (hm' : 0 < m') (bij : Function.Bijective (Sum.elim (Rec.emb K ∘ s) (Rec.emb K ∘ s')))
include hm hm' bij

theorem exp_of_dual : ∃ C ≠ 0, ∀ a b, ∃ (n : ℕ) (x : Fin n → Fin m' → Rec.comm K) (F : (Fin m → Rec.comm K) → Fin n → iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)),
    ∀ χ k h h', A.Reg χ → A.IsExps z χ k s h → A.IsExps z (A.eps / χ) (1 - k) s' h' → (∃ a ≠ 0, smooth (χ.on A.art) k a ≠ 1) → ∀ g,
      C * den A a b (A.eps / χ) ^ m' * ((-1) ^ (∑ i, k (Rec.emb K (s' i))) * gammaStar z U (χ.on A.art) k) *
        (Matrix.of fun i j => h i (g j : Rec.comm K)).det = ∑ t, (F g t).1 χ * (Matrix.of fun i j => h' i (x t j)).det := by
  obtain ⟨Θ, D⟩ := A.exists_isDualMap z U hm hm' bij
  obtain ⟨C, hC, val⟩ := D.value
  refine ⟨C, by rintro rfl; simp at hC, fun a b => ?_⟩
  obtain ⟨n, x, e, he, com⟩ := exists_comm A a b
  obtain ⟨N, l, hl⟩ := exists_minors ℂ_[p] (Fin m') (Fin n)
  choose F mem hF using fun t => D.integral (fun j => e (l t j)) fun _ => he _
  refine ⟨N, fun t j => x (l t j), fun g t => ⟨_, mem t g⟩, fun χ k h h' r E E' sm g => ?_⟩
  have := congrFun (hl (Θ χ) (e · (A.eps / χ)) fun i t => h' i (x t)) g
  rw [D.congr χ (fun i => ∑ t, _) (fun i => den A a b (A.eps / χ) • h' i) fun i g hg => by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using com _ _ (E'.exp i).isCocycle g hg, AlternatingMap.map_smul_univ] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hF _ _ χ r, val χ k h h' E E' sm, Fin.prod_const] at this
  simp only [mul_comm (F _ _ _), this]; ring

theorem star_of_exp : ∃ (C : ℂ_[p]) (N : ℕ), ∀ a b, ∃ (T : Type) (_ : Fintype T) (x : T → Fin m → Rec.comm K) (y : T → Fin m' → K.fixingSubgroup)
    (F : T → iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)), ∀ χ μ k h γ, IsLoc A χ μ → Crit A z U s s' χ k h γ → den A a b χ ≠ 0 →
      ∀ e : Fin m' → Γ p → Qp p, (∀ j, e j ∈ P.Z1 K.fixingSubgroup (P.ofChar μ)) →
        den A a b χ ^ N * (Matrix.of fun i j => expStar z μ (s' i) (e j)).det =
          C * γ * ∑ t, (F t).1 χ * (Matrix.of fun i j => h i (x t j)).det * ∏ j, (e j (y t j) : ℂ_[p]) := by
  obtain ⟨C, C0, H⟩ := exp_of_dual A z U (s := s') (s' := s) hm' hm (by simpa using bij.comp (Equiv.sumComm _ _).bijective)
  obtain ⟨u, pair⟩ := exists_pair A z
  obtain ⟨c, c0, fe⟩ := gammaStar_mul A z U
  refine ⟨(∏ i, u (s' i)) / ((-1) ^ m * c * C), m' + m, fun a b => ?_⟩
  obtain ⟨n, x, F, H⟩ := H a b
  obtain ⟨T, _, x', y, B, pair⟩ := pair a b
  refine ⟨(Fin m' → T) × Fin n, inferInstance, fun t => x t.2, fun t j => y (t.1 j),
    fun t => (∏ j, B (t.1 j)) * ⟨fun χ => (F (fun j => x' (t.1 j)) t.2).1 (A.eps / χ), by
      simpa only [zpow_neg_one, div_eq_mul_inv] using iwasawaFunctionRing₂.twist_mem (F _ t.2).2 A.eps_mem (-1)⟩, fun χ μ k h γ hμ cr d0 e he => ?_⟩
  obtain ⟨h', E⟩ := cr.dual
  obtain ⟨sm, fe⟩ := fe χ k cr.exps.wts cr.smooth (.inl (right_ne_zero_of_mul (cr.eq ▸ cr.ne)))
  have r := reg_of_den A d0
  have H := H _ _ h' h ⟨div_ne_one.2 r.2.symm, fun e => r.1 (div_eq_self.1 e)⟩ E (by rw [div_div_cancel, sub_sub_cancel]; exact cr.exps) sm
  have sign : γ * ((-1) ^ (∑ i, (1 - k) (Rec.emb K (s i))) * gammaStar z U ((A.eps / χ).on A.art) (1 - k)) = (-1) ^ m * c := by
    have : ∏ τ, (-1 : ℂ_[p]) ^ k τ = (∏ i, (-1) ^ k (Rec.emb K (s i))) * ∏ i, (-1) ^ k (Rec.emb K (s' i)) := by
      rw [← bij.prod_comp, Fintype.prod_sum_type]; rfl
    have sub (j : ℤ) : (-1 : ℂ_[p]) ^ (1 - j) = -1 * (-1) ^ j := by simp [zpow_sub₀, div_eq_mul_inv, ← inv_zpow]
    rw [← fe, this, cr.eq]
    simp only [neg_one_sum, Pi.sub_apply, Pi.one_apply, sub, Finset.prod_mul_distrib, Fin.prod_const]; ring
  have := det_expand (den A a b χ) (fun i => u (s' i)) _ (fun j t => (B t).1 χ * e j (y t)) (fun i t => h' i (x' t))
    fun i j => pair hμ d0 E.wts (E.exp i) _ (he j)
  rw [pow_add, mul_right_comm, this, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Subring.coe_mul, Pi.mul_apply, ← Finset.sum_mul, SubmonoidClass.coe_finset_prod, Finset.prod_apply, Finset.prod_mul_distrib,
    mul_assoc (∏ j, (B (t j)).1 χ), ← Finset.mul_sum]
  rw [← H, div_div_cancel, mul_assoc (_ / _), div_mul_eq_mul_div, eq_div_iff (by simp [c0, C0]), ← sign]; ring

theorem exp_of_star : ∃ (C : ℂ_[p]) (N : ℕ), ∀ a b (g : Fin m → Rec.comm K), ∃ (T : Type) (_ : Fintype T) (e : T → Fin m' → Rec.Char p 𝒢 → Γ p → Qp p)
    (F : T → iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)), (∀ t j, IsInt A (e t j)) ∧ ∀ χ μ k h γ, IsLoc A χ μ → Crit A z U s s' χ k h γ → den A a b χ ≠ 0 →
      den A a b χ ^ N * γ * (Matrix.of fun i j => h i (g j)).det =
        C * ∑ t, (F t).1 χ * (Matrix.of fun i j => expStar z μ (s' i) (e t j χ)).det := by
  obtain ⟨C, C0, H⟩ := exp_of_dual A z U hm hm' bij
  refine ⟨C⁻¹, m' + m', fun a b g => ?_⟩
  obtain ⟨n, x, F, H⟩ := H b a
  obtain ⟨e, u, he, u1, star⟩ := exists_star A z a b
  obtain ⟨v, hv⟩ : ∃ v : iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K), ∀ χ, v.1 χ * ((∏ i, u (s' i)) * A.eps.toC a ^ m') = 1 := by
    choose v hv using u1
    refine ⟨(∏ i, v (s' i)) * ⟨_, iwasawaFunctionRing₂.const_mem (A.eps_mem a⁻¹)⟩ ^ m', fun χ => ?_⟩
    simp only [Subring.coe_mul, Subring.coe_pow, Pi.mul_apply, Pi.pow_apply, SubmonoidClass.coe_finset_prod, Finset.prod_apply]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← mul_pow, ← map_mul]; simp [hv]
  refine ⟨Fin n, inferInstance, fun t j => e (x t j),
    fun t => v * (⟨_, iwasawaFunctionRing₂.toC_mem_iwasawa (a * b)⟩ ^ m' * F g t), fun _ _ => he _, fun χ μ k h γ hμ cr d0 => ?_⟩
  obtain ⟨h', E⟩ := cr.dual
  have d : den A a b χ * A.eps.toC a = χ.toC (a * b) * den A b a (A.eps / χ) := by
    have (g : 𝒢) : A.eps.toC g = (A.eps / χ).toC g * χ.toC g := by rw [← IwasawaFamilies.toC_mul, div_mul_cancel]
    simp only [den, this, map_mul]; ring
  have (t : Fin n) := Matrix.det_mul_column (fun i => u (s' i) * den A a b χ) (.of fun i j => h' i (x t j))
  simp only [Matrix.of_apply, ← star hμ d0 E.wts (E.exp _), Finset.prod_mul_distrib, Fin.prod_const] at this
  simp only [Subring.coe_mul _ v, Pi.mul_apply, mul_assoc (v.1 χ), ← Finset.mul_sum]
  rw [eq_inv_mul_iff_mul_eq₀ C0, eq_inv_of_mul_eq_one_left (hv χ), eq_inv_mul_iff_mul_eq₀ (right_ne_zero_of_mul_eq_one (hv χ))]
  refine Eq.trans ?_ ((congrArg ((∏ i, u (s' i)) * den A a b χ ^ m' * χ.toC (a * b) ^ m' * ·)
    (H χ k h h' (reg_of_den A d0) cr.exps E cr.smooth g)).trans ?_)
  · rw [← cr.eq]
    linear_combination C * (∏ i, u (s' i)) * den A a b χ ^ m' * γ * (Matrix.of fun i j => h i (g j)).det * congrArg (· ^ m') d
  · simp only [this, Finset.mul_sum, Subring.coe_mul, Subring.coe_pow, Pi.mul_apply, Pi.pow_apply]
    exact Finset.sum_congr rfl fun t _ => by ring

end ArtinSoluble.C.Loc10
