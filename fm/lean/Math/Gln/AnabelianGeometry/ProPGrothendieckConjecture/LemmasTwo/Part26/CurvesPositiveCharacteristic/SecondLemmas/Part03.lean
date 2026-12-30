import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part01
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F Module Filter IsLocalRing
theorem exists_orthonormal_basis_of_forms_attain_norm {K : Type} [NormedField K] [IsUltrametricDist K] (d : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module K V] [Module.Finite K V] (Λ : Set (V →ₗ[K] K)), finrank K V = d →
    (∀ u ≠ 0, ∃ l ∈ Λ, l u ≠ 0 ∧ ∀ l' ∈ Λ, ‖l' u‖ ≤ ‖l u‖) → ∃ b : Fin d → V, ∀ i, (∀ l ∈ Λ, ‖l (b i)‖ ≤ 1) ∧ ∀ c : Fin d → K, ∃ l ∈ Λ, ‖c i‖ ≤ ‖l (∑ j, c j • b j)‖ := by
  induction d with
  | zero => exact fun _ _ _ _ _ _ _ => ⟨Fin.elim0, fun i => i.elim0⟩
  | succ d ih =>
    intro V _ _ _ Λ e h
    have := nontrivial_of_finrank_eq_succ e
    obtain ⟨u, u0⟩ := exists_ne (0 : V)
    obtain ⟨l, m, l0, mx⟩ := h u u0
    have k := Dual.finrank_ker_add_one_of_ne_zero (f := l) (by rintro rfl; exact l0 rfl)
    obtain ⟨b, hb⟩ := ih (LinearMap.ker l) ((·.domRestrict _) '' Λ) (by omega) fun z z0 => by
      obtain ⟨l', m', n, o⟩ := h z.1 (by simpa using z0)
      exact ⟨_, ⟨l', m', rfl⟩, n, by rintro _ ⟨l'', m'', rfl⟩; exact o l'' m''⟩
    have b0 : ∀ l' ∈ Λ, ‖l' ((l u)⁻¹ • u)‖ ≤ 1 := fun l' m' => by
      rw [map_smul, smul_eq_mul, norm_mul, norm_inv, ← div_eq_inv_mul]
      exact div_le_one_of_le₀ (mx l' m') (norm_nonneg _)
    have c0 : ∀ c : Fin (d + 1) → K, l (c 0 • (l u)⁻¹ • u + ∑ j, c j.succ • (b j).1) = c 0 := fun c => by
      have : ∀ j, l (b j) = 0 := fun j => (b j).2
      simp [this, l0]
    refine ⟨Fin.cons ((l u)⁻¹ • u) fun j => b j, fun i => ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    refine Fin.cases ⟨b0, fun c => ⟨l, m, by rw [c0]⟩⟩ (fun i => ⟨fun l' m' => (hb i).1 _ ⟨l', m', rfl⟩, fun c => ?_⟩) i
    obtain ⟨_, ⟨l', m', rfl⟩, o⟩ := (hb i).2 fun j => c j.succ
    have q : l'.domRestrict (LinearMap.ker l) (∑ j, c j.succ • b j) = l' (c 0 • (l u)⁻¹ • u + ∑ j, c j.succ • (b j).1) + -(c 0 * l' ((l u)⁻¹ • u)) := by simp
    rcases le_max_iff.1 (o.trans (q ▸ IsUltrametricDist.norm_add_le_max _ _)) with a | a
    · exact ⟨l', m', a⟩
    · rw [norm_neg, norm_mul] at a
      exact ⟨l, m, by rw [c0]; exact a.trans (mul_le_of_le_one_right (norm_nonneg _) (b0 l' m'))⟩
variable {K E : Type} [Field K] [Field E] [Algebra K E]
theorem exists_subfield_mem_iff_repr_mem {ι : Type} [Fintype ι] (β : Basis ι K E) (N : Subfield K) (h1 : ∀ k, β.repr 1 k ∈ N) (h2 : ∀ i j k, β.repr (β i * β j) k ∈ N) :
    ∃ S : Subfield E, (∀ c ∈ N, algebraMap K E c ∈ S) ∧ ∀ z, z ∈ S ↔ ∀ k, β.repr z k ∈ N := by
  classical
  let A : Subalgebra N E := { dsE β N.toSubring h1 h2 with
    algebraMap_mem' := fun c k => by
      show β.repr (algebraMap K E c.1) k ∈ N
      rw [Algebra.algebraMap_eq_smul_one, map_smul]
      exact mul_mem c.2 (h1 k) }
  have fg : A.toSubmodule.FG := Submodule.fg_def.2 ⟨_, Set.finite_range β, le_antisymm (Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩ k
    show β.repr (β i) k ∈ N
    rw [β.repr_self, Finsupp.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _])) fun z m => by
      rw [← β.sum_repr z]
      exact sum_mem fun i _ => Submodule.smul_mem _ (⟨_, m i⟩ : N) (Submodule.subset_span ⟨i, rfl⟩)⟩
  exact ⟨{ A.toSubring with inv_mem' := fun z m => show z⁻¹ ∈ A from (IsIntegral.of_mem_of_fg A fg z m).inv_mem m }, fun c m => A.algebraMap_mem ⟨c, m⟩, fun _ => .rfl⟩
variable [FiniteDimensional K E] {w : AbsoluteValue E ℝ}
variable (K w) in
def largeAtOneSmallAtOthers (t : E) : Prop := 1 < w t ∧ ∀ σ : E ≃ₐ[K] E, (∀ a, w (σ a) = w a) ∨ w (σ t) < 1
theorem u1_t {π : K} (h : 1 < w (algebraMap K E π)) : ∃ t, largeAtOneSmallAtOthers K w t := by
  let r : (E ≃ₐ[K] E) → AbsoluteValue E ℝ := fun σ => w.comp (f := (σ : E →+* E)) σ.injective
  have vc : ∀ i : Set.range r, i.1 (algebraMap K E π) = w (algebraMap K E π) := by
    rintro ⟨_, σ, rfl⟩
    exact congrArg w (σ.commutes π)
  obtain ⟨t, t1, t2⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv (v := fun i : Set.range r => i.1)
    (fun i => ⟨algebraMap K E π, w.pos_iff.1 (by linarith), by rw [vc]; exact h.ne'⟩) (fun i j ne q => by
      obtain ⟨t, -, ht⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 q
      have t1 : t = 1 := by
        have := congrFun ht (algebraMap K E π)
        simp only [vc] at this
        exact (Real.rpow_right_inj (by linarith) h.ne').1 (this.trans (Real.rpow_one _).symm)
      refine ne (Subtype.ext (AbsoluteValue.ext fun a => ?_))
      simpa [t1] using congrFun ht a) ⟨r 1, 1, rfl⟩
  refine ⟨t, t1, fun σ => or_iff_not_imp_left.2 fun n => t2 ⟨r σ, σ, rfl⟩ fun e => n fun a => ?_⟩
  exact congrArg (fun i : Set.range r => i.1 a) e
variable (hv : IsNonarchimedean w)
include hv
omit [FiniteDimensional K E] in
theorem u1_ker (a b : abvValuationSubring w hv) : residue _ a = residue _ b ↔ w (a - b) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff, abvValuationSubring_valuation_lt_one_iff]
  rfl
section
open Polynomial MulSemiringAction
theorem abs_charpoly_coeff_sub_pow_lt_one {p : ℕ} [hp : Fact p.Prime] (vp : w p < 1) {y z : E} (hy : ∀ σ : E ≃ₐ[K] E, w (σ y) ≤ 1) (hz : ∀ σ : E ≃ₐ[K] E, w (σ z) ≤ 1) (n : ℕ)
    (h : ∀ σ : E ≃ₐ[K] E, w (σ y - σ z ^ p ^ n) < 1) (i : ℕ) :
    w ((charpoly (E ≃ₐ[K] E) y).coeff i) ≤ 1 ∧ w ((charpoly (E ≃ₐ[K] E) y).coeff i - (charpoly (E ≃ₐ[K] E) z).coeff i ^ p ^ n) < 1 := by
  have : CharP (ResidueField (abvValuationSubring w hv)) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (residue (abvValuationSubring w hv)), ← map_zero (residue (abvValuationSubring w hv)), u1_ker]; simpa using vp)
  have : ExpChar (ResidueField (abvValuationSubring w hv)) p := .prime hp.out
  have k : ∀ (y : E) (hy : ∀ σ : E ≃ₐ[K] E, w (σ y) ≤ 1), (charpoly (E ≃ₐ[K] E) y).coeff i = ((∏ σ : E ≃ₐ[K] E, (X - C (⟨σ y, hy σ⟩ : abvValuationSubring w hv))).coeff i :) := fun y hy => by
    refine Eq.trans ?_ (coeff_map (abvValuationSubring w hv).subtype i)
    simp only [charpoly_eq, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    rfl
  rw [k y hy, k z hz]
  refine ⟨Subtype.prop (p := (· ∈ abvValuationSubring w hv)) _, (u1_ker hv _ (_ ^ p ^ n)).1 ?_⟩
  rw [map_pow, ← iterateFrobenius_def, ← coeff_map, ← coeff_map, ← coeff_map]
  simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  congr 2
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [iterateFrobenius_def, ← map_pow, (u1_ker hv ⟨σ y, hy σ⟩ (⟨σ z, hz σ⟩ ^ p ^ n)).2 (h σ)]
end
variable {t : E} (ht : largeAtOneSmallAtOthers K w t)
include ht
theorem u1_e {a : E} {r : ℝ} (r0 : 0 < r) (ar : w a ≤ r) : ∃ e, (∀ S : Subfield E, t ∈ S → e ∈ S) ∧ w (e - 1) < 1 ∧ ∀ σ : E ≃ₐ[K] E, w (σ e) ≤ 1 ∧ w (σ (a * e)) ≤ r ∧
    ((∀ a, w (σ a) = w a) ∨ w (σ e) < 1 ∧ w (σ (a * e)) < r) := by
  have ev : ∀ᶠ M : ℕ in atTop, ∀ σ : E ≃ₐ[K] E, w (σ t) < 1 → w (σ a) * w (σ t) ^ M < r := eventually_all.2 fun σ => by
    by_cases l : w (σ t) < 1
    · exact (((tendsto_pow_atTop_nhds_zero_of_lt_one (w.nonneg _) l).const_mul (w (σ a))).eventually (gt_mem_nhds (by simpa using r0))).mono fun _ h _ => h
    · exact .of_forall fun _ h => (l h).elim
  obtain ⟨M, hM, M0⟩ := (ev.and (eventually_ne_atTop 0)).exists
  have l1 : 1 < w (t ^ M) := by rw [map_pow]; exact one_lt_pow₀ ht.1 M0
  have l2 : 1 < w (1 + t ^ M) := by rwa [(CompatibilityTheory.IsNonarchimedean.add_eq_right_of_lt hv) (by rwa [map_one])]
  have e1 : w (t ^ M / (1 + t ^ M) - 1) < 1 := by
    rw [div_sub_one (w.pos_iff.1 (by linarith)), sub_add_cancel_right, map_div₀, w.map_neg, map_one]
    exact (div_lt_one (by linarith)).2 l2
  refine ⟨_, fun S m => div_mem (pow_mem m M) (add_mem (one_mem _) (pow_mem m M)), e1, fun σ => ?_⟩
  rcases ht.2 σ with k | k
  · rw [k, k, map_mul, abv_eq_one_of_abv_sub_one_lt_one hv e1, mul_one]
    exact ⟨le_rfl, ar, .inl k⟩
  · have l3 : w (σ t ^ M) < 1 := by rw [map_pow]; exact pow_lt_one₀ (w.nonneg _) k M0
    have : w (σ (t ^ M / (1 + t ^ M))) = w (σ t ^ M) := by
      rw [map_div₀, map_add, map_one, map_pow, map_div₀, (CompatibilityTheory.IsNonarchimedean.add_eq_left_of_lt hv) (by rwa [map_one]), map_one, div_one]
    rw [map_mul, map_mul, this]
    have l4 := hM σ k
    rw [← map_pow] at l4
    exact ⟨l3.le, l4.le, .inr ⟨l3, l4⟩⟩
variable (hI : ∀ σ : E ≃ₐ[K] E, (∀ a, w a ≤ 1 → w (σ a - a) < 1) → σ = 1)
include hI
theorem u1_sep {σ τ : E ≃ₐ[K] E} (h : ∀ a, (∀ ρ : E ≃ₐ[K] E, w (ρ a) ≤ 1) → w (σ a - τ a) < 1) : σ = τ := by
  replace h : ∀ a, (∀ ρ : E ≃ₐ[K] E, w (ρ a) ≤ 1) → w ((σ * τ⁻¹) a - a) < 1 := fun a m => by
    have := h (τ⁻¹ a) fun ρ => m (ρ * τ⁻¹)
    rwa [show τ (τ⁻¹ a) = a from τ.apply_symm_apply a] at this
  refine mul_inv_eq_one.1 (hI _ fun a a1 => ?_)
  generalize σ * τ⁻¹ = ρ at h
  obtain ⟨e, -, e1, he⟩ := u1_e hv ht one_pos a1
  rcases (he ρ).2.2 with k | k
  · have l : w (a * e - a) < 1 := by rw [← mul_sub_one, mul_comm]; exact abv_mul_lt_of_lt_of_le_one e1 a1
    exact et_tr hv (by rwa [← map_sub, k, w.map_sub]) (et_tr hv (h _ fun σ => (he σ).2.1) l)
  · have := (s0_sub hv _ _).trans_lt (max_lt k.1 (h e fun σ => (he σ).1))
    rw [sub_sub_cancel, abv_eq_one_of_abv_sub_one_lt_one hv e1] at this
    exact this.false.elim
theorem u1_bas [IsGalois K E] {p : ℕ} [hp : Fact p.Prime] (vp : w p < 1) : ∃ (n : ℕ) (b : Fin n → E) (β : Basis (Fin n) K E), (∀ j, β j = b j ^ p ∧ ∀ σ : E ≃ₐ[K] E, w (σ (b j)) ≤ 1) ∧
    ∀ a j, ∃ σ : E ≃ₐ[K] E, w (algebraMap K E (β.repr a j)) ≤ w (σ a) := by
  let B : Submonoid E := ⟨⟨{a | ∀ σ : E ≃ₐ[K] E, w (σ a) ≤ 1}, fun x y σ => by rw [map_mul]; exact st_mul (x σ) (y σ)⟩, fun σ => by simp⟩
  let s : (E ≃ₐ[K] E) → B →* abvValuationSubring w hv := fun σ => ⟨⟨fun a => ⟨σ a, a.2 σ⟩, Subtype.ext (map_one σ)⟩, fun a b => Subtype.ext (map_mul σ a.1 b.1)⟩
  let χ : (E ≃ₐ[K] E) → B →* ResidueField (abvValuationSubring w hv) := fun σ => (residue (abvValuationSubring w hv)).toMonoidHom.comp ((powMonoidHom p).comp (s σ))
  have inj : Function.Injective χ := fun σ τ e => u1_sep hv ht hI fun a m => by
    have c : w (σ a ^ p - τ a ^ p) < 1 := (u1_ker hv (s σ ⟨a, m⟩ ^ p) (s τ ⟨a, m⟩ ^ p)).1 (DFunLike.congr_fun e (⟨a, m⟩ : B))
    have := et_frob hv vp 1 ((s0_sub hv _ _).trans (max_le (m σ) (m τ))) (m τ)
    rw [w.map_sub, pow_one, sub_add_cancel] at this
    have := et_tr hv this c
    rw [add_sub_cancel_right, map_pow] at this
    exact not_le.1 fun o => this.not_ge (one_le_pow₀ o)
  have sp := span_flip_eq_top_iff_linearIndependent.2 ((linearIndependent_monoidHom B (ResidueField (abvValuationSubring w hv))).comp χ inj)
  obtain ⟨n, f, hn, f1, li⟩ : ∃ (n : ℕ) (f : Fin n → (E ≃ₐ[K] E) → ResidueField (abvValuationSubring w hv)), finrank K E = n ∧ (∀ i, ∃ a : B, (fun σ => χ σ a) = f i) ∧ LinearIndependent (ResidueField (abvValuationSubring w hv)) f := by
    obtain ⟨f, f1, -, li⟩ := Submodule.exists_fun_fin_finrank_span_eq (ResidueField (abvValuationSubring w hv)) (Set.range (flip ((fun f : B →* _ => (f : B → _)) ∘ χ)))
    refine ⟨_, f, ?_, f1, li⟩
    rw [sp, finrank_top, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  choose b hb using f1
  have k : ∀ (c : Fin n → K) j, ∃ σ : E ≃ₐ[K] E, w (algebraMap K E (c j)) ≤ w (σ (∑ i, c i • (b i).1 ^ p)) := fun c j => by
    obtain ⟨m, -, mx⟩ := Finset.univ.exists_max_image (fun i => w (algebraMap K E (c i))) ⟨j, Finset.mem_univ _⟩
    by_contra! o
    have po : 0 < w (algebraMap K E (c m)) := ((w.nonneg _).trans_lt (o 1)).trans_le (mx j (Finset.mem_univ _))
    let d : Fin n → abvValuationSubring w hv := fun i => ⟨algebraMap K E (c i) / algebraMap K E (c m), show w _ ≤ 1 by rw [map_div₀]; exact (div_le_one po).2 (mx i (Finset.mem_univ _))⟩
    have := Fintype.linearIndependent_iff.1 li (fun i => residue _ (d i)) (funext fun σ => by
      have : residue _ (∑ i, d i * s σ (b i) ^ p) = residue (abvValuationSubring w hv) 0 := (u1_ker hv _ _).2 (by
        refine lt_of_eq_of_lt (congrArg w ?_) (div_lt_one_of_val_lt ((o σ).trans_le (mx j (Finset.mem_univ _))))
        simp only [ZeroMemClass.coe_zero, sub_zero, AddSubmonoidClass.coe_finsetSum, map_sum, Finset.sum_div, Algebra.smul_def, map_mul, map_pow, AlgEquiv.commutes]
        exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _)
      rw [map_sum, map_zero] at this
      rw [Finset.sum_apply]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
      rw [← hb, map_mul]
      rfl) m
    rw [show d m = 1 from Subtype.ext (div_self (w.pos_iff.1 po)), map_one] at this
    exact one_ne_zero this
  have l : LinearIndependent K fun i => (b i).1 ^ p := Fintype.linearIndependent_iff.2 fun c e j => by
    obtain ⟨σ, h⟩ := k c j
    simpa [e] using h
  let β := basisOfLinearIndependentOfCardEqFinrank' _ l (by rw [Fintype.card_fin, hn])
  have e : ∀ j, β j = (b j).1 ^ p := fun j => by simp [β]
  refine ⟨n, fun i => b i, β, fun j => ⟨e j, (b j).2⟩, fun a j => ?_⟩
  simpa only [← e, β.sum_repr] using k (β.repr a) j
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
