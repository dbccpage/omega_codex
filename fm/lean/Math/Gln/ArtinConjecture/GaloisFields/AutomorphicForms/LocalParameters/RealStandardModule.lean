import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.ArchimedeanCharacters
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_comp
open ArtinGalois.Par ArtinGaloisProofs.InducedSatakeParameters

variable {F : Type} [Field F] {n : ℕ} {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)}
  {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {l : Fin n → ℤ} {u : Fin n → ℂ} {e : Fin n → ℕ} {x : ArchimedeanLanglandsParameter.W τ}

def pr (l : Fin n → ℤ) (u : Fin n → ℂ) (e : Fin n → ℕ) (i : Fin n) : RealParameter₄ :=
  if h : 0 < (l i).toNat then {(.inr (⟨(l i).toNat, h⟩, (u i).im), (u i).re)}
  else if l i = 0 then {(.inl (decide (Odd (e i)), (u i).im), (u i).re)} else 0

theorem detR_dim_pr_of_pos {i : Fin n} (h : 0 < l i) :
    detReal (pr l u e i) = ((-1) ^ ((l i).toNat + 1), 2 * u i) ∧ ((pr l u e i).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = 2 := by
  have h' : 0 < (l i).toNat := by omega
  rw [pr, dif_pos h']
  refine ⟨?_, by simp [SymmetricPowerDeduction.RI.dim]⟩
  simp [detReal, Complex.ext_iff]

theorem detR_dim_pr_of_eq_zero {i : Fin n} (h : l i = 0) :
    detReal (pr l u e i) = ((-1) ^ e i, u i) ∧ ((pr l u e i).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = 1 := by
  have h' : ¬ 0 < (l i).toNat := by omega
  rw [pr, dif_neg h', if_pos h]
  refine ⟨?_, by simp [SymmetricPowerDeduction.RI.dim]⟩
  by_cases he : Odd (e i)
  · simp [detReal, he, Complex.ext_iff, he.neg_one_pow]
  · simp [detReal, he, Complex.ext_iff, (Nat.not_odd_iff_even.1 he).neg_one_pow]

theorem pr_eq_zero_of_neg {i : Fin n} (h : l i < 0) : pr l u e i = 0 := by
  rw [pr, dif_neg (by omega), if_neg h.ne]

def IsRealStandardData (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (l : Fin n → ℤ)
    (u : Fin n → ℂ) (e : Fin n → ℕ) (x : ArchimedeanLanglandsParameter.W τ) : Prop :=
  x.1.val = ⟨0, 0, 1, 0⟩ ∧ ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u ∧ ∀ i, (l i = 0 → a x (b i) = (-1 : ℂ) ^ e i • b i) ∧
    (0 < l i → ∃ i', i'.val = i.val + 1 ∧ a x (b i) = b i' ∧ Odd (e i + e i' + l i : ℤ)) ∧
    (l i < 0 → ∃ i', i.val = i'.val + 1 ∧ 0 < l i')

theorem isR_sum_pr_of_isRealStandardData (h : IsRealStandardData a b l u e x) : HasRealParameter₂ a (∑ i, pr l u e i) :=
  ⟨b, l, u, e, x, h.1, h.2.1, fun i => (h.2.2 i).1, rfl⟩

theorem partner (h : IsRealStandardData a b l u e x) : ∃ p : Fin n → Fin n, ∀ i, 0 < l i →
    (p i).val = i.val + 1 ∧ l (p i) = -l i ∧ u (p i) = u i ∧ Odd ((e i : ℤ) + e (p i) + l i) := by
  obtain ⟨hx, hW, hp⟩ := h
  have key : ∀ i, ∃ i' : Fin n, 0 < l i →
      i'.val = i.val + 1 ∧ l i' = -l i ∧ u i' = u i ∧ Odd ((e i : ℤ) + e i' + l i) := fun i => by
    by_cases hi : 0 < l i
    · obtain ⟨i', h1, h2, h3⟩ := (hp i).2.1 hi
      have hc : (l i', u i') = (-l i, u i) := complexCharacter_parameter_injective fun z hz => by
        obtain ⟨y, y', k1, k2, k3⟩ := conj_x hx (Units.mk0 z hz)
        have E : a y (b i') = ArchimedeanLanglandsParameter.complexQuasiCharacter (-l i) (u i) z • b i' := by
          rw [← h2, ← Module.End.mul_apply, ← map_mul, k3, map_mul, Module.End.mul_apply, hW.1 y' _ i k2, map_smul]
          simp [complexCharacter_conj₄ _ _ hz]
        rw [hW.1 y z i' k1] at E
        exact smul_left_injective ℂ (b.ne_zero i') E
      exact ⟨i', fun _ => ⟨h1, (Prod.mk.injEq _ _ _ _ ▸ hc).1, (Prod.mk.injEq _ _ _ _ ▸ hc).2, h3⟩⟩
    · exact ⟨i, fun h => absurd h hi⟩
  choose p hp' using key
  exact ⟨p, hp'⟩

theorem split {M : Type} [AddCommMonoid M] (h : IsRealStandardData a b l u e x) {p : Fin n → Fin n}
    (hp : ∀ i, 0 < l i → (p i).val = i.val + 1 ∧ l (p i) = -l i) (g : Fin n → M) :
    ∑ i, g i = ∑ i, if l i = 0 then g i else if 0 < l i then g i + g (p i) else 0 := by
  have e3 : ∑ i ∈ Finset.univ.filter (fun i => l i < 0), g i = ∑ i ∈ Finset.univ.filter (fun i => 0 < l i), g (p i) := by
    symm
    refine Finset.sum_bij (fun i _ => p i) (fun i hi => ?_) (fun i hi j hj hij => ?_) (fun i hi => ?_) fun i _ => rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := (hp i hi).2; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have h1 := (hp i hi).1
      have h2 := (hp j hj).1
      rw [hij] at h1
      exact Fin.ext (by omega)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨i', h1, h2⟩ := (h.2.2 i).2.2 hi
      exact ⟨i', by simp [h2], Fin.ext (by rw [(hp i' h2).1, h1])⟩
  have e1 : ∀ i, g i = (if l i = 0 then g i else if 0 < l i then g i else 0) + if l i < 0 then g i else 0 := fun i => by
    rcases lt_trichotomy (l i) 0 with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, ← Finset.sum_filter (fun i => l i < 0), e3,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (l i) 0 with h | h | h
  · simp [h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne']

theorem real_param (h : IsRealStandardData a b l u e x) : ((∑ i, pr l u e i).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = n ∧
    ∀ t : ℝ, t ≠ 0 → ∏ i, ArchimedeanLanglandsParameter.realQuasiCharacter (e i) (u i + l i / 2) t = RealUnitsCharacter (detReal (∑ i, pr l u e i)) t := by
  obtain ⟨p, hp⟩ := partner h
  have hp2 : ∀ i, 0 < l i → (p i).val = i.val + 1 ∧ l (p i) = -l i := fun i hi => ⟨(hp i hi).1, (hp i hi).2.1⟩
  constructor
  · let φ : RealParameter₄ →+ ℕ :=
      { toFun := fun P => (P.map fun c => SymmetricPowerDeduction.RI.dim c.1).sum
        map_zero' := by simp
        map_add' := fun P Q => by simp }
    have h1 := split h hp2 (fun _ => 1 : Fin n → ℕ)
    rw [show ((∑ i, pr l u e i).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = ∑ i, φ (pr l u e i) from map_sum φ _ _]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h1.symm.trans (by simp))
    show ((pr l u e i).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = _
    rcases lt_trichotomy (l i) 0 with h | h | h
    · simp [pr_eq_zero_of_neg h, h.ne, h.not_gt]
    · rw [(detR_dim_pr_of_eq_zero h).2, if_pos h]
    · rw [(detR_dim_pr_of_pos h).2, if_neg h.ne', if_pos h]
  · intro t ht
    rw [Finset.prod_congr rfl fun i _ => realCharacter_eq_CR (e i) (u i + l i / 2) ht, prod_realUnitsCharacter _ _ ht, detR_sum]
    congr 1
    refine Prod.ext ?_ ?_
    · have h1 := congrArg Additive.toMul (split h hp2 fun i => Additive.ofMul ((-1 : ℤ) ^ e i))
      simp only [toMul_sum, toMul_ofMul] at h1
      refine h1.trans (Finset.prod_congr rfl fun i _ => ?_)
      rcases lt_trichotomy (l i) 0 with h | h | h
      · simp [pr_eq_zero_of_neg h, h.ne, h.not_gt, detR_zero]
      · rw [(detR_dim_pr_of_eq_zero h).1, if_pos h]; rfl
      · rw [(detR_dim_pr_of_pos h).1, if_neg h.ne', if_pos h, toMul_add, toMul_ofMul, toMul_ofMul, ← pow_add]
        have ho := (hp i h).2.2.2
        rcases Nat.even_or_odd (e i + e (p i)) with k | k
        · rw [k.neg_one_pow, Even.neg_one_pow]
          rw [Int.odd_iff] at ho; rw [Nat.even_iff] at k ⊢; omega
        · rw [k.neg_one_pow, Odd.neg_one_pow]
          rw [Int.odd_iff] at ho; rw [Nat.odd_iff] at k ⊢; omega
    · refine (split h hp2 fun i => u i + (l i : ℂ) / 2).trans (Finset.sum_congr rfl fun i _ => ?_)
      rcases lt_trichotomy (l i) 0 with h | h | h
      · simp [pr_eq_zero_of_neg h, h.ne, h.not_gt, detR_zero]
      · rw [(detR_dim_pr_of_eq_zero h).1, if_pos h, h]; simp
      · rw [(detR_dim_pr_of_pos h).1, if_neg h.ne', if_pos h, (hp i h).2.1, (hp i h).2.2.1]
        push_cast; ring

end ArtinGaloisProofs.e_comp
