import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.RankTorsionPoints
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.RankRounding
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.RankInequality

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}
variable {T : Type} {ν r p j : ℕ} [Fact p.Prime]

theorem CRank_sum_ge {A : Type} [DecidableEq A] {r : ℕ} (F : Finset A) (f : Fin r → A → ℂ)
    (i : Fin r) {α0 : A} (h0 : α0 ∈ F) :
    ‖f i α0‖ - ∑ z ∈ (Finset.univ ×ˢ F).erase (i, α0), ‖f z.1 z.2‖ ≤ ‖∑ k, ∑ α ∈ F, f k α‖ := by
  have e : ∑ k, ∑ α ∈ F, f k α = ∑ z ∈ Finset.univ ×ˢ F, f z.1 z.2 :=
    (Finset.sum_product Finset.univ F (fun z : Fin r × A => f z.1 z.2)).symm
  rw [e, ← Finset.add_sum_erase _ _ (show (i, α0) ∈ Finset.univ ×ˢ F from Finset.mem_product.mpr ⟨Finset.mem_univ i, h0⟩)]
  have h1 := norm_sum_le ((Finset.univ ×ˢ F).erase (i, α0)) (fun z => f z.1 z.2)
  have h2 := norm_sub_le (f i α0 + ∑ z ∈ (Finset.univ ×ˢ F).erase (i, α0), f z.1 z.2)
    (∑ z ∈ (Finset.univ ×ˢ F).erase (i, α0), f z.1 z.2)
  rw [add_sub_cancel_right] at h2
  linarith

theorem exists_sys (hg : 0 < g) (hp : 2 < p) {c : ℝ} (hc : 0 < c) : ∃ ν₀ : ℕ, ∀ ν ≥ ν₀,
    ∀ (r j : ℕ) (X : Fin r → Co g) (ψ₀ : T → Ten (ZMod (p ^ ν)) J (g + g))
      (ψ : Fin r → T → Ten (ZMod (p ^ ν)) J (g + g)), (∀ i i', Angle p c (X i) (X i')) →
      Function.Injective ψ → (∀ i, ∃ α, Carries j ψ₀ (ψ i) α) →
      ∃ S : Sys (g + g) ν r, S.IsAdmissibleSystem₂ p (ν ^ 4) ∧ ∀ e : Fin r → ℤ, (∀ i, |e i| ≤ 1) →
        ∀ i, e i ≠ 0 → 1 ≤ ‖S.fe j ψ₀ e (X i) (ψ i)‖ := by
  classical
  have pp : p.Prime := Fact.out
  set c' : ℝ := min c 1 with hc'def
  have hc' : 0 < c' := lt_min hc one_pos
  have hc1 : c' ≤ 1 := min_le_right _ _
  have hcc : c' ≤ c := min_le_left _ _
  set K : ℝ := CRank_K g with hKdef
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  set L : ℝ := Real.log p with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast pp.one_lt.le)
  have hn : 1 ≤ g + g := by omega
  set Λ : ℝ := 4 / c' * (20 * K * ((g + g : ℕ) : ℝ) + 2 * ((g + g : ℕ) : ℝ) ^ 2 * L + 1) with hΛ
  refine ⟨⌈Λ⌉₊ + 2, ?_⟩
  intro ν hν r j X ψ₀ ψ hA hinj hcar
  have hν2 : 2 ≤ ν := by omega
  have hν3 : ⌈Λ⌉₊ ≤ ν := by omega
  have hνc : Λ ≤ (ν : ℝ) := (Nat.le_ceil Λ).trans (by exact_mod_cast hν3)
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := CRank_num hc' hc1 hK hL hn hν2 hνc
  have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast (by omega : 1 ≤ ν)
  obtain ⟨a1, a2, a3, a4, hsq⟩ := Nat.sum_four_squares (p ^ ν - 1)
  set q : Fin 5 → ℤ := ![1, a1, a2, a3, a4] with hqdef
  have hq0 : q 0 = 1 := rfl
  set M : ℝ := (ν : ℝ) ^ 3 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hMK : 0 ≤ M - K := by linarith
  have hA' : ∀ i i', Angle p c' (X i) (X i') := fun i i' =>
    ⟨fun x => hcc.trans ((hA i i').1 x), fun x x' h1 h2 => ((hA i i').2 x x' h1 h2).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  have hNc : ∀ i x, c' ≤ CRank_N (X i) x := fun i x => (hA' i i).1 x
  have hNpos : ∀ i x, 0 < CRank_N (X i) x := fun i x => lt_of_lt_of_le hc' (hNc i x)
  set V : Fin r → Mat (ZMod (p ^ ν)) (g + g) → ℝ :=
    fun i α => ∏ s, √(CRank_N (X i) (CRank_pt p ν q α s)) with hVdef
  have hmax : ∀ i, ∃ α, Carries j ψ₀ (ψ i) α ∧ ∀ α', Carries j ψ₀ (ψ i) α' → V i α' ≤ V i α := by
    intro i
    obtain ⟨α0, h0⟩ := hcar i
    obtain ⟨α, hα, hmx⟩ := Finset.exists_max_image
      (Finset.univ.filter fun α => Carries j ψ₀ (ψ i) α) (V i) ⟨α0, by simp [h0]⟩
    exact ⟨α, (Finset.mem_filter.mp hα).2, fun α' h' => hmx α' (by simp [h'])⟩
  choose αs hαs hαmax using hmax
  have hsame : ∀ {i k α}, Carries j ψ₀ (ψ i) α → Carries j ψ₀ (ψ k) α → i = k :=
    fun h h' => hinj (CRank_carries_unique hg h h')
  set Nc := Fintype.card (Mat (ZMod (p ^ ν)) (g + g)) with hNcdef
  have hcard : (Nc : ℝ) = Real.exp (((g + g : ℕ) : ℝ) ^ 2 * ν * L) := by
    have e1 : Nc = (p ^ ν) ^ ((g + g) * (g + g)) := by
      rw [hNcdef, Fintype.card_eq_nat_card]
      show Nat.card (Fin (g + g) → Fin (g + g) → ZMod (p ^ ν)) = _
      rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
        ← pow_mul]
    rw [e1, hLdef]
    push_cast
    rw [← Real.exp_log (show (0 : ℝ) < p by exact_mod_cast pp.pos), ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, Real.log_exp]
    congr 1
    push_cast
    ring
  have hr : r ≤ Nc := by
    have := Fintype.card_le_of_injective αs (fun i k h => hsame (hαs i) (by rw [h]; exact hαs k))
    simpa using this
  have hSc : Fintype.card (Fin ν × Fin (g + g) × Fin 5) = ν * ((g + g) * 5) := by
    simp [Fintype.card_prod]
  refine ⟨⟨q, ν ^ 2, fun i s β => CRank_co M (X i) (CRank_pt p ν q (αs i) s) β⟩,
    ⟨hq0, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show ((p ^ ν : ℕ) : ℤ) ∣ ∑ i, q i ^ 2
    have h1 : 1 ≤ p ^ ν := Nat.one_le_pow _ _ pp.pos
    have h2 : ((a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 : ℕ) : ℤ) = ((p ^ ν : ℕ) : ℤ) - 1 := by
      rw [hsq, Nat.cast_sub h1, Nat.cast_one]
    refine ⟨1, ?_⟩
    rw [mul_one]
    simp [hqdef, Fin.sum_univ_five]
    push_cast at h2 ⊢
    linarith
  · show (ν : ℝ) ≤ _
    push_cast
    exact le_self_pow₀ hν1 (by norm_num)
  · show (((ν ^ 2 : ℕ)) : ℝ) ≤ _
    push_cast
    exact pow_le_pow_right₀ hν1 (by norm_num)
  · intro i s β
    refine (CRank_co_norm M hM0 _ _ β).trans ?_
    push_cast
    linarith
  · calc (r : ℝ) ≤ Nc := by exact_mod_cast hr
      _ = Real.exp (((g + g : ℕ) : ℝ) ^ 2 * ν * L) := hcard
      _ ≤ Real.exp _ := Real.exp_le_exp.mpr (by push_cast at i5 ⊢; linarith)
  · intro e he i hei
    set F := Finset.univ.filter fun α : Mat (ZMod (p ^ ν)) (g + g) => Carries j ψ₀ (ψ i) α with hF
    set z : Fin r → Mat (ZMod (p ^ ν)) (g + g) → ℂ := fun k α => ∏ s, ∑ β,
      (CRank_co M (X k) (CRank_pt p ν q (αs k) s) β : ℂ) * X i β (CRank_pt p ν q α s) with hz
    set S₀ := ν * ((g + g) * 5) with hS₀
    set A : ℝ := (M * √(1 - c') + K) * (M + K) ^ (S₀ - 1) with hAdef
    have hA0 : 0 ≤ A := by positivity
    have hV0 : ∀ α, 0 ≤ V i α := fun α => Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    have hmem : αs i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαs i⟩
    have key := CRank_sum_ge F (fun k α => (e k : ℂ) * z k α ^ (ν ^ 2)) i hmem
    have hen : ∀ k, ‖(e k : ℂ)‖ ≤ 1 := fun k => by
      rw [Complex.norm_intCast]; exact_mod_cast he k
    have hei1 : 1 ≤ ‖(e i : ℂ)‖ := by
      rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hei
    have hmain : (M - K) ^ S₀ * V i (αs i) ≤ ‖z i (αs i)‖ := by
      rw [← hSc]
      exact CRank_prod_ge _ _ (fun _ => Real.sqrt_nonneg _) hMK
        fun s => CRank_main M hM0 _ _ (hNpos _ _)
    have jumpPattern_of_ne : ∀ w ∈ (Finset.univ ×ˢ F).erase (i, αs i),
        ‖(e w.1 : ℂ) * z w.1 w.2 ^ (ν ^ 2)‖ ≤ (A * V i (αs i)) ^ (ν ^ 2) := by
      rintro ⟨k, α⟩ hw
      obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
      have hα : Carries j ψ₀ (ψ i) α := (Finset.mem_filter.mp (Finset.mem_product.mp hw).2).2
      have hne' : αs k ≠ α := fun h => by
        have hk : i = k := hsame hα (h ▸ hαs k)
        subst hk
        exact hne (by rw [h])
      obtain ⟨s0, t1, t2⟩ := CRank_torsion hp q hq0 hne'
      have b1 : ‖z k α‖ ≤ A * V i α := by
        rw [hAdef, ← hSc]
        exact CRank_prod_le _ (fun s => √(CRank_N (X i) (CRank_pt p ν q α s)))
          (fun _ => Real.sqrt_nonneg _) (by positivity) s0
          (CRank_angle M hM0 _ _ (hNpos _ _) (fun β => X i β (CRank_pt p ν q α s0)) hc1
            ((hA' k i).2 _ _ t1 t2))
          fun s => CRank_gen M hM0 _ _ (hNpos _ _) (fun β => X i β (CRank_pt p ν q α s))
      have b2 : ‖z k α‖ ≤ A * V i (αs i) :=
        b1.trans (mul_le_mul_of_nonneg_left (hαmax i α hα) hA0)
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (hen k)).trans
        (pow_le_pow_left₀ (norm_nonneg _) b2 _)
    have hsum := Finset.sum_le_card_nsmul _ _ _ jumpPattern_of_ne
    have hcd : ((((Finset.univ : Finset (Fin r)) ×ˢ F).erase (i, αs i)).card : ℝ)
        ≤ Real.exp (2 * ((g + g : ℕ) : ℝ) ^ 2 * ν * L) := by
      have c1 : (((Finset.univ : Finset (Fin r)) ×ˢ F).erase (i, αs i)).card ≤ Nc * Nc := by
        refine Finset.card_erase_le.trans ?_
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul hr (Finset.card_le_univ _)
      calc _ ≤ (Nc : ℝ) * Nc := by exact_mod_cast c1
        _ = _ := by rw [hcard, ← Real.exp_add]; congr 1; ring
    have hVp : 0 ≤ V i (αs i) ^ (ν ^ 2) := pow_nonneg (hV0 _) _
    have herr : ∑ w ∈ (Finset.univ ×ˢ F).erase (i, αs i), ‖(e w.1 : ℂ) * z w.1 w.2 ^ (ν ^ 2)‖
        ≤ 1 / 2 * ((M - K) ^ S₀ * V i (αs i)) ^ (ν ^ 2) := by
      refine hsum.trans ?_
      rw [nsmul_eq_mul, mul_pow A, mul_pow ((M - K) ^ S₀), ← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ i6) hVp
      exact mul_le_mul_of_nonneg_right hcd (pow_nonneg hA0 _)
    have hS1 : S₀ ≠ 0 := by positivity
    have h2 : 2 ≤ (M - K) ^ S₀ * V i (αs i) := by
      have v1 : √c' ^ S₀ ≤ V i (αs i) := by
        rw [← hSc, ← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
          fun s _ => Real.sqrt_le_sqrt (hNc _ _)
      calc (2 : ℝ) ≤ (M - K) * √c' := i2
        _ ≤ ((M - K) * √c') ^ S₀ := le_self_pow₀ (by linarith) hS1
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left v1 (pow_nonneg hMK _)
    have h3 : 2 ≤ ((M - K) ^ S₀ * V i (αs i)) ^ (ν ^ 2) :=
      h2.trans (le_self_pow₀ (by linarith) (by positivity))
    have h4 : ((M - K) ^ S₀ * V i (αs i)) ^ (ν ^ 2) ≤ ‖(e i : ℂ) * z i (αs i) ^ (ν ^ 2)‖ := by
      rw [norm_mul, norm_pow]
      exact (pow_le_pow_left₀ (by linarith) hmain _).trans
        (le_mul_of_one_le_left (by positivity) hei1)
    have fin : 1 ≤ ‖∑ k, ∑ α ∈ F, (e k : ℂ) * z k α ^ (ν ^ 2)‖ := by linarith
    refine fin.trans (le_of_eq (congrArg _ ?_))
    unfold Sys.fe Sys.fv
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ fun α _ => rfl
    ext α
    simp [hF]

end MumfordTateTateForms
