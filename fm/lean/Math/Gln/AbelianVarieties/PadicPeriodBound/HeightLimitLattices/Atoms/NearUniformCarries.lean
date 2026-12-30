import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Statement
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cells

open Filter Topology Matrix Fintype NumberField
open scoped NNReal BigOperators
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
namespace At
variable {Ω Γ Γ' Ω' : Type} [Fintype Ω] [Fintype Γ] [Fintype Γ'] [Fintype Ω'] {ε ε' : ℝ}

open Classical in
theorem sum_fib (f : Ω → Γ) (φ : Γ → ℝ) :
    ∑ a, φ a * (((Finset.univ.filter fun ω => f ω = a).card : ℝ) / card Ω - 1 / card Γ) = 𝔼 ω, φ (f ω) - 𝔼 a, φ a := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← Finset.sum_fiberwise (g := f), Finset.sum_div,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => φ a) fun ω h => by rw [(Finset.mem_filter.1 h).2], Finset.sum_const, nsmul_eq_mul]
  ring
theorem nu_iff {f : Ω → Γ} : IsNearUniform ε f ↔ ∀ φ : Γ → ℝ, (∀ a, |φ a| ≤ 1) → 𝔼 ω, φ (f ω) - 𝔼 a, φ a ≤ ε := by
  simp only [← sum_fib]
  refine ⟨fun h φ hφ => le_trans (Finset.sum_le_sum fun a _ => (le_abs_self _).trans ?_) h, fun h => ?_⟩
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hφ a)
  · classical
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => (sign_mul_self _).symm)) (h (fun a => SignType.sign _) fun a => ?_)
    exact (fun s : SignType => by cases s <;> simp : ∀ s : SignType, |(s : ℝ)| ≤ 1) _
theorem nu_comp {f : Ω → Γ} {g : Γ → Γ'} (h : IsNearUniform ε f) (h' : IsNearUniform ε' g) : IsNearUniform (ε + ε') fun ω => g (f ω) :=
  nu_iff.2 fun φ hφ => by linarith [nu_iff.1 h (fun a => φ (g a)) fun _ => hφ _, nu_iff.1 h' φ hφ]
theorem nu_mono {f : Ω → Γ} (h : IsNearUniform ε f) (l : ε ≤ ε') : IsNearUniform ε' f := le_trans h l
theorem nu_of {f g : Ω → Γ} (h : IsNearUniform ε f) (l : ε ≤ ε') (e : ∀ ω, f ω = g ω) : IsNearUniform ε' g := funext e ▸ nu_mono h l
omit [Fintype Γ] in
theorem nu_inst {a b : Fintype Γ} {f : Ω → Γ} (h : @IsNearUniform _ _ _ a ε f) : @IsNearUniform _ _ _ b ε f := Subsingleton.elim a b ▸ h
theorem nu_unif [Nonempty Ω] {f : Ω → Γ} (h : Unif f) : IsNearUniform 0 f := by
  refine le_of_eq (Finset.sum_eq_zero fun a _ => ?_)
  have : Nonempty Γ := ⟨a⟩
  have h1 : (card Ω : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero
  have h2 : (card Γ : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero
  rw [abs_eq_zero, sub_eq_zero, div_eq_div_iff h1 h2, one_mul, mul_comm]
  exact_mod_cast (h.card_eq a).symm
theorem nu_equiv (e : Ω ≃ Γ) : IsNearUniform 0 e := nu_iff.2 fun φ _ => by rw [Fintype.expect_equiv e _ φ fun _ => rfl, sub_self]
theorem nu_nonneg {f : Ω → Γ} (h : IsNearUniform ε f) : 0 ≤ ε := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) h
theorem nu_right {g : Γ → Γ'} (h : IsNearUniform ε g) : IsNearUniform ε fun p : Ω × Γ => (p.1, g p.2) := nu_iff.2 fun φ hφ => by
  rw [← Finset.univ_product_univ, ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product,
    ← Finset.expect_sub_distrib]
  rcases isEmpty_or_nonempty Ω with _ | _
  · simpa using nu_nonneg h
  · exact Finset.expect_le Finset.univ_nonempty fun a _ => nu_iff.1 h (fun b => φ (a, b)) fun _ => hφ _
theorem nu_left {g : Γ → Γ'} (h : IsNearUniform ε g) : IsNearUniform ε fun p : Γ × Ω => (g p.1, p.2) :=
  nu_of (nu_comp (nu_comp (nu_equiv (Equiv.prodComm Γ Ω)) (nu_right (Ω := Ω) h)) (nu_equiv (Equiv.prodComm Ω Γ')))
    (by simp) fun _ => rfl
theorem nu_prod {f : Ω → Γ} {g : Ω' → Γ'} (h : IsNearUniform ε f) (h' : IsNearUniform ε' g) : IsNearUniform (ε + ε') fun p : Ω × Ω' => (f p.1, g p.2) :=
  nu_of (nu_comp (nu_left (Ω := Ω') h) (nu_right (Ω := Γ) h')) le_rfl fun _ => rfl
theorem nu_pi {g : Γ → Γ'} (h : IsNearUniform ε g) : ∀ n : ℕ, IsNearUniform (n * ε) fun (x : Fin n → Γ) i => g (x i)
  | 0 => nu_of (nu_equiv (Equiv.ofUnique (Fin 0 → Γ) (Fin 0 → Γ'))) (by simp) fun _ => Subsingleton.elim _ _
  | n + 1 => by
    have := nu_comp (nu_comp (nu_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Γ).symm) (nu_prod h (nu_pi h n)))
      (nu_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Γ'))
    refine nu_of this (le_of_eq (by push_cast; ring)) fun x => funext fun i => ?_
    refine Fin.cases rfl (fun _ => rfl) i
omit [Fintype Γ] in
theorem unif_add [AddCommGroup Γ] {f : Ω → Γ} (h : ∀ c, ∃ σ : Ω ≃ Ω, ∀ ω, f (σ ω) = f ω + c) : Unif f := fun a b => by
  obtain ⟨σ, hσ⟩ := h (b - a)
  refine Finset.card_bijective σ σ.bijective fun w => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσ]
  exact ⟨fun e => by rw [e]; abel, fun e => by rw [eq_sub_of_add_eq e]; abel⟩
theorem nu_mod (β P : ℕ) [NeZero β] [NeZero P] : IsNearUniform (P / β) fun z : ZMod β => (z.val : ZMod P) := by
  classical
  have hβ : (0 : ℝ) < β := by exact_mod_cast NeZero.pos β
  have hP : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  refine le_trans (Finset.sum_le_sum (g := fun _ => 1 / (β : ℝ)) fun a _ => ?_) (by simp [div_eq_mul_inv])
  have e : (Finset.univ.filter fun z : ZMod β => (z.val : ZMod P) = a).card = β.count (· ≡ a.val [MOD P]) := by
    rw [Nat.count_eq_card_filter_range]
    refine Finset.card_bij (fun z _ => z.val) (fun z h => ?_) (fun _ _ _ _ h => ZMod.val_injective _ h) fun x h => ?_
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at h ⊢
      exact ⟨ZMod.val_lt z, by rw [← ZMod.natCast_eq_natCast_iff, h, ZMod.natCast_zmod_val]⟩
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at h ⊢
      have := ZMod.val_cast_of_lt h.1
      exact ⟨x, by rw [this, (ZMod.natCast_eq_natCast_iff _ _ _).2 h.2, ZMod.natCast_zmod_val], this⟩
  have h1 : ((β / P : ℕ) : ℝ) ≤ β / P := Nat.cast_div_le
  have h2 : (β : ℝ) / P ≤ (β / P : ℕ) + 1 := by
    rw [div_le_iff₀ hP]
    have := Nat.lt_div_mul_add (a := β) (NeZero.pos P)
    have : β ≤ (β / P + 1) * P := by rw [add_mul, one_mul]; omega
    exact_mod_cast this
  have h3 : (1 : ℝ) / P = β / P / β := by field_simp
  rw [ZMod.card, ZMod.card, h3, ← sub_div, abs_div, abs_of_pos hβ]
  refine div_le_div_of_nonneg_right ?_ hβ.le
  convert_to |((β.count (· ≡ a.val [MOD P]) : ℕ) : ℝ) - _| ≤ _ using 4
  · convert e
  rw [Nat.count_modEq_card _ (NeZero.pos P), abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

omit [Fintype Ω] [Fintype Γ] [Fintype Γ'] in
theorem det_par {f : Ω → Γ} {f' : Ω → Γ'} (h : Γ → ℤ → Γ') (e : ∀ ω, ∃ k ∈ Finset.Icc (-4 : ℤ) 4, f' ω = h (f ω) k) :
    Det 9 (Setoid.ker f) (Setoid.ker f') := by
  classical
  refine det_ker_iff.2 fun ω => ⟨(Finset.Icc (-4 : ℤ) 4).image (h (f ω)), Finset.card_image_le.trans (by simp), fun ω' r => ?_⟩
  obtain ⟨k, a, b⟩ := e ω'
  exact Finset.mem_image.2 ⟨k, a, by rw [b, show f ω = f ω' from r]⟩
theorem carry (β : ℕ) [NeZero β] {x : ℤ} (h : |x| ≤ 3 * β) : ∃ k ∈ Finset.Icc (-4 : ℤ) 4, ((x : ZMod β).val : ℤ) = x + β * k := by
  have hβ : (0 : ℤ) < β := by exact_mod_cast NeZero.pos β
  have h1 := Int.emod_nonneg x hβ.ne'
  have h2 := Int.emod_lt_of_pos x hβ
  have h3 := Int.emod_add_mul_ediv x β
  rw [abs_le] at h
  refine ⟨-(x / β), Finset.mem_Icc.2 ⟨?_, ?_⟩, by rw [ZMod.val_intCast]; linarith⟩ <;> nlinarith
omit [Fintype Ω] in
theorem det_top (f : Ω → Γ) : Det (card Γ) ⊤ (Setoid.ker f) :=
  det_ker_iff.2 fun _ => ⟨Finset.univ, le_rfl, fun _ _ => Finset.mem_univ _⟩
omit [Fintype Ω] [Fintype Ω'] in
theorem det_comap {m : ℕ} {Y Y' : Setoid Ω} (h : Det m Y Y') (f : Ω' → Ω) : Det m (Y.comap f) (Y'.comap f) := by
  rw [← Setoid.ker_mk_eq Y'] at h
  have : Det m (Y.comap f) (Setoid.ker fun ω => (Quotient.mk'' (f ω) : Quotient Y')) :=
    det_ker_iff.2 fun ω => let ⟨s, a, b⟩ := det_ker_iff.1 h (f ω); ⟨s, a, fun ω' e => b (f ω') e⟩
  exact this.mono_right fun _ _ e => Quotient.exact' (s₁ := Y') e

def OptionValueType (Γ Γ' : Type) {ι : Type} : Option ι → Type
  | none => Γ
  | some _ => Γ'
instance {ι : Type} : ∀ k : Option ι, Fintype (OptionValueType Γ Γ' k)
  | none => ‹Fintype Γ›
  | some _ => ‹Fintype Γ'›
def og {Γ Γ' ι : Type} (a : Γ) (b : ι → Γ') : ∀ k : Option ι, OptionValueType Γ Γ' k
  | none => a
  | some i => b i
theorem nearUniform_combine_of_pair {n : ℕ} {f : Ω → Γ} {g : Ω → Fin n → Γ'} (h : IsNearUniform ε fun ω => (f ω, g ω)) : IsNearUniform ε fun ω k => og (f ω) (g ω) k :=
  nu_of (nu_comp h (nu_equiv (⟨fun p k => og p.1 p.2 k, fun x => (x none, fun a => x (some a)), fun _ => rfl,
    fun x => funext fun k => by cases k <;> rfl⟩ : Γ × (Fin n → Γ') ≃ ∀ k : Option (Fin n), OptionValueType Γ Γ' k))) (add_zero _).le fun _ => rfl

section
variable {𝕀 : Type} {𝓕 : Filter 𝕀} {W : 𝕀 → Type} [∀ i, Fintype (W i)] {Lg : 𝕀 → ℝ}
  {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] {pt : (∀ i, Setoid (W i)) → Y}
theorem flat2 (h : PtSys 𝓕 Lg pt) {Γ₀ Γ₁ : 𝕀 → Type} [i₀ : ∀ i, Fintype (Γ₀ i)] [i₁ : ∀ i, Fintype (Γ₁ i)] (n : ℕ)
    (f₀ : ∀ i, W i → Γ₀ i) (f : ℕ → ∀ i, W i → Γ₁ i) {c₀ c₁ : ℝ}
    (hn : ∀ ε > 0, ∀ᶠ i in 𝓕, IsNearUniform ε fun ω => (f₀ i ω, fun a : Fin n => f a i ω))
    (h₀ : Tendsto (fun i => Real.log (card (Γ₀ i)) / Lg i) 𝓕 (𝓝 c₀))
    (h₁ : Tendsto (fun i => Real.log (card (Γ₁ i)) / Lg i) 𝓕 (𝓝 c₁)) :
    dist (boxSum (fun a => pt fun i => Setoid.ker fun ω => (f₀ i ω, f a i ω)) n)
      ((n : ℝ≥0) • pt fun i => Setoid.ker (f₀ i)) ^ 2 = n * c₁ ∧
    nrm (boxSum (fun a => pt fun i => Setoid.ker fun ω => (f₀ i ω, f a i ω)) n) ^ 2 = n ^ 2 * c₀ + c₁ * n ∧
    ∀ a < n, (pt fun i => Setoid.ker fun ω => (f₀ i ω, f a i ω)) =
        (pt fun i => Setoid.ker (f₀ i)) ⊞₂ pt fun i => Setoid.ker (f a i) := by
  classical
  have hc : ∀ k : Option (Fin n), Tendsto (fun i => Real.log (card (OptionValueType (Γ₀ i) (Γ₁ i) k)) / Lg i) 𝓕 (𝓝 (k.elim c₀ fun _ => c₁)) := by
    intro k
    cases k
    exacts [h₀, h₁]
  obtain ⟨Ψ, add, smul, ds, ind⟩ := h.flat (Γ := fun k i => OptionValueType (Γ₀ i) (Γ₁ i) k) (fun k i ω => og (f₀ i ω) (fun a : Fin n => f a i ω) k)
    (fun k => k.elim c₀ fun _ => c₁) (fun ε hε => (hn ε hε).mono fun i e => nu_inst (nearUniform_combine_of_pair e)) hc
  have s₀ : Ψ (Pi.single none 1) = pt fun i => Setoid.ker (f₀ i) := by
    rw [show Pi.single none 1 = ({none} : Set (Option (Fin n))).indicator (1 : Option (Fin n) → ℝ≥0) from by
      funext k; simp [Pi.single_apply, Set.indicator_apply], ind]
    exact congrArg pt (funext fun i => Setoid.ext fun x y => ⟨fun e => congrFun e ⟨none, rfl⟩,
      fun e => funext fun ⟨k, hk⟩ => by cases hk; exact e⟩)
  have s₁ : ∀ a : Fin n, Ψ (Pi.single (some a) 1) = pt fun i => Setoid.ker (f a i) := fun a => by
    rw [show Pi.single (some a) 1 = ({some a} : Set (Option (Fin n))).indicator (1 : Option (Fin n) → ℝ≥0) from by
      funext k; simp [Pi.single_apply, Set.indicator_apply], ind]
    exact congrArg pt (funext fun i => Setoid.ext fun x y => ⟨fun e => congrFun e ⟨some a, rfl⟩,
      fun e => funext fun ⟨k, hk⟩ => by cases hk; exact e⟩)
  have s₂ : ∀ a : Fin n, Ψ (Pi.single none 1 + Pi.single (some a) 1) = pt fun i => Setoid.ker fun ω => (f₀ i ω, f a i ω) := fun a => by
    rw [show Pi.single none 1 + Pi.single (some a) 1 = ({none, some a} : Set (Option (Fin n))).indicator (1 : Option (Fin n) → ℝ≥0) from by
      funext k; cases k <;> simp [Pi.single_apply, Set.indicator_apply], ind]
    exact congrArg pt (funext fun i => Setoid.ext fun x y => ⟨fun e => Prod.ext (congrFun e ⟨none, .inl rfl⟩)
      (congrFun e ⟨some a, .inr rfl⟩), fun e => funext fun ⟨k, hk⟩ => by
        rcases hk with rfl | rfl
        exacts [congrArg Prod.fst e, congrArg Prod.snd e]⟩)
  have s₃ : ∀ m ≤ n, boxSum (fun a => pt fun i => Setoid.ker fun ω => (f₀ i ω, f a i ω)) m =
      Ψ fun k => k.elim m fun a => if a < m then 1 else 0 := fun m => by
    induction m with
    | zero =>
      intro _
      have := smul 0 0
      rw [HCone.zero_smul, zero_smul] at this
      rw [boxSum, ← this]
      congr 1; funext k; cases k <;> simp
    | succ m ih =>
      intro l
      rw [boxSum, ih (by omega), ← s₂ ⟨m, l⟩, ← add]
      congr 1; funext k
      rcases k with _ | a
      · simp
      · simp only [Pi.add_apply, Option.elim, Pi.single_apply, Option.some.injEq, reduceCtorEq, if_false, Fin.ext_iff]
        split_ifs <;> first | omega | simp
  refine ⟨?_, ?_, fun a l => by rw [← s₂ ⟨a, l⟩, add, s₀, s₁]⟩
  · rw [s₃ n le_rfl, ← s₀, ← smul, ds, Fintype.sum_option]
    simp
  · have := smul 0 0
    rw [HCone.zero_smul, zero_smul] at this
    rw [s₃ n le_rfl, nrm, ← this, ds, Fintype.sum_option]
    simp [mul_comm]
end

end At
end HeightLimitLattices
