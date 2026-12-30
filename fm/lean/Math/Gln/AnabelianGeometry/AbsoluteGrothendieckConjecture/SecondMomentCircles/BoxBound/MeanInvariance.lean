import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.BoxBound.BoxRelation

namespace AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical

variable {p : ℕ} [Fact p.Prime]

theorem lb_U2_iff (u : ℤ_[p]) : u ∈ U2 p ↔ ‖u - 1‖ ≤ InvPrimePow₂ p 2 := by
  show ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) ↔ ‖u - 1‖ ≤ (p : ℝ) ^ (-((2 : ℕ) : ℤ))
  norm_num

theorem invPrimePow_lt_one {n : ℕ} (hn : 1 ≤ n) : InvPrimePow₂ p n < 1 := by
  refine (invPrimePow_le_of_le hn).trans_lt ?_
  show (p : ℝ) ^ (-((1 : ℕ) : ℤ)) < 1
  rw [Nat.cast_one, zpow_neg_one]
  exact inv_lt_one_of_one_lt₀ lb_one_lt

theorem lb_norm_one_of {u : ℤ_[p]} (h : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  refine le_antisymm (PadicInt.norm_le_one u) ?_
  by_contra hlt
  push Not at hlt
  have e : (1 : ℤ_[p]) = u + (-(u - 1)) := by ring
  have : ‖(1 : ℤ_[p])‖ < 1 := by
    rw [e]
    refine (PadicInt.nonarchimedean _ _).trans_lt (max_lt hlt ?_)
    rwa [norm_neg]
  simp at this

theorem lb_unit_U2 {u : ℤ_[p]} (h : u ∈ U2 p) : ‖u‖ = 1 :=
  lb_norm_one_of (((lb_U2_iff u).1 h).trans_lt (invPrimePow_lt_one (by norm_num)))

theorem lb_ultra2 {A B : ℤ_[p]} {r : ℝ} (hB : ‖B‖ ≤ r) : ‖A + B‖ ≤ r ↔ ‖A‖ ≤ r := by
  constructor
  · intro h
    have e : A = (A + B) + (-B) := by ring
    rw [e]; exact (PadicInt.nonarchimedean _ _).trans (max_le h (by rwa [norm_neg]))
  · intro h; exact (PadicInt.nonarchimedean _ _).trans (max_le h hB)

theorem lb_pow_sub_one {ρ : ℤ_[p]} (t : ℕ) : ‖ρ ^ t - 1‖ ≤ ‖ρ - 1‖ := by
  obtain ⟨w, hw⟩ := sub_dvd_pow_sub_pow ρ 1 t
  rw [one_pow] at hw
  rw [hw, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one w)

theorem lb_lin_lev {ι : Type} [Fintype ι] (M : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (n : ℕ) (x y : Lat p ι)
    (h : ∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p n) : ‖M x - M y‖ ≤ InvPrimePow₂ p n := by
  have hw : ∀ i, ∃ w : ℤ_[p], w * (p : ℤ_[p]) ^ n = x i - y i := fun i =>
    Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (h i))
  choose w hw using hw
  have e : x - y = ((p : ℤ_[p]) ^ n) • w := by
    funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [← hw i, mul_comm]
  rw [← map_sub, e, map_smul, smul_eq_mul, PadicInt.norm_le_pow_iff_mem_span_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

def scaledFormCharacter (e : ℚ_[p] → ℂ_[p]) {ι : Type} (M : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (b n : ℕ) (x : Lat p ι) :
    ℂ_[p] :=
  e ((b : ℚ_[p]) * (((M x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n))

theorem scaledFormCharacter_lev {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) {ι : Type} [Fintype ι]
    (M : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (b n : ℕ) : Lev p (scaledFormCharacter e M b n) n := by
  intro x y h
  unfold scaledFormCharacter
  have e1 : (b : ℚ_[p]) * (((M x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n) =
      (b : ℚ_[p]) * (((M y : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n) +
        (b : ℚ_[p]) * (((M x - M y : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n) := by
    push_cast; ring
  rw [e1]
  refine lb_e_add_int he _ _ ?_
  rw [norm_mul]
  exact mul_le_one₀ (padic_norm_natCast_le_one₂ b) (norm_nonneg _) (lb_norm_div_le _ n (lb_lin_lev M n x y h))

def lb_chr {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) {ι : Type} [Fintype ι]
    (M : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (b n : ℕ) : LocallyConstant (Lat p ι) ℂ_[p] :=
  ⟨_, lb_lc_of_lev _ _ (scaledFormCharacter_lev he M b n)⟩

theorem lb_chr_apply {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) {ι : Type} [Fintype ι]
    (M : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (b n : ℕ) (x : Lat p ι) :
    lb_chr he M b n x = e ((b : ℚ_[p]) * (((M x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n)) := rfl

theorem norm_dist_character_le {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) (hD1 : AddCharIntegerKernelFacts p) {ι : Type} [Fintype ι]
    (ν : Dist p (Lat p ι)) (B : ℝ) (hFT : FT p ν B) (M : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (b n : ℕ) :
    ‖ν (lb_chr he M b n)‖ ≤ B := by
  apply hFT
  · rw [lb_chr_apply, map_zero]; simpa using (hD1 e he).1
  · intro x y
    rw [lb_chr_apply, lb_chr_apply, lb_chr_apply, map_add, ← he.1]
    congr 1; push_cast; ring

theorem lb_inv_pow {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) (Φ : Module.End ℤ_[p] (Lat p ι))
    (hΦ : Inv p μ Φ) (t : ℕ) : Inv p μ ⇑(Φ ^ t) := by
  induction t with
  | zero => intro f g h; congr 1; ext x; simpa using h x
  | succ t ih =>
    intro f g h
    let T : C(Lat p ι, Lat p ι) := ⟨⇑(Φ ^ t), LinearMap.continuous_on_pi _⟩
    have h1 := hΦ (f.comap T) g (fun x => by
      rw [h x, LocallyConstant.coe_comap_apply]; rw [pow_succ, Module.End.mul_apply]; rfl)
    rw [h1]
    exact ih f (f.comap T) (fun x => rfl)

theorem lb_inv_h {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) (Φ : Module.End ℤ_[p] (Lat p ι))
    (hΦ : Inv p μ Φ) (hSc : Sc p μ) (β : ℤ_[p]) (hβ : β ∈ U2 p) (t : ℕ) :
    Inv p μ (fun x => β • (Φ ^ t) x) := by
  intro f g h
  let T : C(Lat p ι, Lat p ι) := ⟨fun x => β • x, continuous_const_smul β⟩
  rw [lb_inv_pow μ Φ hΦ t (f.comap T) g (fun x => by rw [h x]; rfl)]
  exact hSc β hβ f (f.comap T) (fun x => rfl)

theorem lb_res_inv {X : Type} [TopologicalSpace X] (μ : Dist p X) (g : LocallyConstant X ℂ_[p])
    (T : X → X) (hT : Inv p μ T) (hg : ∀ x, g (T x) = g x) (f f' : LocallyConstant X ℂ_[p])
    (hf : ∀ x, f' x = f (T x)) : res p μ g f' = res p μ g f := by
  rw [base_res_apply, base_res_apply]
  exact hT (g * f) (g * f') (fun x => by
    rw [LocallyConstant.mul_apply, LocallyConstant.mul_apply, hf x, hg x])

end
end AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
