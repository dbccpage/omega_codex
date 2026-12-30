import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.EigenprojectorAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.LatticeDistributions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.PrincipalUnits

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ultrametric_norm_eq_of_norm_sub_lt {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b : E}
    (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  apply le_antisymm
  · calc ‖a‖ = ‖(a - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ max ‖a - b‖ ‖b‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = ‖b‖ := max_eq_right h.le
  · by_contra hlt
    push Not at hlt
    have : ‖b‖ ≤ max ‖b - a‖ ‖a‖ := by
      calc ‖b‖ = ‖(b - a) + a‖ := by rw [sub_add_cancel]
        _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
    rw [norm_sub_rev] at this
    rcases le_max_iff.mp this with h1 | h1
    · linarith
    · linarith

theorem one_lt_natCast_prime : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem prime_zpow_neg_lt_one (n : ℕ) (hn : 1 ≤ n) : (p : ℝ) ^ (-(n : ℤ)) < 1 :=
  zpow_lt_one_of_neg₀ one_lt_natCast_prime (by omega)

theorem U2_norm {a : ℤ_[p]} (h : a ∈ U2 p) : ‖a‖ = 1 := by
  have h1 : ‖a - 1‖ < ‖(1 : ℤ_[p])‖ := by
    rw [norm_one]; exact lt_of_le_of_lt h (prime_zpow_neg_lt_one 2 (by norm_num))
  rw [ultrametric_norm_eq_of_norm_sub_lt h1, norm_one]

theorem pow_mem_principalUnits {a : ℤ_[p]} (h : a ∈ U2 p) (n : ℕ) : a ^ n ∈ U2 p := by
  induction n with
  | zero => simp only [U2, Set.mem_setOf_eq, pow_zero, sub_self, norm_zero]; positivity
  | succ n ih =>
    show ‖a ^ (n + 1) - 1‖ ≤ _
    have e : a ^ (n + 1) - 1 = a ^ n * (a - 1) + (a ^ n - 1) := by ring
    rw [e]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ih)
    rw [norm_mul]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)) h

theorem principalUnits_pow_injective (hU1 : U1_Cut p) {a b : ℤ_[p]} (ha : a ∈ U2 p) (hb : b ∈ U2 p) (q : ℕ)
    (hq : q ≠ 0) (h : a ^ q = b ^ q) : a = b := by
  have hb1 : ‖b‖ = 1 := U2_norm hb
  have hbi : b * b.inv = 1 := PadicInt.mul_inv hb1
  set w := a * b.inv
  have hw : w ∈ U2 p := by
    show ‖a * b.inv - 1‖ ≤ _
    have e : a * b.inv - 1 = ((a - 1) - (b - 1)) * b.inv := by
      rw [sub_sub_sub_cancel_right, sub_mul, hbi]
    rw [e, norm_mul]
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) ?_
    rw [sub_eq_add_neg]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ha ?_)
    rw [norm_neg]; exact hb
  have hwq : w ^ q = 1 := by
    show (a * b.inv) ^ q = 1
    rw [mul_pow, h, ← mul_pow, hbi, one_pow]
  have := hU1 w hw q
  rw [hwq, sub_self, norm_zero] at this
  have hq' : ‖(q : ℤ_[p])‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact_mod_cast hq
  have hw1 : ‖w - 1‖ = 0 := by
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · exact absurd h1 hq'
    · exact h1
  have hw2 : w = 1 := sub_eq_zero.mp (norm_eq_zero.mp hw1)
  calc a = a * (b.inv * b) := by rw [mul_comm b.inv, hbi, mul_one]
    _ = w * b := by ring
    _ = b := by rw [hw2, one_mul]

theorem eigenform_end_pow_apply {ι : Type} (Φ : Module.End ℤ_[p] (Lat p ι)) (l : Lat p ι →ₗ[ℤ_[p]] ℤ_[p])
    (c : ℤ_[p]) (h : ∀ x, l (Φ x) = c * l x) (n : ℕ) (x : Lat p ι) :
    l ((Φ ^ n) x) = c ^ n * l x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, h, pow_succ, mul_assoc]

theorem invariant_end_pow {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) (Φ : Module.End ℤ_[p] (Lat p ι))
    (h : Inv p μ Φ) (n : ℕ) : Inv p μ (fun x => (Φ ^ n) x) := by
  induction n with
  | zero => intro f g hg; congr 1; ext x; rw [hg x]; rfl
  | succ n ih =>
    intro f g hg
    let T : C(Lat p ι, Lat p ι) := ⟨fun x => (Φ ^ n) x, LinearMap.continuous_on_pi _⟩
    let h' := f.comap T
    have h1 : μ g = μ h' := h h' g (fun x => by
      rw [hg x]; show f ((Φ ^ (n + 1)) x) = f ((Φ ^ n) (Φ x)); rw [pow_succ, Module.End.mul_apply])
    rw [h1]
    exact ih f h' (fun x => rfl)

theorem dist_eq_zero_of_vanish_on_two_eigenspaces (h3 : VanishingOfOrderTwoGrowth p) (hLOC : LocalProperty p) (hUNI : AuxiliaryLinearStatement p) (hU1 : U1_Cut p)
    {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) (Φ : Module.End ℤ_[p] (Lat p ι))
    (S : Finset ℤ_[p]) (u u' : ℤ_[p]) (κ : ℕ) (s s' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p])
    (hSU : ∀ v ∈ S, v ∈ U2 p) (hΦ : aeval Φ (∏ v ∈ S, (X - C v)) = 0) (hu : u ∈ S)
    (hu' : u' ∈ S) (huu : u ≠ u') (hκ : 2 ≤ κ)
    (hs : ∀ x, s (Φ x) = u * s x) (hs' : ∀ x, s' (Φ x) = u' * s' x)
    (hss : ∀ x, ‖s x - s' x‖ ≤ (p : ℝ) ^ (-(κ : ℤ)))
    (hO : HasOrderTwoGrowth p μ) (hF : FT p μ 1) (hR : Rat p μ) (hI : Inv p μ Φ) (hSc : Sc p μ)
    (F : LocallyConstant (Lat p ι) ℂ_[p])
    (hF0 : ∀ x, (s' x ∉ U2 p ∨ aeval Φ ((X - C u) * (X - C u')) x = 0) → F x = 0) :
    μ F = 0 := by
  obtain ⟨e, he⟩ := hUNI ι Φ S hSU hΦ
  set q := p ^ e with hqdef
  have hq0 : q ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  set Ψ := Φ ^ q
  have hΨ : ∀ x i, ‖Ψ x i - x i‖ < 1 := by
    intro x i
    have := he 0 x i
    rw [add_zero] at this
    exact lt_of_le_of_lt this (prime_zpow_neg_lt_one 1 le_rfl)
  have hSclop : IsClopen {x | F x ≠ 0} := by
    have := (F.isLocallyConstant.isClopen_fiber 0).compl
    simpa [Set.compl_ofPred] using this
  refine hLOC (Lat p ι) μ {x | F x ≠ 0} hSclop ?_ F (fun y hy => by simpa using hy)
  intro x hx
  have hx' : s' x ∈ U2 p ∧ aeval Φ ((X - C u) * (X - C u')) x ≠ 0 := by
    by_contra hc
    apply hx
    apply hF0
    by_cases h1 : s' x ∈ U2 p
    · right; by_contra h2; exact hc ⟨h1, h2⟩
    · left; exact h1
  obtain ⟨v, hv, hvu, hvu', hPv⟩ := exists_third_eigenprojector_ne_zero Φ S hΦ u u' hu hu' huu x hx'.2
  obtain ⟨i, hi⟩ : ∃ i, aeval Φ ((∏ w ∈ S, (X - C w)) /ₘ (X - C v)) x i ≠ 0 := by
    by_contra hc; push Not at hc; exact hPv (funext hc)
  set Pv := aeval Φ ((∏ w ∈ S, (X - C w)) /ₘ (X - C v))
  let l3 : Lat p ι →ₗ[ℤ_[p]] ℤ_[p] := (LinearMap.proj i).comp Pv
  have hl3 : ∀ y, l3 (Φ y) = v * l3 y := by
    intro y
    show Pv (Φ y) i = v * Pv y i
    have hc := commute_aeval_of_commute₄ Φ Φ rfl ((∏ w ∈ S, (X - C w)) /ₘ (X - C v))
    have : Pv (Φ y) = Φ (Pv y) := by
      rw [← Module.End.mul_apply, ← hc]; rfl
    rw [this, apply_aeval_prod_divByMonic_eq_smul Φ S hΦ v hv y]; rfl
  let lam : Fin 3 → Lat p ι →ₗ[ℤ_[p]] ℤ_[p] := ![s, s', l3]
  let uv : Fin 3 → ℤ_[p] := ![u ^ q, u' ^ q, v ^ q]
  have huU := hSU u hu
  have hu'U := hSU u' hu'
  have hvU := hSU v hv
  have heig : ∀ j x, lam j (Ψ x) = uv j * lam j x := by
    intro j y
    fin_cases j
    · exact eigenform_end_pow_apply Φ s u hs q y
    · exact eigenform_end_pow_apply Φ s' u' hs' q y
    · exact eigenform_end_pow_apply Φ l3 v hl3 q y
  have hU2 : ∀ j, uv j ∈ U2 p := by
    intro j
    fin_cases j
    · exact pow_mem_principalUnits huU q
    · exact pow_mem_principalUnits hu'U q
    · exact pow_mem_principalUnits hvU q
  have n1 : u ^ q ≠ u' ^ q := fun h => huu (principalUnits_pow_injective hU1 huU hu'U q hq0 h)
  have n2 : u ^ q ≠ v ^ q := fun h => hvu (principalUnits_pow_injective hU1 huU hvU q hq0 h).symm
  have n3 : u' ^ q ≠ v ^ q := fun h => hvu' (principalUnits_pow_injective hU1 hu'U hvU q hq0 h).symm
  have hinj : Function.Injective uv := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first | rfl | exact absurd hab n1 | exact absurd hab.symm n1 | exact absurd hab n2 | exact absurd hab.symm n2 | exact absurd hab n3 | exact absurd hab.symm n3
  have hIΨ : Inv p μ Ψ := invariant_end_pow μ Φ hI q
  have hs'x : ‖s' x‖ = 1 := U2_norm hx'.1
  have hsx : ‖s x‖ = 1 := by
    have : ‖s x - s' x‖ < ‖s' x‖ := by
      rw [hs'x]; exact lt_of_le_of_lt (hss x) (prime_zpow_neg_lt_one κ (by omega))
    rw [ultrametric_norm_eq_of_norm_sub_lt this, hs'x]
  have hlx : ∀ j, 0 < ‖lam j x‖ := by
    intro j
    fin_cases j
    · show 0 < ‖s x‖; rw [hsx]; norm_num
    · show 0 < ‖s' x‖; rw [hs'x]; norm_num
    · show 0 < ‖Pv x i‖; exact norm_pos_iff.mpr hi
  refine ⟨⋂ j, (lam j) ⁻¹' Metric.ball (lam j x) ‖lam j x‖, ?_, ?_, ?_⟩
  · apply isClopen_iInter_of_finite
    intro j
    exact IsClopen.preimage ⟨IsUltrametricDist.isClosed_ball _ _, Metric.isOpen_ball⟩
      (LinearMap.continuous_on_pi _)
  · simp only [Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, dist_self]
    exact hlx
  · intro f hf
    apply h3 ι μ 1 Ψ lam uv hΨ heig hU2 hinj hO hF hR hIΨ hSc f
    intro y ⟨j, hj⟩
    apply hf
    simp only [Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, not_forall]
    refine ⟨j, ?_⟩
    rw [hj, dist_comm, dist_zero_right]; exact lt_irrefl _

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
