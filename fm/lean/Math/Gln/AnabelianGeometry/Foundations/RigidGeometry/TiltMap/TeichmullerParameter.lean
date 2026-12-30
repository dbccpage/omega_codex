import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.ReadingsOfSystems
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.ParameterDenominator
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.TailBound
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section U0C1
variable {S S' : Type} [NormedField S] [NormedField S'] [IsUltrametricDist S] [IsUltrametricDist S']
  [CompleteSpace S] [CompleteSpace S'] {s : S → S'} {ρ ρ₂ : ℝ}

theorem norm_tsum_sub_map_tsum_le (hs : IsApproximateHom s ρ) (hsn : ∀ z, ‖s z‖ = ‖z‖) (hρ0 : 0 < ρ) (hρ₂ : ρ ≤ ρ₂) (hρ₂1 : ρ₂ < 1)
    (c : ℕ → S) (g : ℕ → S') (hc : ∀ n, ‖c n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (hcg : ∀ n, ‖g n - s (c n)‖ ≤ ρ₂)
    {z : S} (hz : ‖z‖ < 1) : ‖(∑' n, g n * s z ^ n) - s (∑' n, c n * z ^ n)‖ ≤ ρ₂ := by
  have hρ1 : ρ ≤ 1 := hρ₂.trans hρ₂1.le
  have hsz : ‖s z‖ < 1 := by rw [hsn]; exact hz
  obtain ⟨hsum1, -, hb1⟩ := summable_norm_tsum_le_of_coeff_le_one c hc hz
  obtain ⟨hsum2, -, hb2⟩ := summable_norm_tsum_le_of_coeff_le_one g hg hsz
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, ‖z‖ ^ N0 ≤ ρ := by
    obtain ⟨N0, h⟩ := exists_pow_lt_of_lt_one hρ0 hz
    exact ⟨N0, h.le⟩
  have hpow : ∀ n, N0 ≤ n → ‖z‖ ^ n ≤ ρ := fun n hn =>
    (pow_le_pow_of_le_one (norm_nonneg _) hz.le hn).trans hN0
  set F := Finset.range N0
  have t1 : ‖(∑' n, c n * z ^ n) - ∑ n ∈ F, c n * z ^ n‖ ≤ ρ :=
    norm_sub_sum_le_of_hasSum F hρ0.le hsum1.hasSum fun n hn => by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hc n)).trans
        (hpow n (by simpa [F] using hn))
  have t2 : ‖(∑' n, g n * s z ^ n) - ∑ n ∈ F, g n * s z ^ n‖ ≤ ρ :=
    norm_sub_sum_le_of_hasSum F hρ0.le hsum2.hasSum fun n hn => by
      rw [norm_mul, norm_pow, hsn]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hg n)).trans
        (hpow n (by simpa [F] using hn))
  have hterm : ∀ n, ‖c n * z ^ n‖ ≤ 1 := fun n => by
    rw [norm_mul, norm_pow]; exact mul_le_one₀ (hc n) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hz.le)
  have hFs : ‖∑ n ∈ F, c n * z ^ n‖ ≤ 1 := ultrametric_norm_sum_le₂ F _ zero_le_one fun n _ => hterm n
  have e1 : ‖s (∑' n, c n * z ^ n) - s (∑ n ∈ F, c n * z ^ n)‖ ≤ ρ := by
    have := approximateHom_norm_add_sub_le_max hs hFs (t1.trans hρ1)
    rw [show ∑ n ∈ F, c n * z ^ n + ((∑' n, c n * z ^ n) - ∑ n ∈ F, c n * z ^ n) = ∑' n, c n * z ^ n by ring] at this
    exact this.trans (max_le t1 le_rfl)
  have e2 : ‖s (∑ n ∈ F, c n * z ^ n) - ∑ n ∈ F, s (c n * z ^ n)‖ ≤ ρ :=
    approximateHom_norm_sum_sub_le hs hρ0.le F _ fun n _ => hterm n
  have e3 : ‖(∑ n ∈ F, g n * s z ^ n) - ∑ n ∈ F, s (c n * z ^ n)‖ ≤ ρ₂ := by
    rw [← Finset.sum_sub_distrib]
    refine ultrametric_norm_sum_le₂ F _ (hρ0.le.trans hρ₂) fun n _ => ?_
    have hzp := approximateHom_near_pow hs hρ₂ hρ1 hz.le hsz.le (by rw [sub_self, norm_zero]; exact hρ0.le.trans hρ₂) n
    exact approximateHom_near_mul hs hρ₂ hρ1 (hc n) ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hz.le)) (hg n) (hcg n) hzp
  have : (∑' n, g n * s z ^ n) - s (∑' n, c n * z ^ n) =
      ((∑' n, g n * s z ^ n) - ∑ n ∈ F, g n * s z ^ n) + ((∑ n ∈ F, g n * s z ^ n) - ∑ n ∈ F, s (c n * z ^ n)) -
        (s (∑ n ∈ F, c n * z ^ n) - ∑ n ∈ F, s (c n * z ^ n)) - (s (∑' n, c n * z ^ n) - s (∑ n ∈ F, c n * z ^ n)) := by ring
  rw [this]
  refine (ultrametric_norm_sub_le_max₄ _ _).trans (max_le ((ultrametric_norm_sub_le_max₄ _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (t2.trans hρ₂) e3)) (e2.trans hρ₂))) (e1.trans hρ₂))
end U0C1

section U0C2
theorem isApproximateHom_mono {S S' : Type} [NormedCommRing S] [NormedCommRing S'] {s : S → S'} {ρ ρ' : ℝ} (h : IsApproximateHom s ρ)
    (hρ : ρ ≤ ρ') : IsApproximateHom s ρ' :=
  ⟨h.1.trans hρ, fun x y hx hy => ⟨(h.2 x y hx hy).1.trans (max_le_max le_rfl hρ), (h.2 x y hx hy).2.1.trans hρ,
    (h.2 x y hx hy).2.2.trans hρ⟩⟩

theorem coverComparison_mono {r : ℕ} {O S K S' K' : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K]
    [NormedCommRing S'] [NormedCommRing K'] {D : PolarGapData r O} {C : PolarGapLaurentChart D S K} {C' : PolarGapLaurentChart D S' K'} {s : S → S'} {ρ ρ' : ℝ}
    (h : IsCompatibleApproximateHom C C' s ρ) (hρ : ρ ≤ ρ') (hρ' : ρ' < 1) : IsCompatibleApproximateHom C C' s ρ' :=
  ⟨lt_of_lt_of_le h.1 hρ, hρ', isApproximateHom_mono h.2.2.1 hρ, fun c hc => (h.2.2.2 c hc).trans hρ⟩

variable {l : ℕ} [Fact l.Prime]
theorem mem_and_norm_le_one_of_mem_integerSubring (k : FinitePadicSubfield l) {c : ℂ_[l]} (hc : c ∈ IntegerSubring₃ k) : c ∈ k.1 ∧ ‖c‖ ≤ 1 := by
  induction hc using Subring.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, by simp⟩
  | one => exact ⟨one_mem _, by simp⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.2 hy.2)⟩
  | neg x _ hx => exact ⟨neg_mem hx.1, by rw [norm_neg]; exact hx.2⟩
  | mul x y _ _ hx hy => exact ⟨mul_mem hx.1 hy.1, by rw [norm_mul]; exact mul_le_one₀ hx.2 (norm_nonneg _) hy.2⟩
end U0C2

section U0C3
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} {a : κ} {ε : ℤˣ} {E : El P b a ε} {B : Type} [NormedField B] [Algebra κ B] {Y : TiltedEllipticCover E B}

theorem norm_sub_flat_teichmuller_parameter_le (Y : TiltedEllipticCover E B) : ‖algebraMap κ B a - Y.fl E.la.1‖ ≤ ρ := by
  have hT := Y.tt.1
  obtain ⟨hl2, -, hlal, -, ⟨c₀, hc₀j, hc₀r⟩, -, -⟩ := E.ok
  have hl := (Fact.out : l.Prime)
  have hl3 : 3 ≤ l := by
    rcases hl.eq_two_or_odd' with h | h
    · exact absurd h hl2
    · have := hl.two_le; obtain ⟨m, hm⟩ := h; omega
  have hpow : c₀ ^ (l ^ 2 - 2 + 2) = c₀ := by
    have h4 : 4 ≤ l ^ 2 := by nlinarith
    have e : l ^ 2 - 2 + 2 = l ^ 2 := by omega
    rw [e]
    apply Subtype.ext
    apply b.j.injective
    simp only [SubmonoidClass.coe_pow, map_pow]
    rw [hc₀j]
    have := congrArg Subtype.val hlal
    simpa using this
  have hnd : ¬ l ∣ l ^ 2 - 2 + 1 := by
    intro h
    have h4 : 4 ≤ l ^ 2 := by nlinarith
    have e : l ^ 2 - 2 + 1 = l ^ 2 - 1 := by omega
    rw [e] at h
    have h2 : l ∣ l ^ 2 := dvd_pow_self l two_ne_zero
    have : l ∣ 1 := by
      have := (Nat.dvd_sub h2 h)
      rwa [Nat.sub_sub_self (by nlinarith)] at this
    exact hl.one_lt.ne' (Nat.dvd_one.1 this)
  have hsh : Y.sh (algebraMap κ B (b.r c₀)) = b.j c₀ := (hT.ul.2.2.2.2 c₀).2 _ hpow hnd
  have hx1 : ‖algebraMap κ B (b.r c₀)‖ ≤ 1 := by
    rw [← (hT.iv.1 _).1, hsh]; exact (b.ok.2.2.1 _).1 c₀.2
  have := (hT.iv.1 (algebraMap κ B (b.r c₀))).2 hx1
  rw [hsh, hc₀j, hc₀r, norm_sub_rev] at this
  exact this

theorem coverComparison_flat_model (U : TiltedModelCover X Y) {ρ₂ : ℝ}
    (hc : ∀ c ∈ k.1, ‖c‖ ≤ 1 → ‖Y.fl c - U.rd c‖ ≤ ρ₂ ∧ ‖Y.sh (U.rd c) - c‖ ≤ ρ₂) (hρ : ρ ≤ ρ₂) (hρ₂1 : ρ₂ < 1) :
    IsCompatibleApproximateHom S.C U.C Y.fl ρ₂ := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by have := (Fact.out : l.Prime).pos; positivity) P.ul.2.2.1
  refine ⟨lt_of_lt_of_le hρ0 hρ, hρ₂1, isApproximateHom_mono Y.tt.1.ul.2.2.2.1 hρ, fun c hc1 => ?_⟩
  rw [S.V.md.1, U.xt.2.2.1 c]
  exact (hc c.1 (mem_and_norm_le_one_of_mem_integerSubring k c.2).1 hc1).1

theorem coverComparison_flat_sharp_elliptic (U : TiltedModelCover X Y) {KB : Type} [NormedCommRing KB] (CB : PolarGapLaurentChart E.D B KB) (hCB : CB.ι = U.C.ι) {ρ₂ : ℝ}
    (hc : ∀ c ∈ k.1, ‖c‖ ≤ 1 → ‖Y.fl c - U.rd c‖ ≤ ρ₂ ∧ ‖Y.sh (U.rd c) - c‖ ≤ ρ₂) (hρ : ρ ≤ ρ₂) (hρ₂1 : ρ₂ < 1) :
    IsCompatibleApproximateHom E.C CB Y.fl ρ₂ ∧ IsCompatibleApproximateHom CB E.C Y.sh ρ₂ := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by have := (Fact.out : l.Prime).pos; positivity) P.ul.2.2.1
  refine ⟨⟨lt_of_lt_of_le hρ0 hρ, hρ₂1, isApproximateHom_mono Y.tt.1.ul.2.2.2.1 hρ, fun c hc1 => ?_⟩,
    ⟨lt_of_lt_of_le hρ0 hρ, hρ₂1, isApproximateHom_mono Y.tt.1.ul.2.2.1 hρ, fun c hc1 => ?_⟩⟩
  · rw [E.V.md.1, hCB, U.xt.2.2.1 c]
    exact (hc c.1 (mem_and_norm_le_one_of_mem_integerSubring k c.2).1 hc1).1
  · rw [E.V.md.1, hCB, U.xt.2.2.1 c]
    exact (hc c.1 (mem_and_norm_le_one_of_mem_integerSubring k c.2).1 hc1).2
end U0C3
end PadicSections.G.LocalCurveModels
