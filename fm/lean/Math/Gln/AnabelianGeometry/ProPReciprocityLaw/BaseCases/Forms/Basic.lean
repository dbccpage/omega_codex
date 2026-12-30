import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.Series

set_option autoImplicit false

open scoped MatrixGroups ModularForm Manifold Topology
open UpperHalfPlane hiding I
open Function.Periodic (qParam)

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds

open Forms

variable {R R' : Subring ℂ} {k k' : ℤ} {f g : ℍ → ℂ} {c : ℂ}

theorem hasFourierSeriesOver_iff : HasFourierSeriesOver R f ↔
    ∃ (M : ℕ) (p : PowerSeries ℂ), M ≠ 0 ∧ (M : ℂ)⁻¹ ∈ R ∧ p ∈ seriesOver R ∧ HasQSeries M p f :=
  ⟨fun ⟨M, a, h0, hM, ha, h⟩ => ⟨M, .mk a, h0, hM, fun n => by simpa using ha n,
    fun τ => by simpa using h τ⟩, fun ⟨M, p, h⟩ => ⟨M, fun n => p.coeff n, h⟩⟩

theorem Forms.HasQSeries.hasFourierSeriesOver {p : PowerSeries ℂ} (hf : HasQSeries 1 p f)
    (hp : p ∈ seriesOver R) : HasFourierSeriesOver R f :=
  hasFourierSeriesOver_iff.mpr ⟨1, p, one_ne_zero, by simp, hp, hf⟩

namespace HasFourierSeriesOver

theorem mono (hf : HasFourierSeriesOver R f) (h : R ≤ R') : HasFourierSeriesOver R' f :=
  let ⟨M, a, h0, hM, ha, hs⟩ := hf
  ⟨M, a, h0, h hM, fun n => h (ha n), hs⟩

theorem const (hc : c ∈ R) : HasFourierSeriesOver R fun _ => c :=
  (hasQSeries_const 1 c).hasFourierSeriesOver (C_mem_seriesOver hc)

theorem zero : HasFourierSeriesOver R 0 := const R.zero_mem

theorem one : HasFourierSeriesOver R 1 := const R.one_mem

private theorem add_and_mul (hf : HasFourierSeriesOver R f) (hg : HasFourierSeriesOver R g) :
    HasFourierSeriesOver R (f + g) ∧ HasFourierSeriesOver R (f * g) := by
  simp only [hasFourierSeriesOver_iff] at *
  obtain ⟨M, p, hM0, hM, hp, hf⟩ := hf
  obtain ⟨N, p', hN0, hN, hp', hg⟩ := hg
  have hg := mul_comm N M ▸ hg.expand hM0
  have hMN : ((M * N : ℕ) : ℂ)⁻¹ ∈ R := by simpa using mul_mem hN hM
  rw [← expand_mem_seriesOver hN0] at hp
  rw [← expand_mem_seriesOver hM0] at hp'
  exact ⟨⟨_, _, mul_ne_zero hM0 hN0, hMN, add_mem hp hp', (hf.expand hN0).add hg⟩,
    ⟨_, _, mul_ne_zero hM0 hN0, hMN, mul_mem hp hp', (hf.expand hN0).mul hg⟩⟩

theorem add (hf : HasFourierSeriesOver R f) (hg : HasFourierSeriesOver R g) :
    HasFourierSeriesOver R (f + g) := (hf.add_and_mul hg).1

theorem mul (hf : HasFourierSeriesOver R f) (hg : HasFourierSeriesOver R g) :
    HasFourierSeriesOver R (f * g) := (hf.add_and_mul hg).2

theorem smul (hf : HasFourierSeriesOver R f) (hc : c ∈ R) : HasFourierSeriesOver R (c • f) :=
  (const hc).mul hf

theorem neg (hf : HasFourierSeriesOver R f) : HasFourierSeriesOver R (-f) := by
  simpa using hf.smul (neg_mem R.one_mem)

theorem sub (hf : HasFourierSeriesOver R f) (hg : HasFourierSeriesOver R g) :
    HasFourierSeriesOver R (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

theorem pow (hf : HasFourierSeriesOver R f) (n : ℕ) : HasFourierSeriesOver R (f ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ} (hf : ∀ i ∈ s, HasFourierSeriesOver R (f i)) :
    HasFourierSeriesOver R (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hf

theorem prod {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ} (hf : ∀ i ∈ s, HasFourierSeriesOver R (f i)) :
    HasFourierSeriesOver R (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one hf

theorem mdifferentiable (hf : HasFourierSeriesOver R f) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
  let ⟨_, _, _, _, _, h⟩ := hasFourierSeriesOver_iff.mp hf
  h.mdifferentiable

theorem isBoundedAtImInfty (hf : HasFourierSeriesOver R f) : IsBoundedAtImInfty f :=
  let ⟨_, _, hM, _, _, h⟩ := hasFourierSeriesOver_iff.mp hf
  (h.tendsto hM).isBigO_one ℝ

theorem mem_seriesOver (hf : HasFourierSeriesOver R f) {M : ℕ} {p : PowerSeries ℂ}
    (hp : HasQSeries M p f) (hM : M ≠ 0) : p ∈ seriesOver R := by
  obtain ⟨N, p', hN, -, hp', hf⟩ := hasFourierSeriesOver_iff.mp hf
  rwa [← expand_mem_seriesOver hN,
    (hp.expand hN).unique (mul_comm N M ▸ hf.expand hM) (mul_ne_zero hM hN), expand_mem_seriesOver]

theorem isFormOver (hf : HasFourierSeriesOver R f) (h : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    IsFormOver R k f :=
  ⟨by simp only [h]; exact Set.finite_range_const, fun γ => by rwa [h]⟩

end HasFourierSeriesOver

namespace IsFormOver

theorem mono (hf : IsFormOver R k f) (h : R ≤ R') : IsFormOver R' k f :=
  ⟨hf.finite, fun γ => (hf.fourier γ).mono h⟩

theorem hasFourierSeriesOver (hf : IsFormOver R k f) : HasFourierSeriesOver R f := by
  simpa only [SlashAction.slash_one] using hf.fourier 1

theorem mdifferentiable (hf : IsFormOver R k f) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
  hf.hasFourierSeriesOver.mdifferentiable

theorem zero : IsFormOver R k 0 :=
  HasFourierSeriesOver.zero.isFormOver fun _ => SlashAction.zero_slash _ _

theorem const (hc : c ∈ R) : IsFormOver R 0 fun _ => c :=
  (HasFourierSeriesOver.const hc).isFormOver fun γ => ModularForm.is_invariant_const γ c

theorem one : IsFormOver R 0 1 := const R.one_mem

theorem slash (hf : IsFormOver R k f) (γ : SL(2, ℤ)) : IsFormOver R k (f ∣[k] γ) := by
  constructor <;> simp only [← SlashAction.slash_mul]
  exacts [hf.finite.subset (Set.range_subset_iff.mpr fun _ => ⟨_, rfl⟩), fun _ => hf.fourier _]

theorem add (hf : IsFormOver R k f) (hg : IsFormOver R k g) : IsFormOver R k (f + g) := by
  constructor <;> simp only [SlashAction.add_slash]
  · exact (hf.finite.add hg.finite).subset
      (Set.range_subset_iff.mpr fun γ => Set.add_mem_add ⟨γ, rfl⟩ ⟨γ, rfl⟩)
  · exact fun γ => (hf.fourier γ).add (hg.fourier γ)

theorem mul (hf : IsFormOver R k f) (hg : IsFormOver R k' g) : IsFormOver R (k + k') (f * g) := by
  constructor <;> simp only [ModularForm.mul_slash_SL2]
  · exact (hf.finite.mul hg.finite).subset
      (Set.range_subset_iff.mpr fun γ => Set.mul_mem_mul ⟨γ, rfl⟩ ⟨γ, rfl⟩)
  · exact fun γ => (hf.fourier γ).mul (hg.fourier γ)

theorem smul (hf : IsFormOver R k f) (hc : c ∈ R) : IsFormOver R k (c • f) :=
  zero_add k ▸ (const hc).mul hf

theorem neg (hf : IsFormOver R k f) : IsFormOver R k (-f) := by
  simpa using hf.smul (neg_mem R.one_mem)

theorem sub (hf : IsFormOver R k f) (hg : IsFormOver R k g) : IsFormOver R k (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem pow (hf : IsFormOver R k f) (n : ℕ) : IsFormOver R (k * n) (f ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [pow_succ, mul_add] using ih.mul hf

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ} (hf : ∀ i ∈ s, IsFormOver R k (f i)) :
    IsFormOver R k (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hf

theorem prod {ι : Type*} {s : Finset ι} {k : ι → ℤ} {f : ι → ℍ → ℂ}
    (hf : ∀ i ∈ s, IsFormOver R (k i) (f i)) : IsFormOver R (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using one
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at hf
    rw [Finset.sum_cons, Finset.prod_cons]
    exact hf.1.mul (ih hf.2)

end IsFormOver

theorem IsCoefficientRing.exp_mem (hR : IsCoefficientRing R) (r : ℚ) :
    Complex.exp (2 * Real.pi * Complex.I * r) ∈ R := by
  refine hR.closed _ (IsIntegral.of_pow r.pos ?_)
  have h : (r.den : ℂ) * r = r.num := by exact_mod_cast r.den_mul_eq_num
  rw [← Complex.exp_nat_mul, mul_left_comm, h, mul_comm, Complex.exp_int_mul_two_pi_mul_I]
  exact isIntegral_one

section Place

variable {q : ℕ} [Fact q.Prime] (j : ℂ →+* ℂ_[q])

theorem Forms.norm_map_ratCast (r : ℚ) : ‖j r‖ = ‖(r : ℚ_[q])‖ := by
  rw [map_ratCast, ← map_ratCast (algebraMap ℚ_[q] ℂ_[q]), norm_algebraMap']

theorem Forms.norm_map_natCast {n : ℕ} (hn : ¬q ∣ n) : ‖j n‖ = 1 := by
  rw [← Rat.cast_natCast, norm_map_ratCast, Rat.cast_natCast, Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hn

theorem inv_natCast_mem_integersAt {n : ℕ} (hn : ¬q ∣ n) : (n : ℂ)⁻¹ ∈ integersAt j := by
  change ‖j _‖ ≤ 1
  rw [map_inv₀, norm_inv, norm_map_natCast j hn, inv_one]

theorem isCoefficientRing_integersAt (hq : 5 ≤ q) : IsCoefficientRing (integersAt j) where
  closed x hx :=
    (Valuation.integer.integers ((NormedField.valuation (K := ℂ_[q])).comap j)).mem_of_integral hx
  six := inv_natCast_mem_integersAt j (n := 6) fun h => by
    rcases (Nat.Prime.dvd_mul (m := 2) (n := 3) Fact.out).mp h with h | h <;>
      have := Nat.le_of_dvd (by norm_num) h <;> omega

end Place

end MainClauses.AnabelianReciprocity.ProP.Seeds
