import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.GammaData
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.export
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW

theorem a4_mono {B : Base} (W : TowerWithFamilies B) (A : ℕ) (C₁ C C' : ℝ) (hC : C ≤ C')
    (h : W.A4 ⟨A, C₁, C⟩) : W.A4 ⟨A, C₁, C'⟩ := by
  obtain ⟨hrank, hstar, hcount, hb41, hhol, hsumm, heq, hb42, hb43, hmaj, hl41a, hl41b, hbrum⟩ := h
  refine ⟨hrank, hstar, ?_, hb41, hhol, hsumm, heq, ?_, hb43, ?_, hl41a, hl41b, ?_⟩
  · obtain ⟨K, hK⟩ := hcount
    refine ⟨max K 0, fun Q hQ => ⟨(hK Q hQ).1, ?_⟩⟩
    have h1 := (hK Q hQ).2
    have hp : 0 ≤ Q ^ C := Real.rpow_nonneg (by linarith) _
    calc _ ≤ K * Q ^ C := h1
      _ ≤ max K 0 * Q ^ C := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
      _ ≤ max K 0 * Q ^ C' :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hC) (le_max_right _ _)
  · intro ε hε
    obtain ⟨K, hK⟩ := hb42 ε hε
    refine ⟨max K 0, fun π π' hπ hπ' z hz => ?_⟩
    have h1 := hK π π' hπ hπ' z hz
    have hx : 1 ≤ B.cond π * B.cond π' * (1 + ‖z‖) := by
      have c0 : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hrank π).2 (hrank π').2) c0
    have hm : 0 ≤ max (-z.re) 0 := le_max_right _ _
    have he : C * max (-z.re) 0 + ε ≤ C' * max (-z.re) 0 + ε := by
      have := mul_le_mul_of_nonneg_right hC hm
      linarith
    calc _ ≤ K * (B.cond π * B.cond π' * (1 + ‖z‖)) ^ (C * max (-z.re) 0 + ε) := h1
      _ ≤ max K 0 * (B.cond π * B.cond π' * (1 + ‖z‖)) ^ (C * max (-z.re) 0 + ε) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ max K 0 * (B.cond π * B.cond π' * (1 + ‖z‖)) ^ (C' * max (-z.re) 0 + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx he) (le_max_right _ _)
  · obtain ⟨b, r, G, K, hr, hb, hb0, hb1, hG, hGb, hrest⟩ := hmaj
    refine ⟨b, r, G, max K 0, hr.trans hC, hb, hb0, hb1, hG, fun z hz => ?_, hrest⟩
    have h1 := hGb z hz
    have hx : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    calc _ ≤ K * (1 + ‖z‖) ^ C := h1
      _ ≤ max K 0 * (1 + ‖z‖) ^ C :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ max K 0 * (1 + ‖z‖) ^ C' :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hC) (le_max_right _ _)
  · obtain ⟨K, hK0, hK⟩ := hbrum
    refine ⟨K, hK0, fun π π' hπ hπ' t => ?_⟩
    have h1 := hK π π' hπ hπ' t
    have hx : 1 ≤ B.cond π * B.cond π' * (1 + |t|) := by
      have c0 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hrank π).2 (hrank π').2) c0
    calc K * (B.cond π * B.cond π' * (1 + |t|)) ^ (-C') ≤ K * (B.cond π * B.cond π' * (1 + |t|)) ^ (-C) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hK0.le
      _ ≤ _ := h1

theorem two_le_q {k : Fld} [NumberField k] [IsCMField k] (w : RamanujanSelberg.Pl k) : (2 : ℝ) ≤ RamanujanSelberg.q w := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  show ((2 : ℕ) : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ)
  exact_mod_cast (show 2 ≤ Ideal.absNorm w.asIdeal by omega)

theorem T_two {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (i : Fam Tw) : (2 : ℝ) ≤ Tw.T i.1 := by
  obtain ⟨e, F, t, ht, -⟩ := i
  obtain ⟨f, hf⟩ := ht
  obtain ⟨-, -, -, hE, -⟩ := hf
  obtain ⟨w₀, hw₀⟩ := Tw.ne
  have he : 2 ≤ e := (hE w₀ hw₀).1
  have hq : ∀ w ∈ Tw.Sd, (2 : ℝ) ≤ RamanujanSelberg.q w ^ e := fun w _ => by
    have h2 : (2 : ℝ) ≤ RamanujanSelberg.q w := two_le_q w
    calc (2 : ℝ) ≤ RamanujanSelberg.q w := h2
      _ ≤ RamanujanSelberg.q w ^ e := le_self_pow₀ (by linarith) (by omega)
  show (2 : ℝ) ≤ ∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ e
  calc (2 : ℝ) ≤ 2 ^ Tw.Sd.card := le_self_pow₀ (by norm_num) (Finset.card_ne_zero.2 ⟨w₀, hw₀⟩)
    _ = ∏ w ∈ Tw.Sd, (2 : ℝ) := (Finset.prod_const _).symm
    _ ≤ ∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ e := Finset.prod_le_prod₀ (fun _ _ => by norm_num) hq

theorem ite_pnat (m : ℕ+) : (if (m : ℕ) = 1 then (1 : ℂ) else 0) = if m = 1 then 1 else 0 := by
  by_cases h : m = 1
  · subst h; simp
  · have h' : (m : ℕ) ≠ 1 := fun h' => h (PNat.coe_eq_one_iff.1 h')
    simp [h, h']

theorem fin_one : Module.Finite ℂ ↥(⊤ : Submodule ℂ (Unit → ℂ)) ∧
    Module.finrank ℂ ↥(⊤ : Submodule ℂ (Unit → ℂ)) ≤ 1 := by
  refine ⟨inferInstance, ?_⟩
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_unit]

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants}
  {ω : Fam Tw → (base T).Form → ℂ → ℂ} {mass : ∀ i, Mem Tw i → ℝ}

theorem a3_mk (c : Consts)
    (h1 : ∀ v, MeasureTheory.IsProbabilityMeasure ((world T Tw n gc ω mass).hμ v))
    (h2 : ∀ v, ((world T Tw n gc ω mass).hμ v).IsMulLeftInvariant)
    (h3 : ∃ K, ∀ i l, 1 ≤ l → ∀ f ∈ (world T Tw n gc ω mass).LenK i l, ∀ g, ‖f g‖ ≤ K * l * (world T Tw n gc ω mass).integralLpNorm 2 f)
    (h4 : ∀ p ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∃ K, ∀ i l, 1 ≤ l → ∀ f ∈ (world T Tw n gc ω mass).LenK i l,
      (world T Tw n gc ω mass).integralLpNorm p f ≤ K * l ^ ε * (world T Tw n gc ω mass).integralLpNorm 1 f)
    (h5 : ∀ M : ℝ, ∃ K, ∀ i, let ball := {a : (base T).P → ℂ | ∀ p, ‖a p‖ ≤ M * (Places.nm p : ℝ) ^ (-c.ϑ / 2)}
      (∀ a ∈ ball, ‖(world T Tw n gc ω mass).placewiseMean i 1 a‖ ≤ K) ∧ ∀ l, 1 ≤ l → ∀ f ∈ (world T Tw n gc ω mass).LenK i l,
        TendstoUniformlyOn (fun t a => (world T Tw n gc ω mass).meanTr i f t a) ((world T Tw n gc ω mass).placewiseMean i f) atTop ball ∧
        ∀ a ∈ ball, ∀ x ≥ (0 : ℝ), Summable (fun p => ‖Places.sh a x p‖ ^ 2) →
          ‖(world T Tw n gc ω mass).placewiseMean i f a‖ ≤ K * (world T Tw n gc ω mass).integralLpNorm 2 f * l ^ x * Real.exp (Places.nsq (Places.sh a x) / 2)) :
    (world T Tw n gc ω mass).A3 c := by
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h3, h4, h5⟩
  · exact fun _ => ⟨MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ ())⟩
  · exact fun _ => monotone_const
  · exact fun _ => trivial
  · exact fun _ _ _ _ _ _ _ _ _ => trivial
  · exact fun _ _ _ _ => trivial
  · exact fun _ _ b _ => ⟨measurable_from_top, ‖b ()‖, fun o => by cases o; exact le_rfl⟩
  · refine ⟨1, fun i l hl => ⟨fin_one.1, ?_⟩⟩
    have h1 : (Module.finrank ℂ ↥(⊤ : Submodule ℂ (Unit → ℂ)) : ℝ) ≤ 1 := by exact_mod_cast fin_one.2
    have h2 : 0 ≤ Real.log l := Real.log_nonneg hl
    simp only [Nat.cast_one, pow_one, one_mul]
    exact h1.trans (by linarith)

theorem w_pt : ∀ i, (∀ o o' : (world T Tw n gc ω mass).Ω i, o = o') ∧
    ∀ π s m o, (world T Tw n gc ω mass).Γ i π s m o = if m = 1 then 1 else 0 :=
  fun _ => ⟨fun o o' => by cases o; cases o'; rfl, fun _ _ m _ => ite_pnat m⟩
end
end ArtinGaloisProofs.export
