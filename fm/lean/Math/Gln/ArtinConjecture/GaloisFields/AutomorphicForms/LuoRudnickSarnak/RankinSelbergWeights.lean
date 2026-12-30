import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LuoRudnickSarnak.CoefficientBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelberg.LogarithmicGrowth
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LuoRudnickSarnakBound₂
open ArtinGalois.Pair ArtinGalois.Aut

theorem countable_finitePlaces₃ (F : Type) [Field F] [NumberField F] : Countable (RamanujanSelberg.Pl F) := by
  have : Countable (𝓞 F) := (Module.Free.chooseBasis ℤ (𝓞 F)).equivFun.toEquiv.injective.countable
  have : Countable (Ideal (𝓞 F)) :=
    Function.Surjective.countable (f := fun s : Finset (𝓞 F) => Ideal.span (s : Set (𝓞 F)))
      fun I => (IsNoetherian.noetherian I)
  exact Function.Injective.countable (f := fun v : RamanujanSelberg.Pl F => v.asIdeal) fun _ _ h => HeightOneSpectrum.ext h

variable {F : Type} [Field F] [NumberField F]

theorem q_two (v : RamanujanSelberg.Pl F) : (2 : ℝ) ≤ RamanujanSelberg.q v := by
  have h : (1 : ℝ) < RamanujanSelberg.q v := ArtinGaloisProofs.e_orth.q_one v
  rw [RamanujanSelberg.q] at h ⊢
  exact_mod_cast (show 2 ≤ Ideal.absNorm v.asIdeal from (by exact_mod_cast h : 1 < Ideal.absNorm v.asIdeal))

def rankinSelbergWeight (f : RamanujanSelberg.Form F) (p : RamanujanSelberg.Pl F × ℕ) : ℝ := ‖cuspFormDatum f p.1 (p.2 + 1)‖ ^ 2 / (p.2 + 1)
def rankinSelbergFrequency (p : RamanujanSelberg.Pl F × ℕ) : ℝ := (p.2 + 1) * Real.log (RamanujanSelberg.q p.1)

theorem term_eq (f : RamanujanSelberg.Form F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) :
    term (cuspFormDatum f) (cuspFormDatum f) z p = (rankinSelbergWeight f p : ℂ) * cexp (-(1 + z) * (rankinSelbergFrequency p : ℝ)) := by
  have q0 : (0 : ℝ) < RamanujanSelberg.q p.1 := ArtinGaloisProofs.WeakTransferDataEquality.q_pos p.1
  simp only [term, rankinSelbergWeight, rankinSelbergFrequency]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 q0.ne'), ← Complex.ofReal_log q0.le,
    show (-(1 + z) * (((p.2 + 1 : ℝ) * Real.log (RamanujanSelberg.q p.1) : ℝ) : ℂ)) =
      -((Real.log (RamanujanSelberg.q p.1) : ℂ) * ((p.2 + 1 : ℂ) * (1 + z))) by push_cast; ring,
    Complex.exp_neg, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  field_simp

theorem bound (f : RamanujanSelberg.Form F) (hf : Sph f.φ) : ∃ ϑ : ℝ, 0 < ϑ ∧ Bd ϑ (cuspFormDatum f) := by
  have := countable_finitePlaces₃ F
  obtain ⟨n, m, π, π', α, β, hn, hm, hu, hu', hα, hβ, e, e0, du⟩ := ArtinGaloisProofs.e_orth.pair_data f f hf hf
  have cf := ArtinGaloisProofs.e_orth.conv f hf
  have h0 : ∀ p, 0 ≤ rankinSelbergWeight f p := fun p => by unfold rankinSelbergWeight; positivity
  have hl : ∀ p : RamanujanSelberg.Pl F × ℕ, 0 ≤ rankinSelbergFrequency p := fun p => by
    have := Real.log_nonneg (ArtinGaloisProofs.e_orth.q_one p.1).le
    unfold rankinSelbergFrequency; positivity
  have hs : ∀ c : ℝ, 1 < c → Summable fun p => rankinSelbergWeight f p * Real.exp (-c * rankinSelbergFrequency p) := fun c hc => by
    refine (cf (c - 1) (by linarith)).congr fun p => ?_
    rw [term_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 p), Complex.norm_exp]
    simp
  obtain ⟨φ, L, hφ, pol, hL, -, eq⟩ := (RankinSelbergTheory.Main.part F n m π π' _ α β hn hm hu hu' hα hβ).2 0
    (du.2 (Eventually.of_forall fun _ _ _ => rfl))
  obtain ⟨C, N, hb⟩ := pol 0 2
  have he : ∀ s : ℂ, 1 < s.re → φ s = (s - 1) * cexp (ser (rankinSelbergWeight f) rankinSelbergFrequency s) := fun s hs => by
    have hz : 0 < (s - 1).re := by simpa using hs
    have h := ArtinGaloisProofs.e_orth.exp_Z hn hm hu hu' hα hβ cf cf e e0 hL hz
    rw [add_sub_cancel] at h
    rw [eq s hs, ← h]
    simp [Z, ser, term_eq]
  obtain ⟨C', δ, δ0, δ1, hC⟩ := key h0 hl hs hφ hb he
  have l2 : 0 < δ / 2 * Real.log 2 := mul_pos (by linarith) (Real.log_pos one_lt_two)
  refine ⟨δ / 4, by linarith, Real.sqrt (|C'| / (δ / 2 * Real.log 2)), fun v m m0 => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have q0 : (0 : ℝ) < RamanujanSelberg.q v := ArtinGaloisProofs.WeakTransferDataEquality.q_pos v
  have h := hC (v, k)
  simp only [rankinSelbergWeight, rankinSelbergFrequency] at h
  rw [div_le_iff₀ (by positivity)] at h
  set X : ℝ := (k + 1 : ℝ) * Real.log (RamanujanSelberg.q v) with hX
  have lq : Real.log 2 ≤ Real.log (RamanujanSelberg.q v) := Real.log_le_log two_pos (q_two v)
  have hk : (k : ℝ) + 1 ≤ Real.exp (δ / 2 * X) / (δ / 2 * Real.log 2) := by
    rw [le_div_iff₀ l2]
    have h1 := Real.add_one_le_exp (δ / 2 * X)
    have h2 : δ / 2 * ((k : ℝ) + 1) * Real.log 2 ≤ δ / 2 * ((k : ℝ) + 1) * Real.log (RamanujanSelberg.q v) :=
      mul_le_mul_of_nonneg_left lq (by positivity)
    rw [hX] at h1 ⊢
    nlinarith
  have sq : ‖cuspFormDatum f v (k + 1)‖ ^ 2 ≤ |C'| / (δ / 2 * Real.log 2) * Real.exp ((1 - δ / 2) * X) := by
    refine h.trans ?_
    calc C' * Real.exp ((1 - δ) * X) * ((k : ℝ) + 1)
        ≤ |C'| * Real.exp ((1 - δ) * X) * (Real.exp (δ / 2 * X) / (δ / 2 * Real.log 2)) := by
          gcongr
          exact le_abs_self _
      _ = |C'| / (δ / 2 * Real.log 2) * (Real.exp ((1 - δ) * X) * Real.exp (δ / 2 * X)) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  rw [← Real.sqrt_sq (norm_nonneg (cuspFormDatum f v (k + 1)))]
  refine (Real.sqrt_le_sqrt sq).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), ← Real.exp_half, Real.rpow_def_of_pos q0, hX]
  congr 2
  push_cast
  ring

end ArtinGaloisProofs.LuoRudnickSarnakBound₂
