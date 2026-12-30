import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.UniformPureSystems
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.SeriesCancellation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.EllipticWhittakerLocal

theorem ev_const_mul {x : LocalCorrespondence.LF} {n : ℕ} (c : ℂ) (f : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (fun g => c * f g) M = c * LocalCorrespondence.ev f M := by
  unfold LocalCorrespondence.ev; split_ifs <;> simp

theorem unipotent_integral_const_mul {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n : ℕ} (c : ℂ) (f : x.G n → ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun g => c * f g) = c * LocalCorrespondence.iwasawaIntegral₂ D f := by
  unfold LocalCorrespondence.iwasawaIntegral₂
  simp only [ev_const_mul, integral_const_mul]
  rw [← tsum_mul_left]
  congr 1; funext a; ring

theorem ite_scale {X z : ℝ} {A : ℂ} (s : ℂ) {_ : Decidable (X = z)} :
    (if X = z then A * (X : ℂ) ^ s else 0) = (z : ℂ) ^ s * (if X = z then A else 0) := by
  split_ifs with h
  · rw [h]; ring
  · simp

theorem one_lt_q (x : LocalCorrespondence.LF) : 1 < x.q := by
  have h1 : Ideal.absNorm x.v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
  have h2 : Ideal.absNorm x.v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
  unfold LocalCorrespondence.LF.q; omega

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem split_slice_eq_cpow_mul {G : Glob F k} (Q : QS G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (t : ℤ)
    (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) :
    Q.slice n r Φ t W₁ W₂ s = (((Q.x.q : ℝ) ^ t : ℝ) : ℂ) ^ s * Q.slice n r Φ t W₁ W₂ 0 := by
  unfold QS.slice
  simp only [ite_scale, ev_const_mul, unipotent_integral_const_mul, integral_const_mul, Complex.cpow_zero, mul_one]

theorem inert_slice_eq_cpow_mul {G : Glob F k} (Q : QL G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (t : ℤ)
    (W' : Q.x.G r → ℂ) (s : ℂ) :
    Q.slice n r Φ t W' s = (((Q.x.q : ℝ) ^ t : ℝ) : ℂ) ^ s * Q.slice n r Φ t W' 0 := by
  unfold QL.slice QL.absDetPow
  simp only [ite_scale, ev_const_mul, unipotent_integral_const_mul, integral_const_mul, Complex.cpow_zero, mul_one]

theorem ofReal_cpow_ne {x : ℝ} (hx : x ≠ 0) (z : ℂ) : ((x : ℝ) : ℂ) ^ z ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => hx (Complex.ofReal_eq_zero.mp h.1)

theorem split_dotF_ne_zero {G : Glob F k} (Q : QS G) (c : Fin 3 → kˣ) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ) (s : ℂ) :
    Q.splitProportionalityFactor c ω₁ ω₂ s ≠ 0 := by
  have hav : ∀ i, ‖algebraMap k Q.x.K (c i : k)‖ * ‖algebraMap k Q.x.K (G.c.σ (c i : k))‖ ≠ 0 := by
    intro i
    refine mul_ne_zero (norm_ne_zero_iff.mpr ?_) (norm_ne_zero_iff.mpr ?_)
    · exact (_root_.map_ne_zero _).mpr (c i).ne_zero
    · exact (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr (c i).ne_zero)
  unfold QS.splitProportionalityFactor
  simp only
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (ofReal_cpow_ne (hav 0) _) (ofReal_cpow_ne (hav 1) _)) ?_) ?_
  · exact Units.ne_zero _
  · exact Units.ne_zero _

theorem inert_dotF_ne_zero {G : Glob F k} (Q : QL G) (c : Fin 3 → kˣ) (j : ℤ) {lam : ℂ} (hlam : lam ≠ 0)
    (ωP : Q.x.Kˣ →* ℂˣ) (s : ℂ) : Q.inertProportionalityFactor c j lam ωP s ≠ 0 := by
  have hav : ∀ i, ‖algebraMap k Q.x.K (c i : k)‖ ≠ 0 := fun i =>
    norm_ne_zero_iff.mpr ((_root_.map_ne_zero _).mpr (c i).ne_zero)
  unfold QL.inertProportionalityFactor
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (ofReal_cpow_ne (hav 0) _) (ofReal_cpow_ne (hav 1) _)) ?_) ?_
  · exact Units.ne_zero _
  · exact zpow_ne_zero _ hlam

theorem cross_split {G : Glob F k} (Q : QS G) {m r' : ℕ} {c : Fin 3 → kˣ} {ω₁ ω₂ : Q.x.Kˣ →* ℂˣ} {M₀ M : ℝ}
    {pa pb : ℂ[X]} (hpb : pb ≠ 0) {W₁ W₂ : Q.x.G (r' + 1) → ℂ} {Φ Φ' : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ}
    {I I' : ℂ → ℂ}
    (h : ∃ ha hb : ℂ[X], hb ≠ 0 ∧
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → I s * hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) ∧
      ∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W₁ W₂ s) J ∧
        pa.eval ((Q.y.q : ℂ) ^ (-(2 * s))) * J * hb.eval ((Q.x.q : ℂ) ^ (-s)) =
          Q.splitProportionalityFactor c ω₁ ω₂ s * ha.eval ((Q.x.q : ℂ) ^ (-s)) * pb.eval ((Q.y.q : ℂ) ^ (-(2 * s))))
    (h' : ∃ ha hb : ℂ[X], hb ≠ 0 ∧
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → I' s * hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) ∧
      ∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ' t W₁ W₂ s) J ∧
        pa.eval ((Q.y.q : ℂ) ^ (-(2 * s))) * J * hb.eval ((Q.x.q : ℂ) ^ (-s)) =
          Q.splitProportionalityFactor c ω₁ ω₂ s * ha.eval ((Q.x.q : ℂ) ^ (-s)) * pb.eval ((Q.y.q : ℂ) ^ (-(2 * s))))
    (hs : Summable fun t => Q.slice (m + 1) (r' + 1) Φ t W₁ W₂ M)
    (hs' : Summable fun t => Q.slice (m + 1) (r' + 1) Φ' t W₁ W₂ M) {μ μ' : ℂ}
    (hμ : ∀ ha hb : ℂ[X], hb ≠ 0 →
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → I s * hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) →
      μ * hb.eval ((Q.x.q : ℂ) ^ (-(M : ℂ))) = ha.eval ((Q.x.q : ℂ) ^ (-(M : ℂ))))
    (hμ' : ∀ ha hb : ℂ[X], hb ≠ 0 →
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → I' s * hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) →
      μ' * hb.eval ((Q.x.q : ℂ) ^ (-(M : ℂ))) = ha.eval ((Q.x.q : ℂ) ^ (-(M : ℂ)))) :
    (∑' t, Q.slice (m + 1) (r' + 1) Φ t W₁ W₂ M) * μ' = (∑' t, Q.slice (m + 1) (r' + 1) Φ' t W₁ W₂ M) * μ := by
  obtain ⟨ha, hb, hb0, hv, hJ⟩ := h
  obtain ⟨ha', hb', hb0', hv', hJ'⟩ := h'
  have hq : (1 : ℝ) < (Q.x.q : ℝ) := by exact_mod_cast one_lt_q Q.x
  have hy : (1 : ℝ) < (Q.y.q : ℝ) := by exact_mod_cast one_lt_q Q.y
  have ex : ((Q.x.q : ℝ) : ℂ) = (Q.x.q : ℂ) := Complex.ofReal_natCast _
  have ey : ((Q.y.q : ℝ) : ℂ) = (Q.y.q : ℂ) := Complex.ofReal_natCast _
  exact cross_abs (q := (Q.x.q : ℝ)) (y := (Q.y.q : ℝ)) (M := M) (M₀ := M₀)
    (f₁ := fun t s => Q.slice (m + 1) (r' + 1) Φ t W₁ W₂ s) (f₂ := fun t s => Q.slice (m + 1) (r' + 1) Φ' t W₁ W₂ s)
    (K := Q.splitProportionalityFactor c ω₁ ω₂) (I₁ := I) (I₂ := I') hq hy (fun t s => split_slice_eq_cpow_mul Q _ _ Φ t W₁ W₂ s)
    (fun t s => split_slice_eq_cpow_mul Q _ _ Φ' t W₁ W₂ s) (split_dotF_ne_zero Q c ω₁ ω₂) hpb hb0 hb0'
    (by rw [ex]; exact hv) (by rw [ex]; exact hv') (by rw [ex, ey]; exact hJ) (by rw [ex, ey]; exact hJ') hs hs'
    (by rw [ex]; exact hμ) (by rw [ex]; exact hμ')

theorem cross_inert {G : Glob F k} (Q : QL G) {m r' : ℕ} {c : Fin 3 → kˣ} {j : ℤ} {lam : ℂ} (hlam : lam ≠ 0)
    {ωP : Q.x.Kˣ →* ℂˣ} {M₀ M : ℝ}
    {pa pb : ℂ[X]} (hpb : pb ≠ 0) {W' : Q.x.G (r' + 1) → ℂ} {Φ Φ' : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ}
    {I I' : ℂ → ℂ}
    (h : ∃ ha hb : ℂ[X], hb ≠ 0 ∧
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → I s * hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) ∧
      ∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W' s) J ∧
        pa.eval ((Q.y.q : ℂ) ^ (-(2 * s))) * J * hb.eval ((Q.x.q : ℂ) ^ (-s)) =
          Q.inertProportionalityFactor c j lam ωP s * ha.eval ((Q.x.q : ℂ) ^ (-s)) * pb.eval ((Q.y.q : ℂ) ^ (-(2 * s))))
    (h' : ∃ ha hb : ℂ[X], hb ≠ 0 ∧
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → I' s * hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) ∧
      ∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ' t W' s) J ∧
        pa.eval ((Q.y.q : ℂ) ^ (-(2 * s))) * J * hb.eval ((Q.x.q : ℂ) ^ (-s)) =
          Q.inertProportionalityFactor c j lam ωP s * ha.eval ((Q.x.q : ℂ) ^ (-s)) * pb.eval ((Q.y.q : ℂ) ^ (-(2 * s))))
    (hs : Summable fun t => Q.slice (m + 1) (r' + 1) Φ t W' M)
    (hs' : Summable fun t => Q.slice (m + 1) (r' + 1) Φ' t W' M) {μ μ' : ℂ}
    (hμ : ∀ ha hb : ℂ[X], hb ≠ 0 →
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → I s * hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) →
      μ * hb.eval ((Q.x.q : ℂ) ^ (-(M : ℂ))) = ha.eval ((Q.x.q : ℂ) ^ (-(M : ℂ))))
    (hμ' : ∀ ha hb : ℂ[X], hb ≠ 0 →
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → I' s * hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) →
      μ' * hb.eval ((Q.x.q : ℂ) ^ (-(M : ℂ))) = ha.eval ((Q.x.q : ℂ) ^ (-(M : ℂ)))) :
    (∑' t, Q.slice (m + 1) (r' + 1) Φ t W' M) * μ' = (∑' t, Q.slice (m + 1) (r' + 1) Φ' t W' M) * μ := by
  obtain ⟨ha, hb, hb0, hv, hJ⟩ := h
  obtain ⟨ha', hb', hb0', hv', hJ'⟩ := h'
  have hq : (1 : ℝ) < (Q.x.q : ℝ) := by exact_mod_cast one_lt_q Q.x
  have hy : (1 : ℝ) < (Q.y.q : ℝ) := by exact_mod_cast one_lt_q Q.y
  have ex : ((Q.x.q : ℝ) : ℂ) = (Q.x.q : ℂ) := Complex.ofReal_natCast _
  have ey : ((Q.y.q : ℝ) : ℂ) = (Q.y.q : ℂ) := Complex.ofReal_natCast _
  exact cross_abs (q := (Q.x.q : ℝ)) (y := (Q.y.q : ℝ)) (M := M) (M₀ := M₀)
    (f₁ := fun t s => Q.slice (m + 1) (r' + 1) Φ t W' s) (f₂ := fun t s => Q.slice (m + 1) (r' + 1) Φ' t W' s)
    (K := Q.inertProportionalityFactor c j lam ωP) (I₁ := I) (I₂ := I') hq hy (fun t s => inert_slice_eq_cpow_mul Q _ _ Φ t W' s)
    (fun t s => inert_slice_eq_cpow_mul Q _ _ Φ' t W' s) (inert_dotF_ne_zero Q c j hlam ωP) hpb hb0 hb0'
    (by rw [ex]; exact hv) (by rw [ex]; exact hv') (by rw [ex, ey]; exact hJ) (by rw [ex, ey]; exact hJ') hs hs'
    (by rw [ex]; exact hμ) (by rw [ex]; exact hμ')

end ArtinGaloisProofs.SliceClassKernel
