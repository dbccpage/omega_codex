import Gln.GaussianModel.AllRanks.Theta.FirstLeg.PolynomialFrames
import Gln.GaussianModel.AllRanks.Theta.FirstLeg.Correlation
import Gln.GaussianModel.AllRanks.Twisted.CharacterEquidistribution
noncomputable section
namespace Grand.Theta
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory 𝔸 Twisted ComplexConjugate Function
open GaussianFoundations.Integers (constants)
variable {n N l : ℕ} [HasField n] {q : Quad (Addr n)} {φ κ ν : Test (Fin n) ℂ} {t R b ε δ s γ : ℝ} {K : Set (Banach n)} {I : Type} [Fintype I]

theorem integral_addr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Addr n → E) : ∫ g, f g = ∫ u, f (shift u) := rfl

theorem hat_of_test {f : Addr n → ℂ} (e : ∀ u, f (shift u) = t • φ u) (ξ) : Twisted.hat f (shift ξ) = t • Test.transform φ (tw ξ) := by
  rw [Twisted.hat, Test.transform_apply, ← integral_smul, integral_addr]
  exact congrArg _ (funext fun u => by simp [e, conj_psi]; ring)

theorem mass_ripple_le (ψ : Profile (Addr n)) (f h θ ξ) : |(((PhaseProfile.ripple ψ f h).turn θ).profileAtFrequency ξ).mass - ψ.mass| ≤ ‖Twisted.hat f ξ‖ := by
  have := continuousCircleCharacter ξ
  have i : Integrable fun u => f u * conj (wave ξ u * θ : ℂ) := ψ.integrable.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall (by simpa))
  simp only [Divisor.mass_eq_integral, PhaseProfile.frequency_apply, PhaseProfile.turn_apply, PhaseProfile.ripple_apply, Circle.coe_mul, ← RCLike.re_to_complex]
  grw [integral_add ψ.integrable i.re, add_sub_cancel_left, integral_re i, RCLike.abs_re_le_norm]
  simp [← mul_assoc, integral_mul_const, Twisted.hat]

structure IsQuad (q : Quad (Addr n)) (κ ν : Test (Fin n) ℂ) (l : ℕ) (t R : ℝ) (N : ℕ) (b : ℝ) : Prop where
  pos : 0 < t
  κ_eq (u) : q.κ (shift u) = ((l : ℝ)⁻¹ * (2 * ∫ x, ‖ν x‖)) • κ u
  ν_eq (u) : q.ν (shift u) = t • ν u
  β_eq (u) : q.β (shift u) = t * ‖ν u‖
  smooth : ∃ χ : Test (Fin n) ℝ, (∀ x, χ x = q.ψ (shift x)) ∧ support χ ⊆ Scalar.box n R N
  support_κ : support κ ⊆ Scalar.box n R N
  support_ν : support ν ⊆ Scalar.box n R N
  le (u) : t * (2 * ‖ν u‖ + ∫ x, ‖ν x‖) ≤ b

variable (κ ν) in
def sample (ξ : Addr n) (θ : Circle) (g : Addr n) : Test (Fin n) ℂ :=
  ((2 * ∫ x, ‖ν x‖ : ℝ) * conj (wave ξ g * θ : ℂ)) • Test.translate (-shift.symm g) κ

namespace IsQuad
variable (h : IsQuad q κ ν l t R N b)
include h

theorem mass : q.β.mass = t * ∫ x, ‖ν x‖ := by simp only [Divisor.mass_eq_integral, ← integral_shift, h.β_eq, integral_const_mul]
theorem mass_le : q.β.mass ≤ b := by rw [h.mass]; nlinarith [h.le 0, h.pos, norm_nonneg (ν 0)]
theorem β_le (u) : 2 * q.β (shift u) ≤ b := by rw [h.β_eq]; linarith [h.le u, h.mass, q.β_pos]

theorem isTight (pair : IsPair K φ κ ν ε) {p : I → ℝ} {A : I → Profile (Addr n)} {θ : I → Circle} {ξ} {ω φ' : Test (Fin n) ℂ} (h₁ : ∀ g, ∑ i, p i * A i g = q.β g)
    (h₂ : ∀ u, ∑ i, p i * A i (shift u) * conj (wave ξ (shift u) * θ i : ℂ) = t / 2 * conj (ω u)) (near : ‖corr κ ω - embed φ'‖ ≤ ε) :
    IsTight (fun i => p i * q.β.mass⁻¹) A (fun i g => embed (sample κ ν ξ (θ i) g)) K (embed φ') ε := by
  have t0 := h.pos; have w0 := pair.pos
  have real (d : Addr n → ℝ) (c : Continuous d) : avg (fun i => p i * q.β.mass⁻¹) A (fun _ => d) = (∫ u, ‖ν u‖ * d (shift u)) / ∫ x, ‖ν x‖ := by
    rw [avg_eq fun _ => c, ← integral_shift, ← integral_div]
    simp only [smul_eq_mul, ← mul_assoc, mul_right_comm (p _) _⁻¹, ← Finset.sum_mul, h₁, h.β_eq, h.mass]
    exact congrArg _ (funext fun u => by field_simp)
  have cont (i) : Continuous fun g => embed (sample κ ν ξ (θ i) g) := by
    have := continuousCircleCharacter ξ
    simp only [sample, map_smul]; exact .fun_smul (by fun_prop) ((continuous_embed κ).comp shift.symm.continuous)
  obtain ⟨d, c, small, k⟩ := pair.near
  refine ⟨by simpa [avg, Divisor.mass_eq_integral, w0.ne'] using real 1 continuous_const, cont, le_of_eq_of_le (congrArg (‖· - embed φ'‖) ?_) near, _,
    c.comp shift.symm.continuous, (real _ (c.comp shift.symm.continuous)).trans_le ((div_le_iff₀ w0).2 small), fun i g _ => ?_⟩
  swap; rw [sample, map_smul]; exact k _ _ (by simp [abs_of_pos w0])
  rw [avg_eq cont, integral_addr, corr]
  refine congrArg _ (funext fun u => ?_)
  simp only [sample, map_smul, ← smul_assoc, ← Finset.sum_smul, Homeomorph.symm_apply_apply, h.mass]
  congr 1
  have := Complex.ofReal_ne_zero.2 t0.ne'; have := Complex.ofReal_ne_zero.2 w0.ne'
  rw [show conj (ω u) = 2 / t * (t / 2 * conj (ω u)) by field_simp, ← h₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Complex.real_smul, smul_eq_mul]; push_cast; field_simp

theorem isCell {A z : Profile (Addr n)} (a : ∀ g, A g ≤ 2 * q.β g) (le : ∀ g, z g ≤ 2 * q.ψ g) (m : |A.mass - q.β.mass| ≤ δ * q.β.mass) :
    IsCell R N q.β.mass b δ (q.ψ + z) A :=
  ⟨fun {x} ne => h.support_ν fun e => ne (le_antisymm (by simpa [h.β_eq, e] using a (shift x)) (A.nonneg _)), fun g => (a g).trans (h.β_le (shift.symm g)),
    Divisor.disjoint_def.2 fun g => (Divisor.disjoint_def.1 q.disjoint g).imp (fun e => by rw [Divisor.add_apply]; linarith [le g, z.nonneg g])
      fun e => by linarith [a g, A.nonneg g], m⟩

variable {τ : Scale} {L : Lin} [World L] [Integers.Large L] [IsRich L] {W : AllFields τ L} [NeZero n] {H : FarHeight W n} {T : Frame H.world (Addr n) (Pts n)}

theorem exists_presents (pair : IsPair K φ κ ν ε) (lφ : φ.level ∣ N) (lκ : κ.level ∣ N) (stage : IsStage T 0 q.ψ q.β.mass) (ratios : H.HasRatios T q.ψ R N q.β.mass b s)
    (l0 : l ≠ 0) (large : ∀ ψ ∈ ({φ, 0} : Set _), IsLarge H.world (Addr n) embed.toAddMonoidHom K ψ ε l) {ξ} (γ0 : 0 ≤ γ)
    (size : ∀ S, S.level ∣ N → H.rhoHt 0 (realPartWave (tw ξ) S) ≤ γ * ‖embed S‖) {θ : I → Circle} {Q : Partition H.world I} (neutral : Q.In Neutral) (o : Q.In (On T.sitesᶜ))
    (m₁ : ∑ i, rk (Q i) * (θ i : ℂ) = 0) (m₂ : ∑ i, rk (Q i) * (θ i : ℂ) ^ 2 = 0) (lt : δ < 1) (d₁ : ‖Twisted.hat q.κ (shift ξ)‖ ≤ δ * q.β.mass)
    (d₂ : ‖Twisted.hat q.ν (shift ξ)‖ ≤ δ * q.β.mass) :
    ∃ a, Presents (constants H.world) (39 * δ) (Q.mix fun i => q.cross (fun χ => T.K ((χ.profileAtFrequency (shift ξ)).about 0)) (θ i)) a ∧
      disc (matrixClass a ^ l) (H.rho 0 (realPartWave (tw ξ) φ)) ≤ 2 * (l * (9 * δ + 8 * s) + γ * (10 * ε)) := by
  have le (ψ : Profile (Addr n)) (f h θ g) : ((PhaseProfile.ripple ψ f h).turn θ).profileAtFrequency (shift ξ) g ≤ 2 * ψ g := by
    grw [PhaseProfile.frequency_apply, PhaseProfile.turn_apply, PhaseProfile.ripple_apply, Complex.re_le_norm]; simpa [two_mul] using h g
  choose f r using fun i => ratios ((q.zeros.turn (θ i)).profileAtFrequency (shift ξ)) (realPartWave (tw ξ) ((l : ℝ)⁻¹ • sample κ ν (shift ξ) (θ i) (shift 0))) δ
    (fun x => by rw [wavy_apply_eq_re_conj_psi_mul]; exact congrArg (_ + Complex.re ·) (by simp [-shift_zero, sample, h.κ_eq]; ring))
    (fun x m => h.support_κ fun e => m (by simp [-shift_zero, wavy_apply_eq_re_conj_psi_mul, sample, e])) lt ((mass_ripple_le ..).trans d₁)
  obtain ⟨a, a', pres, law, law'⟩ := stage.exists_presents lt neutral o
    (fun i => r i ((q.cell.turn (θ i)).profileAtFrequency (shift ξ)) (h.isCell (le _ _ _ _) (le _ _ _ _) ((mass_ripple_le ..).trans d₂)))
    fun i => r i q.β (h.isCell (fun g => by linarith [q.β.nonneg g]) (le _ _ _ _) (by simpa using (norm_nonneg _).trans d₂))
  have e (θ g) : Test.translate (-shift.symm g) (realPartWave (tw ξ) ((l : ℝ)⁻¹ • sample κ ν (shift ξ) θ (shift 0))) = realPartWave (tw ξ) ((l : ℝ)⁻¹ • sample κ ν (shift ξ) θ g) := by
    obtain ⟨u, rfl⟩ := shift.surjective g
    ext x; rw [Test.translate_apply, wavy_apply_eq_re_conj_psi_mul, wavy_apply_eq_re_conj_psi_mul]; exact congrArg _ (by simp [-shift_zero, sample, coe_psi_add]; ring)
  simp only [e] at law law'
  have key {ψ} (m : ψ ∈ ({φ, 0} : Set _)) {A e} := large ψ m (Test.atLevel _ _ N).toAddSubgroup (fun S => H.rho 0 (realPartWave (tw ξ) ((l : ℝ)⁻¹ • S))) (γ / l)
    (by obtain rfl | rfl := m; exacts [lφ, zero_mem _]) (by positivity) (fun _ _ => by rw [smul_add, map_add, H.origin.rho_add])
    (fun S m => ((H.origin.size_rho _).tilt_le zero_le_one).trans <| by
      grw [size _ ((Test.level_smul_dvd ..).trans m), embed_smul, norm_smul_of_nonneg (by positivity)]; simp [div_eq_mul_inv, mul_assoc])
    (p := fun i => rk (Q i) * q.β.mass⁻¹) (A := A) (fun i => sample κ ν (shift ξ) (θ i)) (a := e) (e := 9 * δ + 8 * s)
  have mem {A z : Profile (Addr n)} (c : IsCell R N q.β.mass b δ z A) (θ) (g) (m : g ∈ tsupport A) : (sample κ ν (shift ξ) θ g).level ∣ N :=
    (Test.level_smul_dvd ..).trans (level_translate_neg lκ (closure_minimal (t := shift.symm ⁻¹' Scalar.box n R N) (fun g => c.support (x := shift.symm g))
      ((compact_box R N).isClosed.preimage shift.symm.continuous) m).2)
  have sum (x y z u : ℂ) : ∑ i, rk (Q i) * (x + y * θ i + z * conj (θ i : ℂ) + u * conj (θ i : ℂ) ^ 2) = x := by
    have h₀ := congrArg Complex.ofReal Q.sum_rk; have h₁ := congrArg conj m₁; have h₂ := congrArg conj m₂
    simp only [map_sum, map_mul, map_pow, Complex.conj_ofReal, map_zero, Complex.ofReal_sum] at h₀ h₁ h₂
    simp [mul_add, Finset.sum_add_distrib, mul_left_comm (rk (Q _) : ℂ), ← Finset.mul_sum, ← Finset.sum_mul, h₀, h₁, h₂, m₁]
  have cell (i g) : ((q.cell.turn (θ i)).profileAtFrequency (shift ξ) g : ℂ) = q.β g + (q.ν g * conj (wave (shift ξ) g * θ i : ℂ) + conj (q.ν g) * (wave (shift ξ) g * θ i)) / 2 := by
    rw [PhaseProfile.frequency_apply, PhaseProfile.turn_apply, Quad.cell, PhaseProfile.ripple_apply, Complex.ofReal_add, Complex.re_eq_add_conj]; simp
  have one (z : Circle) : (z : ℂ) * conj (z : ℂ) = 1 := by simp [← Circle.coe_inv_eq_conj]
  have t₁ := key (.inl rfl) (fun i => mem (h.isCell (le _ _ _ _) (le _ _ q.norm_κ 1) ((mass_ripple_le ..).trans d₂)) _) (h.isTight pair
    (fun g => Complex.ofReal_injective <| by
      rw [← sum (q.β g) (conj (q.ν g) * wave (shift ξ) g / 2) (q.ν g * conj (wave (shift ξ) g : ℂ) / 2) 0, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul, cell, map_mul]; ring)
    (fun u => by
      rw [← sum (t / 2 * _) 0 (q.β (shift u) * conj (wave (shift ξ) (shift u) : ℂ)) (q.ν (shift u) * conj (wave (shift ξ) (shift u) : ℂ) ^ 2 / 2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := one (wave (shift ξ) (shift u) * θ i)
      rw [cell]; simp only [h.ν_eq, Complex.real_smul, map_mul, Complex.conj_ofReal, Circle.coe_mul] at this ⊢
      linear_combination rk (Q i) * (t / 2 * conj (ν u)) * this) pair.mean (A := fun i => (q.cell.turn (θ i)).profileAtFrequency (shift ξ))) law
  have t₂ := key (.inr rfl) (fun i => mem (h.isCell (fun g => by linarith [q.β.nonneg g]) (le _ _ q.norm_κ 1) (by simpa using (norm_nonneg _).trans d₂)) _)
    (h.isTight pair (ω := 0) (A := fun _ => q.β) (by simp) (fun u => by
      simpa [mul_assoc] using sum 0 0 (q.β (shift u) * conj (wave (shift ξ) (shift u) : ℂ)) 0) (by simpa [corr] using (norm_nonneg _).trans pair.mean)) law'
  have l0 : (l : ℝ) ≠ 0 := mod_cast l0
  simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_neg, inv_smul_smul₀ l0, map_neg, H.origin.rho_neg, map_zero, H.origin.rho_zero, inv_one, mul_one] at t₁ t₂
  have := InvertibleMatrixClass.tilt_pow_comp zero_le_one a a'⁻¹ l (H.rho 0 (realPartWave (tw ξ) φ))⁻¹ 1
  grw [mul_one, mul_one, matrixClass_inv, inv_pow, InvertibleMatrixClass.tilt_inv zero_le_one, t₁, t₂] at this
  exact ⟨_, pres, this.trans_eq (by field_simp; ring)⟩

end IsQuad
end Grand.Theta
