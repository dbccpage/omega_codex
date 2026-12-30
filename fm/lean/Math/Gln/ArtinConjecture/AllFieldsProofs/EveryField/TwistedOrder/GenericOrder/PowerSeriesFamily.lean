import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.JetCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Taylor
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.IdentityPrinciple
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L Filter Topology
open ArtinSoluble.L.Chars
open An (HolOn expChar)
variable {p : ℕ} [Fact p.Prime] {C : CompleteFieldOverPadicComplex p} {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem spreadA_family {X : Set (Chars G C)} {f : Chars G C → C} (h : An.HolOn X f) (χ₁ : Chars G C) {d : G → C}
    (hc : Continuous d) (hd : ∀ a b, d (a * b) = d a + d b) {s : ℕ} (e : G →ₜ* Multiplicative (Fin s → ℤ_[p]))
    {ρ : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ < 1) {a : C} (a0 : a ≠ 0) (ha : ∀ g, ‖a‖ * ‖d g‖ < (p : ℝ)⁻¹)
    (hmem : ∀ x : C, ‖x‖ ≤ ‖a‖ * ρ → ∀ ψ : Chars (Multiplicative (Fin s → ℤ_[p])) C, χ₁ * expChar (x • d) * ψ.comp e ∈ X) :
    ∃ c : ℕ → (Fin s → ℕ) → C,
      Tendsto (fun ak : ℕ × (Fin s → ℕ) => ‖c ak.1 ak.2‖ * (‖a‖ * ρ) ^ ak.1 * ρ ^ (∑ i, ak.2 i)) cofinite (𝓝 0) ∧
      ∀ (x : C) (ψ : Chars (Multiplicative (Fin s → ℤ_[p])) C), ‖x‖ ≤ ‖a‖ * ρ →
        (∀ i, ‖(ψ (.ofAdd (Pi.single i 1)) : C) - 1‖ ≤ ρ) →
        HasSum (fun ak : ℕ × (Fin s → ℕ) => c ak.1 ak.2 * x ^ ak.1 * ∏ i, ((ψ (.ofAdd (Pi.single i 1)) : C) - 1) ^ ak.2 i)
          (f (χ₁ * expChar (x • d) * ψ.comp e)) := by
  have : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  let H := Multiplicative (Fin (s + 1) → ℤ_[p])
  let b : Fin (s + 1) → H := fun i => .ofAdd (Pi.single i 1)
  have hb : TorusBasis p b := TorusBasis.of_equiv (ContinuousMulEquiv.refl H)
  let sc : Multiplicative (Fin s → ℤ_[p]) →ₜ* H :=
    ⟨⟨⟨fun v => .ofAdd (Fin.cons 0 v.toAdd), by ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp⟩,
      fun v w => Multiplicative.toAdd.injective (funext (Fin.cases (zero_add (0 : ℤ_[p])).symm fun _ => rfl))⟩,
      continuous_ofAdd.comp (continuous_const.finCons continuous_toAdd)⟩
  let X₀ : Chars H C → C := fun ψ => a * ((ψ (b 0) : C) - 1)
  let Λ : Chars H C → Chars G C := fun ψ => χ₁ * expChar (X₀ ψ • d) * (ψ.comp sc).comp e
  let B := Chars.ball C.C (Set.univ : Set H) ρ
  have hX₀ : ∀ ψ ∈ B, ‖X₀ ψ‖ ≤ ‖a‖ * ρ := fun ψ hψ => by
    simp only [X₀, norm_mul]; exact mul_le_mul_of_nonneg_left (hψ _ trivial) (norm_nonneg _)
  have hsmall : ∀ ψ ∈ B, ∀ g, ‖X₀ ψ * d g‖ < (p : ℝ)⁻¹ := fun ψ hψ g => by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_right ((hX₀ ψ hψ).trans (mul_le_of_le_one_right (norm_nonneg a) ρ1.le)) (norm_nonneg _)).trans_lt (ha g)
  have hsp : ∀ ψ ∈ B, ∀ g, _ := fun ψ hψ g => An.Runge.exp_spec hc hd (hsmall ψ hψ) g
  have hBa := affinoid_ball (C := C.C) (G := H) ρ1
  have hU : Chars.Affinoid (Λ '' B) := by
    refine ⟨fun g => ⟨1, ?_⟩, fun η hη => ?_⟩
    · rintro _ ⟨ψ, -, rfl⟩; exact (Chars.norm_eq_one _ g).le
    · have h1 : ∀ᶠ g in 𝓝 (1 : G), ‖(χ₁ g : C) - 1‖ ≤ η :=
        ((Chars.Affinoid.singleton χ₁).equi η hη).mono fun g hg => hg χ₁ rfl
      have d1 : d 1 = 0 := by simpa using hd 1 1
      have h2 : ∀ᶠ g in 𝓝 (1 : G), ‖a‖ * ρ * ‖d g‖ < η :=
        ((hc.norm.const_mul (‖a‖ * ρ)).tendsto' 1 0 (by simp [d1])).eventually (Iio_mem_nhds hη)
      have h3 := ((sc.comp e).continuous.tendsto' 1 1 (map_one (sc.comp e))).eventually (hBa.equi η hη)
      filter_upwards [h1, h2, h3] with g g1 g2 g3
      rintro _ ⟨ψ, hψ, rfl⟩
      have e2 : ‖(expChar (X₀ ψ • d) g : C) - 1‖ ≤ η := by
        rw [(hsp ψ hψ g).1, norm_mul]
        exact ((mul_le_mul_of_nonneg_right (hX₀ ψ hψ) (norm_nonneg _)).trans_lt g2).le
      have key : ∀ u v : C.C, ‖u‖ = 1 → ‖u - 1‖ ≤ η → ‖v - 1‖ ≤ η → ‖u * v - 1‖ ≤ η := fun u v hu h k => by
        rw [show u * v - 1 = u * (v - 1) + (u - 1) by ring]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h)
        rw [norm_mul, hu, one_mul]; exact k
      simp only [Λ, ContinuousMonoidHom.mul_apply, Units.val_mul]
      refine key _ _ (by rw [norm_mul, Chars.norm_eq_one, Chars.norm_eq_one, one_mul]) ?_ (g3 ψ hψ)
      exact key _ _ (Chars.norm_eq_one _ g) g1 e2
  have hUX : Λ '' B ⊆ X := by rintro _ ⟨ψ, hψ, rfl⟩; exact hmem _ (hX₀ ψ hψ) (ψ.comp sc)
  have hM : UnifLim.Bdd (monomials H C.C) B := hBa.unif
  have hap : Chars.Approx B (fun ψ => f (Λ ψ)) := by
    refine UnifLim.approx ((h _ hUX hU).unif.comp hM Λ (fun ψ hψ => Set.mem_image_of_mem Λ hψ) ?_)
    rintro _ ⟨g, rfl⟩
    have u0 : UnifLim (monomials H C.C) B X₀ :=
      (UnifLim.const a).mul hM ((UnifLim.of_mem (M := monomials H C.C) ⟨b 0, rfl⟩).sub (.const 1))
    have u1 : UnifLim (monomials H C.C) B (fun ψ => (expChar (X₀ ψ • d) g : C)) := by
      refine (UnifLim.tsum (fun n : ℕ => (u0.pow hM n).mul hM (.const (d g ^ n / (n.factorial : C.C)))) fun ε hε => ?_).congr
        fun ψ hψ => ?_
      · have ha' : ‖a * d g‖ < (p : ℝ)⁻¹ := (norm_mul_le _ _).trans_lt (ha g)
        obtain ⟨χa, ka⟩ := Chars.exists_char_padicLog_eq_of_norm_lt p (hc.const_mul a) (by simp [hd, mul_add]) (fun g => (norm_mul_le _ _).trans_lt (ha g))
        have hsn := HasLog.hasSum_exp_padicLog ((ka g).1.trans_lt ha')
        rw [(ka g).2] at hsn
        have hev := (tendsto_zero_iff_norm_tendsto_zero.1 hsn.summable.tendsto_cofinite_zero).eventually_le_const hε
        refine hev.mono fun n hn ψ hψ => le_trans ?_ hn
        simp only [norm_mul, norm_div, norm_pow, mul_pow, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ n) (by positivity)) (norm_nonneg _)
        exact (hX₀ ψ hψ).trans (mul_le_of_le_one_right (norm_nonneg a) ρ1.le)
      · refine (HasSum.congr_fun (HasLog.hasSum_exp_padicLog ((hsp ψ hψ g).1.trans_lt (hsmall ψ hψ g))) fun n => ?_).tsum_eq
        rw [(hsp ψ hψ g).2.1]; simp only [X₀, mul_pow]; ring
    exact ((UnifLim.const (χ₁ g : C.C)).mul hM u1).mul hM (UnifLim.of_mem (M := monomials H C.C) ⟨sc (e g), rfl⟩)
  obtain ⟨A, hA, hsum⟩ := (hb.approx_iff ρ0 ρ1).1 hap
  let E : ℕ × (Fin s → ℕ) ≃ (Fin (s + 1) → ℕ) := Fin.consEquiv fun _ => ℕ
  refine ⟨fun n k => A (Fin.cons n k) / a ^ n, ?_, fun x ψ hx hψ => ?_⟩
  · refine (hA.comp E.injective.tendsto_cofinite).congr fun q => ?_
    simp [E, Fin.consEquiv, Fin.sum_univ_succ, pow_add, mul_pow]
    field_simp
  · have hxa : ‖x / a‖ ≤ ρ := by rw [norm_div, div_le_iff₀ (norm_pos_iff.2 a0)]; linarith
    obtain ⟨φ, hφ, -⟩ := hb.existsUnique (Fin.cons (x / a) fun i => (ψ (.ofAdd (Pi.single i 1)) : C) - 1)
      (Fin.cases (by simpa using hxa.trans_lt ρ1) (fun i => by simpa using (hψ i).trans_lt ρ1))
    have hφB : φ ∈ B := (hb.mem_ball ρ0.le).2 (Fin.cases (by rw [hφ]; simpa using hxa) (fun i => by rw [hφ]; simpa using hψ i))
    have hx0 : X₀ φ = x := by simp only [X₀, hφ, Fin.cons_zero]; field_simp
    have hsb : ∀ i, sc (.ofAdd (Pi.single i 1)) = b i.succ := fun i => by
      refine Multiplicative.toAdd.injective (funext (Fin.cases ?_ fun j => ?_))
      · show (0 : ℤ_[p]) = (Pi.single i.succ (1 : ℤ_[p]) : Fin (s + 1) → ℤ_[p]) 0
        simp [Pi.single_apply, (Fin.succ_ne_zero i).symm]
      · show (Pi.single i (1 : ℤ_[p]) : Fin s → ℤ_[p]) j = (Pi.single i.succ (1 : ℤ_[p]) : Fin (s + 1) → ℤ_[p]) j.succ
        simp [Pi.single_apply, Fin.succ_inj]
    have hbt : TorusBasis p (fun i : Fin s => (Multiplicative.ofAdd (Pi.single i (1 : ℤ_[p])) : Multiplicative (Fin s → ℤ_[p]))) :=
      TorusBasis.of_equiv (ContinuousMulEquiv.refl (Multiplicative (Fin s → ℤ_[p])))
    have hps : φ.comp sc = ψ := hbt.ext fun i => by
      have := hφ i.succ
      simp only [Fin.cons_succ] at this
      simpa [hsb] using this
    have h0 := (E.hasSum_iff).2 (hsum φ hφB)
    simp only [Λ, hx0, hps] at h0
    refine h0.congr_fun fun q => ?_
    simp [E, Fin.consEquiv, Chars.mon, Fin.prod_univ_succ, hφ, div_pow]
    field_simp

end ArtinAllFieldsProofs.RetractionTameTwist
