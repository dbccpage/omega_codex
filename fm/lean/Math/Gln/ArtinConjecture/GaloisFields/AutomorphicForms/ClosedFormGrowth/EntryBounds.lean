import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedFormGrowth.ConeBounds
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix Complex ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6eta
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def nu (g : GL (Fin N) K) : ℝ := ((|Algebra.norm ℚ g.val.det| : ℚ) : ℝ)

theorem nu_mul_inv (g : GL (Fin N) K) : nu g * nu g⁻¹ = 1 := by
  rw [nu, nu, ← Rat.cast_mul, ← abs_mul, ← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    det_one, map_one, abs_one, Rat.cast_one]

theorem nu_upper (g : GL (Fin N) K) {b : ℝ} (b0 : 0 ≤ b) (hb : ∀ σ : X.Φ, ∀ i j, ‖σ.1 (g.val i j)‖ ^ 2 ≤ b) :
    nu g ≤ ((N.factorial : ℝ) ^ 2) ^ Fintype.card X.Φ * b ^ (N * Fintype.card X.Φ) := by
  rw [nu, ← ArtinGaloisProofs.z6quo.prod_Phi X, pow_mul, ← mul_pow, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun σ _ => by positivity) fun σ _ => ?_
  rw [show σ.1 g.val.det = (g.val.map σ.1).det by
    rw [show g.val.map σ.1 = σ.1.mapMatrix g.val from rfl, ← RingHom.map_det]]
  have := det_bd2 (g.val.map σ.1) b0 (hb σ)
  simpa using this

theorem adet_eq_nu_inv_mul (g : GL (Fin N) K) {a a₀ u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) (ha : a = iK K N g * a₀ * u) :
    Setup.adet a = (nu g)⁻¹ * Setup.adet a₀ := by
  rw [ha, ArtinGaloisProofs.z6quo.adelicDet_mul₄, ArtinGaloisProofs.z6quo.adelicDet_mul₄, ArtinGaloisProofs.z6quo.adet_eq_one_of_mem X hu, mul_one, ArtinGaloisProofs.z6quo.adet_iK_eq_inv_abs_norm_det, nu]

theorem card_Phi : 1 ≤ Fintype.card X.Φ := by
  have hK : 0 < Fintype.card (K →+* ℂ) := by
    rw [NumberField.Embeddings.card]; exact Module.finrank_pos
  obtain ⟨σ₀⟩ := Fintype.card_pos_iff.1 hK
  rw [Fintype.card_coe, Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
  by_cases h : σ₀ ∈ X.Φ
  · exact ⟨σ₀, h⟩
  · exact ⟨(starRingEnd ℂ).comp σ₀, not_not.1 (mt (X.typ σ₀).2 h)⟩

theorem pow_lem {r Kc s : ℝ} {p : ℕ} (hp : 1 ≤ p) (hr : 0 < r) (hs : 1 ≤ s) (h : r ^ p ≤ Kc * s ^ p) :
    r ≤ (1 + Kc) * s ^ p := by
  have h1 : r ≤ 1 + r ^ p := by
    rcases le_or_gt r 1 with h' | h'
    · linarith [pow_nonneg hr.le p]
    · linarith [le_self_pow₀ h'.le (by omega : p ≠ 0)]
  have h2 : 1 ≤ s ^ p := one_le_pow₀ hs
  nlinarith

theorem conj_bd {b : ℝ} (y : K) (hb : ∀ σ : X.Φ, ‖σ.1 y‖ ≤ b) (σ : K →+* ℂ) : ‖σ y‖ ≤ b := by
  by_cases hσ : σ ∈ X.Φ
  · exact hb ⟨σ, hσ⟩ 
  · have hc : (starRingEnd ℂ).comp σ ∈ X.Φ := not_not.1 fun h => hσ ((X.typ σ).2 h)
    simpa using hb ⟨_, hc⟩


theorem lin_bd {y B Kc s : ℝ} (hB : 0 ≤ B) (hBK : B ≤ Kc) (hq : 1 ≤ s) (h : y ^ 2 ≤ B * s) :
    y ≤ (1 + Kc) * s := by
  nlinarith [sq_nonneg (y - 1)]

set_option maxHeartbeats 800000 in
theorem rep_bd {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) (A : Finset (FiniteAdelicGeneralLinear₂ K N)) (a : FiniteAdelicGeneralLinear₂ K N) :
    ∃ c' K₀ : ℝ, 0 < c' ∧ 0 ≤ K₀ ∧ ∀ (g : GL (Fin N) K) (r : ℝ), 0 < r → ∀ x₀ ∈ C, ∀ a₀ ∈ A, ∀ u ∈ X.U,
      a = iK K N g * a₀ * u →
      (∀ σ : K →+* ℂ, ∀ i j, ‖σ (g.val i j)‖ ≤ K₀ * X.sz (r • X.act g x₀) ^ (N * Fintype.card X.Φ + 1)) ∧
      (∀ σ : K →+* ℂ, ∀ i j, ‖σ ((g⁻¹).val i j)‖ ≤ K₀ * X.sz (r • X.act g x₀) ^ (N * Fintype.card X.Φ + 1)) ∧
      (∀ σ : X.Φ, ∀ i j, ‖σ.1 ((g⁻¹).val i j)‖ ^ 2 ≤ r * X.sz (r • X.act g x₀) / c') := by
  obtain ⟨c, c0, hc⟩ := low_C X hC hCc
  obtain ⟨c', c'0, hc'⟩ := low_inv X hC hCc
  set p := N * Fintype.card X.Φ with hpdef
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.1 X.pos)
    (Nat.one_le_iff_ne_zero.1 (card_Phi X)))
  set F : ℝ := ((N.factorial : ℝ) ^ 2) ^ Fintype.card X.Φ with hF
  have F0 : 0 ≤ F := by positivity
  set E : ℝ := ∑ b ∈ A, Setup.adet a / Setup.adet b with hEdef
  set e2 : ℝ := ∑ b ∈ A, Setup.adet b / Setup.adet a with hyp393
  have hE : 0 ≤ E := Finset.sum_nonneg fun b _ => (div_pos (ArtinGaloisProofs.z6quo.adelicDet_pos₃ a) (ArtinGaloisProofs.z6quo.adelicDet_pos₃ b)).le
  have he2 : 0 ≤ e2 := Finset.sum_nonneg fun b _ => (div_pos (ArtinGaloisProofs.z6quo.adelicDet_pos₃ b) (ArtinGaloisProofs.z6quo.adelicDet_pos₃ a)).le
  have K10 : 0 ≤ F * E / c ^ p := by positivity
  have K20 : 0 ≤ e2 * F / c' ^ p := by positivity
  refine ⟨c', 1 + ((1 + e2 * F / c' ^ p) / c + (1 + F * E / c ^ p) / c'), c'0,
    add_nonneg zero_le_one (add_nonneg (div_nonneg (by linarith) c0.le) (div_nonneg (by linarith) c'0.le)),
    fun g r hr x₀ hx₀ a₀ ha₀ u hu ha => ?_⟩
  obtain ⟨hs1, hsx⟩ := sz_ge X (r • X.act g x₀)
  set s := X.sz (r • X.act g x₀) with hsdef
  have hs0 : 0 < s := by linarith
  have hβ : ∀ σ : X.Φ, ∀ i j, ‖σ.1 (g.val i j)‖ ^ 2 ≤ s / (r * c) := fun σ i j => by
    rw [le_div_iff₀ (mul_pos hr c0)]
    have := F1 X c0.le (hc x₀ hx₀ σ) g hr i j
    linarith
  have hγ : ∀ σ : X.Φ, ∀ i j, ‖σ.1 ((g⁻¹).val i j)‖ ^ 2 ≤ r * s / c' := fun σ i j => by
    rw [le_div_iff₀ c'0]
    have h1 := F2 X (hCc hx₀ σ) c'0.le (hc' x₀ hx₀ σ) g hr i j
    have h2 := sz_inv X (r • X.act g x₀) σ j j
    nlinarith
  have hβ0 : 0 ≤ s / (r * c) := (div_pos hs0 (mul_pos hr c0)).le
  have hγ0 : 0 ≤ r * s / c' := (div_pos (mul_pos hr hs0) c'0).le
  have hνg := nu_upper X g hβ0 hβ
  have hνgi := nu_upper X g⁻¹ hγ0 hγ
  have hνgi0 : 0 ≤ nu g⁻¹ := by unfold nu; positivity
  have hm1 := nu_mul_inv g
  have hνpos : 0 < nu g := by
    rw [nu]; exact Rat.cast_pos.2 (abs_pos.2 (Algebra.norm_ne_zero_iff.2 (ArtinGaloisProofs.z6quo.det_ne g)))
  have had := adet_eq_nu_inv_mul X g hu ha
  have ha0 := ArtinGaloisProofs.z6quo.adelicDet_pos₃ a₀
  have hνE : nu g⁻¹ ≤ E := by
    have e : nu g⁻¹ = Setup.adet a / Setup.adet a₀ := by
      rw [had, mul_div_assoc, div_self ha0.ne', mul_one]; exact eq_inv_of_mul_eq_one_right hm1
    rw [e]
    exact Finset.single_le_sum (f := fun b => Setup.adet a / Setup.adet b)
      (fun b _ => (div_pos (ArtinGaloisProofs.z6quo.adelicDet_pos₃ a) (ArtinGaloisProofs.z6quo.adelicDet_pos₃ b)).le) ha₀
  have hνe2 : nu g ≤ e2 := by
    have e : Setup.adet a₀ / Setup.adet a = nu g := by
      rw [had, mul_comm, ← div_div, div_self ha0.ne', one_div, inv_inv]
    rw [← e]
    exact Finset.single_le_sum (f := fun b => Setup.adet b / Setup.adet a)
      (fun b _ => (div_pos (ArtinGaloisProofs.z6quo.adelicDet_pos₃ b) (ArtinGaloisProofs.z6quo.adelicDet_pos₃ a)).le) ha₀
  have hrp : r ^ p ≤ F * E / c ^ p * s ^ p := by
    have h1 : 1 ≤ F * (s / (r * c)) ^ p * E := by
      calc (1:ℝ) = nu g * nu g⁻¹ := hm1.symm
        _ ≤ F * (s / (r * c)) ^ p * E := mul_le_mul hνg hνE hνgi0 (mul_nonneg F0 (pow_nonneg hβ0 p))
    have h2 : (r * c) ^ p * (s / (r * c)) ^ p = s ^ p := by
      rw [← mul_pow, mul_div_cancel₀ _ (mul_pos hr c0).ne']
    have h3 : (r * c) ^ p ≤ F * E * s ^ p := by
      calc (r * c) ^ p = (r * c) ^ p * 1 := (mul_one _).symm
        _ ≤ (r * c) ^ p * (F * (s / (r * c)) ^ p * E) := mul_le_mul_of_nonneg_left h1 (pow_nonneg (mul_pos hr c0).le p)
        _ = F * E * ((r * c) ^ p * (s / (r * c)) ^ p) := by ring
        _ = _ := by rw [h2]
    rw [mul_pow] at h3
    have hcp : 0 < c ^ p := pow_pos c0 p
    calc r ^ p = r ^ p * c ^ p / c ^ p := (mul_div_cancel_right₀ _ hcp.ne').symm
      _ ≤ F * E * s ^ p / c ^ p := div_le_div_of_nonneg_right h3 hcp.le
      _ = _ := by ring
  have hrip : r⁻¹ ^ p ≤ e2 * F / c' ^ p * s ^ p := by
    have h1 : 1 ≤ e2 * (F * (r * s / c') ^ p) := by
      calc (1:ℝ) = nu g * nu g⁻¹ := hm1.symm
        _ ≤ e2 * (F * (r * s / c') ^ p) := mul_le_mul hνe2 hνgi hνgi0 he2
    have h2 : r⁻¹ ^ p * (r * s / c') ^ p = s ^ p / c' ^ p := by
      rw [← mul_pow, ← div_pow, mul_div_assoc', inv_mul_cancel_left₀ hr.ne']
    calc r⁻¹ ^ p = r⁻¹ ^ p * 1 := (mul_one _).symm
      _ ≤ r⁻¹ ^ p * (e2 * (F * (r * s / c') ^ p)) := mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_pos.2 hr).le p)
      _ = e2 * F * (r⁻¹ ^ p * (r * s / c') ^ p) := by ring
      _ = _ := by rw [h2]; ring
  have hr1 := pow_lem hp hr hs1 hrp
  have hr2 := pow_lem hp (inv_pos.2 hr) hs1 hrip
  have hsp : s ^ p * s = s ^ (p + 1) := (pow_succ s p).symm
  have hq1 : 1 ≤ s ^ (p + 1) := one_le_pow₀ hs1
  have hgb : ∀ σ : X.Φ, ∀ i j, ‖σ.1 (g.val i j)‖ ^ 2 ≤ (1 + e2 * F / c' ^ p) / c * s ^ (p + 1) := fun σ i j => by
    calc _ ≤ s / (r * c) := hβ σ i j
      _ = s * r⁻¹ / c := by rw [← div_eq_mul_inv, div_div]
      _ ≤ s * ((1 + e2 * F / c' ^ p) * s ^ p) / c := by gcongr
      _ = _ := by rw [← hsp]; ring
  have hgib : ∀ σ : X.Φ, ∀ i j, ‖σ.1 ((g⁻¹).val i j)‖ ^ 2 ≤ (1 + F * E / c ^ p) / c' * s ^ (p + 1) :=
    fun σ i j => by
    calc _ ≤ r * s / c' := hγ σ i j
      _ ≤ (1 + F * E / c ^ p) * s ^ p * s / c' := by gcongr
      _ = _ := by rw [mul_assoc _ (s ^ p), hsp]; ring
  have P1 : 0 ≤ (1 + e2 * F / c' ^ p) / c := div_nonneg (by linarith) c0.le
  have P2 : 0 ≤ (1 + F * E / c ^ p) / c' := div_nonneg (by linarith) c'0.le
  have hK1 : (1 + e2 * F / c' ^ p) / c ≤ (1 + e2 * F / c' ^ p) / c + (1 + F * E / c ^ p) / c' :=
    le_add_of_nonneg_right P2
  have hK2 : (1 + F * E / c ^ p) / c' ≤ (1 + e2 * F / c' ^ p) / c + (1 + F * E / c ^ p) / c' :=
    le_add_of_nonneg_left P1
  refine ⟨fun σ i j => conj_bd X _ (fun σ => lin_bd P1 hK1 hq1 (hgb σ i j)) σ,
    fun σ i j => conj_bd X _ (fun σ => lin_bd P2 hK2 hq1 (hgib σ i j)) σ, hγ⟩

end ArtinGaloisProofs.z6eta
