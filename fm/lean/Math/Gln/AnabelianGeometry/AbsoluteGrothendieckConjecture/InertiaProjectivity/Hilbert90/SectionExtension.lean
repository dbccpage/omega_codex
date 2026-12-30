import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Hilbert90.CocycleExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Hilbert90.NormalSubgroupIndexP

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂

section
variable {Γ A : Type} [Group Γ] [CommGroup A] [MulDistribMulAction Γ A]
variable {c : Γ → Γ → A} [Fact (IsMulTwoCocycle c)]

theorem partialSection_one {N : Subgroup Γ} {T : Γ → w34h9_E c}
    (hT2 : ∀ n ∈ N, ∀ m ∈ N, T (n * m) = T n * T m) : T 1 = 1 := by
  have h := hT2 1 N.one_mem 1 N.one_mem
  rw [one_mul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem partialSection_inv {N : Subgroup Γ} {T : Γ → w34h9_E c}
    (hT2 : ∀ n ∈ N, ∀ m ∈ N, T (n * m) = T n * T m) {n : Γ} (hn : n ∈ N) : T n⁻¹ = (T n)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hT2 _ (N.inv_mem hn) _ hn, inv_mul_cancel, partialSection_one hT2]

theorem partialSection_pow {N : Subgroup Γ} {T : Γ → w34h9_E c}
    (hT2 : ∀ n ∈ N, ∀ m ∈ N, T (n * m) = T n * T m) {n : Γ} (hn : n ∈ N) (t : ℕ) :
    T (n ^ t) = T n ^ t := by
  induction t with
  | zero => rw [pow_zero, pow_zero, partialSection_one hT2]
  | succ t ih => rw [pow_succ, hT2 _ (N.pow_mem hn t) _ hn, ih, pow_succ]

theorem cocycleExtension_pow_mul_section {N : Subgroup Γ} {σ : Γ} (hN : ∀ n ∈ N, σ * n * σ⁻¹ ∈ N)
    (T : Γ → w34h9_E c) (y : w34h9_E c) (hy : ∀ n ∈ N, y * T n = T (σ * n * σ⁻¹) * y) :
    ∀ k : ℕ, ∀ n ∈ N, y ^ k * T n = T (σ ^ k * n * (σ ^ k)⁻¹) * y ^ k := by
  intro k
  induction k with
  | zero => intro n _; simp
  | succ k ih =>
    intro n hn
    rw [pow_succ y k, mul_assoc, hy n hn, ← mul_assoc, ih _ (hN n hn), mul_assoc,
      show σ ^ k * (σ * n * σ⁻¹) * (σ ^ k)⁻¹ = σ ^ (k + 1) * n * (σ ^ (k + 1))⁻¹ by group]

theorem partialSection_extends {p : ℕ} [Fact p.Prime]
    (hH1 : ∀ (Q : Subgroup Γ) (f : Γ → A), (∀ g ∈ Q, ∀ h ∈ Q, f (g * h) = f g * g • f h) →
      ∃ γ : A, ∀ g ∈ Q, f g * γ = g • γ)
    (hNm : ∀ (Q Q' : Subgroup Γ) (σ : Γ), Q' ≤ Q → (∀ g ∈ Q, ∀ h ∈ Q', g * h * g⁻¹ ∈ Q') →
      Q'.relIndex Q = p → σ ∈ Q → σ ∉ Q' → ∀ b : A, (∀ g ∈ Q, g • b = b) →
      ∃ y : A, (∀ h ∈ Q', h • y = y) ∧ ∏ j ∈ Finset.range p, σ ^ j • y = b)
    {Q N : Subgroup Γ} (hle : N ≤ Q) (hN : ∀ g ∈ Q, ∀ h ∈ N, g * h * g⁻¹ ∈ N)
    (hidx : N.relIndex Q = p) {σ : Γ} (hσ : σ ∈ Q) (hσn : σ ∉ N)
    (T : Γ → w34h9_E c) (hT1 : ∀ n ∈ N, (T n).snd = n)
    (hT2 : ∀ n ∈ N, ∀ m ∈ N, T (n * m) = T n * T m) :
    ∃ S : Γ → w34h9_E c, (∀ g ∈ Q, (S g).snd = g) ∧ ∀ g ∈ Q, ∀ h ∈ Q, S (g * h) = S g * S h := by
  classical
  obtain ⟨hdec, hmod⟩ := cosets_eq_pow_of_normal_prime_index hN hidx hσ hσn
  have hσp : σ ^ p ∈ N := by
    have := (hmod 0 p).2 (by simp [Nat.ModEq])
    simpa using this
  have hconjN : ∀ g ∈ Q, ∀ n ∈ N, g⁻¹ * n * g ∈ N := fun g hg n hn => by
    simpa using hN g⁻¹ (Q.inv_mem hg) n hn
  let x0 : w34h9_E c := ⟨1, σ⟩
  let u : Γ → w34h9_E c := fun m => x0 * T (σ⁻¹ * m * σ) * x0⁻¹ * (T m)⁻¹
  have hu_snd : ∀ m ∈ N, (u m).snd = 1 := by
    intro m hm
    simp only [u, cocycleExtension_mul_snd, cocycleExtension_inv_snd, hT1 _ (hconjN σ hσ m hm), hT1 m hm, x0]
    group
  obtain ⟨ψ, hu⟩ : ∃ ψ : Γ → A, ∀ m ∈ N, u m = cocycleExtensionInl c (ψ m) :=
    ⟨fun m => (u m).fst * c 1 1, fun m hm => cocycleExtension_eq_inl_of_snd_eq_one _ (hu_snd m hm)⟩
  have hψ : ∀ m ∈ N, ∀ m' ∈ N, ψ (m * m') = ψ m * m • ψ m' := by
    intro m hm m' hm'
    apply cocycleExtensionInl_inj (c := c)
    rw [cocycleExtensionInl_mul, ← hu _ (N.mul_mem hm hm'), ← hu m hm]
    have hcm : T m * cocycleExtensionInl c (ψ m') = cocycleExtensionInl c (m • ψ m') * T m := by
      rw [cocycleExtension_mul_inl, hT1 m hm]
    have h2 : cocycleExtensionInl c (m • ψ m') = T m * u m' * (T m)⁻¹ := by
      rw [hu m' hm', hcm, mul_inv_cancel_right]
    rw [h2]
    simp only [u]
    rw [show σ⁻¹ * (m * m') * σ = (σ⁻¹ * m * σ) * (σ⁻¹ * m' * σ) by group,
      hT2 _ (hconjN σ hσ m hm) _ (hconjN σ hσ m' hm'), hT2 m hm m' hm']
    group
  obtain ⟨γ, hγ⟩ := hH1 N ψ hψ
  let x : w34h9_E c := cocycleExtensionInl c γ * x0
  have hxs : x.snd = σ := by simp [x, x0, cocycleExtensionInl]
  have hPx : ∀ n ∈ N, x * T n = T (σ * n * σ⁻¹) * x := by
    intro n hn
    have hmN : σ * n * σ⁻¹ ∈ N := hN σ hσ n hn
    have h1 : x0 * T n = u (σ * n * σ⁻¹) * T (σ * n * σ⁻¹) * x0 := by
      simp only [u]
      rw [show σ⁻¹ * (σ * n * σ⁻¹) * σ = n by group]
      group
    calc x * T n = cocycleExtensionInl c γ * (x0 * T n) := by simp only [x]; group
      _ = cocycleExtensionInl c γ * (cocycleExtensionInl c (ψ (σ * n * σ⁻¹)) * T (σ * n * σ⁻¹) * x0) := by
          rw [h1, hu _ hmN]
      _ = cocycleExtensionInl c (ψ (σ * n * σ⁻¹) * γ) * T (σ * n * σ⁻¹) * x0 := by
          rw [mul_comm (ψ _) γ, cocycleExtensionInl_mul]; group
      _ = cocycleExtensionInl c ((σ * n * σ⁻¹) • γ) * T (σ * n * σ⁻¹) * x0 := by rw [hγ _ hmN]
      _ = T (σ * n * σ⁻¹) * cocycleExtensionInl c γ * x0 := by
          rw [cocycleExtension_mul_inl (T (σ * n * σ⁻¹)) γ, hT1 _ hmN]
      _ = T (σ * n * σ⁻¹) * x := by simp only [x]; group
  have hPk := cocycleExtension_pow_mul_section (fun n hn => hN σ hσ n hn) T x hPx
  let B : w34h9_E c := x ^ p * (T (σ ^ p))⁻¹
  have hBs : B.snd = 1 := by
    simp only [B, cocycleExtension_mul_snd, cocycleExtension_inv_snd, cocycleExtension_pow_snd, hxs, hT1 _ hσp]
    group
  obtain ⟨β, hB⟩ : ∃ β : A, B = cocycleExtensionInl c β := ⟨_, cocycleExtension_eq_inl_of_snd_eq_one B hBs⟩
  have hβN : ∀ m ∈ N, m • β = β := by
    intro m hm
    have hn' : (σ ^ p)⁻¹ * m * σ ^ p ∈ N := N.mul_mem (N.mul_mem (N.inv_mem hσp) hm) hσp
    have h1 := hPk p _ hn'
    rw [show σ ^ p * ((σ ^ p)⁻¹ * m * σ ^ p) * (σ ^ p)⁻¹ = m by group,
      show (σ ^ p)⁻¹ * m * σ ^ p = (σ ^ p)⁻¹ * (m * σ ^ p) by group,
      hT2 _ (N.inv_mem hσp) _ (N.mul_mem hm hσp), hT2 _ hm _ hσp, partialSection_inv hT2 hσp] at h1
    have h2 : B * T m = T m * B := by
      simp only [B]
      calc x ^ p * (T (σ ^ p))⁻¹ * T m
          = x ^ p * ((T (σ ^ p))⁻¹ * (T m * T (σ ^ p))) * (T (σ ^ p))⁻¹ := by group
        _ = T m * (x ^ p * (T (σ ^ p))⁻¹) := by rw [h1]; group
    rw [hB] at h2
    have h3 := cocycleExtension_mul_inl (T m) β
    rw [hT1 m hm, ← h2] at h3
    exact (cocycleExtensionInl_inj (mul_right_cancel h3)).symm
  have hβσ : σ • β = β := by
    have h1 := hPk 1 _ hσp
    rw [pow_one, pow_one, show σ * σ ^ p * σ⁻¹ = σ ^ p by group] at h1
    have h3 : x * (T (σ ^ p))⁻¹ = (T (σ ^ p))⁻¹ * x := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, h1, inv_mul_cancel_left]
    have h2 : x * B = B * x := by
      simp only [B]
      calc x * (x ^ p * (T (σ ^ p))⁻¹) = x ^ p * (x * (T (σ ^ p))⁻¹) := by group
        _ = x ^ p * ((T (σ ^ p))⁻¹ * x) := by rw [h3]
        _ = x ^ p * (T (σ ^ p))⁻¹ * x := by group
    rw [hB, cocycleExtension_mul_inl x β, hxs] at h2
    exact cocycleExtensionInl_inj (mul_right_cancel h2)
  have hσk : ∀ k : ℕ, σ ^ k • β = β := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, ih, hβσ]
  have hβQ : ∀ g ∈ Q, g • β = β := by
    intro g hg
    obtain ⟨k, hk⟩ := hdec g hg
    rw [show g = σ ^ k * ((σ ^ k)⁻¹ * g) by group, mul_smul, hβN _ hk, hσk]
  obtain ⟨y, hyN, hyP⟩ := hNm Q N σ hle hN hidx hσ hσn β⁻¹ (fun g hg => by rw [smul_inv', hβQ g hg])
  let x' : w34h9_E c := cocycleExtensionInl c y * x
  have hx's : x'.snd = σ := by simp [x', cocycleExtensionInl, hxs]
  have hyT : ∀ m ∈ N, cocycleExtensionInl c y * T m = T m * cocycleExtensionInl c y := by
    intro m hm
    rw [cocycleExtension_mul_inl (T m) y, hT1 m hm, hyN m hm]
  have hPx' : ∀ n ∈ N, x' * T n = T (σ * n * σ⁻¹) * x' := by
    intro n hn
    simp only [x']
    rw [mul_assoc, hPx n hn, ← mul_assoc, hyT _ (hN σ hσ n hn), mul_assoc]
  have hx'pow : ∀ k : ℕ, x' ^ k = cocycleExtensionInl c (∏ j ∈ Finset.range k, σ ^ j • y) * x ^ k := by
    intro k
    induction k with
    | zero => simp [cocycleExtensionInl_one]
    | succ k ih =>
      have h1 := cocycleExtension_mul_inl (x ^ k) y
      rw [cocycleExtension_pow_snd, hxs] at h1
      rw [pow_succ, ih, Finset.prod_range_succ, cocycleExtensionInl_mul, pow_succ]
      simp only [x', mul_assoc]
      rw [← mul_assoc (x ^ k) (cocycleExtensionInl c y), h1]
      simp only [mul_assoc]
  have hx'p : x' ^ p = T (σ ^ p) := by
    have e : x ^ p = cocycleExtensionInl c β * T (σ ^ p) := by rw [← hB]; simp only [B]; group
    rw [hx'pow, hyP, e, ← mul_assoc, ← cocycleExtensionInl_mul, inv_mul_cancel, cocycleExtensionInl_one, one_mul]
  have hPk' := cocycleExtension_pow_mul_section (fun n hn => hN σ hσ n hn) T x' hPx'
  have hM : ∀ K1 K2 : ℕ, ∀ m1 ∈ N, ∀ m2 ∈ N, σ ^ K1 * m1 = σ ^ K2 * m2 →
      x' ^ K1 * T m1 = x' ^ K2 * T m2 := by
    intro K1 K2
    wlog hK : K1 ≤ K2 generalizing K1 K2
    · intro m1 hm1 m2 hm2 he
      exact (this K2 K1 (le_of_not_ge hK) m2 hm2 m1 hm1 he.symm).symm
    intro m1 hm1 m2 hm2 he
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
    have h1 : (σ ^ K1)⁻¹ * σ ^ (K1 + d) ∈ N := by
      have e : (σ ^ K1)⁻¹ * σ ^ (K1 + d) = m1 * m2⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← he, inv_mul_cancel_left]
      rw [e]; exact N.mul_mem hm1 (N.inv_mem hm2)
    have h2 : K1 ≡ K1 + d [MOD p] := (hmod _ _).1 h1
    have h3 : p ∣ d := by
      have := (Nat.modEq_iff_dvd' (Nat.le_add_right K1 d)).1 h2
      simpa using this
    obtain ⟨t, rfl⟩ := h3
    have hm : m1 = (σ ^ p) ^ t * m2 := by
      rw [pow_add, pow_mul, mul_assoc] at he
      exact mul_left_cancel he
    rw [pow_add, pow_mul, hx'p, mul_assoc, hm, hT2 _ (N.pow_mem hσp t) _ hm2,
      partialSection_pow hT2 hσp t]
  let kk : Γ → ℕ := fun g => if h : g ∈ Q then Classical.choose (hdec g h) else 0
  have hkk : ∀ g ∈ Q, (σ ^ kk g)⁻¹ * g ∈ N := fun g hg => by
    simp only [kk, dif_pos hg]; exact Classical.choose_spec (hdec g hg)
  let S : Γ → w34h9_E c := fun g => x' ^ kk g * T ((σ ^ kk g)⁻¹ * g)
  have hS : ∀ g ∈ Q, ∀ K : ℕ, ∀ m ∈ N, g = σ ^ K * m → S g = x' ^ K * T m := by
    intro g hg K m hm he
    exact hM _ _ _ (hkk g hg) _ hm (by rw [← he]; group)
  refine ⟨S, fun g hg => ?_, fun g hg h hh => ?_⟩
  · simp only [S, cocycleExtension_mul_snd, cocycleExtension_pow_snd, hx's, hT1 _ (hkk g hg)]
    group
  · have hn := hkk g hg
    have hn' := hkk h hh
    have hz := hconjN (σ ^ kk h) (Q.pow_mem hσ _) _ hn
    have e1 := hPk' (kk h) _ hz
    rw [show σ ^ kk h * ((σ ^ kk h)⁻¹ * ((σ ^ kk g)⁻¹ * g) * σ ^ kk h) * (σ ^ kk h)⁻¹ =
      (σ ^ kk g)⁻¹ * g by group] at e1
    rw [hS (g * h) (Q.mul_mem hg hh) (kk g + kk h) _ (N.mul_mem hz hn') (by group),
      hT2 _ hz _ hn', pow_add]
    simp only [S]
    rw [mul_assoc (x' ^ kk g), ← mul_assoc (x' ^ kk h), e1]
    group

end

end AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂
