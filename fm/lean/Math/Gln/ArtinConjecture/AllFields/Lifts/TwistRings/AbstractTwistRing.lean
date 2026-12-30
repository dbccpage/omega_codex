import Mathlib
namespace ArtinAllFields.GaloisLifts.TwistRingValuations
open Ideal
variable {P N : Type} [CommRing P] [CommRing N] [IsDomain N] (π : P →+* N) (ϖ : N)

def fil (k : ℕ) : Ideal P := (span {ϖ ^ k}).comap π

def cancels (y : P) : Submonoid P where
  carrier := {s | ∀ k f, s * f ∈ span {y} ⊔ fil π ϖ k → f ∈ span {y} ⊔ fil π ϖ k}
  one_mem' := by simp
  mul_mem' a b k f h := b k f (a k _ (by rwa [← mul_assoc]))

variable {π ϖ} {k l : ℕ} {f g y β Ξ : P}

omit [IsDomain N] in
theorem mem_fil : f ∈ fil π ϖ k ↔ ϖ ^ k ∣ π f := mem_span_singleton

theorem mem_span_singleton_sup_iff {I : Ideal P} : f ∈ span {y} ⊔ I ↔ ∃ q, f - y * q ∈ I :=
  mem_span_singleton_sup.trans (exists_congr fun q => ⟨fun ⟨b, h, e⟩ => by rw [← e]; convert h using 1; ring, fun h => ⟨_, h, by ring⟩⟩)

theorem mem_eq {I : Ideal P} (h : f ∈ I) (e : g = f) : g ∈ I := e ▸ h

omit [IsDomain N] in
theorem fil_mul (a : f ∈ fil π ϖ k) (b : g ∈ fil π ϖ l) : f * g ∈ fil π ϖ (k + l) := by
  rw [mem_fil] at *
  rw [_root_.map_mul, pow_add]
  exact mul_dvd_mul a b

theorem fil_cancel (pr : Prime ϖ) (a : y ∉ fil π ϖ 1) (b : y * f ∈ fil π ϖ k) : f ∈ fil π ϖ k := by
  rw [mem_fil] at *
  exact pr.pow_dvd_of_dvd_mul_left k (a := π y) (by simpa using a) (by simpa using b)

section
variable (pr : Prime ϖ) (ne : Ξ ∉ fil π ϖ 1) (see : ∀ k f q, ϖ ^ k ∣ π f - π β * q → f ∈ span {β} ⊔ fil π ϖ k)
include pr see

theorem exists_sub_mul_mem_filtration_succ {σ : P} (ne : y ∉ fil π ϖ 1) (hy : y - β * σ ∈ fil π ϖ 1) (hf : f ∈ fil π ϖ k) {q} (h : ϖ ^ (k + 1) ∣ π f - π y * q) :
    ∃ r ∈ fil π ϖ k, f - β * r ∈ fil π ϖ (k + 1) := by
  have hq : ϖ ^ k ∣ q := pr.pow_dvd_of_dvd_mul_left k (a := π y) (by simpa [mem_fil] using ne)
    (by simpa using dvd_sub (mem_fil.1 hf) ((pow_dvd_pow ϖ k.le_succ).trans h))
  obtain ⟨r, hr⟩ := mem_span_singleton_sup_iff.1 (see (k + 1) f (π σ * q) (by
    convert dvd_add h (pow_add ϖ k 1 ▸ mul_dvd_mul hq (mem_fil.1 hy)) using 1
    simp; ring))
  refine ⟨r, fil_cancel pr (y := β) (fun h => ne (mem_eq (add_mem hy (mul_mem_right σ _ h)) (by ring))) ?_, hr⟩
  exact mem_eq (sub_mem hf (mem_fil.2 ((pow_dvd_pow ϖ k.le_succ).trans (mem_fil.1 hr)))) (by ring)

include ne in
theorem cross [IsNoetherianRing P] {σ y' c G : P} {a : ℕ} (𝔫 : Ideal P) [h𝔫 : 𝔫.IsPrime] (eu : Ξ - y * (β * σ) ∈ fil π ϖ 1) (eq : Ξ = y * y' + c * G)
    (hc : c ∈ fil π ϖ a) (pos : 0 < a) (hβ : β ∈ 𝔫) (hσ : σ ∉ 𝔫) (hG : G ∉ 𝔫) (can : ∀ s ∉ 𝔫, s ∈ cancels π ϖ y)
    (flat : ∀ (m k : ℕ) r, c * r ∈ span {β ^ m} ⊔ (span {y} ⊔ fil π ϖ (k + a)) → r ∈ span {β ^ m} ⊔ (span {y} ⊔ fil π ϖ k))
    (hg : π Ξ ∣ π g) (hk : g ∈ fil π ϖ k) : g ∈ span {y} ⊔ fil π ϖ (k + 1) := by
  have mono : ∀ {k l f}, f ∈ fil π ϖ k → l ≤ k → f ∈ fil π ϖ l := fun h l => mem_fil.2 ((pow_dvd_pow ϖ l).trans (mem_fil.1 h))
  have cG := mul_mem_right G _ hc
  have ny : y ∉ fil π ϖ 1 := fun h => ne (eq ▸ add_mem (mul_mem_right _ _ h) (mono cG pos))
  have ny' : y' ∉ fil π ϖ 1 := fun h => ne (eq ▸ add_mem (mul_mem_left _ _ h) (mono cG pos))
  have hy' : y' - β * σ ∈ fil π ϖ 1 := fil_cancel pr ny (mem_eq (sub_mem eu (mono cG pos)) (by rw [eq]; ring))
  have step : ∀ k g, π Ξ ∣ π g → g ∈ fil π ϖ k → ∀ m ≤ a, ∃ r ∈ fil π ϖ k, σ ^ m * g - y' * r ∈ fil π ϖ (k + m) := by
    rintro k g ⟨q, hq⟩ hk m
    have dq : ϖ ^ k ∣ q := pr.pow_dvd_of_dvd_mul_left k (a := π Ξ) (by simpa [mem_fil] using ne) (hq ▸ mem_fil.1 hk)
    induction m with
    | zero => exact fun _ => ⟨0, zero_mem _, by simpa using hk⟩
    | succ m ih =>
      intro l
      obtain ⟨r, hr, h⟩ := ih (by omega)
      obtain ⟨r', hr', h'⟩ := exists_sub_mul_mem_filtration_succ pr see ny' hy' h (q := π σ ^ m * π y * q - π r) (by
        rw [add_assoc, pow_add]
        convert (mul_dvd_mul dq (mem_fil.1 (mono cG l))).mul_left (π σ ^ m) using 1
        simp [hq, eq]; ring)
      exact ⟨σ * r + r', add_mem (mul_mem_left _ _ hr) (mono hr' (by omega)), mem_eq (sub_mem (mul_mem_left _ σ h') (fil_mul hr' hy' :)) (by ring)⟩
  have key : ∀ (m : ℕ) k g, π Ξ ∣ π g → g ∈ fil π ϖ k → ∃ s ∈ 𝔫.primeCompl, s * g ∈ span {β ^ m} ⊔ (span {y} ⊔ fil π ϖ (k + 1)) := by
    intro m
    induction m with
    | zero => exact fun _ _ _ _ => ⟨1, one_mem _, by simp⟩
    | succ m ih =>
      intro k g hg hk
      obtain ⟨r, hr, h⟩ := step k g hg hk a le_rfl
      obtain ⟨s, hs, h₁⟩ := ih (k + a) (Ξ * r - y * σ ^ a * g) (by rw [map_sub, _root_.map_mul, _root_.map_mul]; exact dvd_sub (dvd_mul_right _ _) (hg.mul_left _))
        (mem_eq (sub_mem (fil_mul hr cG) (mul_mem_left _ y h)) (by rw [eq]; ring))
      have h₂ := flat m (k + 1) (s * G * r) (by
        rw [add_right_comm]
        exact mem_eq (add_mem h₁ (mem_sup_right (mem_sup_left (mul_mem_right (s * σ ^ a * g - s * r * y') _ (mem_span_singleton_self y))))) (by rw [eq]; ring))
      refine ⟨s * G * σ ^ a, mul_mem (mul_mem hs hG) (pow_mem (S := 𝔫.primeCompl) hσ _), ?_⟩
      simp only [mem_span_singleton_sup_iff] at h₂ ⊢
      obtain ⟨q, q', h₂⟩ := h₂
      exact ⟨σ * q, β * σ * q', mem_eq (add_mem (mul_mem_left _ (β * σ) h₂) (mul_mem_left _ (s * G) (add_mem (mono h (by omega)) (fil_mul hr hy')))) (by ring)⟩
  let L := Localization.AtPrime 𝔫
  let J := (span {y} ⊔ fil π ϖ (k + 1)).map (algebraMap P L)
  have : algebraMap P L g ∈ J := by
    rw [← Quotient.eq_zero_iff_mem]
    refine IsHausdorff.haus (I := IsLocalRing.maximalIdeal L) inferInstance _ fun m => SModEq.zero.2 ?_
    have := (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔫.primeCompl L _ _).2 (key m k g hg hk)
    rw [Ideal.map_sup, map_span, Set.image_singleton, mem_span_singleton_sup_iff] at this
    obtain ⟨q, hq⟩ := this
    rw [Ideal.Quotient.eq.2 hq, _root_.map_pow]
    exact Submodule.smul_mem_smul (n := Ideal.Quotient.mk J q) (pow_mem_pow ((IsLocalization.AtPrime.to_map_mem_maximal_iff L 𝔫 β).2 hβ) m) Submodule.mem_top
  obtain ⟨s, hs, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔫.primeCompl L _ _).1 this
  exact can s hs _ _ h

include ne in
theorem approx {ι : Type} [Fintype ι] {Y : ι → P} (eu : Ξ - β * ∏ α, Y α ∈ fil π ϖ 1) (cβ : ∀ α, β ∈ cancels π ϖ (Y α))
    (cY : ∀ α α', α' ≠ α → Y α' ∈ cancels π ϖ (Y α)) (cr : ∀ α k g, π Ξ ∣ π g → g ∈ fil π ϖ k → g ∈ span {Y α} ⊔ fil π ϖ (k + 1))
    (hf : π Ξ ∣ π f) (k : ℕ) : f ∈ span {Ξ} ⊔ fil π ϖ k := by
  classical
  induction k with
  | zero => exact mem_sup_right (by simp [mem_fil])
  | succ k ih =>
    obtain ⟨r, hr⟩ := mem_span_singleton_sup_iff.1 ih
    have hg : π Ξ ∣ π (f - Ξ * r) := by rw [map_sub, _root_.map_mul]; exact dvd_sub hf (dvd_mul_right _ _)
    have (s : Finset ι) : ∃ q, f - Ξ * r - (β * ∏ α ∈ s, Y α) * q ∈ fil π ϖ (k + 1) := by
      induction s using Finset.induction with
      | empty =>
        obtain ⟨q, hq⟩ := hg
        obtain ⟨r, -, h⟩ := exists_sub_mul_mem_filtration_succ pr see ne eu hr (q := q) (by rw [hq]; simp)
        exact ⟨r, by simpa using h⟩
      | insert α s n ih =>
        obtain ⟨q, h⟩ := ih
        obtain ⟨q', h'⟩ := mem_span_singleton_sup_iff.1 (mul_mem (cβ α) (Submonoid.prod_mem _ fun α' m => cY α α' (ne_of_mem_of_not_mem m n)) (k + 1) q
          (mem_eq (sub_mem (cr α k _ hg hr) (mem_sup_right h)) (by ring)))
        exact ⟨q', mem_eq (add_mem h (mul_mem_left _ (β * ∏ α ∈ s, Y α) h')) (by rw [Finset.prod_insert n]; ring)⟩
    obtain ⟨q, h⟩ := this .univ
    have hq : q ∈ fil π ϖ k := fil_cancel pr (y := β * ∏ α, Y α) (fun h => ne (mem_eq (add_mem eu h) (by ring)))
      (mem_eq (sub_mem hr (mem_fil.2 ((pow_dvd_pow ϖ k.le_succ).trans (mem_fil.1 h)))) (by ring))
    exact mem_span_singleton_sup_iff.2 ⟨r + q, mem_eq (sub_mem h (fil_mul hq eu)) (by ring)⟩

end

theorem exists_slope {W R : Type} [CommRing R] (ψ : P →+* R) (𝔧 : Ideal R) {t t' : W → R} (v : W) (h : ∀ w, t w - 1 ∈ 𝔧) (h' : ∀ w, t' w - 1 ∈ 𝔧)
    (e : ∀ w ≠ v, t w = t' w) (f : MvPolynomial W P) :
    ∃ G, f.eval₂ ψ t - f.eval₂ ψ t' = (t v - t' v) * G ∧ G - ψ ((f.pderiv v).eval 1) ∈ 𝔧 ∧ f.eval₂ ψ t - ψ (f.eval 1) ∈ 𝔧 := by
  simp only [← Ideal.Quotient.eq] at *
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add f g a b =>
    obtain ⟨G, a, a', a''⟩ := a
    obtain ⟨G', b, b', b''⟩ := b
    exact ⟨G + G', by simp only [MvPolynomial.eval₂_add]; linear_combination a + b, by simp [a', b'], by simp [a'', b'']⟩
  | mul_X f w a =>
    obtain ⟨G, a, a', a''⟩ := a
    by_cases n : w = v
    · subst n
      exact ⟨f.eval₂ ψ t + t' w * G, by simp; linear_combination t' w * a, by simp [a', a'', h'], by simp [a'', h]⟩
    · exact ⟨t' w * G, by simp [e w n]; linear_combination t' w * a, by simp [a', h', MvPolynomial.pderiv_X_of_ne n], by simp [a'', h]⟩

end ArtinAllFields.GaloisLifts.TwistRingValuations
