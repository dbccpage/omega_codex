import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SupportClass
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.InducedSpace
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SupportOrthogonality
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem q_one (x : LocalCorrespondence.LF) : (1 : ℝ) < x.q := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem det_ne (g : x.G n) : g.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g

theorem norm_pow (x : LocalCorrespondence.LF) {z : x.K} (hz : z ≠ 0) : ∃ k : ℤ, ‖z‖ = (x.q : ℝ) ^ k := by
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow (F := x.F) (v := x.v) hz
  exact ⟨k, by rw [hk]; rfl⟩

theorem cls_dvd {i i' : ℤ} {g : x.G n} (h : InCls i g) (h' : InCls i' g) : (n : ℤ) ∣ i - i' := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨j', hj'⟩ := h'
  have := (zpow_right_strictMono₀ (q_one x)).injective (hj.symm.trans hj')
  exact ⟨j' - j, by linarith⟩

theorem cls_cong {i i' : ℤ} {g : x.G n} (h : InCls i g) (hd : (n : ℤ) ∣ i - i') : InCls i' g := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨d, hd⟩ := hd
  exact ⟨j + d, by rw [hj]; congr 1; linarith⟩

theorem cls_one : InCls (x := x) (n := n) 0 1 := ⟨0, by simp⟩

theorem cls_mul {i i' : ℤ} {g h : x.G n} (hg : InCls i g) (hh : InCls i' h) : InCls (i + i') (g * h) := by
  obtain ⟨j, hj⟩ := hg
  obtain ⟨j', hj'⟩ := hh
  refine ⟨j + j', ?_⟩
  rw [Units.val_mul, Matrix.det_mul, norm_mul, hj, hj', ← zpow_add₀ (zero_lt_one.trans (q_one x)).ne']
  congr 1; ring

theorem cls_exists (g : x.G n) : ∃ k : ℤ, InCls k g := by
  obtain ⟨k, hk⟩ := norm_pow x (det_ne g)
  exact ⟨k, 0, by simpa using hk⟩

theorem cls_mul_right {i i' : ℤ} {g h : x.G n} (hh : InCls i' h) : InCls (i + i') (g * h) ↔ InCls i g := by
  refine ⟨fun hgh => ?_, fun hg => cls_mul hg hh⟩
  obtain ⟨k, hk⟩ := cls_exists g
  refine cls_cong hk ?_
  have h2 := cls_dvd (cls_mul hk hh) hgh
  simpa using h2

theorem detClass_zero_of_mem_centerMulCompact {k : x.G n} (hk : k ∈ CenterMulIntegralPoints x n) : InCls 0 k := by
  obtain ⟨z, u, hu, rfl⟩ := hk
  obtain ⟨j, hj⟩ := norm_pow x z.ne_zero
  refine ⟨j, ?_⟩
  rw [Units.val_mul, Matrix.det_mul, norm_mul, hu.1.2, mul_one, scalarMatrix_val_eq_smul, Matrix.det_smul, Matrix.det_one, mul_one,
    _root_.norm_pow, Fintype.card_fin, hj, ← zpow_natCast ((x.q : ℝ) ^ j), ← _root_.zpow_mul]
  congr 1; ring

theorem detClass_centerMulCompact_mul_iff {i : ℤ} {k g : x.G n} (hk : k ∈ CenterMulIntegralPoints x n) : InCls i (k * g) ↔ InCls i g := by
  refine ⟨fun h => ?_, fun h => by simpa using cls_mul (detClass_zero_of_mem_centerMulCompact hk) h⟩
  have := cls_mul (detClass_zero_of_mem_centerMulCompact (centreCompact_inv_mem hk)) h
  simpa using this

theorem cls_fin [NeZero n] (j : ℤ) (g : x.G n) : ∃ i : Fin n, InCls ((i : ℤ) + j) g := by
  obtain ⟨k, hk⟩ := cls_exists g
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h0 := Int.emod_nonneg (k - j) hn
  have h1 := Int.emod_lt_of_pos (k - j) (by omega : (0 : ℤ) < n)
  refine ⟨⟨((k - j) % n).toNat, by omega⟩, cls_cong hk ⟨(k - j) / n, ?_⟩⟩
  have h2 := Int.emod_def (k - j) n
  simp only [Int.toNat_of_nonneg h0]
  linarith

theorem fin_dvd {i i' : Fin n} (h : (n : ℤ) ∣ (i : ℤ) - (i' : ℤ)) : i = i' := by
  have h1 := i.isLt
  have h2 := i'.isLt
  have h3 : (i : ℤ) - (i' : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
  exact Fin.ext (by omega)

def trc {V : Type} [Zero V] (i : ℤ) (f : x.G n → V) : x.G n → V := fun g => if InCls i g then f g else 0

theorem truncation_supported_on_class {V : Type} [Zero V] (i : ℤ) (f : x.G n → V) : OnCls i (trc i f) := fun g hg => by
  by_contra h
  exact hg (if_neg h)

theorem truncation_apply_of_mem_class {V : Type} [Zero V] {i : ℤ} {f : x.G n → V} {g : x.G n} (h : InCls i g) : trc i f g = f g := if_pos h

theorem sum_truncation_eq {V : Type} [AddCommMonoid V] [NeZero n] (j : ℤ) (f : x.G n → V) (g : x.G n) :
    ∑ i : Fin n, trc ((i : ℤ) + j) f g = f g := by
  obtain ⟨i, hi⟩ := cls_fin j g
  rw [Finset.sum_eq_single i ?_ (fun h => absurd (Finset.mem_univ i) h), truncation_apply_of_mem_class hi]
  intro i' _ hne
  exact if_neg fun h => hne (fin_dvd (by simpa using cls_dvd h hi))

theorem trc_mul_left_of_mem_ZK {V : Type} [Zero V] (f : x.G n → V) (A : V → V) (hA : A 0 = 0) {k : x.G n} (hk : k ∈ CenterMulIntegralPoints x n)
    (i : ℤ) (g : x.G n) (h : f (k * g) = A (f g)) : trc i f (k * g) = A (trc i f g) := by
  by_cases hg : InCls i g
  · rw [truncation_apply_of_mem_class hg, truncation_apply_of_mem_class ((detClass_centerMulCompact_mul_iff hk).2 hg), h]
  · rw [trc, trc, if_neg hg, if_neg (mt (detClass_centerMulCompact_mul_iff hk).1 hg), hA]

theorem truncation_support {V : Type} [Zero V] (f : x.G n → V) (i : ℤ) {P : x.G n → Prop} (h : ∀ g, f g ≠ 0 → P g)
    (g : x.G n) (hg : trc i f g ≠ 0) : P g := h g fun h0 => hg (by unfold trc; split_ifs <;> simp [h0])

theorem truncation_smooth {V : Type} [Zero V] (f : x.G n → V) (i : ℤ)
    (h : ∃ (ϖ : x.Kˣ) (m : ℕ), RamanujanSelberg.Unif x.v ϖ ∧ ∀ (X : IntegralLocalMatrix x n) (h : x.G n) (g : x.G n), InCongruenceSubgroup₂ ϖ m X h → f (g * h) = f g) :
    ∃ (ϖ : x.Kˣ) (m : ℕ), RamanujanSelberg.Unif x.v ϖ ∧
      ∀ (X : IntegralLocalMatrix x n) (h : x.G n) (g : x.G n), InCongruenceSubgroup₂ ϖ m X h → trc i f (g * h) = trc i f g := by
  obtain ⟨ϖ, m, hu, hr⟩ := h
  refine ⟨ϖ, m + 1, hu, fun X h g hX => ?_⟩
  obtain ⟨Y, hY⟩ := levelCongruenceSet_subset hu hu (Nat.le_succ m) (mem_levelSubgroup_of_inKm hX)
  have hk : h ∈ CenterMulIntegralPoints x n := ⟨1, h, mem_maximalCompact_iff_mem_integralGL.2 (mem_integral_KO_of_inKm hu (Nat.succ_pos m) hX), by rw [scalarMatrix_map_one, one_mul]⟩
  have he : InCls i (g * h) ↔ InCls i g := by simpa using cls_mul_right (i := i) (g := g) (detClass_zero_of_mem_centerMulCompact hk)
  by_cases hg : InCls i g
  · rw [truncation_apply_of_mem_class hg, truncation_apply_of_mem_class (he.2 hg), hr Y h g hY]
  · rw [trc, trc, if_neg hg, if_neg (mt he.1 hg)]

theorem truncation_mem_compactInduction {L : Lam x n} {f : x.G n → L.V} (hf : f ∈ cIndSet L) (i : ℤ) : trc i f ∈ cIndSet L :=
  ⟨fun k hk g => trc_mul_left_of_mem_ZK f (L.ρ k) (map_zero _) hk i g (hf.1 k hk g),
    hf.2.1.imp fun _ hC => truncation_support f i hC, truncation_smooth f i hf.2.2⟩

theorem truncation_mem_compactInductionDual {L : Lam x n} {f : x.G n → Module.Dual ℂ L.V} (hf : f ∈ cIndDSet L) (i : ℤ) :
    trc i f ∈ cIndDSet L :=
  ⟨fun k hk g => trc_mul_left_of_mem_ZK f (fun φ => φ.comp (L.ρ k⁻¹)) (LinearMap.zero_comp _) hk i g (hf.1 k hk g),
    hf.2.1.imp fun _ hC => truncation_support f i hC, truncation_smooth f i hf.2.2⟩

theorem split {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (T : U →ₗ[ℂ] (x.G n → V)) (hT : Function.Injective T) (S : Set (x.G n → V)) (hr : Set.range T = S)
    (hS : ∀ f ∈ S, ∀ i : ℤ, trc i f ∈ S) :
    ∃ p : U → ℤ → U, ∀ a, (∀ i, OnCls i (T (p a i))) ∧ (∀ i g, InCls i g → T (p a i) g = T a g) ∧
      ∀ [NeZero n] (j : ℤ), ∑ i : Fin n, p a ((i : ℤ) + j) = a := by
  have h : ∀ (a : U) (i : ℤ), ∃ b, T b = trc i (T a) := fun a i => by
    have := hS (T a) (hr ▸ ⟨a, rfl⟩) i
    rwa [← hr] at this
  choose p hp using h
  refine ⟨p, fun a => ⟨fun i => hp a i ▸ truncation_supported_on_class i (T a), fun i g hg => by rw [hp, truncation_apply_of_mem_class hg], ?_⟩⟩
  intro _ j
  refine hT (funext fun g => ?_)
  simp only [map_sum, Finset.sum_apply, hp]
  exact sum_truncation_eq j (T a) g

theorem reps {P : x.G n → Prop} (C : Finset (x.G n)) : (∀ g, P g → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c) →
    ∃ C' : Finset (x.G n), (∀ c ∈ C', ∀ c' ∈ C', c ≠ c' → ∀ k ∈ CenterMulIntegralPoints x n, c' ≠ k * c) ∧
      ∀ g, P g → ∃ c ∈ C', ∃ k ∈ CenterMulIntegralPoints x n, g = k * c := by
  induction C using Finset.strongInduction with
  | H C ih =>
    intro hC
    by_cases hd : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ k ∈ CenterMulIntegralPoints x n, c' ≠ k * c
    · exact ⟨C, hd, hC⟩
    · push Not at hd
      obtain ⟨c, hc, c', hc', hne, k, hk, hkc⟩ := hd
      refine ih (C.erase c') (Finset.erase_ssubset hc') fun g hg => ?_
      obtain ⟨d, hd, l, hl, rfl⟩ := hC g hg
      by_cases hdc : d = c'
      · exact ⟨c, Finset.mem_erase.2 ⟨hne, hc⟩, l * k, centreCompact_mul_mem hl hk, by rw [hdc, hkc, mul_assoc]⟩
      · exact ⟨d, Finset.mem_erase.2 ⟨hdc, hd⟩, l, hl, rfl⟩

theorem orth {L : Lam x n} {σ₁ σ₂ : LocalCorrespondence.Irr x n} {T : σ₁.V →ₗ[ℂ] (x.G n → L.V)}
    {T₂ : σ₂.V →ₗ[ℂ] (x.G n → Module.Dual ℂ L.V)} {B : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ}
    (hr : Set.range T = cIndSet L)
    (hB : ∀ (a : σ₁.V) (b : σ₂.V) (C : Finset (x.G n)), (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ k ∈ CenterMulIntegralPoints x n, c' ≠ k * c) →
      (∀ g, T a g ≠ 0 → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c) → B a b = ∑ c ∈ C, T₂ b c (T a c))
    {i i' : ℤ} {a : σ₁.V} {b : σ₂.V} (ha : OnCls i (T a)) (hb : OnCls i' (T₂ b)) (hd : ¬ (n : ℤ) ∣ i - i') :
    B a b = 0 := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ : T a ∈ cIndSet L := hr ▸ ⟨a, rfl⟩
  obtain ⟨C', h1, h2⟩ := reps C hC
  rw [hB a b C' h1 h2]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h : T a c = 0
  · rw [h, map_zero]
  · have h' : T₂ b c = 0 := by
      by_contra h'
      exact hd (cls_dvd (ha c h) (hb c h'))
    rw [h', LinearMap.zero_apply]

theorem main : ArtinGalois.EllipticWhittakerLocal.D6SuppJoin := by
  intro hPF hP hW hWD hI hN hU F k _ _ _ _ _ G Q m hD hDy e ϖ ψ₀ β L σ₁ σ₂ he hu hψ hβ hL hc hg hDist W₁ hW₁ W₂ hW₂
    h1 h2 hs
  obtain ⟨Λ₁, a, hΛ₁, rfl⟩ := hW₁
  obtain ⟨Λ₂, b, hΛ₂, rfl⟩ := hW₂
  dsimp only at h1 h2
  have hne₁ : Λ₁ ≠ 0 := fun h => by simp [h] at h1
  have hne₂ : Λ₂ ≠ 0 := fun h => by simp [h] at h2
  obtain ⟨B, hB0, hBinv, hBphi⟩ :=
    hPF F k G Q m e ϖ ψ₀ β L σ₁ σ₂ Λ₁ Λ₂ hD hDy he hu hψ hβ hL hc hg hDist hΛ₁ hΛ₂ hne₁ hne₂
  obtain ⟨T, hT, hr, hp⟩ := hc
  have hn1 : 1 ≤ m + 1 := by omega
  obtain ⟨T₂, hT₂, hr₂, hp₂, hBf⟩ := hP _ (m + 1) e ϖ ψ₀ β L σ₁ σ₂ T B hn1 he hu hψ hβ hL hT hr hp hB0 hBinv
  have hc' : Continuous (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) := by rw [← Q.hDm.1]; exact Q.Dm.cont
  have hne' : (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) ≠ 1 := by rw [← Q.hDm.1]; exact Q.Dm.ne
  obtain ⟨i₁, hi₁⟩ := hW _ _ (m + 1) e ϖ ψ₀ β L σ₁ T Λ₁ hn1 he hu hψ hβ hL Q.D.cont Q.D.ne hT hr hp hΛ₁
  obtain ⟨i₂, hi₂⟩ := hWD _ _ (m + 1) e ϖ ψ₀ β L σ₂ T₂ Λ₂ hn1 he hu hψ hβ hL hc' hne' hT₂ hr₂ hp₂ hΛ₂
  obtain ⟨pa, hpa⟩ := split T hT _ hr fun f hf => truncation_mem_compactInduction hf
  obtain ⟨pb, hpb⟩ := split T₂ hT₂ _ hr₂ fun f hf => truncation_mem_compactInductionDual hf
  obtain ⟨hao, hav, has⟩ := hpa a
  obtain ⟨hbo, hbv, hbs⟩ := hpb b
  have step : ∀ j : ℤ, ¬ ((m + 1 : ℕ) : ℤ) ∣ j → ∀ s : Q.x.G (m + 1), InCls j s →
      ∑ i : Fin (m + 1), B (pa a (i : ℤ)) (σ₂.π s (pb b ((i : ℤ) + j))) = 0 := by
    intro j hj s hjs
    have hz : B a (σ₂.π s b) = 0 := by
      rw [← (hBphi a b).1 s]
      by_contra hne
      obtain ⟨l, hl⟩ := hs s.val hne
      have h0 : InCls 0 s := ⟨l, by rw [hl]; congr 1; push_cast; ring⟩
      exact hj (by simpa using cls_dvd hjs h0)
    have hx : a = ∑ i : Fin (m + 1), pa a (i : ℤ) := by simpa using (has 0).symm
    rw [hx, ← hbs j] at hz
    simp only [map_sum, LinearMap.sum_apply] at hz
    rw [← hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    symm
    refine Finset.sum_eq_single i (fun i' _ hne => ?_) (fun h => absurd (Finset.mem_univ i) h)
    refine orth hr hBf (i := (i' : ℤ)) (i' := (i : ℤ)) (hao _) (fun h hh => ?_) (fun hd => hne (fin_dvd hd))
    rw [hp₂] at hh
    exact (cls_mul_right hjs).1 (hbo _ _ hh)
  have dich : ∀ (i : Fin (m + 1)) (k : ℤ), pa a (i : ℤ) ≠ 0 → ¬ ((m + 1 : ℕ) : ℤ) ∣ k - (i : ℤ) → pb b k = 0 := by
    intro i k hi hk
    obtain ⟨j, rfl⟩ : ∃ j, k = (i : ℤ) + j := ⟨k - (i : ℤ), by ring⟩
    have hj : ¬ ((m + 1 : ℕ) : ℤ) ∣ j := by simpa using hk
    have hz := hI _ (m + 1) e ϖ ψ₀ β L σ₁ σ₂ T T₂ B j (fun i => pa a (i : ℤ)) (fun i => pb b ((i : ℤ) + j))
      hn1 he hu hψ hβ hL hT hr hp hT₂ hr₂ hp₂ hBf (fun i => hao _) (fun i => hbo _) (step j hj) i
    exact (hN _ (m + 1) e ϖ ψ₀ β L σ₁ σ₂ T T₂ B (i : ℤ) j _ _ hn1 he hu hψ hβ hL hT hr hp hT₂ hr₂ hp₂ hBf
      (hao _) (hbo _) hz).resolve_left hi
  obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), pa a (i : ℤ) ≠ 0 := by
    by_contra hno
    push Not at hno
    have : a = 0 := by rw [← has 0]; simp [hno]
    simp [this] at h1
  have hOb : OnCls (i : ℤ) (T₂ b) := by
    intro g hg
    obtain ⟨k, hk⟩ := cls_exists g
    by_contra hni
    have := dich i k hi fun hd => hni (cls_cong hk hd)
    exact hg (by rw [← hbv k g hk, this]; simp)
  have hOa : OnCls (i : ℤ) (T a) := by
    intro g hg
    obtain ⟨i', hi'⟩ := cls_fin 0 g
    rw [add_zero] at hi'
    have hne : pa a (i' : ℤ) ≠ 0 := fun h => hg (by rw [← hav _ g hi', h]; simp)
    obtain rfl : i = i' := by
      by_contra hne'
      have hb0 : pb b (i : ℤ) = 0 := dich i' _ hne fun hd => hne' (fin_dvd hd)
      have : b = 0 := hT₂ (by
        rw [map_zero]; funext h
        by_contra hh
        exact hh (by rw [← hbv _ h (hOb h hh), hb0]; simp))
      simp [this] at h2
    exact hi'
  have fin : ∀ (i₀ : ℤ) (W : Q.x.G (m + 1) → ℂ), W 1 = 1 → (∀ g, W g ≠ 0 → InCls ((i : ℤ) - i₀) g) →
      ∀ g, W g ≠ 0 → ∃ j : ℤ, ‖g.val.det‖ = (Q.x.q : ℝ) ^ ((m + 1 : ℤ) * j) := by
    intro i₀ W hW1 hWc g hg
    obtain ⟨j, hj⟩ := cls_cong (hWc g hg) (i' := 0) (by
      simpa using cls_dvd (hWc 1 (by simp [hW1])) (cls_one (x := Q.x)))
    exact ⟨j, by rw [hj]; congr 1; push_cast; ring⟩
  exact ⟨fin i₁ _ h1 fun g => hi₁ _ a g hOa, fin i₂ _ h2 fun g => hi₂ _ b g hOb⟩

end ArtinGaloisProofs.SupportOrthogonality

theorem ArtinGalois.EllipticWhittakerLocal.d6SuppJoin_holds : ArtinGalois.EllipticWhittakerLocal.D6SuppJoin := ArtinGaloisProofs.SupportOrthogonality.main
