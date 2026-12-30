import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.SheetSumDefs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.ResidueDisc

open Matrix IntermediateField Classical
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG

theorem oEnt_low {V : Type} {s s' : ℕ} {P : MvPolynomial V ℤ} (h : Low s P) (hs : s ≤ s') : Low s' P :=
  ⟨h.1.trans hs, fun μ => (h.2 μ).trans (pow_le_pow_right₀ (by norm_num) hs)⟩

theorem oEnt_free {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} {s s' ρ : ℕ} (h : Free x s' ρ) (hs : s ≤ s') : Free x s ρ :=
  fun P hP hd hc => h P hP (hd.trans hs) fun k => (hc k).trans (pow_le_pow_right₀ (by norm_num) hs)

theorem oEnt_arith {n M s t L c₀ c₂ SY C₂ l₁ s₁ : ℕ} (hL : 1 ≤ L) (hl : l₁ ≤ L + n)
    (hs₁ : s₁ = s + c₂ + n * M * SY + (t + c₀ + L) * (n * M) * l₁) :
    s + C₂ * (s₁ + M * L) + s + 1 ≤
      (3 + C₂ * (c₂ + 1 + n * SY + n * (c₀ + 1) * (n + 1) + 1)) * (s + 1 + (t + L) * M * L) := by
  have htL : 1 ≤ t + L := by omega
  have hM : M ≤ (t + L) * M * L := by
    calc M = 1 * M * 1 := by ring
      _ ≤ (t + L) * M * L := Nat.mul_le_mul (Nat.mul_le_mul_right _ htL) hL
  have hML : M * L ≤ (t + L) * M * L := by
    calc M * L = 1 * M * L := by ring
      _ ≤ (t + L) * M * L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htL)
  have h1 : t + c₀ + L ≤ (t + L) * (c₀ + 1) := by nlinarith
  have h2 : l₁ ≤ L * (n + 1) := by nlinarith
  have hA : (t + c₀ + L) * (n * M) * l₁ ≤ n * (c₀ + 1) * (n + 1) * ((t + L) * M * L) := by
    calc (t + c₀ + L) * (n * M) * l₁ ≤ ((t + L) * (c₀ + 1)) * (n * M) * (L * (n + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
      _ = n * (c₀ + 1) * (n + 1) * ((t + L) * M * L) := by ring
  have hB : n * M * SY ≤ n * SY * ((t + L) * M * L) := by
    calc n * M * SY = n * SY * M := by ring
      _ ≤ n * SY * ((t + L) * M * L) := Nat.mul_le_mul_left _ hM
  generalize (t + L) * M * L = Q at hM hML hA hB ⊢
  generalize n * SY = a at hB ⊢
  generalize n * (c₀ + 1) * (n + 1) = bb at hA ⊢
  have hs1 : s₁ ≤ (c₂ + 1 + a + bb) * (s + 1 + Q) := by
    rw [hs₁]
    nlinarith [Nat.zero_le (c₂ * s), Nat.zero_le (c₂ * Q), Nat.zero_le (a * s), Nat.zero_le (bb * s),
      Nat.zero_le (a * Q), Nat.zero_le (bb * Q), Nat.zero_le a, Nat.zero_le bb]
  have h3 : C₂ * (s₁ + M * L) ≤ C₂ * ((c₂ + 1 + a + bb) * (s + 1 + Q) + (s + 1 + Q)) :=
    Nat.mul_le_mul_left _ (add_le_add hs1 (by omega))
  nlinarith [h3]

set_option maxHeartbeats 1000000 in
theorem oEnt (h₁ : SmallPolynomialPresentation) (h₂ : SeriesProductCoefficients) (h₃ : SheetSumGaloisStatement) : EntriesAtConjugatePoints := by
  intro K₀ n g l _ Φ K hfam hle hfin hee _ p _ io φ₀ x L Ax _ d₀ hx hx1 htr htd hfd hnor hio
  have hstd : Std Φ K l := ⟨hfam, hle, hfin⟩
  obtain ⟨ϑ, hϑL, f, hf, u, C₁, hu, hP⟩ := h₁ K₀ n g l Φ K hfam hle hfin hee p io φ₀ x L hx hx1 htr htd hfd
  obtain ⟨Γ, _, _, res, hLst, hG⟩ := h₃ K₀ n g l Φ K hfam hle hfin hee p φ₀ L hfd hnor
  obtain ⟨C₂, hS⟩ := h₂ K₀ n g l Φ K hfam hle hfin hee Ax
  obtain ⟨sα, hsα⟩ := nice_reg hstd (a_mem (Φ := Φ) (K := K))
  choose sy hsy using fun i => nice_reg hstd (pol_le (coordinate_mem_polynomialSubring (Φ := Φ) (K := K) i))
  have hfix : ∀ τ : ℂ_[p] ≃ₐ[adjoin ℚ (Set.range φ₀)] ℂ_[p], ∀ y ∈ Set.range φ₀, τ y = y :=
    fun τ y hy => τ.commutes ⟨y, subset_adjoin _ _ hy⟩
  have hcst : ∀ r : NumberField.RingOfIntegers K, io (algebraMap _ K r) ∈ Set.range φ₀ := by
    intro r
    have hm : ((algebraMap (NumberField.RingOfIntegers K) K r : K) : ℂ) ∈ IntegersAwayFrom₂ K 1 :=
      mem_localizedIntegers_one_iff.2 ⟨SetLike.coe_mem _, (NumberField.RingOfIntegers.isIntegral_coe r).algebraMap⟩
    exact ⟨⟨_, pol_le (cst_pol hm)⟩, hio _ _ rfl⟩
  obtain ⟨SY, hSY⟩ : ∃ SY, SY = ∑ i, sy i := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = sα + d₀ + SY + n + 3 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = d₀ * sα := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = c₂ + 1 + n * SY + n * (c₀ + 1) * (n + 1) := ⟨_, rfl⟩
  refine ⟨ϑ, f, Γ, inferInstance, inferInstance, res, C₁ * (3 + C₂ * (K₁ + 1)),
    fun τ => ⟨hLst τ ϑ hϑL, hf.1, hf.2.1, ?_, hf.2.2.2⟩, ?_⟩
  · have e1 : (τ : ℂ_[p] →+* ℂ_[p]).comp (io.comp (algebraMap (NumberField.RingOfIntegers K) K)) =
        io.comp (algebraMap _ K) := by
      ext r; exact hfix τ _ (hcst r)
    have e2 : (τ : ℂ_[p] →+* ℂ_[p]) ∘ (cond · ϑ x) = (cond · (τ ϑ) x) := by
      funext bb; cases bb
      · exact hfix τ x hx
      · rfl
    have := congrArg (τ : ℂ_[p] →+* ℂ_[p]) hf.2.2.1
    rwa [MvPolynomial.eval₂_comp_left, e1, e2, map_zero] at this
  intro N X φ rep M s t t' ρ S b b' α d o a e w J hφ hrep ho ha he hb hG2 hα hd hw hCS hPicZeroTorsionFree hJ
  subst hJ
  obtain ⟨κ, mv, hcls, htr3⟩ := hG N X φ rep hφ hrep
  obtain ⟨f₀, hf₀⟩ := id hx
  have hαe : α = ⟨_, X.le a_mem⟩ := Subtype.ext hα
  have hφ₀ : ∀ r : RegK Φ K, φ (Subring.inclusion X.le r) = φ₀ r := fun r => by rw [← hφ]; rfl
  have hRL : ∀ F : X.S, F.1 ∈ RegK Φ K → φ F ∈ L := fun F hF => by
    have e : φ F = φ₀ ⟨F.1, hF⟩ := hφ₀ ⟨F.1, hF⟩
    rw [e]; exact L.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨⟨F.1, hF⟩, rfl⟩⟩
  have hxφ : φ (Subring.inclusion X.le f₀) = x := (hφ₀ f₀).trans hf₀
  have hux : φ (Polynomial.aeval (Subring.inclusion X.le f₀) u) = Polynomial.aeval x u := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hxφ,
      RingHom.ext_int (φ.comp (algebraMap ℤ X.S)) (algebraMap ℤ ℂ_[p])]
  have hu₀ : φ₀ (Polynomial.aeval f₀ u) = Polynomial.aeval x u := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hf₀,
      RingHom.ext_int (φ₀.comp (algebraMap ℤ (RegK Φ K))) (algebraMap ℤ ℂ_[p])]
  have hL1 : 1 ≤ Nat.log 2 (M + 2) := Nat.log_pos (by norm_num) (by omega)
  have hM2 : M + 2 < 2 ^ (Nat.log 2 (M + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hlog : Nat.log 2 (n * M + 2) ≤ Nat.log 2 (M + 2) + n := by
    have h2 : n < 2 ^ n := Nat.lt_two_pow_self
    have h3 : n * M + 2 < 2 ^ (Nat.log 2 (M + 2) + n + 1) := by
      calc n * M + 2 < (n + 1) * (M + 3) := by nlinarith
        _ ≤ 2 ^ n * 2 ^ (Nat.log 2 (M + 2) + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ (Nat.log 2 (M + 2) + n + 1) := by rw [← pow_add]; ring_nf
    exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) h3)
  have hyN : ∀ i, X.Nice SY SY (X.y i) := fun i => by
    have hi : sy i ≤ SY := hSY ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (sy j)) (Finset.mem_univ i)
    exact (hsy i N X).mono hstd hi hi
  have hαN : X.Nice sα sα α := by rw [hαe]; exact hsα N X
  have hpow : ∀ {T s' : ℕ} (f : X.S) (k K' : ℕ), X.Nice T s' f → k ≤ 2 ^ K' → X.Nice (T + K') (k * s') (f ^ k) := by
    intro T s' f k K' hf hk
    have := Tow.Nice.prod hstd (Finset.range k) (fun _ => s') (fun _ => f) T K' (fun _ _ => hf) (by simpa using hk)
    simpa [Finset.prod_const, Finset.sum_const] using this
  have hF₀ : ∀ (g' : X.G) (k : ℕ) (ev : Fin n → ℕ), k ≤ d₀ → (∀ i, ev i ≤ M) →
      X.Nice (t + c₀ + Nat.log 2 (M + 2)) (s + c₂ + n * M * SY) (b' g' * α ^ k * ∏ i, X.y i ^ ev i) := by
    intro g' k ev hk hev
    have h1 : X.Nice (sα + d₀) (k * sα) (α ^ k) := hpow α k d₀ hαN (hk.trans Nat.lt_two_pow_self.le)
    have h2 : ∀ i, X.Nice (SY + (Nat.log 2 (M + 2) + 1)) (ev i * SY) (X.y i ^ ev i) := fun i =>
      hpow _ _ _ (hyN i) (by have := hev i; omega)
    have h3 := Tow.Nice.prod hstd Finset.univ (fun i => ev i * SY) (fun i => X.y i ^ ev i)
      (SY + (Nat.log 2 (M + 2) + 1)) n (fun i _ => h2 i) (by simpa using (Nat.lt_two_pow_self (n := n)).le)
    have hb1 : X.Nice (t + sα + d₀ + SY + (Nat.log 2 (M + 2) + 1) + n) s (b' g') :=
      (hb g').2.mono hstd (by omega) le_rfl
    have h1' : X.Nice (t + sα + d₀ + SY + (Nat.log 2 (M + 2) + 1) + n) (k * sα) (α ^ k) :=
      h1.mono hstd (by omega) le_rfl
    have h3' : X.Nice (t + sα + d₀ + SY + (Nat.log 2 (M + 2) + 1) + n + 1) (∑ i, ev i * SY) (∏ i, X.y i ^ ev i) :=
      h3.mono hstd (by omega) le_rfl
    have h4 := derivSizeBound_mul X hstd (derivSizeBound_mul X hstd hb1 h1') h3'
    refine h4.mono hstd (by omega) ?_
    have h5 : ∑ i, ev i * SY ≤ n * M * SY := by
      calc ∑ i, ev i * SY ≤ ∑ _i : Fin n, M * SY := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hev i)
        _ = n * M * SY := by simp [Finset.sum_const]; ring
    have h6 : k * sα ≤ c₂ := hc₂ ▸ Nat.mul_le_mul_right _ hk
    omega
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = s + c₂ + n * M * SY + (t + c₀ + Nat.log 2 (M + 2)) * (n * M) * Nat.log 2 (n * M + 2) :=
    ⟨_, rfl⟩
  have hD : ∀ (g' : X.G) (k : ℕ) (ev : Fin n → ℕ), k ≤ d₀ → (∀ i, ev i ≤ M) → ∀ m : Fin n →₀ ℕ, (∀ i, m i ≤ M) →
      ∀ β ≤ m, X.HasIntegralSize s₁ (X.D β (b' g' * α ^ k * ∏ i, X.y i ^ ev i)) := by
    intro g' k ev hk hev m hm β hβ
    refine (X.isSz hstd).mono (hF₀ g' k ev hk hev β) ?_
    have hdeg : β.degree ≤ n * M := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ i, β i ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ => (Finsupp.le_def.1 hβ i).trans (hm i)
        _ = n * M := by simp
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (t + c₀ + Nat.log 2 (M + 2)) hdeg)
      (Nat.log_mono_right (b := 2) (by omega : β.degree + 2 ≤ n * M + 2))
    rw [hs₁]
    omega
  obtain ⟨d', hd'R, hd'S, hd'0, hE⟩ := hS N X p φ M s₁ t' a d w
    (fun u => ⟨by rw [(ha u).1]; exact he _, (ha u).2.trans (by rw [hs₁]; omega)⟩) hd hw
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = C₂ * (s₁ + M * Nat.log 2 (M + 2)) := ⟨_, rfl⟩
  rw [← hs₂] at hd'S hE
  obtain ⟨s₃, hs₃⟩ : ∃ s₃, s₃ = s + s₂ + s := ⟨_, rfl⟩
  have norms_le_uniformBound : C₁ * (s₃ + 1) ≤ S := by
    have := oEnt_arith (s := s) (t := t) (c₀ := c₀) (c₂ := c₂) (SY := SY) (C₂ := C₂) hL1 hlog hs₁
    rw [hs₃, hs₂]
    calc C₁ * (s + C₂ * (s₁ + M * Nat.log 2 (M + 2)) + s + 1)
        ≤ C₁ * ((3 + C₂ * (K₁ + 1)) * (s + 1 + (t + Nat.log 2 (M + 2)) * M * Nat.log 2 (M + 2))) :=
          Nat.mul_le_mul_left _ (by rw [hK₁]; exact this)
      _ ≤ S := by rw [← mul_assoc]; exact hCS
  have hE' : ∀ (m : ∀ i, Fin (o i)) (a' : ∀ u, Fin (a u)) (j : Fin d₀) (z' : (X.G × Fin d₀) × ∀ v, Fin (e v)),
      ∃ E : X.S, X.HasIntegralSize s₂ E ∧ ∀ σ : X.G, φ (σ.1 E) = φ d' * oJ d₀ o a e (fun (σ : X.G) y => towerPadicTaylorSeries X φ (σ.1 (b' y)))
        (towerPadicTaylorSeries X φ α) (fun i => φ (X.y i)) w ((m, σ, a'), j) z' := by
    intro m a' j z'
    by_cases hc : (j : ℕ) = 0 ∨ j = z'.1.2
    · obtain ⟨E, hES, hEe⟩ := hE (b' z'.1.1 * α ^ (z'.1.2 - j : ℕ) * ∏ i, X.y i ^ (z'.2 (.inl i) : ℕ))
        (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (fun u => (a' u : ℕ)) (fun u => (z'.2 (.inr u) : ℕ))
        (fun i => by simp; have := (m i).isLt; have := ho i; have := he (.inl i); omega)
        (fun u => ⟨(a' u).isLt.le, by have h1 := (z'.2 (.inr u)).isLt; have h2 := (ha u).1; omega⟩)
        (hD _ _ _ ((Nat.sub_le _ _).trans z'.1.2.isLt.le)
          (fun i => by have := (z'.2 (.inl i)).isLt; have := he (.inl i); omega) _
          (fun i => by simp; have := (m i).isLt; have := ho i; have := he (.inl i); omega))
      refine ⟨E, hES, fun σ => ?_⟩
      have hfx : ∀ f : X.S, f.1 ∈ RegK Φ K → σ.1 f = f := fun f hf => (X.fixed f).2 hf σ σ.2
      have hfy : ∀ i, σ.1 (X.y i) = X.y i := fun i => hfx _ (pol_le (coordinate_mem_polynomialSubring i))
      have hfa : σ.1 α = α := hfx α (by rw [hα]; exact a_mem)
      have hot : ∀ f, towerPadicTaylorSeries X φ f = X.tay hfam φ f := fun f => rfl
      rw [hEe σ]
      dsimp only [oJ]
      rw [if_pos hc]
      simp only [map_mul, map_pow, map_prod, hfy, hfa, hot, X.tay_y hfam φ]
    · refine ⟨0, ?_, fun σ => ?_⟩
      · simpa using (X.isSz hstd).sum (∅ : Finset Unit) (fun _ => 0) (fun _ => 1) s₂ 0 (by simp) (by simp)
      · dsimp only [oJ]; rw [if_neg hc]; simp
  have hd'L := hRL d' hd'R
  refine ⟨κ, mv, Polynomial.aeval x u ^ (s₃ + 1) * φ d', hcls, ?_, ?_, ?_, ?_⟩
  · exact ⟨Polynomial.aeval (Subring.inclusion X.le f₀) u ^ (s₃ + 1) * d', by rw [map_mul, map_pow, hux]⟩
  · have hs23 : s₂ ≤ s₃ := by omega
    exact (hP N X φ s₃ d' hφ ((X.isSz hstd).mono hd'S hs23) hd'L).2 ρ hd'0 (oEnt_free hPicZeroTorsionFree norms_le_uniformBound)
  · rintro ⟨⟨m, σ, a'⟩, j⟩ z'
    obtain ⟨E, -, hEe⟩ := hE' m a' j z'
    refine ⟨Polynomial.aeval (Subring.inclusion X.le f₀) u ^ (s₃ + 1) * σ.1 E, ?_⟩
    rw [map_mul, map_pow, hux, hEe σ, mul_assoc]
  · rintro I pm ⟨⟨⟨i, a'⟩, m, g'⟩, c', j⟩ ⟨⟨i', z'⟩, cz⟩
    obtain ⟨E, hES, hEe⟩ := hE' m a' j z'
    obtain ⟨F, hFdef⟩ : ∃ F : X.S, F = ∑ σ, if κ σ = c' ∧ pm (rep σ) i' = i then (mv σ cz).1 (b g') * σ.1 E else 0 :=
      ⟨_, rfl⟩
    obtain ⟨hFL, hFτ⟩ := htr3 (fun r => pm r i' = i) cz c' (b g') E F hFdef
    beta_reduce at hFτ
    have hFS : X.HasIntegralSize s₃ F := by
      rw [hs₃, hFdef]
      have hsum := (X.isSz hstd).sum Finset.univ (fun σ => if κ σ = c' ∧ pm (rep σ) i' = i then (1 : ℤ) else 0)
        (fun σ => (mv σ cz).1 (b g') * σ.1 E) (s + s₂) s
        (fun σ _ => (X.isSz hstd).mul ((hb g').1.smul hstd (mv σ cz)) (hES.smul hstd σ)) ?_
      · have heq : (∑ σ, if κ σ = c' ∧ pm (rep σ) i' = i then (mv σ cz).1 (b g') * σ.1 E else 0) =
            ∑ σ ∈ Finset.univ, (if κ σ = c' ∧ pm (rep σ) i' = i then (1 : ℤ) else 0) • ((mv σ cz).1 (b g') * σ.1 E) :=
          Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
        rw [heq]; exact hsum
      · calc ∑ σ ∈ Finset.univ, |(if κ σ = c' ∧ pm (rep σ) i' = i then (1 : ℤ) else 0)|
            ≤ ∑ _σ ∈ (Finset.univ : Finset X.G), (1 : ℤ) := Finset.sum_le_sum fun σ _ => by split_ifs <;> simp
          _ ≤ 2 ^ s := by simpa using (show (Fintype.card X.G : ℤ) ≤ 2 ^ s by exact_mod_cast hG2)
    have hPF := hP N X φ s₃ F hφ hFS
    have hPF2 := hPF hFL
    obtain ⟨⟨P, hPl, hPe⟩, -⟩ := hPF2
    refine ⟨P, oEnt_low hPl norms_le_uniformBound, fun τ => ?_⟩
    have hτu : τ (Polynomial.aeval x u) = Polynomial.aeval x u := hfix τ _ ⟨_, hu₀⟩
    have hτP : ∀ Q : MvPolynomial Bool ℤ,
        τ (MvPolynomial.aeval (cond · ϑ x) Q) = MvPolynomial.aeval (cond · (τ ϑ) x) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on
      next c => simp [MvPolynomial.aeval_C, algebraMap_int_eq, map_intCast]
      next q q' hq hq' => simp only [map_add, hq, hq']
      next q bb hq =>
      simp only [map_mul, hq, MvPolynomial.aeval_X]
      cases bb
      · simp [hfix τ x hx]
      · rfl
    have hsumeq : (∑ σ, if κ σ = res τ * c' ∧ pm (rep σ) i' = i then φ ((mv σ cz).1 (b g')) * φ (σ.1 E) else 0) =
        φ d' * sheetSumMatrix κ mv (fun σ => pm (rep σ)) (fun σ y => φ (σ.1 (b y)))
          (oJ d₀ o a e (fun (σ : X.G) y => towerPadicTaylorSeries X φ (σ.1 (b' y))) (towerPadicTaylorSeries X φ α) (fun i => φ (X.y i)) w)
          (res τ) (((i, a'), m, g'), c', j) ((i', z'), cz) := by
      dsimp only [sheetSumMatrix]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs
      · rw [hEe σ]; ring
      · simp
    calc MvPolynomial.aeval (cond · (τ ϑ) x) P = τ (MvPolynomial.aeval (cond · ϑ x) P) := (hτP P).symm
      _ = τ (Polynomial.aeval x u ^ (s₃ + 1) * φ F) := by rw [hPe]
      _ = Polynomial.aeval x u ^ (s₃ + 1) * τ (φ F) := by rw [map_mul, map_pow, hτu]
      _ = Polynomial.aeval x u ^ (s₃ + 1) * (φ d' * sheetSumMatrix κ mv (fun σ => pm (rep σ)) (fun σ y => φ (σ.1 (b y)))
          (oJ d₀ o a e (fun (σ : X.G) y => towerPadicTaylorSeries X φ (σ.1 (b' y))) (towerPadicTaylorSeries X φ α) (fun i => φ (X.y i)) w)
          (res τ) (((i, a'), m, g'), c', j) ((i', z'), cz)) := by rw [hFτ τ, hsumeq]
      _ = _ := (mul_assoc _ _ _).symm

end MumfordTateTateForms.LU
