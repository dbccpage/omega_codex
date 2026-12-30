import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.SolvableQuotient

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch

noncomputable section

attribute [-instance] UniformSpace.Completion.instSMul

variable {p : ℕ} [Fact p.Prime]

def isPrimeCyclicChain (A U : Subgroup (baseGaloisGroup p)) (k : ℕ) (H : ℕ → Subgroup (baseGaloisGroup p))
    (σ : ℕ → baseGaloisGroup p) (m : ℕ → ℕ) : Prop :=
  H 0 = A ∧ H k = U ∧
    ∀ i < k, (m i).Prime ∧ isCyclicQuotientBy p (H i) (H (i + 1)) (σ i) (m i) ∧ σ i ∉ H (i + 1)

theorem exists_isPrimeCyclicChain_succ {A U' U : Subgroup (baseGaloisGroup p)} {k : ℕ} {H : ℕ → Subgroup (baseGaloisGroup p)}
    {σ : ℕ → baseGaloisGroup p} {m : ℕ → ℕ} (hC : isPrimeCyclicChain A U' k H σ m) {g : baseGaloisGroup p} {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hs : isCyclicQuotientBy p U' U g ℓ) (hg : g ∉ U) :
    ∃ H' σ' m', isPrimeCyclicChain A U (k + 1) H' σ' m' := by
  obtain ⟨h0, hk, hst⟩ := hC
  refine ⟨fun i => if i ≤ k then H i else U, fun i => if i < k then σ i else g,
    fun i => if i < k then m i else ℓ, ?_, ?_, ?_⟩
  · simp only [Nat.zero_le, if_true]; exact h0
  · simp only [show ¬ (k + 1 ≤ k) by omega, if_false]
  · intro i hi
    by_cases hik : i < k
    · simp only [hik, if_true, show i ≤ k by omega, show i + 1 ≤ k by omega]
      exact hst i hik
    · have hi' : i = k := by omega
      subst hi'
      simp only [lt_irrefl, if_false, le_refl, if_true, show ¬ (i + 1 ≤ i) by omega]
      rw [hk]
      exact ⟨hℓ, hs, hg⟩

section Step

variable {A B : Subgroup (baseGaloisGroup p)} (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ B)

include hcomm in
theorem conj_mem_intermediate_subgroup {U : Subgroup (baseGaloisGroup p)} (hBU : B ≤ U) {a u : baseGaloisGroup p} (ha : a ∈ A)
    (hUA : U ≤ A) (hu : u ∈ U) : a * u * a⁻¹ ∈ U := by
  have h1 := hBU (hcomm a ha u (hUA hu))
  have e : a * u * a⁻¹ = (a * u * a⁻¹ * u⁻¹) * u := by group
  rw [e]; exact U.mul_mem h1 hu

def cyclicExtensionSubgroup (U : Subgroup (baseGaloisGroup p)) (g : baseGaloisGroup p)
    (hconj : ∀ j : ℕ, ∀ u ∈ U, (g ^ j)⁻¹ * u * g ^ j ∈ U) {ℓ : ℕ} (hpos : 0 < ℓ)
    (hgℓ : g ^ ℓ ∈ U) :
    Subgroup (baseGaloisGroup p) where
  carrier := {τ | ∃ j : ℕ, (g ^ j)⁻¹ * τ ∈ U}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro τ1 τ2 ⟨j1, h1⟩ ⟨j2, h2⟩
    refine ⟨j1 + j2, ?_⟩
    have e : (g ^ (j1 + j2))⁻¹ * (τ1 * τ2) =
        ((g ^ j2)⁻¹ * ((g ^ j1)⁻¹ * τ1) * g ^ j2) * ((g ^ j2)⁻¹ * τ2) := by
      rw [pow_add]; group
    rw [e]
    exact U.mul_mem (hconj j2 _ h1) h2
  inv_mem' := by
    rintro τ ⟨j, h⟩
    refine ⟨(ℓ - 1) * j, ?_⟩
    have hgl : (g ^ (ℓ * j))⁻¹ ∈ U := U.inv_mem (by rw [pow_mul]; exact U.pow_mem hgℓ j)
    have hc := hconj ((ℓ - 1) * j) _ (U.inv_mem h)
    have e : (g ^ ((ℓ - 1) * j))⁻¹ * τ⁻¹ =
          ((g ^ ((ℓ - 1) * j))⁻¹ * ((g ^ j)⁻¹ * τ)⁻¹ * g ^ ((ℓ - 1) * j)) *
            (g ^ (ℓ * j))⁻¹ := by
        have : ℓ * j = (ℓ - 1) * j + j := by
          have : ℓ = (ℓ - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        rw [this, pow_add]; group
    rw [e]
    exact U.mul_mem hc hgl

end Step

theorem exists_isPrimeCyclicChain_refine {A B N : Subgroup (baseGaloisGroup p)} (hBA : B ≤ A) (hNB : N ≤ B)
    (hA0 : A ≤ cyclotomicCharKer p) (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ B)
    {S : Finset (baseGaloisGroup p)} (hS : ∀ g ∈ cyclotomicCharKer p, ∃ s ∈ S, s⁻¹ * g ∈ N)
    (hchA : ∃ k H σ m, isPrimeCyclicChain (cyclotomicCharKer p) A k H σ m) :
    ∃ k H σ m, isPrimeCyclicChain (cyclotomicCharKer p) B k H σ m := by
  classical
  let μ : Subgroup (baseGaloisGroup p) → ℕ := fun V => (S.filter (fun s => s ∈ A ∧ s ∉ V)).card
  suffices key : ∀ n, ∀ U : Subgroup (baseGaloisGroup p), μ U = n → B ≤ U → U ≤ A →
      ∃ k H σ m, isPrimeCyclicChain (cyclotomicCharKer p) U k H σ m from key _ B rfl le_rfl hBA
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hμ hBU hUA
  by_cases hAU : A ≤ U
  · have : U = A := le_antisymm hUA hAU
    rw [this]; exact hchA
  obtain ⟨g, hgA, hgU⟩ : ∃ g ∈ A, g ∉ U := by
    by_contra h; push Not at h; exact hAU h
  have hrep : ∀ i : ℕ, ∃ s ∈ S, s⁻¹ * g ^ i ∈ N := fun i => hS _ (hA0 (A.pow_mem hgA i))
  choose f hfS hfN using hrep
  obtain ⟨i1, hi1, i2, hi2, hne, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (S.card + 1)) (t := S) (by simp) (fun i _ => hfS i)
  have hpow : ∃ n, 0 < n ∧ g ^ n ∈ U := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨i2 - i1, by omega, hBU (hNB ?_)⟩
      have e : g ^ (i2 - i1) = ((f i1)⁻¹ * g ^ i1)⁻¹ * ((f i2)⁻¹ * g ^ i2) := by
        rw [hfe]
        have : i2 = i1 + (i2 - i1) := by omega
        conv_rhs => rw [this, pow_add]
        group
      rw [e]; exact N.mul_mem (N.inv_mem (hfN i1)) (hfN i2)
    · refine ⟨i1 - i2, by omega, hBU (hNB ?_)⟩
      have e : g ^ (i1 - i2) = ((f i2)⁻¹ * g ^ i2)⁻¹ * ((f i1)⁻¹ * g ^ i1) := by
        rw [hfe]
        have : i1 = i2 + (i1 - i2) := by omega
        conv_rhs => rw [this, pow_add]
        group
      rw [e]; exact N.mul_mem (N.inv_mem (hfN i2)) (hfN i1)
  set n0 := Nat.find hpow with hn0
  obtain ⟨hn0pos, hn0U⟩ := Nat.find_spec hpow
  have hn01 : n0 ≠ 1 := by
    intro h; apply hgU; have := hn0U; rw [← hn0, h, pow_one] at this; exact this
  set ℓ := Nat.minFac n0 with hℓ
  have hℓp : ℓ.Prime := Nat.minFac_prime hn01
  have hℓd : ℓ ∣ n0 := Nat.minFac_dvd n0
  set d := n0 / ℓ with hd
  have hdℓ : d * ℓ = n0 := Nat.div_mul_cancel hℓd
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, zero_mul] at hdℓ; omega
    · exact h
  have hdn : d < n0 := by
    have := hℓp.two_le
    nlinarith
  set g' := g ^ d with hg'
  have hg'A : g' ∈ A := A.pow_mem hgA d
  have hg'U : g' ∉ U := fun h => Nat.find_min hpow hdn ⟨hd0, h⟩
  have hg'ℓ : g' ^ ℓ ∈ U := by rw [hg', ← pow_mul, hdℓ]; exact hn0U
  have hconj : ∀ j : ℕ, ∀ u ∈ U, (g' ^ j)⁻¹ * u * g' ^ j ∈ U := by
    intro j u hu
    have := conj_mem_intermediate_subgroup hcomm hBU (A.inv_mem (A.pow_mem hg'A j)) hUA hu
    rwa [inv_inv] at this
  set U' := cyclicExtensionSubgroup U g' hconj hℓp.pos hg'ℓ with hU'
  have hUU' : U ≤ U' := fun u hu => ⟨0, by simpa using hu⟩
  have hg'U' : g' ∈ U' := ⟨1, by simp⟩
  have hU'A : U' ≤ A := by
    rintro τ ⟨j, hj⟩
    have e : τ = g' ^ j * ((g' ^ j)⁻¹ * τ) := by group
    rw [e]; exact A.mul_mem (A.pow_mem hg'A j) (hUA hj)
  have hcyc : isCyclicQuotientBy p U' U g' ℓ := by
    refine ⟨hUU', hg'U', hg'ℓ, fun x hx h hh => conj_mem_intermediate_subgroup hcomm hBU (hU'A hx) hUA hh, ?_⟩
    rintro τ ⟨j, hj⟩
    refine ⟨j % ℓ, Nat.mod_lt _ hℓp.pos, ?_⟩
    have hj' : g' ^ j = g' ^ (j % ℓ) * g' ^ (ℓ * (j / ℓ)) := by rw [← pow_add, Nat.mod_add_div]
    have e : (g' ^ (j % ℓ))⁻¹ * τ = g' ^ (ℓ * (j / ℓ)) * ((g' ^ j)⁻¹ * τ) := by
      rw [hj', mul_inv_rev]; group
    rw [e, pow_mul]; exact U.mul_mem (U.pow_mem hg'ℓ _) hj
  obtain ⟨s, hsS, hsN⟩ := hS g' (hA0 hg'A)
  have hsU : s⁻¹ * g' ∈ U := hBU (hNB hsN)
  have hsA : s ∈ A := by
    have e : s = g' * (s⁻¹ * g')⁻¹ := by group
    rw [e]; exact A.mul_mem hg'A (A.inv_mem (hUA hsU))
  have hsnU : s ∉ U := fun h => hg'U (by
    have e : g' = s * (s⁻¹ * g') := by group
    rw [e]; exact U.mul_mem h hsU)
  have hsU' : s ∈ U' := by
    have e : s = g' * (s⁻¹ * g')⁻¹ := by group
    rw [e]; exact U'.mul_mem hg'U' (U'.inv_mem (hUU' hsU))
  have hlt : μ U' < μ U := by
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1, fun hxU => hx.2.2 (hUU' hxU)⟩
    · have : s ∈ S.filter (fun s => s ∈ A ∧ s ∉ U') := h (by simp [hsS, hsA, hsnU])
      simp only [Finset.mem_filter] at this
      exact this.2.2 hsU'
  obtain ⟨k, H, σ, m, hC⟩ := ih (μ U') (hμ ▸ hlt) U' rfl (hBU.trans hUU') hU'A
  obtain ⟨H', σ', m', hC'⟩ := exists_isPrimeCyclicChain_succ hC hℓp hcyc hg'U
  exact ⟨k + 1, H', σ', m', hC'⟩

theorem chainM_of (h : existsSolvableQuotient p) : existsChainToFixer p := by
  intro H1 hH1
  obtain ⟨M, N, r, K, hN, hNH1, ⟨S, hS⟩, hK0, hKr, hK⟩ := h H1 hH1
  have hKN : ∀ j ≤ r, N ≤ K j := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => rw [hKr]
    | of_succ j hjr ih => exact ih.trans (hK j hjr).1
  have hKleCycloKer : ∀ j ≤ r, K j ≤ cyclotomicCharKer p := by
    intro j hj
    induction j with
    | zero => rw [hK0]
    | succ j ih => exact (hK j (by omega)).1.trans (ih (by omega))
  have hch : ∀ j ≤ r, ∃ k H σ m, isPrimeCyclicChain (cyclotomicCharKer p) (K j) k H σ m := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨0, fun _ => cyclotomicCharKer p, fun _ => 1, fun _ => 2, rfl, by rw [hK0], ?_⟩
      intro i hi; omega
    | succ j ih =>
      exact exists_isPrimeCyclicChain_refine (hK j (by omega)).1 (hKN (j + 1) hj) (hKleCycloKer j (by omega))
        (hK j (by omega)).2 hS (ih (by omega))
  obtain ⟨k, H, σ, m, h0, hk, hst⟩ := hch r le_rfl
  refine ⟨M, k, H, σ, m, h0, ?_, ?_, hst⟩
  · rw [hk, hKr]; exact hNH1
  · intro g; rw [hk, hKr]; exact hN g

theorem chainC_of_solv (h : existsSolvableQuotient p) : existsPrimeIndexChain p :=
  chainC_of (chainM_of h)

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
