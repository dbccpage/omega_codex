import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumsVandermonde

open Filter
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeMultisetLimits
open GeneralLinearForms.EisensteinSums

def cf {X : Type} (m : Multiset X) : X →₀ ℂ := (m.map (fun x => Finsupp.single x (1 : ℂ))).sum

lemma countFinsupp_apply {X : Type} [DecidableEq X] (m : Multiset X) (x : X) : cf m x = (m.count x : ℂ) := by
  induction m using Multiset.induction_on with
  | empty => simp [cf]
  | cons a m ih =>
    have h : cf (a ::ₘ m) = Finsupp.single a 1 + cf m := by simp [cf]
    rw [h, Finsupp.add_apply, ih, Multiset.count_cons, Finsupp.single_apply]
    by_cases hx : a = x
    · subst hx; simp [add_comm]
    · have hx' : ¬ x = a := fun e => hx e.symm
      simp [hx, hx']

lemma linearCombination_countFinsupp {X P : Type} (φ : X → P → ℂ) (m : Multiset X) :
    Finsupp.linearCombination ℂ φ (cf m) = sm φ m := by
  unfold cf sm
  rw [map_multiset_sum, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  simp

lemma pow_act {X P I : Type} {φ : X → P → ℂ} {ξ : I → P → ℂ} {T : I → Equiv.Perm X}
    (h : ∀ g x, φ (T g x) = ξ g * φ x) (g : I) (j : ℕ) (x : X) :
    φ ((T g ^ j) x) = ξ g ^ j * φ x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih, pow_succ', mul_assoc]

lemma lc_map {X P I : Type} {φ : X → P → ℂ} {ξ : I → P → ℂ} {T : I → Equiv.Perm X}
    (h : ∀ g x, φ (T g x) = ξ g * φ x) (g : I) (j : ℕ) (a : X →₀ ℂ) :
    Finsupp.linearCombination ℂ φ (Finsupp.mapDomain (T g ^ j) a)
      = ξ g ^ j * Finsupp.linearCombination ℂ φ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb, mul_add]
  | single x c =>
    rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, pow_act h, mul_smul_comm]

lemma fin_j {X : Type} (R : Equiv.Perm X) (hR : ∀ x, ∀ n : ℕ, 0 < n → (R ^ n) x ≠ x)
    (a : X →₀ ℂ) (x : X) : ∀ᶠ j : ℕ in cofinite, a ((R ^ j).symm x) = 0 := by
  have inj : Function.Injective (fun j : ℕ => (R ^ j).symm x) := by
    have key : ∀ j k : ℕ, j < k → (R ^ j).symm x ≠ (R ^ k).symm x := by
      intro j k hjk e
      have h1 : (R ^ k) ((R ^ j).symm x) = x := by rw [e]; simp
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
      have h2 : R ^ (j + d + 1) = R ^ (d + 1) * R ^ j := by rw [← pow_add]; congr 1; omega
      rw [h2, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at h1
      exact hR x (d + 1) (Nat.succ_pos d) h1
    intro j k e
    rcases lt_trichotomy j k with h | h | h
    · exact absurd e (key j k h)
    · exact h
    · exact absurd e.symm (key k j h)
  have hf : ((fun j : ℕ => (R ^ j).symm x) ⁻¹' (a.support : Set X)).Finite :=
    Set.Finite.preimage inj.injOn a.support.finite_toSet
  refine (Filter.eventually_cofinite.2 (hf.subset ?_))
  intro j hj
  simpa using hj

theorem main : PowerSumsInInvariantSubmodule → St_co → St_lim := by
  intro hlg hco X P I _ φ ξ ψ T o 𝒰 Z U hA ho hFr h𝒰 hZ hU
  obtain ⟨hind, hact⟩ := hA
  have hTo : T o = 1 := by
    ext x
    apply hind.injective
    rw [hact, ho, one_mul]; rfl
  have hW : ∀ g, ∀ w ∈ Submodule.span ℂ (Set.range φ), ξ g * w ∈ Submodule.span ℂ (Set.range φ) := by
    intro g w hw
    rw [← Finsupp.range_linearCombination] at hw ⊢
    obtain ⟨a, rfl⟩ := hw
    exact ⟨Finsupp.mapDomain (⇑(T g ^ 1)) a, by rw [lc_map hact, pow_one]⟩
  have hmem : ∀ j : ℕ, ∑ g, ξ g ^ j * ψ g ∈ Submodule.span ℂ (Set.range φ) := by
    intro j
    rw [← hZ j, ← linearCombination_countFinsupp, ← Finsupp.range_linearCombination]
    exact ⟨_, rfl⟩
  have hAg : ∀ g, ∃ a : X →₀ ℂ, Finsupp.linearCombination ℂ φ a = DifferenceProduct ξ * ψ g := by
    intro g
    have := hlg P I ξ ψ _ hW hmem g
    rw [← Finsupp.range_linearCombination] at this
    exact this
  choose A hAeq using hAg
  obtain ⟨D, hD, hloc⟩ := hco X P I φ ξ T ⟨hind, hact⟩
  have hDZ : ∀ j, D (cf (Z j)) = ∑ g, Finsupp.mapDomain (T g ^ j) (A g) := by
    intro j
    apply hind
    rw [hD, linearCombination_countFinsupp, hZ j, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [lc_map hact, hAeq, mul_left_comm]
  have hDU : D (cf U) = A o := by
    ext x
    obtain ⟨s, hs⟩ := hloc x
    have e1 : ∀ᶠ j in (𝒰 : Filter ℕ), D (cf (Z j)) x = D (cf U) x := by
      have : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ y ∈ s, (Z j).count y = U.count y :=
        (Filter.eventually_all_finset s).2 (fun y _ => hU y)
      filter_upwards [this] with j hj
      apply hs
      intro y hy
      rw [countFinsupp_apply, countFinsupp_apply, hj y hy]
    have e2 : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ g, g ≠ o → A g ((T g ^ j).symm x) = 0 := by
      rw [Filter.eventually_all]
      intro g
      by_cases hg : g = o
      · exact Filter.Eventually.of_forall (fun _ h => absurd hg h)
      · have := h𝒰 (fin_j (T g) (fun y n hn => by
          have := hFr g hg y n hn
          rwa [hTo, one_pow, Equiv.Perm.one_apply] at this) (A g) x)
        filter_upwards [this] with j hj _ using hj
    obtain ⟨j, h1, h2⟩ := (e1.and e2).exists
    rw [← h1, hDZ, Finsupp.finsetSum_apply, Finset.sum_eq_single o]
    · rw [hTo, one_pow]; simp [Equiv.Perm.one_def]
    · intro g _ hg
      rw [Finsupp.mapDomain_equiv_apply]
      exact h2 g hg
    · intro h; exact absurd (Finset.mem_univ o) h
  rw [← linearCombination_countFinsupp, ← hD, hDU, hAeq]

end GeneralLinearForms.Proofs₂.SatakeMultisetLimits
