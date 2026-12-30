import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Module (finrank)

namespace RiemannRochPlaces

variable {X : Type}

private lemma degree_nonneg_of_nonneg {A : X →₀ ℤ} (hA : 0 ≤ A) : 0 ≤ A.degree := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_nonneg fun i _ => hA i

private lemma apply_le_degree_of_nonneg {A : X →₀ ℤ} (hA : 0 ≤ A) (P : X) : A P ≤ A.degree := by
  classical
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ A.support
  · exact Finset.single_le_sum (f := fun i => A i) (fun i _ => hA i) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun i _ => hA i

private lemma eq_zero_of_nonneg_of_degree_eq_zero {A : X →₀ ℤ} (hA : 0 ≤ A) (h : A.degree = 0) :
    A = 0 := by
  ext P
  have h1 := apply_le_degree_of_nonneg hA P
  have h2 : 0 ≤ A P := hA P
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

private lemma le_add_single (D : X →₀ ℤ) (P : X) {n : ℤ} (hn : 0 ≤ n) :
    D ≤ D + Finsupp.single P n := fun Q => by
  classical
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

variable [UptoPlaces] {F : Type} [Field F] [Algebra ℂ F] (V : Places F X)

private lemma l_add_single_sub_le [Nonempty X] {K : X →₀ ℤ}
    (h2 : ∀ P, V.L (K + Finsupp.single P 1) ≤ V.L K) (D : X →₀ ℤ) (P : X) :
    (V.l (D + Finsupp.single P 1) : ℤ) - V.l (K - (D + Finsupp.single P 1)) ≤
      V.l D - V.l (K - D) + 1 := by
  have a1 := V.l_add_single D P
  have a2 := V.l_add_single (K - (D + Finsupp.single P 1)) P
  have e2 : K - (D + Finsupp.single P 1) + Finsupp.single P 1 = K - D := by abel
  rw [e2] at a2
  have a3 := V.l_mono (le_add_single D P zero_le_one)
  have a4 := V.l_mono (le_add_single (K - (D + Finsupp.single P 1)) P zero_le_one)
  rw [e2] at a4
  by_contra hc
  have hb : V.l (D + Finsupp.single P 1 - Finsupp.single P 1) < V.l (D + Finsupp.single P 1) := by
    rw [add_sub_cancel_right]; omega
  have hd : V.l (K - D - Finsupp.single P 1) < V.l (K - D) := by
    rw [sub_sub]; omega
  obtain ⟨f, hf, hf1, hf2⟩ := (V.l_lt_iff P).1 hb
  obtain ⟨h, hh, hh1, hh2⟩ := (V.l_lt_iff P).1 hd
  have hm := V.mul_mem_L (V.mem_L.2 (Or.inr hf1)) (V.mem_L.2 (Or.inr hh1))
  have e3 : D + Finsupp.single P 1 + (K - D) = K + Finsupp.single P 1 := by abel
  rw [e3] at hm
  rcases V.mem_L.1 (h2 P hm) with h0 | h0
  · exact mul_ne_zero hf hh h0
  · have h4 : (0 : X →₀ ℤ) P ≤ (V.dv (f * h) + K) P := h0 P
    rw [V.mul f h hf hh] at h4
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at hf2 hh2 h4
    omega

private lemma defect_antitone [Nonempty X] {K : X →₀ ℤ}
    (h2 : ∀ P, V.L (K + Finsupp.single P 1) ≤ V.L K) :
    ∀ n : ℕ, ∀ D E : X →₀ ℤ, D ≤ E → (E - D).degree = n →
      (V.l E : ℤ) - V.l (K - E) - E.degree ≤ V.l D - V.l (K - D) - D.degree
  | 0, D, E, hle, hn => by
    have h0 : E - D = 0 :=
      eq_zero_of_nonneg_of_degree_eq_zero (fun Q => by simpa using hle Q) (by simpa using hn)
    rw [sub_eq_zero.1 h0]
  | n + 1, D, E, hle, hn => by
    classical
    obtain ⟨P, hP⟩ : ∃ P, D P < E P := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      have h0 : E - D = 0 := by
        ext Q
        have := hle Q
        have := hc Q
        simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
        omega
      rw [h0, map_zero] at hn
      omega
    have hE : E - Finsupp.single P 1 + Finsupp.single P 1 = E := sub_add_cancel _ _
    have hle' : D ≤ E - Finsupp.single P 1 := fun Q => by
      have := hle Q
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with hQ
      · subst hQ; omega
      · omega
    have hn' : (E - Finsupp.single P 1 - D).degree = (n : ℤ) := by
      rw [map_sub, map_sub, Finsupp.degree_single]
      rw [map_sub] at hn
      push_cast at hn
      omega
    have i1 := defect_antitone h2 n D _ hle' hn'
    have i2 := l_add_single_sub_le V h2 (E - Finsupp.single P 1) P
    rw [hE] at i2
    have i3 : E.degree = (E - Finsupp.single P 1).degree + 1 := by
      rw [map_sub, Finsupp.degree_single]; ring
    omega

private lemma defect_anti [Nonempty X] {K : X →₀ ℤ}
    (h2 : ∀ P, V.L (K + Finsupp.single P 1) ≤ V.L K) {D E : X →₀ ℤ} (hle : D ≤ E) :
    (V.l E : ℤ) - V.l (K - E) - E.degree ≤ V.l D - V.l (K - D) - D.degree := by
  have h0 : 0 ≤ E - D := fun Q => by
    have := hle Q
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  exact defect_antitone V h2 _ D E hle (Int.toNat_of_nonneg (degree_nonneg_of_nonneg h0)).symm

private lemma degree_le_l_add [Infinite X] {g : ℕ}
    (h1 : ∀ D : X →₀ ℤ, D.degree = g → 0 < V.l D) :
    ∀ n : ℕ, ∀ D : X →₀ ℤ, V.l D = n → D.degree ≤ n + g - 1
  | 0, D, hD => by
    by_contra hc
    obtain ⟨P⟩ := (inferInstance : Nonempty X)
    have hle : D - Finsupp.single P (D.degree - g) ≤ D := fun Q => by
      classical
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have i1 := V.l_mono hle
    have i2 := h1 (D - Finsupp.single P (D.degree - g))
      (by rw [map_sub, Finsupp.degree_single]; ring)
    omega
  | n + 1, D, hD => by
    obtain ⟨f, hf, hf1⟩ := V.l_pos_iff.1 (by omega : 0 < V.l D)
    obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset (V.dv f + D).support
    have hz : V.dv f P + D P = 0 := by simpa using hP
    have hlt := (V.l_lt_iff P).2 ⟨f, hf, hf1, hz⟩
    have hs := V.l_add_single (D - Finsupp.single P 1) P
    rw [sub_add_cancel] at hs
    have i1 := degree_le_l_add h1 n (D - Finsupp.single P 1) (by omega)
    rw [map_sub, Finsupp.degree_single] at i1
    push_cast
    omega

private lemma riemannRoch_of_forall [Infinite X] {g : ℕ} (hg : 0 < g) (K : X →₀ ℤ)
    (h1 : ∀ D : X →₀ ℤ, D.degree = g → 0 < V.l D)
    (h2 : ∀ P, V.L (K + Finsupp.single P 1) ≤ V.L K) (h3 : V.l K = g) :
    V.PlacesRiemannRoch g K := by
  obtain ⟨P⟩ := (inferInstance : Nonempty X)
  have low : ∀ D : X →₀ ℤ, 1 - (g : ℤ) ≤ V.l D - V.l (K - D) - D.degree := by
    intro D
    obtain ⟨N, hN, hKN⟩ : ∃ N : ℤ, 0 ≤ N ∧ (K - D).degree < N :=
      ⟨max 0 (K - D).degree + 1, by omega, by omega⟩
    have hle := le_add_single D P hN
    have h0 : V.l (K - (D + Finsupp.single P N)) = 0 := by
      show finrank ℂ (V.L _) = 0
      rw [V.L_eq_bot, finrank_bot]
      rw [map_sub, map_add, Finsupp.degree_single]
      rw [map_sub] at hKN
      omega
    have i1 := defect_anti V h2 hle
    have i2 := degree_le_l_add V h1 _ (D + Finsupp.single P N) rfl
    rw [h0, map_add, Finsupp.degree_single] at i1
    rw [map_add, Finsupp.degree_single] at i2
    push_cast at i1
    omega
  have sum : ∀ D : X →₀ ℤ, ((V.l D : ℤ) - V.l (K - D) - D.degree) +
      ((V.l (K - D) : ℤ) - V.l (K - (K - D)) - (K - D).degree) = -K.degree := by
    intro D
    rw [sub_sub_cancel, map_sub]
    ring
  obtain ⟨f, hf, hf1⟩ := V.l_pos_iff.1 (by omega : 0 < V.l K)
  have hK' : (0 : X →₀ ℤ) ≤ K + V.dv f := by rwa [add_comm]
  have i1 := defect_anti V h2 hK'
  have e1 : K - (K + V.dv f) = 0 + V.dv f⁻¹ := by rw [V.places_divisor_inv]; abel
  rw [e1, V.places_riemannRochDim_add_divisor (inv_ne_zero hf), V.places_riemannRochDim_add_divisor hf, map_add, V.deg, add_zero, sub_zero,
    map_zero, V.l_zero] at i1
  have i2 := low K
  have i3 := sum 0
  rw [sub_self, V.l_zero] at i2
  simp only [sub_zero, sub_self, map_zero, V.l_zero] at i3
  refine ⟨by omega, fun D => ?_⟩
  have j1 := low D
  have j2 := low (K - D)
  have j3 := sum D
  omega

private lemma riemannRoch_large_degree [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) {D : X →₀ ℤ}
    (hD : 2 * (g : ℤ) - 2 < D.degree) :
    (V.l D : ℤ) = D.degree + 1 - g := by
  have h0 : V.l (K - D) = 0 := by
    show finrank ℂ (V.L _) = 0
    rw [V.L_eq_bot, finrank_bot]
    rw [map_sub, h.1]
    omega
  rw [h.2 D, h0]
  ring

private lemma riemannRoch_dim_canonical [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) : V.l K = g := by
  have := h.2 K
  rw [sub_self, V.l_zero, h.1] at this
  omega

private lemma riemannRoch_equiv_canonical [Nonempty X] {g : ℕ} {K D : X →₀ ℤ} (h : V.PlacesRiemannRoch g K)
    (hD : D.degree = 2 * g - 2) (hl : g ≤ V.l D) :
    ∃ f ≠ 0, V.dv f + K = D := by
  have i1 := h.2 D
  rw [hD] at i1
  obtain ⟨f, hf, hf1⟩ := V.l_pos_iff.1 (by omega : 0 < V.l (K - D))
  refine ⟨f, hf, ?_⟩
  have h0 := eq_zero_of_nonneg_of_degree_eq_zero hf1
    (by rw [map_add, map_sub, V.deg, h.1, hD]; ring)
  rw [← sub_eq_zero, ← h0]
  abel

private lemma strong_approximation_of_riemannRoch [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) (D : X →₀ ℤ)
    (T : Finset X) (R : X) (hR : R ∉ T) :
    ∃ f ≠ 0, (∀ P ∈ T, V.dv f P = D P) ∧ ∀ P ≠ R, D P ≤ V.dv f P := by
  classical
  set E : X →₀ ℤ := Finsupp.single R (2 * (g : ℤ) + D.degree + 1) - D with hE
  have hdeg : E.degree = 2 * g + 1 := by
    rw [hE, map_sub, Finsupp.degree_single]; ring
  have hlE := riemannRoch_large_degree V h (D := E) (by omega)
  have hlP : ∀ P, (V.l (E - Finsupp.single P 1) : ℤ) = 2 * g + 1 - 1 + 1 - g := fun P => by
    rw [riemannRoch_large_degree V h (by rw [map_sub, Finsupp.degree_single]; omega), map_sub,
      Finsupp.degree_single, hdeg]
  have := V.finite_L E
  let p : Option T → Submodule ℂ (V.L E) := fun o => match o with
    | none => ⊥
    | some P => (V.L (E - Finsupp.single P.1 1)).comap (V.L E).subtype
  have hne : ∀ o, p o ≠ ⊤ := by
    rintro (_ | P) ho
    · have : Nontrivial (V.L E) := Module.nontrivial_of_finrank_pos (R := ℂ)
        (by change 0 < V.l E; omega)
      exact bot_ne_top ho
    · have hle : V.L E ≤ V.L (E - Finsupp.single P.1 1) := Submodule.comap_subtype_eq_top.1 ho
      have := V.finite_L (E - Finsupp.single P.1 1)
      have := Submodule.finrank_mono hle
      change V.l E ≤ V.l (E - Finsupp.single P.1 1) at this
      have := hlP P.1
      omega
  obtain ⟨x, hx⟩ : ∃ x : V.L E, ∀ o, x ∉ p o := by
    by_contra hc
    push Not at hc
    obtain ⟨o, ho⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p)
      (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hc x))
    exact hne o ho
  have hx0 : (x : F) ≠ 0 := by
    have := hx none
    simp only [p, Submodule.mem_bot] at this
    exact fun h0 => this (Subtype.ext h0)
  have hf1 : 0 ≤ V.dv (x : F) + E := (V.mem_L.1 x.2).resolve_left hx0
  have hRE : ∀ P, P ≠ R → E P = - D P := fun P hP => by
    simp [hE, Ne.symm hP]
  refine ⟨x, hx0, fun P hP => ?_, fun P hP => ?_⟩
  · have hPR : P ≠ R := fun e => hR (e ▸ hP)
    have hnot : ¬ (0 ≤ V.dv (x : F) + (E - Finsupp.single P 1)) := fun h0 =>
      hx (some ⟨P, hP⟩) (by simp only [p, Submodule.mem_comap]; exact V.mem_L.2 (Or.inr h0))
    by_contra hc
    apply hnot
    intro Q
    have i1 : 0 ≤ V.dv (x : F) Q + E Q := by simpa using hf1 Q
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply,
      Finsupp.coe_zero, Pi.zero_apply]
    split_ifs with hQ
    · subst hQ
      rw [hRE P hPR] at i1 ⊢
      omega
    · omega
  · have i1 : 0 ≤ V.dv (x : F) P + E P := by simpa using hf1 P
    rw [hRE P hP] at i1
    omega

end RiemannRochPlaces

open RiemannRochPlaces in
theorem riemannRochLemmas_holds : RiemannRochLemmasOf := by
  intro _
  exact ⟨fun V _ _ hg K h1 h2 h3 => riemannRoch_of_forall V hg K h1 h2 h3,
    fun V _ _ _ _ h hD => riemannRoch_large_degree V h hD,
    fun V _ _ _ h => riemannRoch_dim_canonical V h,
    fun V _ _ _ _ h hD hl => riemannRoch_equiv_canonical V h hD hl,
    fun V _ _ _ h D T R hR => strong_approximation_of_riemannRoch V h D T R hR⟩

end AbcNumberFields.Torelli
