import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.PowerSeriesSubstitution

open MvPowerSeries

variable {ι σ τ k : Type} [Field k]

def Low (n : ℕ) (f : MvPowerSeries τ k) : Prop := ∀ e : τ →₀ ℕ, e.degree < n → coeff e f = 0

theorem Low.zero (n : ℕ) : Low n (0 : MvPowerSeries τ k) := fun _ _ => map_zero _

theorem Low.mono {m n : ℕ} {f : MvPowerSeries τ k} (h : Low n f) (le : m ≤ n) : Low m f :=
  fun e he => h e (lt_of_lt_of_le he le)

theorem low_one {f : MvPowerSeries τ k} (h : constantCoeff f = 0) : Low 1 f := by
  intro e he
  have : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by omega)
  subst this
  simpa using h

theorem Low.add {n : ℕ} {f g : MvPowerSeries τ k} (hf : Low n f) (hg : Low n g) : Low n (f + g) := by
  intro e he
  simp [hf e he, hg e he]

theorem Low.mul {m n : ℕ} {f g : MvPowerSeries τ k} (hf : Low m f) (hg : Low n g) :
    Low (m + n) (f * g) := by
  classical
  intro e he
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = e := by simpa using hx
  have hd : x.1.degree + x.2.degree = e.degree := by rw [← map_add, hx']
  rcases lt_or_ge x.1.degree m with h | h
  · simp [hf _ h]
  · have h2 : x.2.degree < n := by omega
    simp [hg _ h2]

theorem low_prod (a : σ → MvPowerSeries τ k) (ha : ∀ s, constantCoeff (a s) = 0) (d : σ →₀ ℕ) :
    Low d.degree (d.prod fun s m => a s ^ m) := by
  induction d using Finsupp.induction with
  | zero => intro e he; simp at he
  | single_add s m d hs hm ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun s m => a s ^ m) (pow_zero _), map_add,
      Finsupp.degree_single]
    refine Low.mul ?_ ih
    clear hm
    induction m with
    | zero => intro e he; omega
    | succ m ihm => rw [pow_succ]; exact ihm.mul (low_one (ha s))

theorem low_prod_sub {a b : σ → MvPowerSeries τ k} (ha : ∀ s, constantCoeff (a s) = 0)
    (hb : ∀ s, constantCoeff (b s) = 0) {n : ℕ} (hab : ∀ s, Low (n + 1) (a s - b s))
    (d : σ →₀ ℕ) :
    Low (n + d.degree) ((d.prod fun s m => a s ^ m) - d.prod fun s m => b s ^ m) := by
  classical
  generalize hD : d.degree = D
  induction D generalizing d with
  | zero =>
    have : d = 0 := (Finsupp.degree_eq_zero_iff d).1 hD
    subst this
    simpa using Low.zero (n + 0)
  | succ D ih =>
    have hne : d ≠ 0 := by rintro rfl; simp at hD
    obtain ⟨s, hs⟩ : ∃ s, d s ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Finsupp.ext h)
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + Finsupp.single s 1 :=
      ⟨d - Finsupp.single s 1,
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs))).symm⟩
    have hD' : d'.degree = D := by
      rw [map_add, Finsupp.degree_single] at hD
      omega
    have key : ∀ c : σ → MvPowerSeries τ k, ((d' + Finsupp.single s 1).prod fun s m => c s ^ m)
        = (d'.prod fun s m => c s ^ m) * c s := fun c => by
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun s m => c s ^ m) (pow_zero _), pow_one]
    rw [key a, key b]
    have e : ∀ A B x y : MvPowerSeries τ k, A * x - B * y = A * (x - y) + (A - B) * y :=
      fun A B x y => by ring
    rw [e]
    refine Low.add ?_ ?_
    · exact ((low_prod a ha d').mul (hab s)).mono (by omega)
    · exact ((ih d' hD').mul (low_one (hb s))).mono (by omega)

theorem coeff_subst_congr [Finite σ] {a b : σ → MvPowerSeries τ k}
    (ha : ∀ s, constantCoeff (a s) = 0) (hb : ∀ s, constantCoeff (b s) = 0) {n : ℕ}
    (hab : ∀ s, Low (n + 1) (a s - b s)) {f : MvPowerSeries σ k}
    (hf : ∀ d : σ →₀ ℕ, d.degree < 2 → coeff d f = 0) :
    Low (n + 2) (subst a f - subst b f) := by
  intro e he
  rw [map_sub, sub_eq_zero, coeff_subst (hasSubst_of_constantCoeff_zero ha),
    coeff_subst (hasSubst_of_constantCoeff_zero hb)]
  refine finsum_congr fun d => ?_
  rcases lt_or_ge d.degree 2 with h | h
  · simp [hf d h]
  · have h1 := low_prod_sub ha hb hab d e (by omega)
    rw [map_sub, sub_eq_zero] at h1
    rw [h1]

theorem exists_single (d : σ →₀ ℕ) (h : d.degree = 1) : ∃ s, d = Finsupp.single s 1 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, d s ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [show d = 0 from Finsupp.ext hc] at h
    simp at h
  have e := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs))
  have hd := congrArg Finsupp.degree e
  rw [map_add, Finsupp.degree_single, h] at hd
  have h0 : d - Finsupp.single s 1 = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
  exact ⟨s, by rw [← e, h0, zero_add]⟩

theorem exists_subst_fun [Finite σ] {L : ι → MvPowerSeries σ k}
    (z : ∀ i, constantCoeff (L i) = 0)
    (ind : LinearIndependent k fun i s => coeff (Finsupp.single s 1) (L i))
    {c : ι → MvPowerSeries τ k} (hc : ∀ i, constantCoeff (c i) = 0) :
    ∃ g : σ → MvPowerSeries τ k, (∀ s, constantCoeff (g s) = 0) ∧ ∀ i, subst g (L i) = c i := by
  classical
  cases nonempty_fintype σ
  have : Finite ι := ind.finite
  cases nonempty_fintype ι
  let v : ι → σ → k := fun i s => coeff (Finsupp.single s 1) (L i)
  obtain ⟨r, hr⟩ := (Finsupp.linearCombination k v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 ind)
  let B : σ → ι → k := fun s j => r (Pi.single s 1) j
  have hB : ∀ i j, ∑ s, v i s * B s j = if i = j then 1 else 0 := by
    intro i j
    have h : r (v i) = Finsupp.single i 1 := by
      simpa using DFunLike.congr_fun hr (Finsupp.single i 1)
    have hv : v i = ∑ s, v i s • (Pi.single s 1 : σ → k) := by
      funext s
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum] at h
    have h' := DFunLike.congr_fun h j
    simpa [B, Finsupp.single_apply, Finsupp.finsetSum_apply] using h'
  let M : ι → MvPowerSeries σ k := fun i => L i - ∑ s, v i s • X s
  have hM : ∀ i, ∀ d : σ →₀ ℕ, d.degree < 2 → coeff d (M i) = 0 := by
    intro i d hd
    rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with h | h
    · have : d = 0 := (Finsupp.degree_eq_zero_iff d).1 h
      subst this
      simp [M, z i]
    · obtain ⟨s, rfl⟩ := exists_single d h
      simp [M, v, coeff_X, Finsupp.single_left_inj]
  have hM0 : ∀ i, constantCoeff (M i) = 0 := fun i => by
    simpa using hM i 0 (by simp)
  let Φ : (σ → MvPowerSeries τ k) → σ → MvPowerSeries τ k :=
    fun g s => ∑ j, B s j • (c j - subst g (M j))
  have hΦ0 : ∀ g : σ → MvPowerSeries τ k, (∀ s, constantCoeff (g s) = 0) →
      ∀ s, constantCoeff (Φ g s) = 0 := by
    intro g hg s
    simp [Φ, hc, constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hg) hg (hM0 _)]
  have hΦ : ∀ (a b : σ → MvPowerSeries τ k) (n : ℕ), (∀ s, constantCoeff (a s) = 0) →
      (∀ s, constantCoeff (b s) = 0) → (∀ s, Low (n + 1) (a s - b s)) →
      ∀ s, Low (n + 2) (Φ a s - Φ b s) := by
    intro a b n ha hb hab s e he
    simp only [Φ, map_sub, map_sum, coeff_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := coeff_subst_congr ha hb hab (hM j) e he
    rw [map_sub, sub_eq_zero] at h
    simp [h]
  let it : ℕ → σ → MvPowerSeries τ k := fun n => Φ^[n] 0
  have divisionIterate_succ : ∀ n, it (n + 1) = Φ (it n) := fun n => Function.iterate_succ_apply' Φ n 0
  have it0 : ∀ n s, constantCoeff (it n s) = 0 := by
    intro n
    induction n with
    | zero => intro s; simp [it]
    | succ n ih => rw [divisionIterate_succ]; exact hΦ0 _ ih
  have step : ∀ n s, Low (n + 1) (it (n + 1) s - it n s) := by
    intro n
    induction n with
    | zero => intro s; exact low_one (by simp [it0])
    | succ n ih =>
      intro s
      rw [divisionIterate_succ (n + 1)]
      nth_rewrite 2 [divisionIterate_succ n]
      exact hΦ _ _ n (it0 _) (it0 _) ih s
  have stable : ∀ m n, m ≤ n → ∀ (s : σ) (e : τ →₀ ℕ), e.degree ≤ m →
      coeff e (it n s) = coeff e (it m s) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => intros; rfl
    | succ n hmn ih =>
      intro s e he
      have h := step n s e (by omega)
      rw [map_sub, sub_eq_zero] at h
      rw [h, ih s e he]
  let g : σ → MvPowerSeries τ k := fun s e => coeff e (it e.degree s)
  have hg : ∀ (n : ℕ) (s : σ), Low (n + 1) (g s - it n s) := by
    intro n s e he
    rw [map_sub, sub_eq_zero]
    exact (stable e.degree n (by omega) s e le_rfl).symm
  have g0 : ∀ s, constantCoeff (g s) = 0 := by
    intro s
    have h := hg 0 s 0 (by simp)
    simpa [it0] using h
  have fix : ∀ s, Φ g s = g s := by
    intro s
    refine MvPowerSeries.ext fun e => ?_
    have h1 := hΦ g (it e.degree) e.degree g0 (it0 _) (hg e.degree) s e (by omega)
    have h2 := hg (e.degree + 1) s e (by omega)
    rw [map_sub, sub_eq_zero] at h1 h2
    rw [h1, h2, divisionIterate_succ]
  refine ⟨g, g0, fun i => ?_⟩
  have hs := hasSubst_of_constantCoeff_zero g0
  have lin : ∑ s, v i s • g s = c i - subst g (M i) := by
    calc ∑ s, v i s • g s = ∑ s, v i s • ∑ j, B s j • (c j - subst g (M j)) :=
          Finset.sum_congr rfl fun s _ => congrArg (fun x : MvPowerSeries τ k => v i s • x) (fix s).symm
      _ = ∑ j, (∑ s, v i s * B s j) • (c j - subst g (M j)) := by
          simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
          exact Finset.sum_comm
      _ = c i - subst g (M i) := by simp [hB]
  have hL : L i = M i + ∑ s, v i s • X s := (sub_add_cancel _ _).symm
  have hX : subst g (∑ s, v i s • (X s : MvPowerSeries σ k)) = ∑ s, v i s • g s := by
    rw [← substAlgHom_apply (R := k) hs, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul]
    exact congrArg (fun x : MvPowerSeries τ k => v i s • x) (substAlgHom_X hs s)
  rw [hL, subst_add hs, hX, lin]
  exact add_sub_cancel _ _

end ArtinAllFieldsProofs.PowerSeriesSubstitution
