import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Charts
open MvPolynomial

variable {S k M σ : Type} [CommRing S] [Field k] [AddCommGroup M] [Module S M] (π : S →+* k)

def saturation (N : Submodule S M) : Submodule S M where
  carrier := {m | ∃ d, π d ≠ 0 ∧ d • m ∈ N}
  zero_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨d, hd, hx⟩ ⟨e, he, hy⟩
    refine ⟨d * e, by simp [hd, he], ?_⟩
    convert add_mem (N.smul_mem e hx) (N.smul_mem d hy) using 1
    module
  smul_mem' := by
    rintro c x ⟨d, hd, hx⟩
    exact ⟨d, hd, smul_comm c d x ▸ N.smul_mem c hx⟩

def IsFiniteAt (N : Submodule S M) : Prop :=
  ∃ W : Submodule S M, W.FG ∧ ∀ m, m ∈ saturation π (W ⊔ N)

variable {π} {N N' : Submodule S M}

theorem le_saturation : N ≤ saturation π N := fun _ h => ⟨1, by simp, by simpa⟩

theorem mem_saturation_of_smul {d : S} {m : M} (hd : π d ≠ 0) (h : d • m ∈ saturation π N) :
    m ∈ saturation π N := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e * d, by simp [hd, he], by rwa [mul_smul]⟩

theorem saturation_le (h : N ≤ saturation π N') : saturation π N ≤ saturation π N' :=
  fun _ ⟨_, hd, hm⟩ => mem_saturation_of_smul hd (h hm)

theorem IsFiniteAt.mono (h : IsFiniteAt π N) (hN : N ≤ N') : IsFiniteAt π N' := by
  obtain ⟨W, hW, h⟩ := h
  exact ⟨W, hW, fun m => saturation_le ((sup_le_sup_left hN W).trans le_saturation) (h m)⟩

theorem exists_common_denominator [Finite σ] {m : σ → M} (h : ∀ i, m i ∈ saturation π N) :
    ∃ d, π d ≠ 0 ∧ ∀ i, d • m i ∈ N := by
  have := Fintype.ofFinite σ
  choose d hd h using h
  refine ⟨∏ i, d i, by simpa [Finset.prod_eq_zero_iff] using hd, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [hc, mul_comm, mul_smul]
  exact N.smul_mem c (h i)

theorem mem_saturation_of_cyclic {w : M} (h : ∀ m, m ∈ saturation π (Submodule.span S {w} ⊔ N))
    (hφ : ∀ φ : M →ₛₗ[π] k, (∀ m ∈ N, φ m = 0) → φ = 0) : w ∈ saturation π N := by
  by_contra hw
  have h' : ∀ m : M, ∃ d c : S, π d ≠ 0 ∧ d • m - c • w ∈ N := fun m => by
    obtain ⟨d, hd, h⟩ := h m
    obtain ⟨x, hx, n, hn, e⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨d, c, hd, by simpa [← e]⟩
  choose d c hd hc using h'
  have key : ∀ m (d' c' : S), π d' ≠ 0 → d' • m - c' • w ∈ N →
      π (c m) / π (d m) = π c' / π d' := fun m d' c' hd' h => by
    rw [div_eq_div_iff (hd m) hd']
    by_contra hne
    refine hw ⟨c m * d' - c' * d m, by simpa [sub_eq_zero], ?_⟩
    convert sub_mem (N.smul_mem (d m) h) (N.smul_mem d' (hc m)) using 1
    module
  let φ : M →ₛₗ[π] k :=
    { toFun m := π (c m) / π (d m)
      map_add' x y := by
        rw [key (x + y) (d x * d y) (c x * d y + d x * c y) (by simp [hd]),
          div_add_div _ _ (hd x) (hd y)]
        · simp
        · convert add_mem (N.smul_mem (d y) (hc x)) (N.smul_mem (d x) (hc y)) using 1
          module
      map_smul' s x := by
        rw [key (s • x) (d x) (s * c x) (hd x)]
        · simp [mul_div_assoc]
        · convert N.smul_mem s (hc x) using 1
          module }
  have h1 : φ w = π 1 / π 1 := key w 1 1 (by simp) (by simp)
  rw [hφ φ fun m hm => (key m 1 0 (by simp) (by simpa)).trans (by simp)] at h1
  simp at h1

theorem IsFiniteAt.mem_saturation (h : IsFiniteAt π N)
    (hφ : ∀ φ : M →ₛₗ[π] k, (∀ m ∈ N, φ m = 0) → φ = 0) (m : M) : m ∈ saturation π N := by
  classical
  obtain ⟨_, ⟨s, rfl⟩, h⟩ := h
  induction s using Finset.induction_on with
  | empty => simpa using h m
  | insert w s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, sup_assoc] at h
    have hw := mem_saturation_of_cyclic h fun φ h => hφ φ fun m hm =>
      h m (Submodule.mem_sup_right hm)
    exact ih fun m => saturation_le
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hw) le_saturation) (h m)

theorem exists_smul_single_mem [Fintype σ] [DecidableEq σ] (N : Submodule S (σ → S))
    (h : ∀ v : σ → k, (∀ w ∈ N, ∑ i, π (w i) * v i = 0) → v = 0) :
    ∃ d, π d ≠ 0 ∧ ∀ i, d • Pi.single i (1 : S) ∈ N := by
  have hN : IsFiniteAt π N := ⟨⊤, Module.Finite.fg_top, fun m => le_saturation (by simp)⟩
  refine exists_common_denominator fun i => hN.mem_saturation (fun φ hφ => ?_) _
  have key (w : σ → S) : φ w = ∑ i, π (w i) * φ (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp
  have h0 := congrFun (h _ fun w hw => (key w).symm.trans (hφ w hw))
  exact LinearMap.ext fun w => by simp [key w, h0]

variable (π) in
def specialise (N : Submodule S (MvPolynomial σ S)) : Submodule k (MvPolynomial σ k) :=
  Submodule.span k (map π '' N)

theorem map_mem_specialise {N : Submodule S (MvPolynomial σ S)} {f : MvPolynomial σ S}
    (h : f ∈ N) : map π f ∈ specialise π N := Submodule.subset_span ⟨f, h, rfl⟩

theorem mem_specialise_of_mem_span {N : Submodule S (MvPolynomial σ S)}
    {T : Set (MvPolynomial σ S)} (h : ∀ τ ∈ T, ∀ u, monomial u 1 * τ ∈ N) {f : MvPolynomial σ k}
    (hf : f ∈ Ideal.span (map π '' T)) : f ∈ specialise π N := by
  suffices ∀ q, q * f ∈ specialise π N by simpa using this 1
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨τ, hτ, rfl⟩ := hx
    intro q
    induction q using MvPolynomial.induction_on' with
    | monomial u c =>
      simpa [← smul_mul_assoc, smul_monomial] using
        Submodule.smul_mem _ c (map_mem_specialise (π := π) (h τ hτ u))
    | add p q hp hq => exact add_mul p q _ ▸ add_mem hp hq
  | zero => simp
  | add x y _ _ hx hy => exact fun q => mul_add q x y ▸ add_mem (hx q) (hy q)
  | smul a x _ hx => exact fun q => by simpa [mul_assoc] using hx (q * a)

theorem mem_specialise_of_mem_map {N : Submodule S (MvPolynomial σ S)}
    {I : Ideal (MvPolynomial σ S)} (h : I.restrictScalars S ≤ N) {f : MvPolynomial σ k}
    (hf : f ∈ I.map (map π)) : f ∈ specialise π N := by
  rw [Ideal.map] at hf
  exact mem_specialise_of_mem_span (T := (I : Set (MvPolynomial σ S)))
    (fun τ hτ u => h (I.mul_mem_left (monomial u 1) hτ)) hf

theorem IsFiniteAt.mem_saturation_of_specialise {N : Submodule S (MvPolynomial σ S)}
    (h : IsFiniteAt π N) (hk : ∀ f, f ∈ specialise π N) (f : MvPolynomial σ S) :
    f ∈ saturation π N := by
  refine h.mem_saturation (fun φ hφ => ?_) f
  let ψ := (basisMonomials σ k).constr k fun u => φ (monomial u 1)
  have key (f : MvPolynomial σ S) : ψ (map π f) = φ f := by
    induction f using MvPolynomial.induction_on' with
    | monomial u c =>
      have e : ψ (monomial u 1) = φ (monomial u 1) := (basisMonomials σ k).constr_basis k _ u
      have : ψ (π c • monomial u 1) = φ (c • monomial u 1) := by
        rw [ψ.map_smul, φ.map_smulₛₗ, e]
      simpa [smul_monomial] using this
    | add p q hp hq => simp [hp, hq]
  have hψ : specialise π N ≤ LinearMap.ker ψ := Submodule.span_le.2 <| by
    rintro _ ⟨f, hf, rfl⟩
    exact (key f).trans (hφ f hf)
  exact LinearMap.ext fun f => (key f).symm.trans (hψ (hk _))

theorem eq_top_of_forall_exists_eval_ne_zero [IsAlgClosed k] [Finite σ]
    {I : Ideal (MvPolynomial σ k)} (h : ∀ x : σ → k, ∃ f ∈ I, eval x f ≠ 0) : I = ⊤ := by
  rw [← Ideal.radical_eq_top, ← vanishingIdeal_zeroLocus_eq_radical (K := k), eq_top_iff]
  intro _ _ x hx
  obtain ⟨f, hf, h⟩ := h x
  exact (h (hx f hf)).elim

theorem IsFiniteAt.exists_C_mem [IsAlgClosed k] [Finite σ] {I : Ideal (MvPolynomial σ S)}
    (hI : IsFiniteAt π (I.restrictScalars S)) (h : ∀ x : σ → k, ∃ f ∈ I, eval₂ π x f ≠ 0) :
    ∃ d, π d ≠ 0 ∧ C d ∈ I := by
  have htop : I.map (map π) = ⊤ := eq_top_of_forall_exists_eval_ne_zero fun x => by
    obtain ⟨f, hf, h⟩ := h x
    exact ⟨_, Ideal.mem_map_of_mem _ hf, by rwa [eval_map]⟩
  obtain ⟨d, hd, h⟩ := hI.mem_saturation_of_specialise
    (fun f => mem_specialise_of_mem_map le_rfl (by simp [htop])) 1
  exact ⟨d, hd, by simpa [smul_eq_C_mul] using h⟩

theorem isFiniteAt_of_monomial [Finite σ] {I : Ideal (MvPolynomial σ S)} {m : ℕ}
    (h : ∀ u : σ →₀ ℕ, u.degree = m + 1 →
      monomial u 1 ∈ saturation π (restrictTotalDegree σ S m ⊔ I.restrictScalars S)) :
    IsFiniteAt π (I.restrictScalars S) := by
  refine ⟨restrictTotalDegree σ S m, Module.Finite.iff_fg.1 inferInstance, fun f => ?_⟩
  have low (f : MvPolynomial σ S) (hf : f.totalDegree ≤ m) :
      f ∈ saturation π (restrictTotalDegree σ S m ⊔ I.restrictScalars S) :=
    le_saturation (Submodule.mem_sup_left ((mem_restrictTotalDegree ..).2 hf))
  induction f using MvPolynomial.induction_on with
  | C c => exact low _ (by simp)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp =>
    obtain ⟨d, hd, hp⟩ := hp
    obtain ⟨w, hw, n, hn, e⟩ := Submodule.mem_sup.1 hp
    refine mem_saturation_of_smul hd ?_
    rw [← smul_mul_assoc, ← e, add_mul, as_sum (w * X i)]
    refine add_mem (sum_mem fun u hu => ?_)
      (le_saturation (Submodule.mem_sup_right (I.mul_mem_right _ hn)))
    have hu : u.degree ≤ m + 1 := (le_totalDegree hu).trans <| (totalDegree_mul ..).trans <|
      add_le_add ((mem_restrictTotalDegree ..).1 hw) (isHomogeneous_X S i).totalDegree_le
    rcases hu.eq_or_lt with hu | hu
    · simpa [smul_monomial] using Submodule.smul_mem _ ((w * X i : MvPolynomial σ S).coeff u) (h u hu)
    · exact low _ ((isHomogeneous_monomial _ rfl).totalDegree_le.trans (Nat.le_of_lt_succ hu))

theorem isFiniteAt_of_forms [IsAlgClosed k] [Finite σ] {I : Ideal (MvPolynomial σ S)}
    (h : ∀ x : σ → k, (∀ (τ : MvPolynomial σ S) n s, τ.IsHomogeneous n → (n = 0 → s = 0) →
      τ - C s ∈ I → eval₂ π x τ = 0) → x = 0) : IsFiniteAt π (I.restrictScalars S) := by
  let T := {τ : MvPolynomial σ S | ∃ n s, τ.IsHomogeneous n ∧ (n = 0 → s = 0) ∧ τ - C s ∈ I}
  obtain ⟨m, hm⟩ : ∃ m, idealOfVars σ k ^ m ≤ Ideal.span (map π '' T) := by
    refine Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.span_le.2 ?_) (idealOfVars_fg σ k)
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    rintro _ ⟨i, rfl⟩ x hx
    rw [h x fun τ n s h₁ h₂ h₃ => (eval_map ..).symm.trans
      (hx _ (Ideal.subset_span ⟨τ, ⟨n, s, h₁, h₂, h₃⟩, rfl⟩))]
    simp
  let W := restrictTotalDegree σ S m ⊔ I.restrictScalars S
  let N := W.comap (homogeneousComponent (m + 1))
  have mem {f : MvPolynomial σ S} {n : ℕ} (hf : f.IsHomogeneous n) :
      f ∈ N ↔ (m + 1 = n → f ∈ W) := by
    rw [Submodule.mem_comap, homogeneousComponent_of_mem hf]
    split_ifs with e <;> simp [e]
  have hN : IsFiniteAt π N := by
    refine ⟨restrictTotalDegree σ S (m + 1), Module.Finite.iff_fg.1 inferInstance, fun f => ?_⟩
    have hf := homogeneousComponent_isHomogeneous (m + 1) f
    refine le_saturation (Submodule.mem_sup.2 ⟨_, (mem_restrictTotalDegree ..).2 hf.totalDegree_le,
      f - homogeneousComponent (m + 1) f, ?_, by abel⟩)
    simp [N, homogeneousComponent_of_mem hf]
  have hT : ∀ τ ∈ T, ∀ u, monomial u 1 * τ ∈ N := by
    rintro τ ⟨n, s, h₁, h₂, h₃⟩ u
    have hu := isHomogeneous_monomial (d := u) (1 : S) rfl
    refine (mem (hu.mul h₁)).2 fun e => Submodule.mem_sup.2
      ⟨C s * monomial u 1, ?_, _, I.mul_mem_left (monomial u 1) h₃, by ring⟩
    by_cases hn : n = 0
    · simp [h₂ hn]
    · exact (mem_restrictTotalDegree ..).2 ((hu.C_mul s).totalDegree_le.trans (by omega))
  have hk (f : MvPolynomial σ k) : f ∈ specialise π N := by
    induction f using MvPolynomial.induction_on' with
    | add p q hp hq => exact add_mem hp hq
    | monomial u c =>
      suffices monomial u 1 ∈ specialise π N by
        simpa [smul_monomial] using Submodule.smul_mem _ c this
      by_cases hu : m + 1 = u.degree
      · exact mem_specialise_of_mem_span hT
          (hm ((monomial_mem_pow_idealOfVars_iff m u one_ne_zero).2 (by omega)))
      · simpa using map_mem_specialise (π := π)
          ((mem (isHomogeneous_monomial (d := u) 1 rfl)).2 fun e => (hu e).elim)
  refine isFiniteAt_of_monomial (m := m) fun u hu => ?_
  obtain ⟨d, hd, h⟩ := hN.mem_saturation_of_specialise hk (monomial u 1)
  exact ⟨d, hd, (mem ((homogeneousSubmodule σ S _).smul_mem d
    (isHomogeneous_monomial 1 hu))).1 h rfl⟩

end MainClauses.AnabelianReciprocity.ProP.Family.Charts
