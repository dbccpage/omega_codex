import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.MonodromyKernelEigenvalues
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_ht
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SmallParameterLocalFactorBounds
variable {x : LocalCorrespondence.LF} {k l m n : ℕ}

abbrev ComplexEndomorphisms (n : ℕ) := Module.End ℂ (Fin n → ℂ)

def Gd (Φ : x.W) (θ : ℝ) (U : WD x n) : Prop := ∃ H E : ComplexEndomorphisms n,
  (∀ a, E (U.N *ᵥ a) - U.N *ᵥ E a = H a) ∧ (∀ a, H (U.N *ᵥ a) - U.N *ᵥ H a = (-2 : ℂ) • (U.N *ᵥ a)) ∧
  (∀ a, H (E a) - E (H a) = (2 : ℂ) • E a) ∧
  ∃ (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (μ : Fin n → ℂ) (w : Fin n → ℝ), ∀ i,
    U.ρ Φ *ᵥ b i = μ i • b i ∧ H (b i) = (w i : ℂ) • b i ∧
    (x.q : ℝ) ^ (w i / 2 - θ) ≤ ‖μ i‖ ∧ ‖μ i‖ ≤ (x.q : ℝ) ^ (w i / 2 + θ)

theorem Gd.intro {Φ : x.W} {θ : ℝ} {U : WD x n} {S : Set (Fin n → ℂ)} (H E : ComplexEndomorphisms n) (hS : Submodule.span ℂ S = ⊤)
    (h1 : ∀ a ∈ S, E (U.N *ᵥ a) - U.N *ᵥ E a = H a)
    (h2 : ∀ a ∈ S, H (U.N *ᵥ a) - U.N *ᵥ H a = (-2 : ℂ) • (U.N *ᵥ a))
    (h3 : ∀ a ∈ S, H (E a) - E (H a) = (2 : ℂ) • E a)
    (h4 : ∀ a ∈ S, ∃ (μ : ℂ) (w : ℝ), U.ρ Φ *ᵥ a = μ • a ∧ H a = (w : ℂ) • a ∧
      (x.q : ℝ) ^ (w / 2 - θ) ≤ ‖μ‖ ∧ ‖μ‖ ≤ (x.q : ℝ) ^ (w / 2 + θ)) : Gd Φ θ U := by
  let N : ComplexEndomorphisms n := U.N.mulVecLin
  have e1 : E * N - N * E = H := LinearMap.ext_on hS fun a ha => h1 a ha
  have e2 : H * N - N * H = (-2 : ℂ) • N := LinearMap.ext_on hS fun a ha => h2 a ha
  have e3 : H * E - E * H = (2 : ℂ) • E := LinearMap.ext_on hS fun a ha => h3 a ha
  refine ⟨H, E, fun a => LinearMap.congr_fun e1 a, fun a => LinearMap.congr_fun e2 a,
    fun a => LinearMap.congr_fun e3 a, ?_⟩
  obtain ⟨t, htS, htsp, htli⟩ := exists_linearIndependent ℂ S
  let b₀ : Module.Basis t ℂ (Fin n → ℂ) := Module.Basis.mk htli (by simp [htsp, hS])
  have : Fintype t := FiniteDimensional.fintypeBasisIndex b₀
  have hc : Fintype.card t = n := by rw [← Module.finrank_eq_card_basis b₀]; simp
  let e : t ≃ Fin n := Fintype.equivFinOfCardEq hc
  choose μ w h using fun i : Fin n => h4 ((e.symm i : t) : Fin n → ℂ) (htS (e.symm i).2)
  exact ⟨b₀.reindex e, μ, w, fun i => by simpa [b₀] using h i⟩

theorem nat_wt {n : ℕ} {H E : ComplexEndomorphisms n} {N : ComplexEndomorphisms n} (h1 : ∀ a, E (N a) - N (E a) = H a)
    (h3 : ∀ a, H (E a) - E (H a) = (2 : ℂ) • E a) {c : Fin n → ℂ} {z : ℂ} (hc : c ≠ 0) (hN : N c = 0)
    (hz : H c = z • c) : ∃ i : ℕ, z = -(i : ℂ) := by
  have hH : ∀ i : ℕ, H ((E ^ i) c) = (z + 2 * i) • (E ^ i) c := fun i => by
    induction i with
    | zero => simpa using hz
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, sub_eq_iff_eq_add.1 (h3 _), ih, map_smul, ← add_smul]
      congr 1
      push_cast
      ring
  have hE : ∀ i : ℕ, N ((E ^ (i + 1)) c) = -(((i : ℂ) + 1) * (z + i)) • (E ^ i) c := fun i => by
    induction i with
    | zero =>
      rw [pow_one, pow_zero, Module.End.one_apply, ← sub_sub_cancel (E (N c)) (N (E c)), h1, hN, map_zero, hz]
      simp
    | succ i ih =>
      rw [pow_succ' E (i + 1), Module.End.mul_apply, ← sub_sub_cancel (E (N _)) (N (E _)), h1, hH, ih, map_smul,
        ← Module.End.mul_apply, ← pow_succ', ← sub_smul]
      congr 1
      push_cast
      ring
  have hex : ∃ i : ℕ, (E ^ i) c = 0 := by
    by_contra hh
    push Not at hh
    have hinj : Function.Injective fun i : ℕ => z + 2 * (i : ℂ) := fun i j e => by simpa using e
    have := (Module.End.eigenvectors_linearIndependent' H _ hinj (fun i => (E ^ i) c)
      fun i => ⟨Module.End.mem_eigenspace_iff.2 (hH i), hh i⟩).finite
    exact not_finite ℕ
  rcases Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 from fun h0 => hc (by
    simpa [h0] using Nat.find_spec hex)) with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have e := hE i
  rw [show (E ^ (i + 1)) c = 0 by simpa [hi] using Nat.find_spec hex, map_zero, eq_comm, smul_eq_zero] at e
  rcases e with e | e
  · have : (i : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero i
    simp only [neg_eq_zero, mul_eq_zero, this, false_or] at e
    linear_combination e
  · exact absurd e (Nat.find_min hex (by omega))

theorem norm_frobenius_eigenvalue_ker_monodromy_le {Φ : x.W} {θ : ℝ} {U : WD x n} (hG : Gd Φ θ U) {μ : ℂ} {a : Fin n → ℂ} (ha : a ≠ 0)
    (hN : U.N *ᵥ a = 0) (he : U.ρ Φ *ᵥ a = μ • a) : ‖μ‖ ≤ (x.q : ℝ) ^ θ := by
  obtain ⟨H, E, h1, h2, h3, b, ν, w, hb⟩ := hG
  let P : ComplexEndomorphisms n := (U.ρ Φ).mulVecLin
  have hcomm : P * H = H * P := b.ext fun i => by
    show U.ρ Φ *ᵥ H (b i) = H (U.ρ Φ *ᵥ b i)
    rw [(hb i).2.1, (hb i).1, Matrix.mulVec_smul, map_smul, (hb i).1, (hb i).2.1, smul_comm]
  let S : Submodule ℂ (Fin n → ℂ) := LinearMap.ker U.N.mulVecLin ⊓ Module.End.eigenspace P μ
  have hS : ∀ v ∈ S, H v ∈ S := fun v hv => by
    obtain ⟨v1, v2⟩ := Submodule.mem_inf.1 hv
    have v1' : U.N *ᵥ v = 0 := v1
    refine Submodule.mem_inf.2 ⟨?_, Module.End.mem_eigenspace_iff.2 ?_⟩
    · show U.N *ᵥ H v = 0
      have := h2 v
      rwa [v1', map_zero, zero_sub, smul_zero, neg_eq_zero] at this
    · rw [← Module.End.mul_apply, hcomm, Module.End.mul_apply, Module.End.mem_eigenspace_iff.1 v2, map_smul]
  have haS : a ∈ S := Submodule.mem_inf.2 ⟨hN, Module.End.mem_eigenspace_iff.2 he⟩
  have : Nontrivial S := ⟨⟨⟨a, haS⟩, 0, fun e => ha (congrArg Subtype.val e)⟩⟩
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (H.restrict hS)
  obtain ⟨c, hc⟩ := hz.exists_hasEigenvector
  have hc0 : (c : Fin n → ℂ) ≠ 0 := fun e => hc.2 (Subtype.ext e)
  have hcH : H c = z • (c : Fin n → ℂ) := congrArg Subtype.val hc.apply_eq_smul
  obtain ⟨hcN, hcP⟩ := Submodule.mem_inf.1 c.2
  obtain ⟨i, hi⟩ : ∃ i, b.repr c i ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hc0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext hh))
  have key : ∀ (T : ComplexEndomorphisms n) (τ : Fin n → ℂ) (σ : ℂ), (∀ i, T (b i) = τ i • b i) → T c = σ • (c : Fin n → ℂ) →
      τ i = σ := fun T τ σ hT hTc => by
    have e := congrArg (fun v => b.repr v i) hTc
    conv_lhs at e => rw [← b.sum_repr c]
    simp only [map_sum, map_smul, hT, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
    exact mul_left_cancel₀ hi (e.trans (mul_comm _ _))
  have k1 : ν i = μ := key P ν μ (fun i => (hb i).1) (Module.End.mem_eigenspace_iff.1 hcP)
  have k2 : (w i : ℂ) = z := key H (fun i => (w i : ℂ)) z (fun i => (hb i).2.1) hcH
  obtain ⟨p, hp⟩ := nat_wt (N := U.N.mulVecLin) h1 h3 hc0 hcN hcH
  have hw : w i = -(p : ℝ) := by
    have := k2.trans hp
    exact_mod_cast this
  rw [← k1]
  refine (hb i).2.2.2.trans (Real.rpow_le_rpow_of_exponent_le (qR_one_lt x).le ?_)
  rw [hw]
  linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

theorem weightBound_zero_of_ess {U : WD x n} (hU : U.IsEssentiallyDiscreteParameter 0) {Φ : x.W} (hΦ : deg Φ = -1) : Gd Φ 0 U := by
  obtain ⟨⟨m, k, V, hV, hn, j, hsp, hρ⟩, hdet⟩ := hU
  have hq := qR_one_lt x
  have htop := monodromy_pow_mul_eq_zero hV hn hρ
  have hb := comb_bij hn hsp htop
  have hd : ‖(V.ρ Φ).det‖ = 1 := norm_det_base hV hn hb hρ Φ hΦ (by rw [hdet, norm_nrm]; simp)
  let e := LinearEquiv.ofBijective (comb U j k) hb
  let v : ℕ → (Fin m → ℂ) → Fin n → ℂ := fun l a => (U.N ^ l * j) *ᵥ a
  have hv : ∀ (l : Fin (k + 1)) a, e (Pi.single l a) = v l a := fun l a => by
    show comb U j k _ = _
    rw [comb_apply, Finset.sum_eq_single l (fun o _ ho => by simp [ho]) (by simp)]
    simp [v]
  let mk : (ℕ → ComplexEndomorphisms n) → ComplexEndomorphisms n := fun f => (∑ l : Fin (k + 1),
    (f l) ∘ₗ (U.N ^ l.val * j).mulVecLin ∘ₗ LinearMap.proj l) ∘ₗ e.symm.toLinearMap
  have hmk : ∀ f (l : ℕ) a, l ≤ k → mk f (v l a) = f l (v l a) := fun f l a hl => by
    have h := hv ⟨l, by omega⟩ a
    simp only [mk, LinearMap.comp_apply, LinearEquiv.coe_coe, ← h, LinearEquiv.symm_apply_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, Matrix.mulVecLin_apply]
    rw [Finset.sum_eq_single (⟨l, by omega⟩ : Fin (k + 1)) (fun o _ ho => by simp [ho]) (by simp)]
    simp [h, v]
  have hN : ∀ l a, U.N *ᵥ v l a = v (l + 1) a := fun l a => by
    simp only [v, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
  have hz : ∀ a, v (k + 1) a = 0 := fun a => by simp [v, htop]
  let H := mk fun l => ((k : ℂ) - 2 * l) • 1
  let E : ComplexEndomorphisms n := (∑ l : Fin (k + 1), ((l : ℂ) * ((k : ℂ) + 1 - l)) •
    ((U.N ^ (l.val - 1) * j).mulVecLin ∘ₗ LinearMap.proj l)) ∘ₗ e.symm.toLinearMap
  have hE : ∀ l a, l ≤ k + 1 → E (v l a) = ((l : ℂ) * ((k : ℂ) + 1 - l)) • v (l - 1) a := fun l a hl => by
    rcases Nat.lt_or_eq_of_le hl with hl | rfl
    · have h := hv ⟨l, hl⟩ a
      simp only [E, LinearMap.comp_apply, LinearEquiv.coe_coe, ← h, LinearEquiv.symm_apply_apply, LinearMap.sum_apply,
        LinearMap.proj_apply, Matrix.mulVecLin_apply, LinearMap.smul_apply]
      rw [Finset.sum_eq_single (⟨l, hl⟩ : Fin (k + 1)) (fun o _ ho => by simp [ho]) (by simp)]
      simp [v]
    · simp [hz]
  have hH : ∀ l a, l ≤ k + 1 → H (v l a) = ((k : ℂ) - 2 * l) • v l a := fun l a hl => by
    rcases Nat.lt_or_eq_of_le hl with hl | rfl
    · simp [H, hmk _ _ _ (Nat.lt_succ_iff.1 hl)]
    · simp [hz]
  let S : Set (Fin n → ℂ) := {c | ∃ (l : Fin (k + 1)) (μ : ℂ) (a : Fin m → ℂ), a ≠ 0 ∧ V.ρ Φ *ᵥ a = μ • a ∧ c = v l a}
  refine Gd.intro (S := S) H E ?_ ?_ ?_ ?_ ?_
  · have hev := Module.End.iSup_maxGenEigenspace_eq_top (V.ρ Φ).mulVecLin
    simp only [(V.ss Φ).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hev
    rw [eq_top_iff, ← LinearMap.range_eq_top.2 e.surjective]
    rintro _ ⟨c, rfl⟩
    show e c ∈ _
    rw [← Finset.univ_sum_single c, map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [hv]
    have : c l ∈ (Submodule.span ℂ S).comap (U.N ^ l.val * j).mulVecLin := by
      suffices h : (⊤ : Submodule ℂ (Fin m → ℂ)) ≤ _ from h Submodule.mem_top
      rw [← hev]
      refine iSup_le fun μ a ha => ?_
      rcases eq_or_ne a 0 with rfl | ha0
      · simp
      · exact Submodule.subset_span ⟨l, μ, a, ha0, Module.End.mem_eigenspace_iff.1 ha, rfl⟩
    exact this
  · rintro _ ⟨l, μ, a, -, -, rfl⟩
    have hl := l.isLt
    rw [hN, hE _ _ (by omega), hE _ _ (by omega), hH _ _ (by omega), Matrix.mulVec_smul, hN, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos l.val with h0 | h0
    · simp [h0]
    · rw [Nat.sub_add_cancel h0, ← sub_smul]
      congr 1
      push_cast
      ring
  · rintro _ ⟨l, μ, a, -, -, rfl⟩
    have hl := l.isLt
    rw [hN, hH _ _ (by omega), hH _ _ (by omega), Matrix.mulVec_smul, hN, ← sub_smul]
    congr 1
    push_cast
    ring
  · rintro _ ⟨l, μ, a, -, -, rfl⟩
    have hl := l.isLt
    rw [hE _ _ (by omega), map_smul, hH _ _ (by omega), hH _ _ (by omega), map_smul, hE _ _ (by omega), smul_smul,
      smul_smul, smul_smul, ← sub_smul]
    congr 1
    rcases Nat.eq_zero_or_pos l.val with h0 | h0
    · simp [h0]
    · rw [Nat.cast_sub (by omega : 1 ≤ l.val)]
      push_cast
      ring
  · rintro _ ⟨l, μ, a, ha0, ha, rfl⟩
    refine ⟨coef x k l Φ * μ, (k : ℝ) - 2 * l, ?_, ?_, ?_, ?_⟩
    · simp only [v]
      rw [Matrix.mulVec_mulVec, WeilDeligneDictionary.WeilDeligneSpecial.B_rel Φ (hρ Φ) l.val, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ha,
        Matrix.mulVec_smul, smul_smul, coef]
    · rw [hH _ _ (by omega)]
      congr 1
      push_cast
      ring
    all_goals
      rw [norm_mul, norm_eig V hV Φ hΦ hd μ a ha0 (.inl ha), mul_one, norm_coef Φ hΦ]
      exact le_of_eq (congrArg _ (by ring))

theorem weightBound_mono₂ {Φ : x.W} {θ θ' : ℝ} {U : WD x n} (h : θ ≤ θ') (hU : Gd Φ θ U) : Gd Φ θ' U := by
  obtain ⟨H, E, h1, h2, h3, b, μ, w, hb⟩ := hU
  exact ⟨H, E, h1, h2, h3, b, μ, w, fun i => ⟨(hb i).1, (hb i).2.1,
    (Real.rpow_le_rpow_of_exponent_le (qR_one_lt x).le (by linarith)).trans (hb i).2.2.1,
    (hb i).2.2.2.trans (Real.rpow_le_rpow_of_exponent_le (qR_one_lt x).le (by linarith))⟩⟩

end ArtinGaloisProofs.a12_ht
