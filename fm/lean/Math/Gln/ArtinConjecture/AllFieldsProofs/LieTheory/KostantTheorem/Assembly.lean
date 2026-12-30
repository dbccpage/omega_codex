import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.AssemblyStatement
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.KostantMultiBlockAssembly
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosA ArtinAllFieldsProofs.P3_11.KosM

theorem sum_rhoShift_sq {n : ℕ} (lam : Fin n → ℤ) :
    ∑ k, rs lam k ^ 2 = cval lam + ((n : ℤ) - 1) * ∑ k, lam k + ∑ k : Fin n, ((n - 1 - (k : ℕ) : ℕ) : ℤ) ^ 2 := by
  have h1 : (∑ k : Fin n, ∑ l : Fin n, if k < l then lam k - lam l else 0)
      = ∑ k : Fin n, (((n - 1 - (k : ℕ) : ℕ) : ℤ) - ((k : ℕ) : ℤ)) * lam k := by
    have hA : ∀ k : Fin n, (∑ l : Fin n, if k < l then lam k else 0) = ((n - 1 - (k : ℕ) : ℕ) : ℤ) * lam k := by
      intro k
      rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi, Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul]
    have hB : ∀ l : Fin n, (∑ k : Fin n, if k < l then lam l else 0) = ((l : ℕ) : ℤ) * lam l := by
      intro l
      rw [← Finset.sum_filter, Finset.filter_gt_eq_Iio, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
    have hsplit : ∀ k l : Fin n, (if k < l then lam k - lam l else 0)
        = (if k < l then lam k else 0) - (if k < l then lam l else 0) := by
      intro k l; split <;> simp
    simp only [hsplit, Finset.sum_sub_distrib, sub_mul]
    rw [Finset.sum_comm (f := fun k l => if k < l then lam l else 0)]
    simp only [hA, hB]
  unfold cval
  rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold rs
  have hk : ((n - 1 - (k : ℕ) : ℕ) : ℤ) = (n : ℤ) - 1 - ((k : ℕ) : ℤ) := by have := k.isLt; omega
  rw [hk]; ring

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem eps_iota {d : ℕ} (j : Fin d) (φ : Finset (Fin d) → V) (S : Finset (Fin d)) :
    eps j (iota j φ) S = if j ∈ S then φ S else 0 := by
  by_cases h : j ∈ S
  · have hs : sgn j S * sgn j S = 1 := by
      unfold sgn; rw [← mul_pow]; norm_num
    simp [eps, iota, h, Finset.insert_erase h, smul_smul, hs]
  · simp [eps, h]

theorem eps_smul {d : ℕ} (j : Fin d) (c : ℂ) (φ : Finset (Fin d) → V) :
    eps j (c • φ) = c • eps j φ := by
  funext S
  by_cases h : j ∈ S <;> simp [eps, h, smul_comm c (sgn j S)]

theorem pointwise_smul {d : ℕ} (A : Module.End ℂ V) (c : ℂ) (φ : Finset (Fin d) → V) :
    pw A (c • φ) = c • pw A φ := by
  funext S; simp [pw]

theorem multiBlockKoszulDifferential_smul {r a b : ℕ} (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (c : ℂ)
    (φ : Finset (Fin (r * (a * b))) → V) : multiBlockKoszulDifferential E (c • φ) = c • multiBlockKoszulDifferential E φ := by
  simp [multiBlockKoszulDifferential, blockKoszulDifferential, pointwise_smul, eps_smul, Finset.smul_sum]

theorem hKt_zero {r a b : ℕ} (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (t : Fin r) :
    hKt E t 0 = 0 := by
  funext S; simp [hKt, iota, pw, Finset.sum_apply]

theorem perm_weight (hP : KosWtPermJ) [FiniteDimensional ℂ V] {r n : ℕ}
    (E : Fin r → Fin n → Fin n → Module.End ℂ V) (hg : ∀ s, GlRel (E s)) (hc : BlocksCommute E)
    (ν : Fin r → Fin n → ℤ) (v : V) (hv : v ≠ 0) (hw : ∀ s m, E s m m v = (ν s m : ℂ) • v) (t : Fin r)
    (σ : Equiv.Perm (Fin n)) :
    ∃ v' : V, v' ≠ 0 ∧ ∀ s m, E s m m v' = ((Function.update ν t (ν t ∘ σ) s m : ℤ) : ℂ) • v' := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one =>
    refine ⟨v, hv, fun s m => ?_⟩
    simpa using hw s m
  | mul_swap f x y hxy ih =>
    obtain ⟨v', hv', hw'⟩ := ih
    obtain ⟨u, hu, huw⟩ := hP V r n E _ v' t x y hg hc hv' hw'
    refine ⟨u, hu, fun s m => ?_⟩
    rw [huw s m]
    by_cases hs : s = t
    · subst hs; simp [Equiv.Perm.mul_apply]
    · simp [hs]

theorem hull_joint (hP : KosWtPermJ) (hD : KosWtDomJ) (hH : KosHull) [FiniteDimensional ℂ V] {r n : ℕ}
    (E : Fin r → Fin n → Fin n → Module.End ℂ V) (lam : Fin r → Fin n → ℤ) (hg : ∀ s, GlRel (E s)) (hc : BlocksCommute E)
    (hi : IsJointIrreducibleHighestWeight E lam) (ν : Fin r → Fin n → ℤ) (v : V) (hv : v ≠ 0) (hw : ∀ s m, E s m m v = (ν s m : ℂ) • v)
    (t : Fin r) (ξ : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (ha : Antitone (ξ ∘ σ)) :
    ∑ k, ξ k * ν t k ≤ ∑ k, ξ (σ k) * lam t k := by
  refine hH n (lam t) (ν t) (fun τ => ?_) ξ σ ha
  obtain ⟨v', hv', hw'⟩ := perm_weight hP E hg hc ν v hv hw t τ
  have h := hD V r n E lam _ v' hg hc hi hv' hw' t
  simpa using h

theorem lam_antitone (hP : KosWtPermJ) (hD : KosWtDomJ) [FiniteDimensional ℂ V] {r n : ℕ}
    (E : Fin r → Fin n → Fin n → Module.End ℂ V) (lam : Fin r → Fin n → ℤ) (hg : ∀ s, GlRel (E s)) (hc : BlocksCommute E)
    (hi : IsJointIrreducibleHighestWeight E lam) (t : Fin r) : Antitone (lam t) := by
  intro k l hkl
  rcases eq_or_lt_of_le hkl with h | h
  · rw [h]
  obtain ⟨v, hv, hw, -⟩ := hi.1
  obtain ⟨v', hv', hw'⟩ := perm_weight hP E hg hc lam v hv hw t (Equiv.swap k l)
  have hd := (hD V r n E lam _ v' hg hc hi hv' hw' t).1 k
  simp only [Function.update_self, Function.comp_apply] at hd
  have hkI : k ∈ Finset.Iic k := Finset.mem_Iic.2 le_rfl
  rw [← Finset.add_sum_erase _ _ hkI, ← Finset.add_sum_erase _ _ hkI, Equiv.swap_apply_left] at hd
  have he : ∑ x ∈ (Finset.Iic k).erase k, lam t (Equiv.swap k l x) = ∑ x ∈ (Finset.Iic k).erase k, lam t x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_erase, Finset.mem_Iic] at hx
    rw [Equiv.swap_apply_of_ne_of_ne hx.1 (ne_of_lt (lt_of_le_of_lt hx.2 h))]
  rw [he] at hd
  linarith

theorem card_blocks {r a b : ℕ} (S : Finset (Fin (r * (a * b)))) :
    S.card = ∑ t : Fin r, (Finset.univ.filter fun q : Fin a × Fin b => rootVectorIndex t q.1 q.2 ∈ S).card := by
  let e : Fin r × (Fin a × Fin b) ≃ Fin (r * (a * b)) :=
    ((Equiv.refl (Fin r)).prodCongr finProdFinEquiv).trans finProdFinEquiv
  have h1 : S.card = ∑ p : Fin r × (Fin a × Fin b), if e p ∈ S then 1 else 0 := by
    rw [e.sum_comp (fun j => if j ∈ S then 1 else 0)]
    simp
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.card_filter]
  rfl

theorem main : KostantHalfMultiBlockOfParts := by
  unfold KostantHalfMultiBlockOfParts
  intro hCAR hH1 hH2 hL hCas hEv hTr hD hP hH hF hLe
  intro V _ _ _ r a b E lam μ i φ hg hc hi hdeg hd hnb hx hy hxr hyr
  have hne : φ ≠ 0 := by
    intro h
    apply hnb 0
    have := multiBlockKoszulDifferential_smul E 0 φ
    rw [zero_smul, zero_smul] at this
    rw [this, h]
  have hcv : ∀ t, (2 : ℂ) • homotopyLaplacianBlock E t φ = ((cval (lam t) - cval (μ t) : ℤ) : ℂ) • φ := by
    intro t
    rw [hH2 hCAR V r a b E t (hg t) φ,
      hEv hL V r a b E t (μ t) φ (hg t) (hx t) (hy t) (hxr t) (hyr t),
      hCas V r (a + b) E lam hg hc hi t, Int.cast_sub, sub_smul]
    congr 1
  have h1 := hH1 hCAR V r a b E φ hc
  rw [hd] at h1
  simp only [hKt_zero, Finset.sum_const_zero, add_zero] at h1
  have h2 : multiBlockKoszulDifferential E ((2 : ℂ) • ∑ t : Fin r, hKt E t φ) = ((∑ t, (cval (lam t) - cval (μ t)) : ℤ) : ℂ) • φ := by
    rw [multiBlockKoszulDifferential_smul, h1, Finset.smul_sum, Int.cast_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun t _ => hcv t
  have hC : ∑ t, (cval (lam t) - cval (μ t)) = 0 := by
    by_contra h
    have h' : ((∑ t, (cval (lam t) - cval (μ t)) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 h
    apply hnb ((((∑ t, (cval (lam t) - cval (μ t)) : ℤ) : ℂ))⁻¹ • ((2 : ℂ) • ∑ t : Fin r, hKt E t φ))
    rw [multiBlockKoszulDifferential_smul, h2, smul_smul, inv_mul_cancel₀ h', one_smul]
  have hsum : ∑ t, ∑ k, rs (μ t) k ^ 2 = ∑ t, ∑ k, rs (lam t) k ^ 2 := by
    rw [Finset.sum_sub_distrib] at hC
    simp only [sum_rhoShift_sq, hTr V r a b E lam μ φ hg hc hi hne hx hy, Finset.sum_add_distrib]
    linarith
  obtain ⟨S, hS⟩ := Function.ne_iff.1 hne
  have hSi : S.card = i := by
    by_contra h; exact hS (hdeg S h)
  let A : Fin r → Finset (Fin a × Fin b) := fun t => Finset.univ.filter fun q => rootVectorIndex t q.1 q.2 ∈ S
  let ν : Fin r → Fin (a + b) → ℤ := fun t =>
    Fin.addCases (fun x => μ t (Fin.castAdd b x) + ((Finset.univ.filter fun y => (x, y) ∈ A t).card : ℤ))
      (fun y => μ t (Fin.natAdd a y) - ((Finset.univ.filter fun x => (x, y) ∈ A t).card : ℤ))
  have hw : ∀ t m, E t m m (φ S) = (ν t m : ℂ) • φ S := by
    intro t m
    refine Fin.addCases (fun x => ?_) (fun y => ?_) m
    · have h := congrFun (hx t x) S
      simp only [GxM, eps_iota, Pi.smul_apply, sub_eq_iff_eq_add] at h
      rw [h]
      simp [ν, A, add_smul, ← Finset.sum_filter, Nat.cast_smul_eq_nsmul]
    · have h := congrFun (hy t y) S
      simp only [GyM, eps_iota, Pi.smul_apply, ← eq_sub_iff_add_eq] at h
      rw [h]
      simp [ν, A, sub_smul, ← Finset.sum_filter, Nat.cast_smul_eq_nsmul]
  have hull := hull_joint hP hD hH E lam hg hc hi ν (φ S) hS hw
  have hμx : ∀ t x, μ t (Fin.castAdd b x) = ν t (Fin.castAdd b x) -
      ((Finset.univ.filter fun y => (x, y) ∈ A t).card : ℤ) := by
    intro t x; simp [ν]
  have hμy : ∀ t y, μ t (Fin.natAdd a y) = ν t (Fin.natAdd a y) +
      ((Finset.univ.filter fun x => (x, y) ∈ A t).card : ℤ) := by
    intro t y; simp [ν]
  have hle : ∀ t, ∑ k, rs (μ t) k ^ 2 ≤ ∑ k, rs (lam t) k ^ 2 := fun t =>
    hLe a b (lam t) (μ t) (ν t) (A t) (hull t) (hμx t) (hμy t)
  have heq : ∀ t, ∑ k, rs (μ t) k ^ 2 = ∑ k, rs (lam t) k ^ 2 := fun t =>
    (Finset.sum_eq_sum_iff_of_le (fun t _ => hle t)).1 hsum t (Finset.mem_univ t)
  have hfin := fun t => hF a b (lam t) (μ t) (ν t) (A t) (lam_antitone hP hD E lam hg hc hi t)
    (hull t) (hμx t) (hμy t) (heq t)
  refine ⟨fun t => (hfin t).1, ?_⟩
  rw [← hSi, card_blocks S]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← (hfin t).2]

end ArtinAllFieldsLemmas.KostantMultiBlockAssembly

theorem ArtinAllFieldsProofs.P3_11.kostantHalfMultiBlockOfParts_holds : ArtinAllFieldsProofs.P3_11.KostantHalfMultiBlockOfParts := ArtinAllFieldsLemmas.KostantMultiBlockAssembly.main
