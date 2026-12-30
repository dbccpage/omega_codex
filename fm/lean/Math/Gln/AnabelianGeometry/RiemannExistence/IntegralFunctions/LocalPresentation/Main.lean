import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.LocalPresentation.FibrePolynomial

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open MvPolynomial

theorem localPresentationReduction_proof : LocalPresentationReduction := by
  intro h4 n h Y inst p hp hfin hh x b hb hinj
  obtain ⟨d, hd⟩ := fibreCard_const h p hp
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hY : IsEmpty Y := ⟨fun y => by
      have h1 := hd (p y)
      rw [hd0, Nat.card_eq_card_finite_toFinset (hfin (p y)), Finset.card_eq_zero] at h1
      have h2 : y ∈ (hfin (p y)).toFinset := (hfin (p y)).mem_toFinset.2 rfl
      rw [h1] at h2
      simp at h2⟩
    refine ⟨1, by simp, fun f _ => ⟨0, Fin.elim0, 0, fun y => isEmptyElim y⟩,
      fun y => isEmptyElim y, ?_⟩
    have : IsEmpty {y : Y // eval (p y : Fin n → ℂ) 1 ≠ 0} := ⟨fun y => isEmptyElim y.1⟩
    intro s _
    rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
    exact isOpen_empty
  have hbc : Continuous b := hb.1
  have hA := h4 h p hp hfin hh d hd b b hb hb
  obtain ⟨e, M, he⟩ := fibrePolynomial_discr_mem p hfin b d hd hdpos hA.1
  have hDne : ∀ w : NonvanishingLocus₃ h, eval (w : Fin n → ℂ) e ≠ 0 → (fibrePolynomial₂ p hfin b w).discr ≠ 0 := fun w hw => by
    rw [show (fibrePolynomial₂ p hfin b w).discr = eval (w : Fin n → ℂ) e / eval (w : Fin n → ℂ) h ^ M from he w]
    exact div_ne_zero hw (pow_ne_zero _ w.2)
  have hinj2 : ∀ y y' : Y, eval (p y : Fin n → ℂ) e ≠ 0 → p y = p y' → b y = b y' → y = y' := by
    intro y y' hy hpp hbb
    have hnd := A1roots_nodup_of_discr _ (fibrePolynomial_monic p hfin b (p y)) (hDne _ hy)
    rw [fibrePolynomial_roots] at hnd
    exact Multiset.inj_on_of_nodup_map hnd y (((hfin _).mem_toFinset.2 rfl))
      y' (((hfin _).mem_toFinset.2 hpp.symm)) hbb
  have hx : eval (x : Fin n → ℂ) e ≠ 0 := by
    intro hx0
    have hnd : (fibrePolynomial₂ p hfin b x).roots.Nodup := by
      rw [fibrePolynomial_roots]
      refine Multiset.Nodup.map_on (fun y hy y' hy' hbb => hinj y y' ?_ ?_ hbb) (Finset.nodup _)
      · exact congrArg Subtype.val (show p y = x from (hfin x).mem_toFinset.1 hy)
      · exact congrArg Subtype.val (show p y' = x from (hfin x).mem_toFinset.1 hy')
    have hdeg : (fibrePolynomial₂ p hfin b x).natDegree = d := (fibrePolynomial_natDegree p hfin b x).trans (hd x)
    have hne := discr_ne_zero_of_nodup _ (fibrePolynomial_monic p hfin b x)
      (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [hdeg]; exact hdpos)) hnd
    apply hne
    rw [show (fibrePolynomial₂ p hfin b x).discr = eval (x : Fin n → ℂ) e / eval (x : Fin n → ℂ) h ^ M from he x,
      hx0, zero_div]
  refine ⟨e, hx, fun f hf => ?_, hinj2,
    open_onto_image p hp hfin b hbc _ fun y hy y' => hinj2 y y' hy⟩
  obtain ⟨-, a, ha, hrel⟩ := h4 h p hp hfin hh d hd b f hb hf
  choose a' N' ha' using ha
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + ∑ j, N' j := ⟨_, rfl⟩
  have hNj : ∀ j, N' j ≤ N := fun j => by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (N' j)) (Finset.mem_univ j); omega
  refine ⟨d, fun j => a' j * h ^ (M + (N - N' j)) * e ^ (N - 1), N, fun y hy => ?_⟩
  show f y = ∑ j : Fin d, eval (p y : Fin n → ℂ) (a' j * h ^ (M + (N - N' j)) * e ^ (N - 1)) /
    eval (p y : Fin n → ℂ) (e * h) ^ N * b y ^ (j : ℕ)
  have hw : eval (p y : Fin n → ℂ) h ≠ 0 := (p y).2
  have hDw : (fibrePolynomial₂ p hfin b (p y)).discr =
      eval (p y : Fin n → ℂ) e / eval (p y : Fin n → ℂ) h ^ M := he (p y)
  have hDne' := hDne (p y) hy
  have hterm : ∀ j : Fin d, eval (p y : Fin n → ℂ) (a' j * h ^ (M + (N - N' j)) * e ^ (N - 1)) /
      eval (p y : Fin n → ℂ) (e * h) ^ N = a j (p y) / (fibrePolynomial₂ p hfin b (p y)).discr := by
    intro j
    obtain ⟨k2, hk2⟩ := Nat.exists_eq_add_of_le (hNj j)
    have hk1 : N = (N - 1) + 1 := by omega
    rw [ha' j (p y), hDw]
    simp only [map_mul, map_pow]
    rw [show N - N' j = k2 by omega, mul_pow,
      show eval (p y : Fin n → ℂ) e ^ N = eval (p y : Fin n → ℂ) e ^ (N - 1) * eval (p y : Fin n → ℂ) e by
        rw [← pow_succ, ← hk1],
      show eval (p y : Fin n → ℂ) h ^ N = eval (p y : Fin n → ℂ) h ^ N' j * eval (p y : Fin n → ℂ) h ^ k2 by
        rw [← pow_add, ← hk2]]
    field_simp
    ring
  have hmain : (fibrePolynomial₂ p hfin b (p y)).discr * f y = ∑ j : Fin d, a j (p y) * b y ^ (j : ℕ) := hrel y
  have hsum : ∑ j : Fin d, eval (p y : Fin n → ℂ) (a' j * h ^ (M + (N - N' j)) * e ^ (N - 1)) /
      eval (p y : Fin n → ℂ) (e * h) ^ N * b y ^ (j : ℕ) =
      (∑ j : Fin d, a j (p y) * b y ^ (j : ℕ)) / (fibrePolynomial₂ p hfin b (p y)).discr := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hterm j]; ring
  rw [hsum, ← hmain, mul_div_cancel_left₀ _ hDne']

end NonPolarizableAndCovers

end
