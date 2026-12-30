import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Matrix PowerSeries
namespace ArtinAllFieldsProofs.MinorOrders
open PowerSeries

variable {K : Type} [Field K]

theorem exists_linearIndependent_extension {n : ℕ} : ∀ (d m : ℕ) (f : Fin m ↪ Fin n) (v : Fin m → Fin n → K), m + d = n → LinearIndependent K v →
    ∃ g : Fin n → Fin n → K, LinearIndependent K g ∧ ∀ a, g (f a) = v a := by
  intro d
  induction d with
  | zero =>
    intro m f v hmn hv
    have hb : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨f.injective, by simp only [Fintype.card_fin]; omega⟩
    let e := Equiv.ofBijective f hb
    refine ⟨fun j => v (e.symm j), hv.comp _ e.symm.injective, fun a => ?_⟩
    show v (e.symm (e a)) = v a
    rw [e.symm_apply_apply]
  | succ d ih =>
    intro m f v hmn hv
    have hlt : m < Module.finrank K (Fin n → K) := by rw [Module.finrank_fin_fun]; omega
    obtain ⟨x, hx⟩ := exists_linearIndependent_cons_of_lt_finrank hv hlt
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ ∉ Set.range f := by
      by_contra H
      simp only [Set.mem_range, not_exists, not_forall, not_not] at H
      have := Fintype.card_le_of_surjective f H
      simp only [Fintype.card_fin] at this
      omega
    let f' : Fin (m + 1) ↪ Fin n := ⟨(Fin.cons j₀ f : Fin (m + 1) → Fin n), Fin.cons_injective_iff.2 ⟨hj₀, f.injective⟩⟩
    obtain ⟨g, hg, hgf⟩ := ih (m + 1) f' (Fin.cons x v) (by omega) hx
    refine ⟨g, hg, fun a => ?_⟩
    have := hgf a.succ
    simpa [f'] using this

theorem exists_isUnit_det_of_linearIndependent {n m : ℕ} (f : Fin m ↪ Fin n) (v : Fin m → Fin n → K) (hv : LinearIndependent K v) :
    ∃ B : Matrix (Fin n) (Fin n) K, IsUnit B.det ∧ ∀ i a, B i (f a) = v a i := by
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  obtain ⟨g, hg, hgf⟩ := exists_linearIndependent_extension (n - m) m f v (by omega) hv
  refine ⟨Matrix.of fun i j => g j i, ?_, fun i a => by simp [hgf]⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  exact hg

theorem exists_unit_lift {n m : ℕ} (f : Fin m ↪ Fin n) (u : Fin m → Fin n → K⟦X⟧)
    (hu : LinearIndependent K fun a i => constantCoeff (u a i)) :
    ∃ P : Matrix (Fin n) (Fin n) K⟦X⟧, IsUnit P.det ∧ ∀ i a, P i (f a) = u a i := by
  classical
  obtain ⟨B, hB, hBf⟩ := exists_isUnit_det_of_linearIndependent f _ hu
  let P : Matrix (Fin n) (Fin n) K⟦X⟧ := Matrix.of fun i j => if h : ∃ a, f a = j then u h.choose i else C (B i j)
  have hPf : ∀ i a, P i (f a) = u a i := by
    intro i a
    have h : ∃ a', f a' = f a := ⟨a, rfl⟩
    simp only [P, Matrix.of_apply, dif_pos h]
    exact congrFun (congrArg u (f.injective h.choose_spec)) i
  refine ⟨P, ?_, hPf⟩
  have hmap : P.map constantCoeff = B := by
    ext i j
    by_cases h : ∃ a, f a = j
    · obtain ⟨a, rfl⟩ := h
      simp [Matrix.map_apply, hPf, hBf]
    · simp only [Matrix.map_apply, P, Matrix.of_apply, dif_neg h, constantCoeff_C]
  rw [isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, hmap]
  exact hB

def dm {A : Type} [CommRing A] (h : ℕ) (d : A) : Matrix (Fin (2 * h)) (Fin h) A :=
  Matrix.of fun i k => if (i : ℕ) = k then (if (k : ℕ) + 1 = h then d else 1) else 0

def smithProduct {A : Type} [CommRing A] {h : ℕ} (P : Matrix (Fin (2 * h)) (Fin (2 * h)) A) (d : A) (Q : Matrix (Fin h) (Fin h) A) :
    Matrix (Fin (2 * h)) (Fin h) A := P * (dm h d * Q)

theorem mul_smithMatrix_apply {A : Type} [CommRing A] {h : ℕ} (hle : h ≤ 2 * h) (P : Matrix (Fin (2 * h)) (Fin (2 * h)) A) (d : A) (i : Fin (2 * h)) (a : Fin h) :
    (P * dm h d) i a = P i (Fin.castLEEmb hle a) * (if (a : ℕ) + 1 = h then d else 1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLEEmb hle a)]
  · simp [dm]
  · intro j _ hj
    have : (j : ℕ) ≠ a := fun e => hj (Fin.ext (by simp [e]))
    simp [dm, this]
  · simp

theorem smith {h n : ℕ} (hn : n ≤ 1) (M : Matrix (Fin (2 * h)) (Fin h) K⟦X⟧)
    (i1 : Module.finrank K (LinearMap.ker (M.map constantCoeff).mulVecLin) ≤ n)
    (i2 : ∀ c : Fin h → K⟦X⟧, (∀ i, X ^ 2 ∣ (M *ᵥ c) i) → ∀ a, X ∣ c a) :
    ∃ (P : Matrix (Fin (2 * h)) (Fin (2 * h)) K⟦X⟧) (Q : Matrix (Fin h) (Fin h) K⟦X⟧) (e₀ : ℕ),
      e₀ ≤ n ∧ IsUnit P.det ∧ IsUnit Q.det ∧ M = smithProduct P (X ^ e₀) Q := by
  classical
  have hle : h ≤ 2 * h := by omega
  by_cases hk : LinearMap.ker (M.map constantCoeff).mulVecLin = ⊥
  · have hli : LinearIndependent K (M.map constantCoeff).col :=
      Matrix.mulVec_injective_iff.1 (LinearMap.ker_eq_bot.1 hk)
    obtain ⟨P, hP, hPf⟩ := exists_unit_lift (Fin.castLEEmb hle) (fun a i => M i a) hli
    refine ⟨P, 1, 0, Nat.zero_le _, hP, by simp, ?_⟩
    refine Matrix.ext fun i a => ?_
    simp only [smithProduct, Matrix.mul_one]
    rw [mul_smithMatrix_apply hle, hPf]
    simp
  have h1 : Module.finrank K (LinearMap.ker (M.map constantCoeff).mulVecLin) = 1 := by
    have := (Submodule.finrank_eq_zero (S := LinearMap.ker (M.map constantCoeff).mulVecLin)).not.2 hk
    omega
  obtain ⟨c₀', hc₀ne, hspan⟩ := finrank_eq_one_iff'.1 h1
  set c₀ : Fin h → K := (c₀' : Fin h → K) with hc₀def
  have hc₀ : (M.map constantCoeff) *ᵥ c₀ = 0 := LinearMap.mem_ker.1 c₀'.2
  have hc₀ne' : c₀ ≠ 0 := fun e => hc₀ne (Subtype.ext e)
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := by
    rcases h with _ | h'
    · exact absurd (funext fun a => a.elim0) hc₀ne'
    · exact ⟨h', rfl⟩
  let fl : Fin 1 ↪ Fin (h' + 1) := ⟨fun _ => Fin.last h', fun a b _ => Subsingleton.elim a b⟩
  obtain ⟨S, hS, hSl⟩ := exists_isUnit_det_of_linearIndependent fl (fun _ => c₀) (linearIndependent_unique_iff.2 hc₀ne')
  have hSl' : ∀ i, S i (Fin.last h') = c₀ i := fun i => hSl i 0
  set Sc : Matrix (Fin (h' + 1)) (Fin (h' + 1)) K⟦X⟧ := S.map C with hScdef
  have hSc : IsUnit Sc.det := by
    have : C S.det = Sc.det := by rw [RingHom.map_det]; rfl
    rw [← this]; exact hS.map C
  set W : Matrix (Fin (2 * (h' + 1))) (Fin (h' + 1)) K⟦X⟧ := M * Sc with hWdef
  have hWl : ∀ i, constantCoeff (W i (Fin.last h')) = 0 := by
    intro i
    have : constantCoeff (W i (Fin.last h')) = ((M.map constantCoeff) *ᵥ c₀) i := by
      simp [hWdef, hScdef, Matrix.mul_apply, Matrix.mulVec, dotProduct, hSl']
    rw [this, hc₀]; rfl
  choose w' hw' using fun i => X_dvd_iff.2 (hWl i)
  let u : Fin (h' + 1) → Fin (2 * (h' + 1)) → K⟦X⟧ := fun a i => if a = Fin.last h' then w' i else W i a
  have hli : LinearIndependent K fun a i => constantCoeff (u a i) := by
    rw [Fintype.linearIndependent_iff]
    intro lam hlam
    have hlam' : ∀ i, ∑ a, lam a * constantCoeff (u a i) = 0 := by
      intro i
      have := congrFun hlam i
      simpa [Finset.sum_apply] using this
    have hlast : lam (Fin.last h') = 0 := by
      by_contra hl
      let ν : Fin (h' + 1) → K := fun a => lam a / lam (Fin.last h')
      let y : Fin (h' + 1) → K⟦X⟧ := fun a => if a = Fin.last h' then 1 else X * C (ν a)
      have hWy : ∀ i, (W *ᵥ y) i = X * ∑ a, C (ν a) * u a i := by
        intro i
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a = Fin.last h'
        · subst ha
          simp [y, u, ν, hw', div_self hl]
          try ring
        · simp [y, u, ha]
          ring
      have hdvd : ∀ i, X ^ 2 ∣ (M *ᵥ (Sc *ᵥ y)) i := by
        intro i
        rw [Matrix.mulVec_mulVec, ← hWdef, hWy, pow_two]
        refine mul_dvd_mul_left X (X_dvd_iff.2 ?_)
        rw [map_sum]
        have : ∑ a, constantCoeff (C (ν a) * u a i) = (lam (Fin.last h'))⁻¹ * ∑ a, lam a * constantCoeff (u a i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [ν, div_eq_inv_mul]
          ring
        rw [this, hlam' i, mul_zero]
      have hc := i2 _ hdvd
      apply hc₀ne'
      funext a
      have := X_dvd_iff.1 (hc a)
      have e : constantCoeff ((Sc *ᵥ y) a) = c₀ a := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
        rw [Finset.sum_eq_single (Fin.last h')]
        · simp [y, hScdef, hSl']
        · intro b _ hb
          simp [y, hb]
        · simp
      rw [← e, this]; rfl
    have hker : (M.map constantCoeff) *ᵥ (S *ᵥ lam) = 0 := by
      rw [Matrix.mulVec_mulVec]
      funext i
      have := hlam' i
      have hW0 : ∀ a, a ≠ Fin.last h' → constantCoeff (u a i) = ((M.map constantCoeff) * S) i a := by
        intro a ha
        simp [u, ha, hWdef, hScdef, Matrix.mul_apply]
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a = Fin.last h'
      · subst ha; rw [hlast]; ring
      · rw [hW0 a ha]; ring
    obtain ⟨s, hs⟩ := hspan ⟨S *ᵥ lam, LinearMap.mem_ker.2 hker⟩
    have hs' : S *ᵥ lam = S *ᵥ (s • Pi.single (Fin.last h') 1) := by
      have e1 : S *ᵥ lam = s • c₀ := by simpa [hc₀def] using (congrArg Subtype.val hs).symm
      rw [e1, Matrix.mulVec_smul]
      congr 1
      funext i
      simp [Matrix.mulVec, hSl']
    have hinj : Function.Injective S.mulVec := by
      rw [Matrix.mulVec_injective_iff, Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det]; exact hS
    have hl := hinj hs'
    intro a
    by_cases ha : a = Fin.last h'
    · subst ha; exact hlast
    · rw [hl]; simp [ha]
  obtain ⟨P, hP, hPf⟩ := exists_unit_lift (Fin.castLEEmb hle) u hli
  refine ⟨P, Sc⁻¹, 1, by omega, hP, Matrix.isUnit_nonsing_inv_det _ hSc, ?_⟩
  have hW : W = (P * dm (h' + 1) (X ^ 1) : Matrix (Fin (2 * (h' + 1))) (Fin (h' + 1)) K⟦X⟧) := by
    refine Matrix.ext fun i a => ?_
    refine Eq.trans ?_ (mul_smithMatrix_apply hle P (X ^ 1) i a).symm
    rw [hPf]
    by_cases ha : a = Fin.last h'
    · subst ha
      simp [u, hw', mul_comm]
    · have : (a : ℕ) ≠ h' := fun e => ha (Fin.ext (by simp; omega))
      simp [u, ha, this]
  have e2 : smithProduct P (X ^ 1) Sc⁻¹ = W * Sc⁻¹ := by
    rw [hW]; exact (Matrix.mul_assoc _ _ _).symm
  rw [e2, hWdef, Matrix.mul_nonsing_inv_cancel_right _ _ hSc]

end ArtinAllFieldsProofs.MinorOrders
