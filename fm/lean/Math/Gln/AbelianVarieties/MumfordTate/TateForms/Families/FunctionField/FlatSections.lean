import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.RegularFunctionSize

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem ringHom_map_aeval_int₂ {R R' V : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (w : V → R)
    (Q : MvPolynomial V ℤ) : φ (MvPolynomial.aeval w Q) = MvPolynomial.aeval (fun v => φ (w v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]

theorem coordDeriv_finset_sum (h : Φ.Fam l) (β) {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → BaseFunction Φ)
    (hf : ∀ t, f t ∈ AnalyticFunctionRing h) : dy Φ β (∑ t ∈ s, f t) = ∑ t ∈ s, dy Φ β (f t) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 := coordDeriv_add h β (zero_mem (AnalyticFunctionRing h)) (zero_mem (AnalyticFunctionRing h))
    simp only [add_zero] at h0
    simp only [Finset.sum_empty]
    linear_combination -h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coordDeriv_add h β (hf a) (sum_mem fun t _ => hf t), ih]

theorem aeval_int_function_apply {V : Type} (w : V → BaseFunction Φ) (Q : MvPolynomial V ℤ) (τ : Φ.T) :
    MvPolynomial.aeval w Q τ = MvPolynomial.aeval (fun v => w v τ) Q :=
  ringHom_map_aeval_int₂ (Pi.evalRingHom (fun _ : Φ.T => ℂ) τ) w Q

theorem constFunction_apply_eq (c : ℂ) (y : Φ.T) : cst Φ c y = c := rfl

abbrev flatSectionVariable (n g m : ℕ) := ((Fin n × Fin (g + g) × Fin (g + g)) ⊕ Fin m) ⊕ (Fin (g + g) × Fin (g + g))

def flatSectionSystem {n g m : ℕ} (P : Fin n → (Fin n × Fin (g + g) × Fin (g + g)) ⊕ Fin m →
    MvPolynomial ((Fin n × Fin (g + g) × Fin (g + g)) ⊕ Fin m) ℤ) (ν : Fin n) :
    flatSectionVariable n g m → MvPolynomial (flatSectionVariable n g m) ℤ :=
  Sum.elim (fun a => MvPolynomial.rename Sum.inl (P ν a))
    (fun p => ∑ s, MvPolynomial.X (Sum.inl (Sum.inl (ν, p.1, s))) * MvPolynomial.X (Sum.inr (s, p.2)))

theorem flatFrameAtMovingPoint_holds : FlatFrameAtMovingPoint := by
  intro K₀ n g l _ Φ K hΦ hle hfin _
  have h : Std Φ K l := ⟨hΦ, hle, hfin⟩
  choose cf hcf using hΦ.conn
  obtain ⟨m, w, P, hw1, hw2, hw3⟩ := reg_sys h (fun q : Fin n × Fin (g + g) × Fin (g + g) =>
    fun τ : Φ.T => (cf q.1 q.2.1 q.2.2).1 τ) (fun q => reg_mem h _)
  obtain ⟨C0, hC0⟩ := poly_rec (flatSectionSystem P)
  let W : flatSectionVariable n g m → BaseFunction Φ := Sum.elim w fun p => if p.1 = p.2 then 1 else 0
  have hWreg : ∀ v, W v ∈ RegK Φ K := by
    rintro (a | p)
    · exact hw2 a
    · show (if p.1 = p.2 then 1 else 0) ∈ RegK Φ K
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  have hint : ∀ v, IsIntegral (RegK Φ K) (W v) := fun v => isIntegral_algebraMap (x := (⟨W v, hWreg v⟩ : RegK Φ K))
  choose sv hsv using fun v => sz_int h (hint v)
  refine ⟨∑ v, sv v + (∑ v, sv v) * C0 + C0, fun N X β i j => ?_⟩
  obtain ⟨Q, hQD, hQl, hQ⟩ := hC0 β.toMultiset.toList (Sum.inr (i, j))
  have hlen : β.toMultiset.toList.length = β.degree := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]; rfl
  rw [hlen] at hQD hQl
  have hmem : MvPolynomial.aeval W Q ∈ RegK Φ K := by
    have := ringHom_map_aeval_int₂ (RegK Φ K).subtype (fun v => (⟨W v, hWreg v⟩ : RegK Φ K)) Q
    exact this ▸ Subtype.prop _
  refine ⟨⟨_, X.le hmem⟩, hmem, ?_, fun τ => ?_⟩
  · have hsz := (Tow.isSz X h).aeval (fun v => (⟨W v, X.le (hWreg v)⟩ : X.S)) (s := ∑ v, sv v)
      (fun v => (Tow.isSz X h).mono (hsv v N X _) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ v))) Q hQD hQl
    have he : MvPolynomial.aeval (fun v => (⟨W v, X.le (hWreg v)⟩ : X.S)) Q = ⟨_, X.le hmem⟩ :=
      Subtype.ext (ringHom_map_aeval_int₂ X.S.subtype _ Q)
    rw [he] at hsz
    refine (Tow.isSz X h).mono hsz ?_
    have hlg : 1 ≤ Nat.log 2 (β.degree + 2) := Nat.log_pos (by norm_num) (by omega)
    generalize ∑ v, sv v = s at *
    generalize Nat.log 2 (β.degree + 2) = L at *
    generalize β.degree = d at *
    have h1 : s * (1 + C0 * d) ≤ s * (1 + C0 * d) * L := Nat.le_mul_of_pos_right _ hlg
    have h2 : s * (1 + C0 * d) + C0 * d ≤ (s + s * C0 + C0) * (d + 1) := by nlinarith [Nat.zero_le (s * d), Nat.zero_le (s * C0)]
    nlinarith [Nat.mul_le_mul_right L h2]
  · set M := (Φ.per τ)⁻¹
    let F : Fin (g + g) × Fin (g + g) → BaseFunction Φ := fun p y => (Φ.per y * M) p.1 p.2
    let Wτ : flatSectionVariable n g m → BaseFunction Φ := Sum.elim w F
    have hdec : ∀ p, F p = ∑ t, cst Φ (M t p.2) * fun y : Φ.T => Φ.per y p.1 t := by
      intro p; funext y
      simp only [F, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply]
      exact Finset.sum_congr rfl fun t _ => by rw [mul_comm]; rfl
    have hpr : ∀ a t, (fun y : Φ.T => Φ.per y a t) ∈ AnalyticFunctionRing hΦ := fun a t => isAnalytic_restrict hΦ (hΦ.an.2.1 a t)
    have han : ∀ v, Wτ v ∈ AnalyticFunctionRing hΦ := by
      rintro (a | p)
      · exact regularSubring_le_analyticSubring hΦ (hw2 a)
      · show F p ∈ AnalyticFunctionRing hΦ
        rw [hdec p]
        exact sum_mem fun t _ => mul_mem (const_mem_analyticSubring hΦ _) (hpr _ _)
    have hstep : ∀ k v, dy Φ (Finsupp.single k 1) (Wτ v) = MvPolynomial.aeval Wτ (flatSectionSystem P k v) := by
      rintro k (a | p)
      · simp only [Wτ, flatSectionSystem, Sum.elim_inl, MvPolynomial.aeval_rename, Sum.elim_comp_inl]
        exact hw3 k a
      · simp only [Wτ, flatSectionSystem, Sum.elim_inr]
        rw [hdec p, coordDeriv_finset_sum hΦ _ _ _ fun t => mul_mem (const_mem_analyticSubring hΦ _) (hpr _ _)]
        have hds : ∀ a t (y : Φ.T), dy Φ (Finsupp.single k 1) (fun y : Φ.T => Φ.per y a t) y =
            ∑ s, (cf k a s).1 y * Φ.per y s t := fun a t y =>
          (coordDeriv_single_restrict hΦ k (fun x => Φ.per x a t) y).trans (hcf k y y.2 a t)
        funext y
        simp only [coordDeriv_const_mul hΦ, Finset.sum_apply, Pi.mul_apply, constFunction_apply_eq, hds]
        simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, hw1, Finset.sum_apply,
          Pi.mul_apply, F, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    have hfold := hQ (BaseFunction Φ) (AnalyticFunctionRing hΦ) (fun ν => dy Φ (Finsupp.single ν 1)) Wτ han
      (fun k f hf f' hf' => ⟨coordDeriv_add hΦ _ hf hf', coordDeriv_single_mul hΦ k hf hf'⟩) hstep
    rw [← coordDeriv_eq_foldr_single hΦ β (han _)] at hfold
    have hev := congrFun hfold τ
    have hW : (fun v => W v τ) = fun v => Wτ v τ := by
      have hI : Φ.per τ * M = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (per_det hΦ τ.2))
      funext v
      rcases v with a | p
      · rfl
      · simp only [W, Wτ, F, Sum.elim_inr, hI, Matrix.one_apply]
        split_ifs <;> rfl
    calc MvPolynomial.aeval W Q τ = MvPolynomial.aeval (fun v => W v τ) Q := aeval_int_function_apply W Q τ
      _ = MvPolynomial.aeval (fun v => Wτ v τ) Q := by rw [hW]
      _ = MvPolynomial.aeval Wτ Q τ := (aeval_int_function_apply Wτ Q τ).symm
      _ = dy Φ β (Wτ (Sum.inr (i, j))) τ := hev.symm
      _ = _ := by
        show (_ : ℂ) * MvPowerSeries.coeff β (Φ.ser τ (ext Φ fun y : Φ.T => (Φ.per y * M) i j)) = _
        rw [ser_res hΦ (fun x => (Φ.per x * M) i j) τ.2]

end MumfordTateTateForms.LG
