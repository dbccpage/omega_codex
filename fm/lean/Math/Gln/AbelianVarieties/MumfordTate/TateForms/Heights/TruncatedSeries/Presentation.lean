import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Part02
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ApproximationLemmas.NewtonIteration
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.PolynomialLength
open MvPolynomial NumberField Filter
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

lemma aeval_sub_aeval_mem_ideal {V A : Type} [CommRing A] (J : Ideal A) (x y : V → A) (h : ∀ v, x v - y v ∈ J)
    (p : MvPolynomial V ℤ) : aeval x p - aeval y p ∈ J := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : aeval x (p + q) - aeval y (p + q) = (aeval x p - aeval y p) + (aeval x q - aeval y q) := by
      simp only [map_add]; ring
    rw [e]; exact J.add_mem hp hq
  | mul_X p v hp =>
    have e : aeval x (p * X v) - aeval y (p * X v) = (aeval x p - aeval y p) * x v + aeval y p * (x v - y v) := by
      simp only [map_mul, aeval_X]; ring
    rw [e]; exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ (h v))

lemma low_mono₂ {V : Type} {s s' : ℕ} {p : MvPolynomial V ℤ} (h : Low s p) (hs : s ≤ s') : Low s' p :=
  ⟨h.1.trans hs, fun μ => (h.2 μ).trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hs)⟩

lemma low_one_X {V : Type} (v : V) : Low 1 (X v : MvPolynomial V ℤ) := by
  classical
  refine ⟨by simp [totalDegree_X], fun μ => ?_⟩
  rw [coeff_X']; split_ifs <;> norm_num

theorem polynomialPresentation_holds : S.PolynomialPresentation := by
  intro j B Γ I W _ _ _ P e
  classical
  choose G hG using fun γ => MumfordTateTateForms.LG.eulerProductNewtonIdentity_holds (j + 1) W (P γ)
  let oV : Ax Γ I B → MvPolynomial (W ⊕ I ⊕ Ax Γ I B) ℤ := fun a => X (Sum.inr (Sum.inr a))
  let gh : Γ → MvPolynomial (W ⊕ I ⊕ Ax Γ I B) ℤ := fun γ =>
    aeval (Sum.elim (fun w => X (Sum.inl w)) (fun c => oV (Sum.inl (Sum.inl (γ, c))))) (G γ)
  let xh : I → MvPolynomial (W ⊕ I ⊕ Ax Γ I B) ℤ := fun i => X (Sum.inr (Sum.inl i)) - gh (e i)
  let σN : Γ ⊕ Option Γ × Fin B → MvPolynomial (W ⊕ I ⊕ Ax Γ I B) ℤ :=
    Sum.elim gh (fun x => oV (Sum.inr (x.1.map Sum.inl, x.2)))
  let σF : (Γ ⊕ I) ⊕ Option (Γ ⊕ I) × Fin B → MvPolynomial (W ⊕ I ⊕ Ax Γ I B) ℤ :=
    Sum.elim (Sum.elim gh xh) (fun x => oV (Sum.inr x))
  let ou : MvPolynomial (W ⊕ I ⊕ Ax Γ I B) ℤ := oV (Sum.inl (Sum.inr ()))
  let Q : MvPolynomial (Fin 3) ℤ := X 0 * (∑ i ∈ Finset.range j, (1 - X 1 * X 0) ^ i) * X 2
  obtain ⟨CN, hCN⟩ := (MumfordTateTateForms.LU.lowProperty_holds (W ⊕ I ⊕ Ax Γ I B) (Γ ⊕ Option Γ × Fin B)).2 σN
  obtain ⟨CF, hCF⟩ := (MumfordTateTateForms.LU.lowProperty_holds (W ⊕ I ⊕ Ax Γ I B) ((Γ ⊕ I) ⊕ Option (Γ ⊕ I) × Fin B)).2 σF
  obtain ⟨CQ, hCQ⟩ := (MumfordTateTateForms.LU.lowProperty_holds (W ⊕ I ⊕ Ax Γ I B) (Fin 3)).1 Q
  filter_upwards [MumfordTateTateForms.LG.towerStmt (j + 1) B Γ, MumfordTateTateForms.LG.towerStmt (j + 1) B (Γ ⊕ I),
    Filter.eventually_ge_atTop (CQ * (CN + CF + 1) + 1)] with κ hTN hTF hκ
  intro N F hN hF
  obtain ⟨N', hN'L, hN'⟩ := hTN N hN
  obtain ⟨F₁, hF₁L, hF₁⟩ := hTF F hF
  have hκ0 : 0 < κ ^ 3 := pow_pos (by omega) 3
  refine ⟨aeval ![ou, aeval σN N', aeval σF F₁] Q, ?_, ?_⟩
  · have hs : 0 < (CN + CF + 1) * κ ^ 3 := Nat.mul_pos (by omega) hκ0
    have hL : ∀ i, Low ((CN + CF + 1) * κ ^ 3) (![ou, aeval σN N', aeval σF F₁] i) := by
      intro i
      fin_cases i
      · exact low_mono₂ (low_one_X _) (by omega)
      · exact low_mono₂ (hCN _ N' hκ0 hN'L) (Nat.mul_le_mul_right _ (by omega))
      · exact low_mono₂ (hCF _ F₁ hκ0 hF₁L) (Nat.mul_le_mul_right _ (by omega))
    refine low_mono₂ (hCQ _ _ hs hL) ?_
    calc CQ * ((CN + CF + 1) * κ ^ 3) = (CQ * (CN + CF + 1)) * κ ^ 3 := by ring
      _ ≤ κ * κ ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = κ ^ 4 := by ring
  · intro A _ 𝔪 t g g' u ξ o hPg hu ho
    set ψ := aeval (R := ℤ) (Sum.elim t (Sum.elim (fun i => g (e i) + ξ i) o)) with hψ
    have hle1 : 𝔪 ^ (j + 1) ≤ 𝔪 := Ideal.pow_le_self (by omega)
    have hle2 : 𝔪 ^ (j + 1) ≤ 𝔪 ^ j := Ideal.pow_le_pow_right (by omega)
    have hoV : ∀ a, ψ (oV a) = o a := by intro a; simp [hψ, oV]
    have hg : ∀ γ, ψ (gh γ) - g γ ∈ 𝔪 ^ (j + 1) := by
      intro γ
      have h2 : o (Sum.inl (Sum.inl (γ, false))) * (P γ).derivative.eval₂ (aeval t).toRingHom (g γ) - 1 =
          (o (Sum.inl (Sum.inl (γ, false))) - g' γ) * (P γ).derivative.eval₂ (aeval t).toRingHom (g γ) := by
        rw [sub_mul, (hPg γ).2]
      have := hG γ A 𝔪 t (g γ) (o (Sum.inl (Sum.inl (γ, true)))) (o (Sum.inl (Sum.inl (γ, false))))
        (by rw [(hPg γ).1]; exact Submodule.zero_mem _) (ho (Sum.inl (Sum.inl (γ, true))))
        (by rw [h2]; exact 𝔪.mul_mem_right _ (ho (Sum.inl (Sum.inl (γ, false)))))
      have heq : ψ (gh γ) = aeval (Sum.elim t fun c => cond c (o (Sum.inl (Sum.inl (γ, true))))
          (o (Sum.inl (Sum.inl (γ, false))))) (G γ) := by
        simp only [gh]
        rw [comp_aeval_apply]
        refine congrArg (fun f => aeval f (G γ)) ?_
        funext v
        rcases v with w | c
        · simp [hψ]
        · cases c <;> simp [hoV]
      rw [heq]; exact this
    have hx : ∀ i, ψ (xh i) - ξ i ∈ 𝔪 ^ (j + 1) := by
      intro i
      have e1 : ψ (xh i) - ξ i = -(ψ (gh (e i)) - g (e i)) := by
        simp only [xh, map_sub]; simp [hψ]; ring
      rw [e1]; exact neg_mem (hg _)
    have hFh : ψ (aeval σF F₁) - aeval (Sum.elim g ξ) F ∈ 𝔪 ^ (j + 1) := by
      have h1 := hF₁ A 𝔪 (Sum.elim g ξ) (fun x => o (Sum.inr x)) (fun v b => ho (Sum.inr (v, b)))
      have h2 : ψ (aeval σF F₁) - aeval (Sum.elim (Sum.elim g ξ) fun x => o (Sum.inr x)) F₁ ∈ 𝔪 ^ (j + 1) := by
        rw [comp_aeval_apply]
        apply aeval_sub_aeval_mem_ideal
        rintro ((γ | i) | x)
        · exact hg γ
        · exact hx i
        · simp [σF, hoV]
      have := (𝔪 ^ (j + 1)).add_mem h2 h1
      rwa [sub_add_sub_cancel] at this
    have hNh : ψ (aeval σN N') - aeval g N ∈ 𝔪 ^ (j + 1) := by
      have h1 := hN' A 𝔪 g (fun x => o (Sum.inr (x.1.map Sum.inl, x.2)))
        (fun v b => by cases v <;> exact ho (Sum.inr (_, b)))
      have h2 : ψ (aeval σN N') - aeval (Sum.elim g fun x => o (Sum.inr (x.1.map Sum.inl, x.2))) N' ∈ 𝔪 ^ (j + 1) := by
        rw [comp_aeval_apply]
        apply aeval_sub_aeval_mem_ideal
        rintro (γ | x)
        · exact hg γ
        · simp [σN, hoV]
      have := (𝔪 ^ (j + 1)).add_mem h2 h1
      rwa [sub_add_sub_cancel] at this
    have hQ : ψ (aeval ![ou, aeval σN N', aeval σF F₁] Q) =
        ψ ou * (∑ i ∈ Finset.range j, (1 - ψ (aeval σN N') * ψ ou) ^ i) * ψ (aeval σF F₁) := by
      simp only [Q, map_mul, map_sum, map_pow, map_sub, map_one, aeval_X]
      rfl
    rw [hQ]
    have ha : ψ ou - u ∈ 𝔪 := by rw [hoV]; exact ho (Sum.inl (Sum.inr ()))
    generalize ψ ou = a at ha ⊢
    generalize ψ (aeval σN N') = n at hNh ⊢
    generalize ψ (aeval σF F₁) = f at hFh ⊢
    generalize aeval g N = Ng at hNh hu ⊢
    generalize aeval (Sum.elim g ξ) F = Fv at hFh ⊢
    have hxm : 1 - n * a ∈ 𝔪 := by
      have e1 : 1 - n * a = u * (-(n - Ng)) + n * (-(a - u)) := by linear_combination -hu
      rw [e1]; exact 𝔪.add_mem (𝔪.mul_mem_left _ (neg_mem (hle1 hNh))) (𝔪.mul_mem_left _ (neg_mem ha))
    have hgeo : a * (∑ i ∈ Finset.range j, (1 - n * a) ^ i) * n = 1 - (1 - n * a) ^ j := by
      linear_combination (-1 : A) * geom_sum_mul (1 - n * a) j
    set S := ∑ i ∈ Finset.range j, (1 - n * a) ^ i
    have e2 : a * S * f - u * Fv = a * S * (f - Fv) + Fv * (a * S * u * (-(n - Ng))) - Fv * u * (1 - n * a) ^ j := by
      linear_combination (-(a * S * Fv)) * hu + (Fv * u) * hgeo
    rw [e2]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _ (hle2 hFh))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (neg_mem (hle2 hNh))))) ?_
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hxm j)

end MumfordTateTateForms.LU.S
