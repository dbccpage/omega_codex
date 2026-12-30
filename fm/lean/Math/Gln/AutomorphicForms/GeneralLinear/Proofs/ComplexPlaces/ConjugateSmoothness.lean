import Gln.AutomorphicForms.GeneralLinear.Proofs.ComplexPlaces.EntrywiseConjugate

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConjugateSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ComplexPlaces

variable {n : ℕ} {H : Type} [Group H]

theorem foldr_capelli_factors_conjGL (j : GL (Fin n) ℂ →* H) (u : ℂ) (σ : Equiv.Perm (Fin n)) (φ : H → ℂ) (L : List (Fin n)) :
    L.foldr (fun b f x => elementaryLieDerivative (j.comp (cjG n)) (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) φ =
    fun g => conj (L.foldr (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then (conj u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0)
      (fun x => conj (φ x)) g) := by
  induction L with
  | nil => funext g; simp
  | cons b L ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    funext g
    have h2 : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    rw [elemDeriv_comp_conjGL]
    simp only [Complex.conj_conj, map_add]
    congr 1
    split_ifs <;> simp [h2]

theorem capelli_comp_conjGL (j : GL (Fin n) ℂ →* H) (u : ℂ) (φ : H → ℂ) (g : H) :
    capelli (j.comp (cjG n)) u φ g = conj (capelli j (conj u) (fun x => conj (φ x)) g) := by
  unfold capelli
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [foldr_capelli_factors_conjGL, map_mul]
  simp

theorem conj_prod_map_add₂ (l : Multiset ℂ) (u : ℂ) : conj (l.map (u + ·)).prod = ((l.map conj).map (conj u + ·)).prod := by
  rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  simp

theorem smoothAt_conj_of_comp_conjGL (j₁ j₂ : GL (Fin n) ℂ →* H) (h : ∀ x, j₂ x = j₁ (cjG n x)) (φ : H → ℂ) (hs : SmoothAt j₁ φ) :
    SmoothAt j₂ (fun x => conj (φ x)) := by
  intro g
  obtain ⟨Φ, h1, h2⟩ := hs g
  have hc : ContDiff ℝ ∞ (fun x : Fin n → Fin n → ℂ => fun a b => conj (x a b)) :=
    contDiff_pi.2 fun a => contDiff_pi.2 fun b => Complex.conjCLE.contDiff.comp (contDiff_apply_apply ℝ ℂ a b)
  refine ⟨fun x => conj (Φ fun a b => conj (x a b)), ?_, fun y => ?_⟩
  · refine Complex.conjCLE.contDiff.comp_contDiffOn (h1.comp hc.contDiffOn fun x hx => ?_)
    have e : (Matrix.of fun a b => conj (x a b)).det = conj (Matrix.of x).det := by
      rw [RingHom.map_det]; rfl
    show (Matrix.of fun a b => conj (x a b)).det ≠ 0
    rw [e]
    exact (map_ne_zero _).2 hx
  · rw [h]
    exact congrArg conj (h2 (cjG n y))

theorem main : InfinitesimalCharacterAlongConj := by
  intro n H _ j φ l
  unfold HasAntiholomorphicInfinitesimalCharacter InfAt
  rw [Multiset.card_map]
  refine and_congr_right fun _ => and_congr ⟨fun hs => ?_, fun hs => ?_⟩ ⟨fun hc u g => ?_, fun hc u g => ?_⟩
  · exact smoothAt_conj_of_comp_conjGL (j.comp (cjG n)) j (fun x => by rw [MonoidHom.comp_apply, conjGL_conjGL₇]) φ hs
  · have := smoothAt_conj_of_comp_conjGL j (j.comp (cjG n)) (fun x => rfl) _ hs
    simpa using this
  · have := hc (conj u) g
    rw [capelli_comp_conjGL, Complex.conj_conj] at this
    have h3 := congrArg conj this
    rw [Complex.conj_conj, map_mul, conj_prod_map_add₂, Complex.conj_conj] at h3
    exact h3
  · rw [capelli_comp_conjGL, hc, map_mul, Complex.conj_conj, ← conj_prod_map_add₂, Complex.conj_conj]

end GeneralLinearForms.Proofs₂.ConjugateSmoothness
