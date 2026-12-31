import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.RankinSelbergZeros
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.EulerProduct.AllPlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.FiniteSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.EulerProductAllPlaces

section eu
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem euP [AdeleTopologyProperties k] (hc : St_cmp) (hm : St_mat) (h1 : St_eu1) (S : Finset (Pl k)) (H : G k n → ℂ) (E : Pl k → ℂ) (Ls : ℂ)
    (hH : Measurable H) (hZ : IsInvariantUnipotentTrivialColumns 0 H) (hI : Integrable H (qm k n 0))
    (hE : ∀ v ∉ S, ∃ (ϖ : (v.adicCompletion k)ˣ) (c : (Fin n → ℤ) → ℂ), Unif v ϖ ∧
      (∀ g (l : Fin n → ℤ), NK v g → H (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = c l * H g) ∧
      ∀ L, HasSum (fun l => c l * (q v : ℂ) ^ twoRhoPairing l) L → L * E v = 1)
    (hP : HasProd (fun v : {v // v ∉ S} => (E v)⁻¹) Ls) :
    ∫ g, H g ∂qm k n 0 = (∫ g in {g | ∀ v ∉ S, NK v g}, H g ∂qm k n 0) * Ls := by
  have hcl : ∀ v : {v // v ∉ S}, IsClopen {g : G k n | NK v.1 g} := fun v => by
    obtain ⟨ϖ, c, hϖ, -⟩ := hE v.1 v.2
    exact isClopen_unipotentCompact h1 v.1 ϖ hϖ
  have hl := lim S H hH hI hcl
  have hs : ∀ (T : Finset {v // v ∉ S}) (v : {v // v ∉ S}), v ∉ T →
      ∫ g in IwasawaSetAtPlaces S n T, H g ∂qm k n 0 = (E v.1)⁻¹ * ∫ g in IwasawaSetAtPlaces S n (insert v T), H g ∂qm k n 0 := by
    intro T v hv
    obtain ⟨ϖ, c, hϖ, hr, hL⟩ := hE v.1 v.2
    have h2 := step hc hm h1 S H hH hZ hI hcl T v hv ϖ c hϖ hr
    by_cases h0 : ∫ g in IwasawaSetAtPlaces S n (insert v T), H g ∂qm k n 0 = 0
    · rw [h0] at h2 ⊢
      simp only [mul_zero] at h2 ⊢
      exact h2.unique hasSum_zero
    · have h2 := h2.mul_right (∫ g in IwasawaSetAtPlaces S n (insert v T), H g ∂qm k n 0)⁻¹
      simp only [mul_inv_cancel_right₀ h0] at h2
      have h3 := hL _ h2
      have he : E v.1 ≠ 0 := by
        intro h; rw [h, mul_zero] at h3; exact zero_ne_one h3
      field_simp at h3 ⊢
      exact h3
  have hp : ∀ T : Finset {v // v ∉ S},
      ∫ g, H g ∂qm k n 0 = (∏ v ∈ T, (E v.1)⁻¹) * ∫ g in IwasawaSetAtPlaces S n T, H g ∂qm k n 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : IwasawaSetAtPlaces S n (∅ : Finset {v // v ∉ S}) = Set.univ := by ext; simp [IwasawaSetAtPlaces]
      rw [this, setIntegral_univ]; simp
    | insert v T hv ih =>
      rw [ih, hs T v hv, Finset.prod_insert hv]; ring
  rw [HasProd, SummationFilter.unconditional_filter] at hP
  have h4 := (hP.mul hl).congr fun T => (hp T).symm
  rw [mul_comm]
  exact tendsto_nhds_unique h4 tendsto_const_nhds |>.symm
end eu

section mat
variable {R : Type} [CommRing R] {m : ℕ}

theorem exists_scalar_mul_mul_blockEmbed (hm : St_mat) (P : GL (Fin (m + 1)) R) (hP : HasLastRowZeroOffDiagonal P) : ∃ (z : Rˣ) (y : GL (Fin (m + 1)) R) (a : GL (Fin m) R),
    z.val = P.val (Fin.last m) (Fin.last m) ∧ IsUnipotentTrivialColumns₂ m y ∧ P = blockScalarDiagonal (m + 1) z * y * up m.le_succ a := by
  have hz : ∀ b : Fin (m + 1), b ≠ Fin.last m → P.val (Fin.last m) b = 0 := fun b hb =>
    hP b (lt_of_le_of_ne (Nat.lt_succ_iff.1 b.2) fun e => hb (Fin.ext e))
  have h1 : P.val (Fin.last m) (Fin.last m) * P.inv (Fin.last m) (Fin.last m) = 1 := by
    have h := congrFun (congrFun P.val_inv (Fin.last m)) (Fin.last m)
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last m) (fun b _ hb => by rw [hz b hb, zero_mul]) (by simp)] at h
    simpa using h
  let z : Rˣ := ⟨P.val (Fin.last m) (Fin.last m), P.inv (Fin.last m) (Fin.last m), h1, by rw [mul_comm]; exact h1⟩
  have hQ : IsUnipotentFromRow m ((blockScalarDiagonal (m + 1) z)⁻¹ * P) := by
    intro a b ha hb
    have ea : a = Fin.last m := Fin.ext (le_antisymm (Nat.lt_succ_iff.1 a.2) ha)
    subst ea
    show ((diagonal fun a : Fin (m + 1) => if a.val < m + 1 then ((z⁻¹ : Rˣ) : R) else 1) * P.val) (Fin.last m) b = _
    rw [Matrix.diagonal_mul]
    by_cases e : Fin.last m = b
    · subst e
      simp only [Fin.val_last, Nat.lt_succ_self, if_true]
      exact z.inv_mul
    · rw [hz b (Ne.symm e), mul_zero, if_neg e]
  obtain ⟨y, a, hy, e⟩ := ((hm R (m + 1)).qz m m.le_succ _).1 hQ
  refine ⟨z, y, a, rfl, hy, ?_⟩
  rw [mul_assoc, ← e, mul_inv_cancel_left]

theorem eq_one_of_blockEmbed (hm : St_mat) (a : GL (Fin m) R) (h : IsUnipotentTrivialColumns₂ m (up m.le_succ a)) : a = 1 := by
  apply Units.ext
  ext i j
  have e := ((hm R (m + 1)).up m m.le_succ a).2.2.2.2 i.castSucc j.castSucc
  rw [dif_pos ⟨i.2, j.2⟩] at e
  show a.val i j = _
  have e' : a.val i j = (up m.le_succ a).val i.castSucc j.castSucc := e.symm
  rw [e']
  by_cases hij : i = j
  · subst hij
    rw [h.1 _ _ le_rfl]; simp
  · rw [h.2 _ _ j.2 (fun e => hij (Fin.castSucc_injective _ e))]
    simp [Matrix.one_apply, hij]
end mat

end GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃
