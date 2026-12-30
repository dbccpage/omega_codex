import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BasicWeight.CentralCharacterUnitary
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.ArchimedeanCoordinates
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ScalarActionWeightSumZero
open ArtinGaloisProofs.CentralCharacterAbsValue (sc map_sc)

theorem schur {H : Type} [Group H] {d : ℕ} {r : H →* WeilDeligneTheory.Mat d ℂ} (hr : WeilDeligneTheory.Irred r) {C : WeilDeligneTheory.Mat d ℂ}
    (hc : ∀ g, r g * C = C * r g) : ∃ a : ℂ, C = a • 1 := by
  obtain ⟨d0, hI⟩ := hr
  have : Nonempty (Fin d) := ⟨⟨0, d0⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' C)
  rcases hI (Module.End.eigenspace (Matrix.toLin' C) a) (fun g v hv => by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
      rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]) with e | e
  · exact absurd e ha
  · refine ⟨a, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
    have := Module.End.mem_eigenspace_iff.1 (e ▸ Submodule.mem_top : v ∈ Module.End.eigenspace (Matrix.toLin' C) a)
    rw [this]; simp

theorem isHighestWeight_apply_scalar {n d : ℕ} {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (z : ℂˣ) :
    ξ (sc z) = ((z : ℂ) ^ (∑ j, a j)) • (1 : WeilDeligneTheory.Mat d ℂ) := by
  obtain ⟨-, hirr, v, hv0, hv⟩ := h
  obtain ⟨α, hα⟩ := schur hirr (C := ξ (sc z)) fun g => by rw [← map_mul, ← map_mul, ArtinGaloisProofs.CentralCharacterAbsValue.sc_comm]
  have e := hv (sc z) fun i j hij => Matrix.diagonal_apply_ne _ (ne_of_gt hij)
  have hd : ∀ i : Fin n, (sc z : GL (Fin n) ℂ).val i i = (z : ℂ) := fun i => Matrix.diagonal_apply_eq _ i
  simp only [hd] at e
  rw [hα, Matrix.smul_mulVec, Matrix.one_mulVec] at e
  have h1 : α = ∏ i, (z : ℂ) ^ a i := by
    have h2 : (α - ∏ i, (z : ℂ) ^ a i) • v = 0 := by rw [sub_smul, e, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv0)
  rw [hα, h1]
  congr 1
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ z.ne_zero, ih]

theorem wt_sc {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ} (a : (E →+* ℂ) → Fin N → ℤ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (ArithmeticGroupCohomology.GLq E N) V) (h : ArtinGalois.RCt.IsWt a ρ)
    (c : (E : Type)ˣ) (r : ℝ) (hr : 0 < r) (hc : ∀ τ : E →+* ℂ, τ c = (r : ℂ)) (v : V) :
    ρ (sc c) v = ((r : ℂ) ^ (∑ τ, ∑ j, a τ j)) • v := by
  obtain ⟨l, e, rfl, he⟩ := h
  refine e.injective (funext fun p => ?_)
  rw [he, map_smul, Pi.smul_apply, smul_eq_mul]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  let z : ℂˣ := Units.mk0 (r : ℂ) hr0
  have hg : ∀ i, Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) (sc c : GL (Fin N) E) = sc z := fun i => by
    rw [map_sc]; exact congrArg sc (Units.ext (hc _))
  have hg' : Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (sc z : GL (Fin N) ℂ) = sc z := by
    rw [map_sc]; exact congrArg sc (Units.ext (Complex.conj_ofReal r))
  have hS : (∑ τ, ∑ j, l.a τ j) = ∑ i : AutomorphicRepresentationsGL.CP E, ((∑ j, l.a (AutomorphicRepresentationsGL.coE i) j) + ∑ j, l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j) := by
    have := ArtinGaloisProofs.cohn.sum_emb (E := E) fun τ => ((∑ j, l.a τ j : ℤ) : ℝ)
    exact_mod_cast this
  have hent : ∀ q, l.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) (sc c : GL (Fin N) E)) p q =
      if p = q then (r : ℂ) ^ (∑ τ, ∑ j, l.a τ j) else 0 := by
    intro q
    unfold ArtinGalois.RCt.WeightWithModels.ent
    simp only [hg, hg', isHighestWeight_apply_scalar (l.hw _) z, isHighestWeight_apply_scalar (l.hw' _) z, Matrix.smul_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      rw [if_pos rfl, hS]
      simp only [Matrix.one_apply_eq, mul_one, ← zpow_add₀ z.ne_zero]
      induction (Finset.univ : Finset (AutomorphicRepresentationsGL.CP E)) using Finset.induction_on with
      | empty => simp
      | insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ hr0, ih]; rfl
    · rw [if_neg hpq]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hpq
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases h1 : (p i).1 = (q i).1
      · rw [Matrix.one_apply_ne (fun h2 => hi (Prod.ext h1 h2)), mul_zero, mul_zero]
      · rw [Matrix.one_apply_ne h1, mul_zero, zero_mul]
  simp [hent]

theorem common {H : Type} [AddCommGroup H] [Module ℂ H] {ι : Type} (T : ι → Module.End ℂ H) (a : ι → ℂ)
    (hc : ∀ i j, Commute (T i) (T j)) (P : Finset ι) :
    ∀ x : H, x ≠ 0 → (∀ i ∈ P, ∃ k : ℕ, ((T i - a i • 1) ^ k) x = 0) →
      ∃ y, y ≠ 0 ∧ (∀ i ∈ P, T i y = a i • y) ∧ ∀ Q : Module.End ℂ H, (∀ i, Commute Q (T i)) → Q x = 0 → Q y = 0 := by
  induction P using Finset.induction_on with
  | empty => exact fun x hx _ => ⟨x, hx, by simp, fun _ _ h => h⟩
  | insert j P hj ih =>
    intro x hx hk
    obtain ⟨k, hk0⟩ := hk j (Finset.mem_insert_self _ _)
    have hne : ∃ k : ℕ, ((T j - a j • 1) ^ k) x = 0 := ⟨k, hk0⟩
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hne = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h => hx (by simpa [h] using Nat.find_spec hne)
    let L : Module.End ℂ H := (T j - a j • 1) ^ m
    have hx' : L x ≠ 0 := Nat.find_min hne (by omega)
    have hL : ∀ Q : Module.End ℂ H, Commute Q (T j) → Commute Q L := fun Q h =>
      (h.sub_right ((Commute.one_right Q).smul_right _)).pow_right m
    have hcomm : ∀ Q : Module.End ℂ H, Commute Q (T j) → Q x = 0 → Q (L x) = 0 := fun Q h h0 => by
      rw [← Module.End.mul_apply, (hL Q h).eq, Module.End.mul_apply, h0, map_zero]
    obtain ⟨y, hy, h1, h2⟩ := ih (L x) hx' fun i hi => by
      obtain ⟨k, hk⟩ := hk i (Finset.mem_insert_of_mem hi)
      exact ⟨k, hcomm _ (((hc i j).sub_left ((Commute.one_left _).smul_left _)).pow_left k) hk⟩
    refine ⟨y, hy, fun i hi => ?_, fun Q h h0 => h2 Q h (hcomm Q (h j) h0)⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have := h2 (T i - a i • 1) (fun q => (hc i q).sub_left ((Commute.one_left _).smul_left _)) (by
        rw [← Module.End.mul_apply, ← pow_succ', ← hm]; exact Nat.find_spec hne)
      exact sub_eq_zero.1 (by simpa using this)
    · exact h1 i hi

end ArtinGaloisProofs.ScalarActionWeightSumZero
