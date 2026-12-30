import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.UnipotentCongruence
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.UnramifiedCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.FiniteIndexMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.NewformConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.LocalUnipotentCongruence GeneralLinearForms.Proofs₂.UnramifiedAdditiveCharacterProof

section mat
variable {R : Type} [CommRing R] {m : ℕ}

def FirstRootCoordinate (ξ : R) : Blk m 1 → R := fun p => if p.1.2.val = 1 then ξ else 0

theorem firstRootCoordinate_add (ξ ξ' : R) : (FirstRootCoordinate (ξ + ξ') : Blk m 1 → R) = FirstRootCoordinate ξ + FirstRootCoordinate ξ' := by
  funext p; simp only [FirstRootCoordinate, Pi.add_apply]; split_ifs <;> simp

theorem block_firstRootCoordinate_apply (ξ : R) (a c : Fin m) : (blk (FirstRootCoordinate ξ) : Matrix (Fin m) (Fin m) R) a c = if a.val = 0 ∧ c.val = 1 then ξ else 0 := by
  simp only [blk, of_apply, FirstRootCoordinate]
  by_cases h : a.val < 1 ∧ 1 ≤ c.val
  · rw [dif_pos h]
    by_cases h2 : c.val = 1
    · rw [if_pos h2, if_pos ⟨by omega, h2⟩]
    · rw [if_neg h2, if_neg (fun e => h2 e.2)]
  · rw [dif_neg h, if_neg (fun e => h ⟨by omega, by omega⟩)]

theorem uni_zero : (uni (0 : Blk m 1 → R) : GL (Fin m) R) = 1 := by
  refine Units.ext ?_
  show 1 + blk (0 : Blk m 1 → R) = 1
  have : (blk (0 : Blk m 1 → R) : Matrix (Fin m) (Fin m) R) = 0 := by
    ext a c; simp only [blk, of_apply]; split_ifs <;> simp
  rw [this, add_zero]

theorem conj12 (M : MatApi R m) (hm : 1 < m) {b : GL (Fin m) R} (hb : IsUnipotentFromRow 1 b) (ξ : R) :
    Uni (b * uni (FirstRootCoordinate ξ) * b⁻¹) ∧ sup 0 (b * uni (FirstRootCoordinate ξ) * b⁻¹) = b.val ⟨0, by omega⟩ ⟨0, by omega⟩ * ξ := by
  have hb' : IsUnipotentFromRow 1 b⁻¹ := (M.qs 1).2.2 b hb
  have en : ∀ a c, (b * uni (FirstRootCoordinate ξ) * b⁻¹).val a c = (1 : Matrix (Fin m) (Fin m) R) a c + b.val a ⟨0, by omega⟩ * ξ * b⁻¹.val ⟨1, hm⟩ c := fun a c => by
    have e : (b * uni (FirstRootCoordinate ξ) * b⁻¹).val = 1 + b.val * blk (FirstRootCoordinate ξ) * b⁻¹.val := by
      show b.val * (1 + blk (FirstRootCoordinate ξ)) * b⁻¹.val = _
      rw [mul_add, mul_one, add_mul, Units.mul_inv]
    have e1 : ∀ j : Fin m, (b.val * (blk (FirstRootCoordinate ξ) : Matrix (Fin m) (Fin m) R)) a j = if j.val = 1 then b.val a ⟨0, by omega⟩ * ξ else 0 := fun j => by
      rw [Matrix.mul_apply, Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
      · rw [block_firstRootCoordinate_apply]
        by_cases h : j.val = 1
        · rw [if_pos ⟨rfl, h⟩, if_pos h]
        · rw [if_neg (fun e => h e.2), if_neg h, mul_zero]
      · intro i _ hi
        rw [block_firstRootCoordinate_apply, if_neg (fun e => hi (Fin.ext e.1)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [e, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single (⟨1, hm⟩ : Fin m)]
    · rw [e1, if_pos rfl]
    · intro j _ hj
      rw [e1, if_neg (fun e => hj (Fin.ext e)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have b0 : ∀ a : Fin m, 1 ≤ a.val → b.val a ⟨0, by omega⟩ = 0 := fun a ha => by
    rw [hb a _ ha (Fin.le_def.2 (Nat.zero_le _)), if_neg (fun e => by rw [e] at ha; simp at ha)]
  refine ⟨fun a c hac => ?_, ?_⟩
  · rw [en, Matrix.one_apply]
    by_cases ha : 1 ≤ a.val
    · rw [b0 a ha]; simp
    · have hc : c.val = 0 := by have := Fin.le_def.1 hac; omega
      have : b⁻¹.val ⟨1, hm⟩ c = 0 := by
        rw [hb' _ c le_rfl (Fin.le_def.2 (by show c.val ≤ 1; omega)), if_neg (fun e => by rw [← e] at hc; simp at hc)]
      rw [this]; simp
  · unfold sup
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m), Finset.sum_eq_single (⟨1, hm⟩ : Fin m)]
    · rw [if_pos ⟨Nat.zero_le _, rfl⟩, en, Matrix.one_apply_ne (fun e => by simpa using congrArg Fin.val e), hb' _ _ le_rfl le_rfl, if_pos rfl]
      ring
    · intro c _ hc
      rw [if_neg (fun e => hc (Fin.ext e.2.symm))]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      have ha' : 1 ≤ a.val := by
        by_contra h; exact ha (Fin.ext (by show a.val = 0; omega))
      refine Finset.sum_eq_zero fun c _ => ?_
      split_ifs with h
      · rw [en, b0 a ha', Matrix.one_apply_ne (fun e => by rw [e] at h; omega)]; simp
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
end mat

variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

theorem cond (Bs : AdeleComponentProperties k) {c : k} (hc : IsUnramifiedCharacterOff c ({v}ᶜ : Set (Pl k))) {D : (Ad k)ˣ} (hD : IsDif D) (τ : v.adicCompletion k) :
    (∀ ξ : v.adicCompletion k, ‖ξ‖ ≤ 1 → psi (algebraMap k (Ad k) c * ev v (τ * ξ)) = 1) ↔ ‖τ‖ ≤ 1 := by
  have d0 : pv v D.val ≠ 0 := (D.isUnit.map (pv v)).ne_zero
  have nc : ‖pv v (algebraMap k (Ad k) c)‖ = ‖pv v D.val‖ := hc.2 D hD v (by simp)
  have := hD.2.2 v ((pv v D.val)⁻¹ * pv v (algebraMap k (Ad k) c) * τ)
  rw [norm_mul, norm_mul, norm_inv, nc, inv_mul_cancel₀ (norm_ne_zero_iff.2 d0), one_mul] at this
  rw [← this]
  refine forall_congr' fun ξ => imp_congr_right fun _ => ?_
  rw [mul_ev Bs, mul_ev Bs]
  have e : pv v D.val * ((pv v D.val)⁻¹ * pv v (algebraMap k (Ad k) c) * τ * ξ) = pv v (algebraMap k (Ad k) c) * (τ * ξ) := by field_simp
  rw [e]

theorem idele_full (Bs : AdeleComponentProperties k) (v : Pl k) (t : (v.adicCompletion k)ˣ) : ∃ M : (Ad k)ˣ, pinf M.val = 1 ∧ pv v M.val = t.val ∧ ∀ w ≠ v, pv w M.val = 1 := by
  have fin : ∀ t : (v.adicCompletion k)ˣ, ∀ᶠ w in cofinite, ‖(if h : w = v then h ▸ t.val else 1 : w.adicCompletion k)‖ ≤ 1 := fun t => by
    refine (Set.finite_singleton v).subset fun w hw => ?_
    by_contra h
    exact hw (by show ‖(if h : w = v then h ▸ t.val else 1 : w.adicCompletion k)‖ ≤ 1; rw [dif_neg (fun e => h (Set.mem_singleton_iff.2 e))]; simp)
  obtain ⟨x, x1, x2⟩ := Bs.ex 1 (fun w => if h : w = v then h ▸ t.val else 1) (fin t)
  obtain ⟨x', x1', x2'⟩ := Bs.ex 1 (fun w => if h : w = v then h ▸ (t⁻¹).val else 1) (fin t⁻¹)
  have e : x * x' = 1 := by
    refine Bs.ext _ _ (by rw [map_mul, x1, x1', map_one, one_mul]) fun w => ?_
    rw [map_mul, x2, x2', map_one]
    by_cases h : w = v
    · subst h; simp
    · simp [h]
  exact ⟨⟨x, x', e, by rw [mul_comm]; exact e⟩, x1, by show pv v x = _; rw [x2]; simp, fun w hw => by show pv w x = _; rw [x2, dif_neg hw]⟩

def IntegralRootSubgroup (Bs : AdeleComponentProperties k) (v : Pl k) (m : ℕ) : Subgroup (GL (Fin m) (v.adicCompletion k)) where
  carrier := {y | ∃ ξ : v.adicCompletion k, ‖ξ‖ ≤ 1 ∧ y = uni (FirstRootCoordinate ξ)}
  one_mem' := ⟨0, by simp, by
    have : (FirstRootCoordinate (0 : v.adicCompletion k) : Blk m 1 → _) = 0 := by funext p; simp [FirstRootCoordinate]
    rw [this, uni_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨ξ, h1, rfl⟩ ⟨ξ', h2, rfl⟩
    exact ⟨ξ + ξ', norm_add_le_of_le_adicCompletion Bs _ _ h1 h2, by rw [firstRootCoordinate_add, uni_add]⟩
  inv_mem' := by
    rintro _ ⟨ξ, h1, rfl⟩
    refine ⟨-ξ, by rwa [norm_neg], inv_eq_of_mul_eq_one_right ?_⟩
    rw [← uni_add, ← firstRootCoordinate_add, add_neg_cancel]
    have : (FirstRootCoordinate (0 : v.adicCompletion k) : Blk m 1 → _) = 0 := by funext p; simp [FirstRootCoordinate]
    rw [this, uni_zero]

theorem integralRootSubgroup_le_integralGL (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) : IntegralRootSubgroup Bs v m ≤ KO v m := by
  rintro _ ⟨ξ, h1, rfl⟩
  have : ∀ p, ‖(FirstRootCoordinate ξ : Blk m 1 → v.adicCompletion k) p‖ ≤ 1 := fun p => by
    simp only [FirstRootCoordinate]; split_ifs
    · exact h1
    · simp
  exact (uni_kl Bs C _ (t := 1) this (by simpa using this)).1

end GeneralLinearForms.Proofs₂.NewformConstruction
