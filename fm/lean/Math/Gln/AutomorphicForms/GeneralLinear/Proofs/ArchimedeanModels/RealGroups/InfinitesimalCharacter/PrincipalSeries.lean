import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InfinitesimalCharacter.BorelEquivariance

open Filter Complex Matrix MeasureTheory RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesInfinitesimalCharacter₂
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SymmetricFunctions

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def chi (L : List CharacterEntry) (t : Fin n → 𝕜ˣ) : ℂ := ∏ i : Fin n, ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)

theorem chi_up (L : List CharacterEntry) (a : Fin n) (τ : 𝕜ˣ) :
    chi L (Function.update 1 a τ) = ch (L.getD a 0 + (0, ((n : ℂ) - 1) / 2 - a.val)) τ := by
  have R := GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.main GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜
  unfold chi
  rw [Finset.prod_eq_single a]
  · rw [Function.update_self, R.2.2.2.2.1]
    congr 1
    simp [ch, mp]
  · intro b _ hb
    rw [Function.update_of_ne hb, Pi.one_apply, (R.2.2.2.1 _).2.1]
    simp [mp, md]
  · simp

def CapelliEntryOperator (u : ℂ) (σ : Equiv.Perm (Fin n)) (a : Fin n) (H : GL (Fin n) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ :=
  fun y => elementaryLieDerivative (J n 𝕜) a (σ a) H y + if σ a = a then (u - ((n : ℂ) - 1) / 2 + a.val) * H y else 0

variable {L : List CharacterEntry} {H : GL (Fin n) 𝕜 → ℂ} (u : ℂ) (σ : Equiv.Perm (Fin n))

theorem op_fix (hch : DetCharacterShiftsDiagonalOperators) (h : Eqv (chi L) H) {a : Fin n} (ha : σ a = a) : CapelliEntryOperator u σ a H 1 = (u + rA 𝕜 (L.getD a 0)) * H 1 := by
  simp only [CapelliEntryOperator, ha, if_true]
  rw [complexField_diagonal_apply_one hch h a _ (chi_up L a)]
  simp [rA]; ring

theorem op_up (h : Eqv (chi L) H) {a : Fin n} (ha : a < σ a) : CapelliEntryOperator u σ a H 1 = 0 := by
  simp only [CapelliEntryOperator, ha.ne', if_false]
  rw [complexField_upper_apply_one_eq_zero h ha, add_zero]

theorem eq_Op (h : Eqv (chi L) H) (a : Fin n) : Eqv (chi L) (CapelliEntryOperator u σ a H) := by
  unfold CapelliEntryOperator; exact eq_op h _ _ _ _

theorem fold_eq (h : Eqv (chi L) H) (l : List (Fin n)) : Eqv (chi L) (l.foldr (CapelliEntryOperator u σ) H) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact eq_Op u σ ih a

theorem fold_fix (hch : DetCharacterShiftsDiagonalOperators) (h : Eqv (chi L) H) (l : List (Fin n)) (hl : ∀ a ∈ l, σ a = a) :
    l.foldr (CapelliEntryOperator u σ) H 1 = (l.map fun a : Fin n => u + rA 𝕜 (L.getD a.val 0)).prod * H 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, op_fix u σ hch (fold_eq u σ h l) (hl a (by simp)), ih fun b hb => hl b (by simp [hb])]
    simp [mul_assoc]

theorem fold_ne (hch : DetCharacterShiftsDiagonalOperators) (h : Eqv (chi L) H) (hσ : σ ≠ 1) : (List.finRange n).foldr (CapelliEntryOperator u σ) H 1 = 0 := by
  have hne : ({a | σ a ≠ a} : Set (Fin n)).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    refine hσ (Equiv.ext fun a => ?_)
    by_contra ha
    have : a ∈ ({a | σ a ≠ a} : Set (Fin n)) := ha
    rw [hc] at this; exact this
  obtain ⟨a, ha, hmin⟩ := (wellFounded_lt (α := Fin n)).has_min _ hne
  have hfix : ∀ b, b < a → σ b = b := fun b hb => by
    by_contra hc; exact hmin b hc hb
  have hlt : a < σ a := by
    rcases lt_trichotomy a (σ a) with h1 | h1 | h1
    · exact h1
    · exact absurd h1.symm ha
    · exact absurd (σ.injective (hfix _ h1)) ha
  obtain ⟨s, t, hst⟩ := List.append_of_mem (List.mem_finRange a)
  have hp := List.pairwise_lt_finRange n
  rw [hst, List.pairwise_append] at hp
  rw [hst, List.foldr_append, List.foldr_cons,
    fold_fix u σ hch (eq_Op u σ (fold_eq u σ h t) a) s fun b hb => hfix b (hp.2.2 b hb a (by simp)),
    op_up u σ (fold_eq u σ h t) hlt, mul_zero]

theorem core (hR : CapelliOperatorRowDeterminant) (hch : DetCharacterShiftsDiagonalOperators) (hK : CapelliCommutesWithRightTranslation) {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L) (g : GL (Fin n) 𝕜) :
    capelli (J n 𝕜) u f g = ((List.finRange n).map fun a : Fin n => u + rA 𝕜 (L.getD a.val 0)).prod * f g := by
  have h1 := hK 𝕜 n f u 1 g hf.1
  rw [one_mul] at h1
  have hE : Eqv (chi L) (fun z => f (z * g)) := fun y t z hy => by
    simp only; rw [mul_assoc, hf.2 y t _ hy]; rfl
  rw [← h1, hR 𝕜 n _ u 1 (GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.smoothGL_mul_right hf.1 g), Finset.sum_eq_single 1]
  · have := fold_fix u 1 hch hE (List.finRange n) (fun _ _ => rfl)
    rw [one_mul] at this
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
    exact this
  · intro σ _ hσ
    have := fold_ne u σ hch hE hσ
    show _ * (List.finRange n).foldr (CapelliEntryOperator u σ) (fun z => f (z * g)) 1 = 0
    rw [this, mul_zero]
  · simp

theorem map_getD_finRange_eq (hL : L.length = n) : (List.finRange n).map (fun a => L.getD a.val 0) = L := by
  refine List.ext_getElem (by simp [hL]) fun i h1 h2 => ?_
  simp [List.getElem?_eq_getElem h2]

theorem inf (hR : CapelliOperatorRowDeterminant) (hch : DetCharacterShiftsDiagonalOperators) (hK : CapelliCommutesWithRightTranslation) (hL : L.length = n) {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L) :
    InfAt (J n 𝕜) f ((L : Multiset CharacterEntry).map (rA 𝕜)) := by
  refine ⟨by simp [hL], hf.1, fun u g => ?_⟩
  rw [core u hR hch hK hf g]
  congr 1
  have : ((L : Multiset CharacterEntry).map (rA 𝕜)).map (u + ·) = ((List.finRange n).map fun a : Fin n => u + rA 𝕜 (L.getD a.val 0) : List ℂ) := by
    conv_lhs => rw [← map_getD_finRange_eq hL]
    simp only [Multiset.map_coe, List.map_map]; rfl
  rw [this, Multiset.prod_coe]

def cj (x : CharacterEntry) : CharacterEntry := (-x.1, conj x.2)

theorem main : CapelliOperatorRowDeterminant → DetCharacterShiftsDiagonalOperators → CapelliCommutesWithRightTranslation → PrincipalSeriesInfinitesimalCharacter := by
  intro hR hch hK 𝕜 _ n L hL f hf
  refine ⟨inf hR hch hK hL hf, ?_⟩
  have hf' : (fun g => conj (f g)) ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (L.map cj) := by
    refine ⟨GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.smoothGL_conj hf.1, fun y t g hy => ?_⟩
    simp only
    rw [hf.2 y t g hy, map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, GeneralLinearForms.Proofs₂.RankOneLocalParameter.conj_character₂ (GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.main GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main)]
    have e0 : (L.map cj).getD i.val 0 = cj (L.getD i.val 0) := by
      have c0 : cj 0 = 0 := Prod.ext (by simp [cj]) (by simp [cj])
      conv_lhs => rw [← c0]
      rw [List.getD_map]
    rw [e0]
    congr 1
    unfold mp
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    simp [map_ofNat]
  have h2 := inf hR hch hK (L := L.map cj) (by simpa using hL) hf'
  unfold ArchimedeanParameters.HasAntiholomorphicInfinitesimalCharacter
  convert h2 using 1
  simp only [Multiset.map_coe, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp [cj, rA, rB, map_ofNat]; ring

end GeneralLinearForms.Proofs₂.PrincipalSeriesInfinitesimalCharacter₂
