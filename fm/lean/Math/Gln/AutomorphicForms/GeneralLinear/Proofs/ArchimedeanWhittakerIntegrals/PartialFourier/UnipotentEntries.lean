import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.PartialFourier.TriangularIntegrability

open Matrix MeasureTheory
open scoped Classical SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierTriangularIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

abbrev StrictIndexPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

def sg0 : StrictIndexPair (m + 1) ⊕ Fin (m + 1) → Tri (m + 1)
  | .inl p => ⟨(⟨p.1.1.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt p.2) p.1.2.isLt⟩, p.1.2), Nat.succ_le_of_lt p.2⟩
  | .inr b => ⟨(0, b), Fin.zero_le b⟩

lemma bijective_strictIndexPair_sum_to_tri : Function.Bijective (sg0 : StrictIndexPair (m + 1) ⊕ Fin (m + 1) → Tri (m + 1)) := by
  constructor
  · rintro (⟨⟨a, b⟩, h⟩ | b) (⟨⟨a', b'⟩, h'⟩ | b') hh
    · simp only [sg0, Subtype.mk.injEq, Prod.mk.injEq, Fin.mk.injEq, Nat.add_right_cancel_iff] at hh
      obtain ⟨h1, h2⟩ := hh
      have : a = a' := Fin.ext h1
      subst this; subst h2; rfl
    · have h1 : a.val + 1 = 0 := congrArg (fun t : Tri (m + 1) => t.1.1.val) hh
      omega
    · have h1 : 0 = a'.val + 1 := congrArg (fun t : Tri (m + 1) => t.1.1.val) hh
      omega
    · simp only [sg0, Subtype.mk.injEq, Prod.mk.injEq, true_and] at hh
      rw [hh]
  · rintro ⟨⟨a, b⟩, h⟩
    induction a using Fin.cases with
    | zero => exact ⟨.inr b, rfl⟩
    | succ i => exact ⟨.inl ⟨(i.castSucc, b), Fin.castSucc_lt_iff_succ_le.mpr h⟩, rfl⟩

def sg : StrictIndexPair (m + 1) ⊕ Fin (m + 1) ≃ Tri (m + 1) := Equiv.ofBijective sg0 bijective_strictIndexPair_sum_to_tri

def TriangularEntriesEquiv [MeasurableSpace 𝕜] : ((StrictIndexPair (m + 1) → 𝕜) × (Fin (m + 1) → 𝕜)) ≃ᵐ (Tri (m + 1) → 𝕜) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : StrictIndexPair (m + 1) ⊕ Fin (m + 1) => 𝕜)).symm.trans (MeasurableEquiv.piCongrLeft (fun _ => 𝕜) sg)

lemma measurePreserving_EE [MeasurableSpace 𝕜] (μ : Measure 𝕜) [SigmaFinite μ] :
    MeasurePreserving (TriangularEntriesEquiv : ((StrictIndexPair (m + 1) → 𝕜) × (Fin (m + 1) → 𝕜)) ≃ᵐ (Tri (m + 1) → 𝕜))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) :=
  (measurePreserving_sumPiEquivProdPi_symm (fun _ : StrictIndexPair (m + 1) ⊕ Fin (m + 1) => μ)).trans (measurePreserving_piCongrLeft (fun _ => μ) sg)

lemma EE_sg_eq_sum_elim [MeasurableSpace 𝕜] (u : StrictIndexPair (m + 1) → 𝕜) (c : Fin (m + 1) → 𝕜) (s : StrictIndexPair (m + 1) ⊕ Fin (m + 1)) :
    TriangularEntriesEquiv (u, c) (sg s) = Sum.elim u c s := by
  simp only [TriangularEntriesEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  cases s <;> rfl

lemma triangularEntriesEquiv_apply_zero_row [MeasurableSpace 𝕜] (u : StrictIndexPair (m + 1) → 𝕜) (c : Fin (m + 1) → 𝕜) (b : Fin (m + 1)) (h : (0 : Fin (m + 1)) ≤ b) :
    TriangularEntriesEquiv (u, c) ⟨(0, b), h⟩ = c b := EE_sg_eq_sum_elim u c (.inr b)

lemma EE_apply_succ [MeasurableSpace 𝕜] (u : StrictIndexPair (m + 1) → 𝕜) (c : Fin (m + 1) → 𝕜) (i : Fin m) (b : Fin (m + 1)) (h : i.succ ≤ b) :
    TriangularEntriesEquiv (u, c) ⟨(i.succ, b), h⟩ = u ⟨(i.castSucc, b), Fin.castSucc_lt_iff_succ_le.mpr h⟩ :=
  EE_sg_eq_sum_elim u c (.inl ⟨(i.castSucc, b), Fin.castSucc_lt_iff_succ_le.mpr h⟩)

lemma ent (y : GL (Fin (m + 1)) 𝕜) (u : StrictIndexPair (m + 1) → 𝕜) (hy : Uni y) (hc : cN y = u) (a b : Fin (m + 1)) :
    y.val a b = if a = b then 1 else if h : a < b then u ⟨(a, b), h⟩ else 0 := by
  rcases lt_or_ge a b with h | h
  · rw [if_neg h.ne, dif_pos h, ← hc]; rfl
  · rw [hy a b h]
    split_ifs with h1 h2
    · rfl
    · exact absurd h2 (not_lt.mpr h)
    · rfl

lemma mat [MeasurableSpace 𝕜] (y x : GL (Fin (m + 1)) 𝕜) (u : StrictIndexPair (m + 1) → 𝕜) (hy : Uni y) (hc : cN y = u) (c : Fin (m + 1) → 𝕜) :
    of.symm ((tri (TriangularEntriesEquiv (u, c)) + of fun a b : Fin (m + 1) => if b.val + 1 = a.val then (1 : 𝕜) else 0) * x.val) =
      (Fin.cons (c ᵥ* x.val) fun i : Fin m => (y * x).val i.castSucc : Mx (m + 1) 𝕜) := by
  funext a b
  induction a using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, of_symm_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [tri, triangularEntriesEquiv_apply_zero_row]
  | succ i =>
    simp only [Fin.cons_succ, of_symm_apply, Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [ent y u hy hc]
    simp only [Matrix.add_apply, tri, of_apply]
    rcases lt_trichotomy k.val i.val with h | h | h
    · have h1 : ¬ i.succ ≤ k := by simp [Fin.le_def]; omega
      have h2 : ¬ i.castSucc = k := by simp [Fin.ext_iff]; omega
      have h3 : ¬ i.castSucc < k := by simp [Fin.lt_def]; omega
      have h4 : ¬ k.val + 1 = i.succ.val := by simp; omega
      rw [dif_neg h1, if_neg h2, dif_neg h3, if_neg h4, add_zero]
    · have h1 : ¬ i.succ ≤ k := by simp [Fin.le_def]; omega
      have h2 : i.castSucc = k := by simp [Fin.ext_iff]; omega
      have h4 : k.val + 1 = i.succ.val := by simp; omega
      rw [dif_neg h1, if_pos h2, if_pos h4, zero_add]
    · have h1 : i.succ ≤ k := by simp [Fin.le_def]; omega
      have h2 : ¬ i.castSucc = k := by simp [Fin.ext_iff]; omega
      have h3 : i.castSucc < k := by simp [Fin.lt_def]; omega
      have h4 : ¬ k.val + 1 = i.succ.val := by simp; omega
      rw [dif_pos h1, if_neg h2, dif_pos h3, if_neg h4, add_zero, EE_apply_succ]

end GeneralLinearForms.Proofs₂.PartialFourierTriangularIntegral
