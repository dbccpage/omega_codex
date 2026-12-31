import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.MirabolicDichotomy

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ForcedZeros

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

def IsCommonUnitaryEigenPoint (Wa Wb : G k n → ℂ) (x : GL (Fin n) (v.adicCompletion k)) : Prop := ∃ c : ℂ, ‖c‖ = 1 ∧
  (∀ z, gv v z = 1 → Wa (z * finitePlaceEmbedding v x) = c * Wa z ∧ Wb (z * finitePlaceEmbedding v x) = c * Wb z) ∧ ∃ b κ, Uni b ∧ κ ∈ KO v n ∧ x = b * κ
def Qq (t : v.adicCompletion k) (Wa Wb : G k n → ℂ) (x : GL (Fin n) (v.adicCompletion k)) : Prop := LastRowCongruentOne t x ∧ IsCommonUnitaryEigenPoint Wa Wb x

theorem Aa_at_one (hm : St_mat) (Wa Wb : G k n → ℂ) : IsCommonUnitaryEigenPoint (v := v) Wa Wb 1 :=
  ⟨1, by simp, fun z _ => by simp, 1, 1, ((hm _ n).z0 1).1.2 ((hm _ n).qs 0).1, one_mem _, by simp⟩

section
variable (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hps : St_psi) {Wa Wb : G k n → ℂ} (tyA : ∀ y g, Uni y → Wa (y * g) = cb y * Wa g) (tyB : ∀ y g, Uni y → Wb (y * g) = cb y * Wb g)
include hb hc hm hps tyA tyB
theorem Aa_mul_left_of_Uni {y x : GL (Fin n) (v.adicCompletion k)} (hy : Uni y) (h : IsCommonUnitaryEigenPoint Wa Wb x) : IsCommonUnitaryEigenPoint Wa Wb (y * x) := by
  obtain ⟨c, hc1, h1, b, κ, ub, hκ, e⟩ := h
  have uy := GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.uni_jFin hb hc v hy
  refine ⟨cb (finitePlaceEmbedding v y : G k n) * c, by rw [norm_mul, hc1, mul_one]; exact (hps k).2.1 _, fun z hz => ?_, y * b, κ, ?_, hκ, by rw [e, mul_assoc]⟩
  · rw [map_mul, ← mul_assoc, GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.comm1 hc hz, mul_assoc, tyA _ _ uy, tyB _ _ uy, (h1 z hz).1, (h1 z hz).2, mul_assoc, mul_assoc]
    exact ⟨rfl, rfl⟩
  · exact ((hm _ n).z0 _).1.2 (((hm _ n).qs 0).2.1 _ _ (((hm _ n).z0 _).1.1 hy) (((hm _ n).z0 _).1.1 ub))

theorem Aa_mul_left_iff_of_Uni {y : GL (Fin n) (v.adicCompletion k)} (x) (hy : Uni y) : IsCommonUnitaryEigenPoint Wa Wb (y * x) ↔ IsCommonUnitaryEigenPoint Wa Wb x :=
  ⟨fun h => by
    have := Aa_mul_left_of_Uni hb hc hm hps tyA tyB (GeneralLinearForms.Proofs₂.TorusLaurentExpansion.uni_inv hm hy) h
    rwa [inv_mul_cancel_left] at this, Aa_mul_left_of_Uni hb hc hm hps tyA tyB hy⟩
end

theorem Aa_mul_right_of_mem_Kl {t : v.adicCompletion k} {Wa Wb : G k n → ℂ} (lA : HasLevelAlong v (finitePlaceEmbedding v) t Wa) (lB : HasLevelAlong v (finitePlaceEmbedding v) t Wb) {x m : GL (Fin n) (v.adicCompletion k)} (hmm : m ∈ PrincipalCongruenceSubgroup₉ v n t)
    (h : IsCommonUnitaryEigenPoint Wa Wb x) : IsCommonUnitaryEigenPoint Wa Wb (x * m) := by
  obtain ⟨c, hc1, h1, b, κ, ub, hκ, e⟩ := h
  refine ⟨c, hc1, fun z hz => ?_, b, κ * m, ub, mul_mem hκ hmm.1, by rw [e, mul_assoc]⟩
  rw [map_mul, ← mul_assoc, lA m hmm, lB m hmm]
  exact h1 z hz

theorem Qq_mul_right_iff_of_mem_Kl (hb : St_bas) (hc : St_cmp) (hm : St_mat) {t : v.adicCompletion k} {Wa Wb : G k n → ℂ} (lA : HasLevelAlong v (finitePlaceEmbedding v) t Wa) (lB : HasLevelAlong v (finitePlaceEmbedding v) t Wb)
    (x : GL (Fin n) (v.adicCompletion k)) {m} (hmm : m ∈ PrincipalCongruenceSubgroup₉ v n t) : Qq t Wa Wb (x * m) ↔ Qq t Wa Wb x :=
  ⟨fun h => by
    have i := GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.Kl_inv hb hc v hmm
    have := And.intro (Pc_mul_right_of_mem_Kl (hb k) (hc k n) (hm _ n) i h.1) (Aa_mul_right_of_mem_Kl lA lB i h.2)
    rwa [mul_inv_cancel_right] at this, fun h => ⟨Pc_mul_right_of_mem_Kl (hb k) (hc k n) (hm _ n) hmm h.1, Aa_mul_right_of_mem_Kl lA lB hmm h.2⟩⟩

theorem eigenPoint_or_vanishes_of_lastRow_near_one (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hps : St_psi) {M₀ M : (Ad k)ˣ} {μ : G k n →₀ ℂ} {U : Set (G k n)} (hT : IsCutOffOperatorAtPlace v n M₀ μ M U)
    {Λ Λ' : G k n → ℂ} (l : Lev {v} M₀ Λ) (l' : Lev {v} M₀ Λ') (ty : IsPartialWhittakerType 1 {v} 0 Λ) (ty' : IsPartialWhittakerType 1 {v} 0 Λ') (hy : ∃ y, gv v y = 1 ∧ Λ' y ≠ 0)
    (hn : 0 < n) {t : v.adicCompletion k} (ht : ‖t‖ < 1) (lA : HasLevelAlong v (finitePlaceEmbedding v) t (act μ Λ)) (lB : HasLevelAlong v (finitePlaceEmbedding v) t Λ') (x : GL (Fin n) (v.adicCompletion k)) (hx : LastRowCongruentOne t x) :
    IsCommonUnitaryEigenPoint (act μ Λ) Λ' x ∨ ∀ z, gv v z = 1 → act μ Λ (z * finitePlaceEmbedding v x) = 0 := by
  obtain ⟨p, κ, hp, hκ, rfl⟩ := dec (hb k) (hc k n) (hm _ n) hn ht x hx
  rcases alt hb hc hm hT l l' ty ty' hps hy p hp with h | h
  · exact Or.inl (Aa_mul_right_of_mem_Kl lA lB hκ h)
  · exact Or.inr fun z hz => by rw [map_mul, ← mul_assoc, lA κ hκ, h z hz]

theorem fc {t : v.adicCompletion k} {Wa Wb w₁ w₂ : G k n → ℂ} (alt : ∀ x, LastRowCongruentOne t x → IsCommonUnitaryEigenPoint Wa Wb x ∨ ∀ z, gv v z = 1 → Wa (z * finitePlaceEmbedding v x) = 0)
    (T1 : ∀ (x : GL (Fin n) (v.adicCompletion k)) (c : ℂ), (∀ z, gv v z = 1 → Wa (z * finitePlaceEmbedding v x) = c * Wa z) → ∀ z, gv v z = 1 → w₁ (z * finitePlaceEmbedding v x) = c * w₁ z)
    (T2 : ∀ (x : GL (Fin n) (v.adicCompletion k)) (c : ℂ), (∀ z, gv v z = 1 → Wb (z * finitePlaceEmbedding v x) = c * Wb z) → ∀ z, gv v z = 1 → w₂ (z * finitePlaceEmbedding v x) = c * w₂ z)
    (z y : G k n) (x : GL (Fin n) (v.adicCompletion k)) (hz : gv v z = 1) (hy : gv v y = 1) :
    (if LastRowCongruentOne t x then w₁ (z * finitePlaceEmbedding v x) * conj (w₂ (y * finitePlaceEmbedding v x)) else 0) = (if Qq t Wa Wb x then (1 : ℂ) else 0) * (w₁ z * conj (w₂ y)) := by
  by_cases hP : LastRowCongruentOne t x
  · by_cases hA : IsCommonUnitaryEigenPoint Wa Wb x
    · rw [if_pos hP, if_pos ⟨hP, hA⟩, one_mul]
      obtain ⟨c, hc1, h1, -⟩ := hA
      rw [T1 x c (fun z hz => (h1 z hz).1) z hz, T2 x c (fun z hz => (h1 z hz).2) y hy, map_mul]
      have : c * conj c = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]; simp
      calc _ = (c * conj c) * (w₁ z * conj (w₂ y)) := by ring
        _ = _ := by rw [this, one_mul]
    · rw [if_pos hP, if_neg (fun h => hA h.2), zero_mul]
      have h0 := (alt x hP).resolve_left hA
      rw [T1 x 0 (fun z hz => by rw [h0 z hz, zero_mul]) z hz, zero_mul, zero_mul]
  · rw [if_neg hP, if_neg (fun h => hP h.1), zero_mul]

end GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
