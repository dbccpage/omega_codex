import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Shintani.LocalFactor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinShintaniFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem norm_sub_one_entry_le_one_of_mem_maximalCompact (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) {v : Pl k} {h : GL (Fin n) (v.adicCompletion k)} (hk : h ∈ KO v n) (i j : Fin n) :
    ‖(h.val - 1) i j‖ ≤ 1 := by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  refine (((hb.nrm v _).2.2 _).2).trans (max_le (((hc.ko v h).1 hk i j).1) ?_)
  rw [norm_neg, Matrix.one_apply]
  split_ifs <;> simp

theorem whittakerCoeff_mul_maximalCompact_off [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) {c : k} (h1 : CoefficientOperatorProperties k n c) {S : Finset (Pl k)} {A : Sys k} {Φ : G k n → ℂ} (cΦ : Continuous Φ)
    (sat : ∀ u ∉ S, Sat u Φ (A u)) {x : G k n} (hx : IsTrivialAtInfinityAndOn S x) (hk : ∀ v, gv v x ∈ KO v n) (y : G k n) : co c 0 Φ (y * x) = co c 0 Φ y := by
  have L : Lev ((S : Set (Pl k))ᶜ) 1 Φ := by
    refine hc.lev _ _ _ cΦ fun v hv y' g hy => ?_
    have e : y' = finitePlaceEmbedding v (gv v y') := by
      refine hc.ext _ _ ?_ fun w => ?_
      · rw [(hc.jF v _).1]
        exact Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
      · by_cases hw : w = v
        · subst hw; rw [(hc.jF w _).2.1]
        · rw [(hc.jF v _).2.2 w hw]; exact hy.2.1 w (by simpa using hw)
    rw [e]
    exact (sat v (by simpa using hv)).2.1 _ (hy.2.2 v).1 g
  rw [← h1.rt 0 Φ x y]
  congr 1
  funext u
  refine L x u ⟨by rw [hx.1]; simp, fun v hv => hx.2 v (by simpa using hv), fun v => ⟨hk v, fun i j => ?_⟩⟩
  rw [Units.val_one, map_one, norm_one]
  exact norm_sub_one_entry_le_one_of_mem_maximalCompact hb hc (hk v) i j

theorem glob [AdeleTopologyProperties k] (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hC : MirabolicCoefficientProperties) (hf : WhittakerFactorisationAtPlace) {X : LocalChoiceData₂ k n} (hX : X.Ok) {c : k} (h1 : CoefficientOperatorProperties k n c)
    {S : Finset (Pl k)} (hU : IsUnramifiedCharacterOff c S) {D : (Ad k)ˣ} (hD : IsDif D) {a b : Sys k} {z : ℂ} {Φ : G k n → ℂ} (cΦ : Continuous Φ) (iΦ : IsInvariantRationalUnipotentFromRow n Φ)
    (sat : ∀ u ∉ S, Sat u Φ (aZ a b z u)) (ne : ∀ u ∉ S, (aZ a b z u).prod ≠ 0) {y : G k n} (hy : ∀ u ∉ S, gv u y = 1) (T : Finset (Pl k)) :
    ∀ x, IsTrivialAtInfinityAndOn S x → (∀ v ∉ T, gv v x ∈ KO v n) → co c 0 Φ (y * x) = co c 0 Φ y * ∏ v ∈ T, loc X c a b v z (gv v x) := by
  induction T using Finset.induction_on with
  | empty =>
    intro x hx hk
    rw [Finset.prod_empty, mul_one]
    exact whittakerCoeff_mul_maximalCompact_off (hb k) (hc k n) h1 cΦ sat hx (fun v => hk v (Finset.notMem_empty v)) y
  | insert v T hv ih =>
    intro x hx hk
    rw [Finset.prod_insert hv]
    by_cases hS : v ∈ S
    · have k1 : gv v x ∈ KO v n := by rw [hx.2 v hS]; exact one_mem _
      rw [loc, if_pos k1, one_mul]
      refine ih x hx fun w hw => ?_
      by_cases e : w = v
      · subst e; exact k1
      · exact hk w (by simp [e, hw])
    · set x₁ : G k n := x * (finitePlaceEmbedding v (gv v x))⁻¹ with hx₁
      have c0 : glInfiniteComponent x₁ = 1 := by rw [hx₁, map_mul, map_inv, ((hc k n).jF v _).1, hx.1]; simp
      have c1 : gv v x₁ = 1 := by rw [hx₁, map_mul, map_inv, ((hc k n).jF v _).2.1, mul_inv_cancel]
      have c2 : ∀ w, w ≠ v → gv w x₁ = gv w x := fun w hw => by
        rw [hx₁, map_mul, map_inv, ((hc k n).jF v _).2.2 w hw, inv_one, mul_one]
      have o1 : IsTrivialAtInfinityAndOn S x₁ := ⟨c0, fun w hw => by rw [c2 w (fun e => hS (e ▸ hw))]; exact hx.2 w hw⟩
      have e : y * x = y * x₁ * finitePlaceEmbedding v (gv v x) := by rw [hx₁]; group
      rw [e, step hb hc hm hC hf hX h1 hU hD cΦ iΦ hS (sat v hS) (ne v hS) (gv v x) (by rw [map_mul, hy v hS, c1, one_mul]),
        ih x₁ o1 fun w hw => ?_]
      · rw [Finset.prod_congr rfl fun w hw => by rw [c2 w (fun e => hv (e ▸ hw))]]
        ring
      · by_cases e : w = v
        · subst e; rw [c1]; exact one_mem _
        · rw [c2 w e]; exact hk w (by simp [e, hw])

end GeneralLinearForms.Proofs₂.EisensteinShintaniFormula
