import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.TangentFormSimilitude
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Statement
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.S
open Module Matrix Submodule ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas.D
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {W : GermWeightData p G} (X : FdAtEveryPrime p W)

theorem tangent_form_similitude_atEveryPrime {t} (ht : t = fun l => (X.τ (X.x l)).toAdd) : (X.d = 0 → ∀ φ : Dual ℤ_[p] _, (zC p ∘ φ ∘ t) ᵥ* J _ _ = 0) ∧ ∀ e, ∃ u, ∀ φ ψ : Dual ℤ_[p] _, (zC p ∘ φ ∘ t) ᵥ* J _ _ ⬝ᵥ zC p ∘ ψ ∘ t = u * ((zC p ∘ φ ∘ X.g e ∘ t) ᵥ* J _ _ ⬝ᵥ zC p ∘ ψ ∘ X.g e ∘ t) := by
  obtain ⟨D, hD⟩ := (jet_statement_holds p X.h).1
  obtain ⟨ev, ⟨⟨cv, -⟩, e1⟩, -⟩ := existsUnique_point_of_character (p := p) (h := X.h) (n := 0) 1 (pow_one _)
  obtain ⟨-, -, -, o1, o2, -, o3, o4, o5, -⟩ := X.ok
  have k : ∀ φ (s : Fin X.U.g ⊕ Fin X.U.g → _) (b : Matrix _ (Fin X.U.g ⊕ Fin X.U.g) _), ev ∘ D φ ∘ ((th p ∘ s - 1) ᵥ* b) = (zC p ∘ φ ∘ s) ᵥ* b.map ev := fun φ s b => funext fun j => by
    simp [vecMul, dotProduct, (hD φ).2, continuous_eval_smul cv, e1, mul_comm]
  replace o3 : X.ρ = th p ∘ t - 1 := o3.trans (by ext1; simp [ht, (o1 _).1])
  refine ⟨fun z φ => map_J (Fin X.U.g) ev ▸ (k φ t _).symm.trans (by rw [← o3, ← o4, z]; ext; simp), fun e => ⟨ev (X.u e), fun φ ψ => ?_⟩⟩
  obtain ⟨a, b⟩ := (o5 e).1
  have s : X.σ e ∘ X.ρ = th p ∘ X.g e ∘ t - 1 := by ext1; simp [o3, ((o2 _).2.2 e).2]
  rw [s, ← vecMul_transpose, one_smul, o3, ← vecMul_one (th p ∘ t - 1)] at a
  rw [o4, show X.σ e ∘ (X.ρ ᵥ* J _ _) = (X.σ e ∘ X.ρ) ᵥ* J _ _ from funext fun j => ((X.σ e).toRingHom.map_vecMul ..).trans (by rw [map_J]; rfl), s, o3, vecMul_vecMul, ← vecMul_smul] at b
  replace a := congrArg (ev ∘ D ψ ∘ ·) a
  replace b := congrArg (ev ∘ D φ ∘ ·) b
  simp only [k] at a b
  simp only [Matrix.map_mul, map_J, Matrix.map_one _ ev.map_zero ev.map_one, vecMul_one, transpose_map, vecMul_transpose, Matrix.map_smul' _ _ _ ev.map_mul] at a b
  rw [← a, dotProduct_mulVec, vecMul_vecMul, b, vecMul_smul, smul_dotProduct, smul_eq_mul]

theorem exists_mem_radical₂_atEveryPrime {ζ} (z0 : ζ ≠ 0) (h : ∀ η, Fintype.linearCombination ℂ_[p] X.a η ᵥ* J _ _ ⬝ᵥ Fintype.linearCombination ℂ_[p] X.a ζ = 0) {P : _ → Prop} (hB : ∀ B ≠ ⊤, IsPSaturated B → (∀ e, ∀ b ∈ B, X.g e b ∈ B) → ∃ ξ : Fin X.h → ℤ_[p], (∀ b ∈ B, ξ ⬝ᵥ b = 0) ∧ P (zC p ∘ ξ)) :
    ∃ ζ, (∀ η, Fintype.linearCombination ℂ_[p] X.a η ᵥ* J _ _ ⬝ᵥ Fintype.linearCombination ℂ_[p] X.a ζ = 0) ∧ P ζ := by
  obtain ⟨-, om⟩ := tangent_form_similitude_atEveryPrime X rfl
  generalize ht : (fun l => (X.τ (X.x l)).toAdd) = t at om
  have inj : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  have ha : X.a = fun i => zC p ∘ LinearMap.proj (R := ℤ_[p]) i ∘ t := ht ▸ rfl
  have hA : ∀ φ : Dual ℤ_[p] _, Fintype.linearCombination ℂ_[p] X.a (fun i => zC p (φ (Pi.single i 1))) = zC p ∘ φ ∘ t := fun φ => funext fun l => by
    simpa [ha, Fintype.linearCombination_apply, mul_comm] using (congrArg (zC p ∘ φ) (pi_eq_sum_univ' (t l))).symm
  let Γ : Matrix _ _ ℤ_[p] := fun i => ∑ l, ((t · i) ᵥ* J _ _) l • t l
  have hΓ : ∀ i (φ : Dual ℤ_[p] _), zC p (φ (Γ i)) = X.a i ᵥ* J _ _ ⬝ᵥ zC p ∘ φ ∘ t := fun i φ => by simp only [Γ, map_sum, map_smul, smul_eq_mul, map_mul, (zC p).map_vecMul, map_J, ha]; rfl
  clear_value Γ
  have al : ∀ v, (∀ i, X.a i ᵥ* J _ _ ⬝ᵥ v = 0) → ∀ η, Fintype.linearCombination ℂ_[p] X.a η ᵥ* J _ _ ⬝ᵥ v = 0 := fun v h η => by simp [Fintype.linearCombination_apply, sum_vecMul, smul_vecMul, sum_dotProduct, h]
  obtain ⟨ξ, u, v⟩ := hB (⨅ (φ : Dual ℤ_[p] _) (_ : ∀ i, φ (Γ i) = 0), LinearMap.ker φ) (fun o => by
      obtain ⟨ξ, u, v⟩ := exists_mulVec_eq_zero_iff.2 (inj (((zC p).map_det Γ).trans ((exists_mulVec_eq_zero_iff.1 ⟨ζ, z0, funext fun i => .trans (Finset.sum_congr rfl fun j _ => congrArg (· * _) (hΓ i (.proj j))) (by
        simpa [ha, Fintype.linearCombination_apply, dotProduct_sum, mul_comm, Pi.single_apply] using h (Pi.single i 1))⟩).trans (map_zero _).symm)))
      simp only [iInf_eq_top, LinearMap.ker_eq_top] at o
      exact u (funext fun j => by simpa using congr($(o ((dotProductBilin ℤ_[p] ℤ_[p]).flip ξ) (congrFun v)) (Pi.single j 1))))
    (fun a m => by simpa [hp.out.ne_zero] using m) fun e b m => by
      simp only [mem_iInf] at m ⊢
      refine fun φ h => m (φ ∘ₗ X.g e) fun i => inj ((hΓ i _).trans ?_)
      obtain ⟨u, q⟩ := om e⁻¹
      have := al _ (fun i => (hΓ i φ).symm.trans (by rw [h, map_zero])) fun j => zC p ((LinearMap.proj i ∘ₗ (X.g e⁻¹).toLinearMap) (Pi.single j 1))
      rw [ha, q, map_zero]; rw [hA] at this
      rw [show zC p ∘ (φ ∘ₗ (X.g e).toLinearMap) ∘ X.g e⁻¹ ∘ t = zC p ∘ φ ∘ t from funext fun l => congrArg (zC p ∘ φ) (by rw [map_inv]; exact (X.g e).apply_symm_apply _)]
      exact mul_eq_zero_of_right _ this
  refine ⟨_, al _ fun i => ?_, v⟩
  simpa [← hA, u (Γ i) (by simp +contextual)] using! (hΓ i (dotProductBilin ℤ_[p] ℤ_[p] ξ)).symm

theorem w6_of_atEveryPrime (fk : ConeFrameCocyclesAtEveryPrime) (cl : StableModuleVectorLinearAtOneAtEveryPrime) (bl : DecomposableVectorStatement) : M.W6AtEveryPrime := by
  intro p hp G _ _ _ W X le F sb st
  have g2 : 2 ≤ X.U.g := X.U.sf.1
  have ni := M.ni_of_genus_lt_atEveryPrime X fk (by omega)
  obtain ⟨r, δ, -, rk, hF, pv, -, -, -, -, dm, hB⟩ := cl p G W X F ni sb st
  obtain rfl | r0 := eq_or_ne r 0
  · exact .inl (wedge_eq_zero_of_degree_one sb hF pv)
  obtain ⟨L, hL⟩ := exists_linearMap_first_terms X.φ δ
  simp only [hL] at dm hB
  obtain ⟨-, i, j, n1⟩ := id ni
  exact .inr (mem_of_dotProduct_eq_zero_of_finrank sb (fun z => n1 ((congrArg (· ⬝ᵥ _) ((tangent_form_similitude_atEveryPrime X rfl).1 z (.proj i))).trans (zero_dotProduct _))) <| rk ▸ card_le_add_two_of_radical bl (A := Fintype.linearCombination _ X.a) (δ := L) (J_transpose ..) (isUnit_det_J ..).ne_zero (fun o => (hB ⊥ (have : Nonempty (Fin X.h) := ⟨i⟩; bot_ne_top) (by simp [IsPSaturated, hp.out.ne_zero]) (by simp)).elim fun ξ q => q.2 (by simp [o]))
    (fun ξ => dm ξ _ rfl) (linearIndependent_iff_injective_fintypeLinearCombination.1 ((fk p G W X).1 (fun k _ _ _ _ _ _ _ _ _ _ _ a _ _ => LinearIndependent k a) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => h) ni)) (by simp; omega)
    (x := Pi.single j 1) (y := Pi.single i 1) (by simpa using n1) (fun ζ z0 h => exists_mem_radical₂_atEveryPrime X z0 h hB) r0)

end ProPGrothendieck.MonodromyTensorLemmas.S
