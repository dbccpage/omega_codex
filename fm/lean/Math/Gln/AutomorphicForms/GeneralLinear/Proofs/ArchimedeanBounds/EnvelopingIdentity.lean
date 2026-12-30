import Gln.AutomorphicForms.GeneralLinear.ArchimedeanBounds.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.NilradicalIdeal
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LieTheory.RowDeterminants.ShiftedDiagonal
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliOperator.DeterminantFormula
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ColumnEntries

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_res
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.FirstRowExpansion

variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

theorem EE_satisfiesGlRelations₂ {R : Type} [Ring R] {x d : Fin n → Fin n → R} (h : ArchimedeanModels.Wey x d) (a b c e : Fin n) :
    ArchimedeanModels.PolarisationOperator x d a b * ArchimedeanModels.PolarisationOperator x d c e - ArchimedeanModels.PolarisationOperator x d c e * ArchimedeanModels.PolarisationOperator x d a b = (if b = c then ArchimedeanModels.PolarisationOperator x d a e else 0) - if e = a then ArchimedeanModels.PolarisationOperator x d c b else 0 := by
  have key : ∀ a b c e, ArchimedeanModels.PolarisationOperator x d a b * ArchimedeanModels.PolarisationOperator x d c e = ∑ k, ∑ l, x k a * x l c * (d k b * d l e) + if b = c then ArchimedeanModels.PolarisationOperator x d a e else 0 := by
    intro a b c e
    have : ∀ k l, x k a * d k b * (x l c * d l e) = x k a * x l c * (d k b * d l e) + if k = l ∧ b = c then x k a * d l e else 0 := by
      intro k l
      rw [mul_assoc, ← mul_assoc (d k b), eq_add_of_sub_eq (h.2.2 k b l c)]
      split_ifs <;> noncomm_ring
    simp only [ArchimedeanModels.PolarisationOperator, Finset.sum_mul_sum, this, Finset.sum_add_distrib]
    by_cases hb : b = c <;> simp [hb]
  rw [key, key, Finset.sum_comm (f := fun k l => x k c * x l a * _)]
  simp only [h.1 _ c _ a, h.2.1 _ e _ b]
  abel

abbrev J (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : GL (Fin n) 𝕜 →* GL (Fin n) 𝕜 := MonoidHom.id _

def ElementaryMatrixOperator₃ (a b : Fin n) : Module.End ℂ (V 𝕜 n) := (ComplexifiedBasisField a b).1
theorem Ev_val (a b : Fin n) (f : V 𝕜 n) : (ElementaryMatrixOperator₃ a b f).1 = elementaryLieDerivative (J 𝕜 n) a b f.1 := funext (complexifiedBasisField_apply a b f)

theorem Ev_gl : SatisfiesGlRelations₂ (ElementaryMatrixOperator₃ (𝕜 := 𝕜) (n := n)) := by
  intro a b c e
  have hp := MatrixDerivatives.main
  have v : ∀ a b (f : CapelliDeterminantFormula.SS hp 𝕜 n), (ArchimedeanModels.PolarisationOperator (CapelliDeterminantFormula.X hp) (CapelliDeterminantFormula.PartialDerivativeEnd hp) a b f).1 = elementaryLieDerivative (J 𝕜 n) a b f.1 :=
    fun a b f => funext (CapelliDeterminantFormula.polarisationOperator_val hp a b f)
  refine LinearMap.ext fun f => Subtype.ext ?_
  have := congrArg (fun A : AddMonoid.End (CapelliDeterminantFormula.SS hp 𝕜 n) => (A ⟨f.1, f.2⟩).1) (EE_satisfiesGlRelations₂ (CapelliDeterminantFormula.weylOperator₃ hp) a b c e)
  have s1 : ∀ (A B : AddMonoid.End (CapelliDeterminantFormula.SS hp 𝕜 n)) f, ((A - B) f).1 = (A f).1 - (B f).1 := fun _ _ _ => rfl
  have s2 : ∀ (A B : AddMonoid.End (CapelliDeterminantFormula.SS hp 𝕜 n)) f, ((A * B) f) = A (B f) := fun _ _ _ => rfl
  have s3 : ∀ f, ((0 : AddMonoid.End (CapelliDeterminantFormula.SS hp 𝕜 n)) f).1 = 0 := fun _ => rfl
  split_ifs at this ⊢ <;>
    simpa only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, Submodule.coe_sub, s1, s2, s3, v, Submodule.coe_zero, Ev_val] using this

theorem map_cdet_eq_capelli {N : Type} [AddCommGroup N] [Module ℂ N] (E : Fin m → Fin m → Module.End ℂ N) (ρ : N →ₗ[ℂ] GL (Fin m) 𝕜 → ℂ)
    (h : ∀ a b f, ρ (E a b f) = elementaryLieDerivative (J 𝕜 m) a b (ρ f)) (u : ℂ) (f : N) : ρ (capelliDeterminant E u f) = capelli (J 𝕜 m) u (ρ f) := by
  funext g
  rw [capelliDeterminant, capelli, LinearMap.sum_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.smul_apply, map_zsmul, Pi.smul_apply, zsmul_eq_mul]
  refine congrArg _ (congrFun ?_ g)
  generalize List.finRange m = l
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.foldr_cons, ← ih, LinearMap.add_apply, map_add, h]
    funext x
    split_ifs
    · rw [Module.algebraMap_end_apply, map_smul]; rfl
    · rw [LinearMap.zero_apply, map_zero]; rfl

theorem cap_val (u : ℂ) (f : V 𝕜 n) : (capelliDeterminant ElementaryMatrixOperator₃ u f).1 = capelli (J 𝕜 n) u f.1 := map_cdet_eq_capelli ElementaryMatrixOperator₃ (V 𝕜 n).subtype Ev_val u f

theorem curve {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (g : GL (Fin n) 𝕜) {γ : ℝ → GL (Fin n) 𝕜} {X : Matrix (Fin n) (Fin n) 𝕜} (h0 : γ 0 = 1)
    (hγ : HasDerivAt (fun t => vl (γ t)) (X : Mx n 𝕜) 0) : HasDerivAt (fun t => f (g * γ t)) (lie (J 𝕜 n) X f g) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => vl (g * γ t)) (mulL g.val X) 0 := (mulL g.val).hasFDerivAt.comp_hasDerivAt 0 hγ
  have h2 : DifferentiableAt ℝ (ex0 f) (vl (g * γ 0)) := dat U_open ((smooth_iff_contDiffOn_extendZero f).1 hf) (mem_U _)
  have h3 := h2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  rw [h0, mul_one] at h3
  rw [lie_eq hf]
  exact h3.congr_of_eventuallyEq (Eventually.of_forall fun t => (extendZero_apply_toMatrix f _).symm)

theorem lie_up {f : GL (Fin (m + 1)) 𝕜 → ℂ} (hf : Sm f) (a b : Fin m) (c : 𝕜) (h : GL (Fin m) 𝕜) :
    lie (J 𝕜 m) (single a b c) (fun x => f (up m.le_succ x)) h = lie (J 𝕜 (m + 1)) (single a.castSucc b.castSucc c) f (up m.le_succ h) := by
  refine Eq.trans ?_ (curve hf (up m.le_succ h) (γ := fun t => up m.le_succ (ex (single a b c) t)) (by rw [ex_zero, map_one]) ?_).deriv
  · simp only [lie, map_mul]; rfl
  · refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
    simp only [vl, ColumnsBlocksConjugation.up_apply]
    by_cases e : i.val < m ∧ j.val < m
    · simp only [dif_pos e]
      have e2 : single a.castSucc b.castSucc c i j = single a b c ⟨i, e.1⟩ ⟨j, e.2⟩ := by simp [single_apply, Fin.ext_iff]
      rw [e2]; exact exp_entry (single a b c) ⟨i, e.1⟩ ⟨j, e.2⟩
    · simp only [dif_neg e]
      convert hasDerivAt_const (0 : ℝ) _ using 1
      rw [single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact e ⟨a.2, b.2⟩

theorem elementaryDerivative_comp_blockEmbed {f : GL (Fin (m + 1)) 𝕜 → ℂ} (hf : Sm f) (a b : Fin m) :
    elementaryLieDerivative (J 𝕜 m) a b (fun x => f (up m.le_succ x)) = fun h => elementaryLieDerivative (J 𝕜 (m + 1)) a.castSucc b.castSucc f (up m.le_succ h) := by
  funext h; simp only [elementaryLieDerivative, lie_up hf]

theorem map_capelliDet₂ {R T : Type} [Ring R] [Algebra ℂ R] [Ring T] [Algebra ℂ T] (ψ : R →ₐ[ℂ] T) (E : Fin n → Fin n → R) (u : ℂ) :
    ψ (capelliDeterminant E u) = capelliDeterminant (fun a b => ψ (E a b)) u := by
  simp [capelliDeterminant, map_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite ψ]

theorem span_wd {T ι : Type} [Ring T] [Algebra ℂ T] (F : ι → T) (D : T) (hD : D ∈ Algebra.adjoin ℂ (range F)) :
    D ∈ Submodule.span ℂ (range fun w : List ι => (w.map F).prod) := by
  have h1 : D ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ (range F)) := hD
  rw [Algebra.adjoin_eq_span] at h1
  refine Submodule.span_mono ?_ h1
  intro x hx
  obtain ⟨L, hL, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
  have : ∀ L : List T, (∀ y ∈ L, y ∈ range F) → ∃ w : List ι, w.map F = L := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons y L ih =>
      intro h
      obtain ⟨p, hp⟩ := h y (by simp)
      obtain ⟨w, hw⟩ := ih fun z hz => h z (by simp [hz])
      exact ⟨p :: w, by simp [hp, hw]⟩
  obtain ⟨w, rfl⟩ := this L hL
  exact ⟨w, rfl⟩

theorem alg {T : Type} [Ring T] [Algebra ℂ T] (F : Fin (m + 1) → Fin (m + 1) → T) (hF : SatisfiesGlRelations₂ F) (l : List ℂ)
    (hl : ∀ u, capelliDeterminant F u = algebraMap ℂ T (l.map (u + ·)).prod) (κ : Fin m) :
    (l.map fun z => capelliDeterminant (fun a b : Fin m => F a.castSucc b.castSucc) (-z - 1 / 2)).prod ∈ Submodule.span ℂ
      ((fun p : (Fin (m + 1) × Fin (m + 1)) × List (Fin (m + 1) × Fin (m + 1)) => ((p.1 :: p.2).map fun q => F q.1 q.2).prod) ''
        {p | p.1.1.val ≤ κ.val ∧ κ.val < p.1.2.val}) := by
  set R := Algebra.adjoin ℂ (range fun q : Fin (m + 1) × Fin (m + 1) => F q.1 q.2)
  let E : ℕ → ℕ → R := fun a b => if h : a < m + 1 ∧ b < m + 1 then ⟨F ⟨a, h.1⟩ ⟨b, h.2⟩, Algebra.subset_adjoin ⟨(_, _), rfl⟩⟩ else 0
  have hE : ∀ a b (ha : a < m + 1) (hb : b < m + 1), (E a b).1 = F ⟨a, ha⟩ ⟨b, hb⟩ := fun a b ha hb => by simp only [E, dif_pos (And.intro ha hb)]
  have hG : SatisfiesGlRelations₂ (RestrictedGenerators E (m + 1)) := fun a b c d => Subtype.ext (by
    have := hF a b c d
    split_ifs at this ⊢ <;> simpa [RestrictedGenerators, hE _ _ (Fin.is_lt _) (Fin.is_lt _)] using this)
  obtain ⟨p, hp⟩ : ∃ p, m = p + (κ.val + 1) := ⟨m - (κ.val + 1), by omega⟩
  have e : p + 1 + (κ.val + 1) = m + 1 := by omega
  have h1 := pure (E := E) (p := p) (k := κ.val + 1) (by rw [e]; exact hG) (by omega) l (fun u => by
    rw [e, ← cdet_Er_eq_Bd hG]
    refine Subtype.ext ((map_capelliDet₂ R.val _ u).trans ?_)
    rw [Subalgebra.coe_algebraMap, ← hl]
    congr 1; funext a b; exact hE _ _ a.2 b.2)
  rw [e, ← hp] at h1
  have e2 : (l.map fun z => capelliDeterminant (fun a b : Fin m => F a.castSucc b.castSucc) (-z - 1 / 2)).prod = R.val (l.map fun z => Bd E m m (-z - 1 / 2)).prod := by
    rw [map_list_prod, List.map_map]
    refine congrArg _ (List.map_congr_left fun z _ => ?_)
    rw [Function.comp, ← cdet_Er_eq_Bd (hG.le m.le_succ), map_capelliDet₂]
    congr 1; funext a b; exact (hE _ _ a.castSucc.2 b.castSucc.2).symm
  rw [e2]
  generalize (l.map fun z => Bd E m m (-z - 1 / 2)).prod = x at h1
  induction h1 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, r, h1, h2, h3, rfl⟩ := hx
    rw [map_mul, Subalgebra.coe_val, hE a b (by omega) h3]
    have := span_wd _ r.1 r.2
    generalize r.1 = y at this
    induction this using Submodule.span_induction with
    | mem x hx => obtain ⟨w, rfl⟩ := hx; exact Submodule.subset_span ⟨((⟨a, by omega⟩, ⟨b, h3⟩), w), ⟨by simp; omega, by simp; omega⟩, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_res
