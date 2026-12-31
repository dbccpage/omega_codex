import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.EnvelopingIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_res
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.FirstRowExpansion

variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

def CapelliEigenspace (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (l : List ℂ) : Submodule ℂ (V 𝕜 n) where
  carrier := {f | ∀ u, capelliDeterminant ElementaryMatrixOperator₃ u f = (l.map (u + ·)).prod • f}
  add_mem' := fun hf hg u => by rw [map_add, hf u, hg u, smul_add]
  zero_mem' := fun u => by simp
  smul_mem' := fun c f hf u => by rw [map_smul, hf u, smul_comm]

def CapelliEigenspaceGenerator (l : List ℂ) (a b : Fin n) : Module.End ℂ (CapelliEigenspace 𝕜 n l) := (ElementaryMatrixOperator₃ a b).restrict fun f hf u => by
  rw [← Module.End.mul_apply, ← (central Ev_gl u a b).eq, Module.End.mul_apply, hf u, map_smul]

theorem EM_val (l : List ℂ) (a b : Fin n) (f : CapelliEigenspace 𝕜 n l) : (CapelliEigenspaceGenerator l a b f).1.1 = elementaryLieDerivative (J 𝕜 n) a b f.1.1 := Ev_val a b f.1

theorem EM_gl (l : List ℂ) : SatisfiesGlRelations₂ (CapelliEigenspaceGenerator (𝕜 := 𝕜) (n := n) l) := by
  intro a b c d
  refine LinearMap.ext fun f => Subtype.ext ?_
  have := congrArg (fun A => A f.1) (Ev_gl (𝕜 := 𝕜) a b c d)
  split_ifs at this ⊢ <;> exact this

theorem wd_val (l : List ℂ) (L : List (Fin n × Fin n)) (f : CapelliEigenspace 𝕜 n l) : ((L.map fun q => CapelliEigenspaceGenerator l q.1 q.2).prod f).1.1 = AdaptedFunctions.wd L f.1.1 := by
  induction L with
  | nil => rfl
  | cons q L ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, EM_val, ih]; rfl

def rho (l : List ℂ) : CapelliEigenspace 𝕜 (m + 1) l →ₗ[ℂ] GL (Fin m) 𝕜 → ℂ where
  toFun f x := f.1.1 (up m.le_succ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem main : ArchimedeanBounds.St_res := by
  intro 𝕜 _ m l κ
  have h := alg (CapelliEigenspaceGenerator (𝕜 := 𝕜) (n := m + 1) l) (EM_gl l) l (fun u => LinearMap.ext fun f => Subtype.ext (Subtype.ext (by
    refine (map_cdet_eq_capelli (CapelliEigenspaceGenerator l) ((V 𝕜 (m + 1)).subtype ∘ₗ (CapelliEigenspace 𝕜 (m + 1) l).subtype) (EM_val l) u f).trans ?_
    exact (cap_val u f.1).symm.trans (congrArg Subtype.val (f.2 u))))) κ
  obtain ⟨q, hq, e⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h
  refine ⟨q.support, q, fun p hp => hq hp, fun w hw h => ?_⟩
  let f : CapelliEigenspace 𝕜 (m + 1) l := ⟨⟨w, hw.2.1⟩, fun u => Subtype.ext ((cap_val u _).trans (funext fun g => by simpa using hw.2.2 u g))⟩
  have e1 : ∀ L : List ℂ, caps (L.map fun z => -z - 1 / 2) (rho l f) =
      rho l ((L.map fun z => capelliDeterminant (fun a b : Fin m => CapelliEigenspaceGenerator l a.castSucc b.castSucc) (-z - 1 / 2)).prod f) := by
    intro L
    induction L with
    | nil => rfl
    | cons z L ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, Module.End.mul_apply, map_cdet_eq_capelli _ (rho l) fun a b f => by
        funext x; exact (congrFun (EM_val l _ _ f) _).trans (congrFun (elementaryDerivative_comp_blockEmbed f.1.2 a b) x).symm, ← ih]
      rfl
  refine (congrFun (e1 l) h).trans ?_
  rw [← e, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  exact congrArg _ (congrFun (wd_val l (p.1 :: p.2) f) _)

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_res
