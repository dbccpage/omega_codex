import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Defs

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums Classical

variable {K : Type} [Field K] (p l : ℕ) [Fact l.Prime]

theorem inv_conj_mem_geometricPart {X : Cv K} (g₀ h : X.G) (hh : h.1 ∈ HE.barPart (K := K) p X.G) :
    (g₀⁻¹ * h * g₀).1 ∈ HE.barPart (K := K) p X.G := by
  refine ⟨(g₀⁻¹ * h * g₀).2, fun c hc => ?_⟩
  have hc' : g₀.1 c ∈ HE.kSet (K := K) p := by
    obtain ⟨n, hn, hx⟩ := hc
    exact ⟨n, hn, by rw [← map_pow, hx]⟩
  have := hh.2 _ hc'
  change g₀.1⁻¹ (h.1 (g₀.1 c)) = c
  rw [this]
  exact AlgEquiv.symm_apply_apply _ c

theorem inv_conj_mem_geometricProLKernelSet {X : Cv K} (g₀ h : X.G) (hh : h.1 ∈ GeometricProLKernelSet p l X) : (g₀⁻¹ * h * g₀).1 ∈ GeometricProLKernelSet p l X := by
  intro U hU hUX hUn hUi hUb
  have := hUn g₀.1⁻¹ (X.G.inv_mem g₀.2) h.1 (hh U hU hUX hUn hUi hUb)
  simpa [mul_assoc] using this


variable {m : Type} [Fintype m] [DecidableEq m]

def ConjCocycleFun {X : Cv K} (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (g₀ : X.G) (z : X.G → m → EllAdicAlgClosure l) : X.G → m → EllAdicAlgClosure l :=
  fun h => if h.1 ∈ HE.barPart (K := K) p X.G then (W g₀).val.mulVec (z (g₀⁻¹ * h * g₀)) else 0

theorem conjCocycleFun_mem_geometricCocycles {X : Cv K} (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (hW : ∀ i k, Continuous fun g => (W g).val i k)
    (g₀ : X.G) (z : GeometricCocycles p l X W) : ConjCocycleFun p l W g₀ z.1 ∈ GeometricCocycles p l X W := by
  obtain ⟨z1, z2, z3, z4⟩ := z.2
  refine ⟨fun h hh => by simp [ConjCocycleFun, hh], fun h hh => ?_, fun g h hg hh => ?_, ?_⟩
  · unfold ConjCocycleFun; split_ifs
    · rw [z2 _ (inv_conj_mem_geometricProLKernelSet p l g₀ h hh)]; simp
    · rfl
  · have hgh : (g * h).1 ∈ HE.barPart (K := K) p X.G := ⟨(g * h).2, fun c hc => by
      change g.1 (h.1 c) = c; rw [hh.2 c hc, hg.2 c hc]⟩
    simp only [ConjCocycleFun, hgh, hg, hh, if_true]
    have e : g₀⁻¹ * (g * h) * g₀ = (g₀⁻¹ * g * g₀) * (g₀⁻¹ * h * g₀) := by group
    rw [e, z3 _ _ (inv_conj_mem_geometricPart p g₀ g hg) (inv_conj_mem_geometricPart p g₀ h hh), Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    have : (W g₀).val * (W (g₀⁻¹ * g * g₀)).val = (W g).val * (W g₀).val := by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]; congr 2; group
    rw [this]
  · have hc : Continuous fun h : X.G => g₀⁻¹ * h * g₀ := by fun_prop
    have hM : Continuous fun v : m → EllAdicAlgClosure l => (W g₀).val.mulVec v := Continuous.matrix_mulVec continuous_const continuous_id
    have h1 : ContinuousOn (fun h : X.G => (W g₀).val.mulVec (z.1 (g₀⁻¹ * h * g₀))) {g : X.G | g.1 ∈ HE.barPart (K := K) p X.G} :=
      hM.comp_continuousOn (z4.comp hc.continuousOn fun h hh => inv_conj_mem_geometricPart p g₀ h hh)
    refine h1.congr fun h hh => ?_
    simp [ConjCocycleFun, show h.1 ∈ HE.barPart (K := K) p X.G from hh]

theorem exists_isCocycleConjugation {X : Cv K} (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (hW : ∀ i k, Continuous fun g => (W g).val i k)
    (g₀ : X.G) : ∃ T, IsCocycleConjugation p l X W g₀ T := by
  refine ⟨{ toFun := fun z => ⟨ConjCocycleFun p l W g₀ z.1, conjCocycleFun_mem_geometricCocycles p l W hW g₀ z⟩,
            map_add' := fun a b => Subtype.ext (funext fun h => by
              simp only [ConjCocycleFun, Submodule.coe_add, Pi.add_apply]; split_ifs <;> simp [Matrix.mulVec_add]),
            map_smul' := fun c a => Subtype.ext (funext fun h => by
              simp only [ConjCocycleFun, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [Matrix.mulVec_smul]) }, ?_⟩
  intro z h hh
  simp [ConjCocycleFun, hh]

end AffineCurveCorrespondences
end G
end PadicSections
