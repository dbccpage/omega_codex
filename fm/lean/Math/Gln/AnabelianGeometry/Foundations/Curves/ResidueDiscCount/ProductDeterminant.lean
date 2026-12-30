import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.SpanningFamily
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section R1
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L]

theorem nonZeroDivisors_le_comap_aeval_gen {s : L} (hs : Transcendental κ s) :
    nonZeroDivisors (Polynomial κ) ≤
      (nonZeroDivisors κ⟮s⟯).comap (aeval (AdjoinSimple.gen κ s) : Polynomial κ →ₐ[κ] κ⟮s⟯) := by
  intro p hp
  rw [Submonoid.mem_comap]
  apply mem_nonZeroDivisors_of_ne_zero
  intro h0
  have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
  apply hs
  refine ⟨p, hp0, ?_⟩
  have := congrArg (algebraMap κ⟮s⟯ L) h0
  rw [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at this
  exact this

def RatFuncToAdjoinSimple {s : L} (hs : Transcendental κ s) : RatFunc κ →ₐ[κ] κ⟮s⟯ :=
  RatFunc.liftAlgHom (aeval (AdjoinSimple.gen κ s)) (nonZeroDivisors_le_comap_aeval_gen hs)

theorem ratFuncToAdjoinSimple_algebraMap {s : L} (hs : Transcendental κ s) (p : Polynomial κ) :
    RatFuncToAdjoinSimple hs (algebraMap (Polynomial κ) (RatFunc κ) p) = aeval (AdjoinSimple.gen κ s) p := by
  have := RatFunc.liftAlgHom_apply_div (aeval (AdjoinSimple.gen κ s)) (nonZeroDivisors_le_comap_aeval_gen hs) p 1
  simpa [RatFuncToAdjoinSimple] using this

theorem ratFuncToAdjoinSimple_bijective {s : L} (hs : Transcendental κ s) : Function.Bijective (RatFuncToAdjoinSimple hs) := by
  refine ⟨(RatFuncToAdjoinSimple hs).toRingHom.injective, ?_⟩
  intro y
  obtain ⟨r, q, hrq⟩ := (IntermediateField.mem_adjoin_simple_iff κ (y : L)).1 y.2
  refine ⟨algebraMap (Polynomial κ) (RatFunc κ) r / algebraMap (Polynomial κ) (RatFunc κ) q, ?_⟩
  apply Subtype.ext
  have := RatFunc.liftAlgHom_apply_div (aeval (AdjoinSimple.gen κ s)) (nonZeroDivisors_le_comap_aeval_gen hs) r q
  simp only [RatFuncToAdjoinSimple]
  rw [this, IntermediateField.coe_div, hrq]
  congr 1 <;> rw [← AdjoinSimple.algebraMap_gen κ s, aeval_algebraMap_apply] <;> rfl

def RatFuncEquivAdjoinSimple {s : L} (hs : Transcendental κ s) : RatFunc κ ≃ₐ[κ] κ⟮s⟯ :=
  AlgEquiv.ofBijective (RatFuncToAdjoinSimple hs) (ratFuncToAdjoinSimple_bijective hs)

end R1

section R2

theorem det_pi_comp_proj_eq_prod {K : Type} [Field K] (ι : Type) [Fintype ι] : ∀ (Mo : ι → Type) [∀ i, AddCommGroup (Mo i)]
    [∀ i, Module K (Mo i)] [∀ i, FiniteDimensional K (Mo i)] (f : ∀ i, Mo i →ₗ[K] Mo i),
    LinearMap.det (LinearMap.pi fun i => (f i).comp (LinearMap.proj i)) = ∏ i, LinearMap.det (f i) := by
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ (Mo : ι → Type) [∀ i, AddCommGroup (Mo i)]
    [∀ i, Module K (Mo i)] [∀ i, FiniteDimensional K (Mo i)] (f : ∀ i, Mo i →ₗ[K] Mo i),
    LinearMap.det (LinearMap.pi fun i => (f i).comp (LinearMap.proj i)) = ∏ i, LinearMap.det (f i)) ?_ ?_ ?_ ι
  · intro α β _ e hα Mo _ _ _ f
    letI : Fintype α := Fintype.ofEquiv β e.symm
    have h := hα (fun a => Mo (e a)) (fun a => f (e a))
    let E : ((a : α) → Mo (e a)) ≃ₗ[K] ((b : β) → Mo b) := LinearEquiv.piCongrLeft K Mo e
    have hc : (E : _ →ₗ[K] _) ∘ₗ (LinearMap.pi fun a => (f (e a)).comp (LinearMap.proj a)) ∘ₗ
        (E.symm : _ →ₗ[K] _) = LinearMap.pi fun b => (f b).comp (LinearMap.proj b) := by
      apply LinearMap.ext; intro x; funext b
      obtain ⟨a, rfl⟩ := e.surjective b
      change (Equiv.piCongrLeft Mo e) _ (e a) = _
      rw [Equiv.piCongrLeft_apply_apply]
      simp only [LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval]
      congr 1
    rw [← hc, LinearMap.det_conj, h]
    exact Fintype.prod_equiv e _ _ (fun a => rfl)
  · intro Mo _ _ _ f
    rw [LinearMap.det_eq_one_of_subsingleton]
    simp
  · intro α _ hα Mo _ _ _ f
    let E : ((i : Option α) → Mo i) ≃ₗ[K] Mo none × ((i : α) → Mo (some i)) :=
      LinearEquiv.piOptionEquivProd K
    have hc : (E : _ →ₗ[K] _) ∘ₗ (LinearMap.pi fun i => (f i).comp (LinearMap.proj i)) ∘ₗ (E.symm : _ →ₗ[K] _) =
        LinearMap.prodMap (f none) (LinearMap.pi fun i => (f (some i)).comp (LinearMap.proj i)) := by
      apply LinearMap.ext; rintro ⟨x, y⟩
      refine Prod.ext ?_ (funext fun i => ?_) <;> simp [E, LinearEquiv.piOptionEquivProd, Equiv.piOptionEquivProd]
    rw [← LinearMap.det_conj _ E, hc, LinearMap.det_prodMap, hα (fun i => Mo (some i)) (fun i => f (some i)),
      Fintype.prod_option]

end R2

end PadicSections.G.LocalCurveModels
