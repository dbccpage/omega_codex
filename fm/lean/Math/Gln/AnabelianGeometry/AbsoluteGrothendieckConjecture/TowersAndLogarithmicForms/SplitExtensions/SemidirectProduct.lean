import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.NormalizingSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction

noncomputable section

section
variable {H F : Type} [Group H] [Group F] (ρ : H →* MulAut F)

def tw_j : F →* (galoisSemidirectRight ρ).ker where
  toFun f := ⟨semidirectMk ρ f 1, rfl⟩
  map_one' := rfl
  map_mul' a b := by
    apply Subtype.ext
    show (⟨a * b, 1⟩ : F ⋊[ρ] H) = ⟨a, 1⟩ * ⟨b, 1⟩
    apply SemidirectProduct.ext <;> simp

theorem tw_j_coe (f : F) : ((tw_j ρ f : (galoisSemidirectRight ρ).ker) : galoisSemidirect ρ) = semidirectMk ρ f 1 := rfl

def semidirectKernelEquiv : F ≃* (galoisSemidirectRight ρ).ker :=
  { tw_j ρ with
    invFun := fun q => galoisSemidirectLeft ρ q.1
    left_inv := fun _ => rfl
    right_inv := fun q => by
      apply Subtype.ext
      have h : galoisSemidirectRight ρ q.1 = 1 := q.2
      show semidirectMk ρ (galoisSemidirectLeft ρ q.1) 1 = q.1
      rw [← h]
      rfl }

theorem semidirectKernelEquiv_apply (f : F) : semidirectKernelEquiv ρ f = tw_j ρ f := rfl
theorem semidirectKernelEquiv_symm_apply (q : (galoisSemidirectRight ρ).ker) : (semidirectKernelEquiv ρ).symm q = galoisSemidirectLeft ρ q.1 := rfl

theorem semidirect_conj_mk_one (γ : F ⋊[ρ] H) (f : F) :
    γ * (⟨f, 1⟩ : F ⋊[ρ] H) * γ⁻¹ = ⟨γ.left * ρ γ.right f * γ.left⁻¹, 1⟩ := by
  apply SemidirectProduct.ext
  · simp [mul_assoc]
  · simp

theorem tw_conj (γ : galoisSemidirect ρ) (f : F) :
    γ * ((tw_j ρ f : (galoisSemidirectRight ρ).ker) : galoisSemidirect ρ) * γ⁻¹ = (tw_j ρ (semidirectAction ρ γ f) : galoisSemidirect ρ) :=
  semidirect_conj_mk_one ρ γ f

variable [TopologicalSpace H] [TopologicalSpace F]

theorem tw_j_cont : Continuous (tw_j ρ) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_induced_rng.2 ?_
  show Continuous fun f : F => (f, (1 : H))
  exact continuous_id.prodMk continuous_const

theorem continuous_semidirectKernelEquiv : Continuous (semidirectKernelEquiv ρ) := tw_j_cont ρ

theorem continuous_semidirectKernelEquiv_symm : Continuous (semidirectKernelEquiv ρ).symm :=
  (continuous_galoisSemidirectLeft ρ).comp continuous_subtype_val
end

section
variable {p : ℕ} [Fact p.Prime]
variable {F K : Type} [Group F] [TopologicalSpace F] [Group K] [TopologicalSpace K]

theorem tw_rel_map (φ : F →* K) {g n : ℕ} (α β : Fin g → F) (x : Fin n → F) :
    φ (rel α β x) = rel (fun i => φ (α i)) (fun i => φ (β i)) (fun c => φ (x c)) := by
  unfold rel
  rw [map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  simp [Function.comp_def, map_mul, map_inv]

theorem tw_mark (e : F ≃* K) (he : Continuous e) (hes : Continuous e.symm) {g n : ℕ}
    {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x) :
    MarkSys p (fun i => e (α i)) (fun i => e (β i)) (fun c => e (x c)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hM
  refine ⟨h1, h2, ?_, ?_⟩
  · have h := tw_rel_map e.toMonoidHom α β x
    simp only [MulEquiv.coe_toMonoidHom] at h
    rw [← h, h3, map_one]
  intro P _ _ hP a b ξ hr
  obtain ⟨t, ⟨ht, hta, htb, htx⟩, hu⟩ := h4 P hP a b ξ hr
  refine ⟨t.comp e.symm.toMonoidHom, ⟨ht.comp_continuous hes, fun i => by simp [hta],
    fun i => by simp [htb], fun c => by simp [htx]⟩, ?_⟩
  rintro t' ⟨ht', h1', h2', h3'⟩
  have := hu (t'.comp e.toMonoidHom) ⟨ht'.comp_continuous he, fun i => by simp [h1'],
    fun i => by simp [h2'], fun c => by simp [h3']⟩
  ext k
  have h := congrArg (fun s : F →* P => s (e.symm k)) this
  simpa using h

theorem proP_of_continuous_mulEquiv (e : F ≃* K) (he : Continuous e) (hP : ProP p F) : ProP p K := by
  intro N hNo hNn
  obtain ⟨m, hm⟩ := hP (N.comap e.toMonoidHom) (hNo.preimage he) (hNn.comap _)
  refine ⟨m, ?_⟩
  rw [← hm, Subgroup.index_comap_of_surjective _ e.surjective]
end

end
end AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
