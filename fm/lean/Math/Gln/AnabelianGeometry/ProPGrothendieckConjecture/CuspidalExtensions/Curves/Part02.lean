import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem curves_DV_of_CU : HyperbolicSurfaceCuspLemma → FunctionFieldExtensionLemma4 := by
  intro hCU p _ g n B F E _ _ _ _ _ _ _ _ _ χ M H P E' P' E'' _ _ _ _ _ _ _ _ _ _ _ _ A A' α hn hE hD
  obtain ⟨-, h2, -, h4⟩ := hE
  let R : E' → E'' → Prop := fun e e' => A'.N.π e' = (A.N.π e : E) ∧ ∀ q, KernelConj A'.N e' (α q) = α (KernelConj A.N e q)
  have ex : ∀ e, ∃ e', R e e' := fun e => by
    obtain ⟨e', a, -, c⟩ := h4 e trivial
    exact ⟨e', a, fun q => A'.N.inj (by rw [j_kernelConj]; exact c q _ (j_kernelConj A.N e q).symm)⟩
  have un : ∀ e a b, R e a → R e b → a = b := fun e a b ha hb => by
    obtain ⟨q, hq⟩ := (A'.N.ex (a * b⁻¹)).1 (by simp [ha.1, hb.1])
    have h : KernelConj A'.N a = KernelConj A'.N b := MulEquiv.ext fun s => by
      obtain ⟨s, rfl⟩ := α.surjective s
      exact (ha.2 s).trans (hb.2 s).symm
    have h' : MulAut.conj q = 1 := by rw [← kernelConj_j_eq_conj A'.N, hq, map_mul, map_inv, h, mul_inv_cancel]
    have : q = 1 := (hCU p g (n + 1) P' A'.N.S (by omega)).1.le (Subgroup.mem_center_iff.2 fun y =>
      (mul_inv_eq_iff_eq_mul.1 (MulEquiv.congr_fun h' y)).symm)
    rw [this, map_one] at hq
    exact mul_inv_eq_one.1 hq.symm
  choose t ht using ex
  let θ : E' →* E'' := MonoidHom.mk' t fun a b => un (a * b) _ _ (ht _)
    ⟨by simp [(ht a).1, (ht b).1], fun q => by rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, (ht b).2, (ht a).2]⟩
  have hθ : ∀ e, R e (θ e) := ht
  have θc : Continuous θ := by
    suffices h : IsClosed {z : E' × E'' | θ z.1 = z.2} by
      refine continuous_iff_isClosed.2 fun s hs => ?_
      convert isClosedMap_fst_of_compactSpace _ (h.inter (hs.preimage continuous_snd)) using 1
      ext e
      exact ⟨fun k => ⟨(e, θ e), ⟨rfl, k⟩, rfl⟩, by rintro ⟨z, ⟨k, k'⟩, rfl⟩; change θ z.1 ∈ s; rw [show θ z.1 = z.2 from k]; exact k'⟩
    have : {z : E' × E'' | θ z.1 = z.2} = {z : E' × E'' | A'.N.π z.2 = (A.N.π z.1 : E)} ∩ ⋂ q, {z : E' × E'' | KernelConj A'.N z.2 (α q) = α (KernelConj A.N z.1 q)} := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => h ▸ hθ z.1, fun h => un _ _ _ (hθ _) h⟩
    rw [this]
    exact (isClosed_eq (A'.N.π.continuous.comp continuous_snd) (continuous_subtype_val.comp (A.N.π.continuous.comp continuous_fst))).inter
      (isClosed_iInter fun q => isClosed_eq (continuous_kernelConj_apply A'.N continuous_snd continuous_const)
        (α.continuous.comp (continuous_kernelConj_apply A.N continuous_fst continuous_const)))
  have θj : ∀ q, θ (A.N.j q) = A'.N.j (α q) := fun q => un _ _ _ (hθ _)
    ⟨by rw [Mx_proj_comp_j, Mx_proj_comp_j]; rfl, fun s => by rw [kernelConj_j_eq_conj, kernelConj_j_eq_conj]; simp⟩
  obtain ⟨C, i, ⟨d1, d2, d3, S, b, ε, π, d4, d5, d6, d7⟩, d8⟩ := hD
  refine ⟨C, θ.comp i, ⟨θc.comp d1, d2, fun γ => ?_, S, b, ε, α.toMulEquiv.toMonoidHom.comp π, d4,
    ⟨α.continuous.comp d5.1, α.surjective.comp d5.2.1, fun γ => ?_⟩, ⟨d6.1, d6.2.1, fun c => ?_⟩, fun γ => ?_⟩, ?_⟩
  · rw [← d3]
    change χ (M.π (A'.N.π (θ (i γ)))) = _
    rw [(hθ _).1]; rfl
  · rw [← d5.2.2]
    exact α.toMulEquiv.map_eq_one_iff
  · obtain ⟨γ, k1, k2⟩ := d6.2.2 c
    exact ⟨γ, k1, (α.toMulEquiv.toMonoidHom.map_isConj k2).trans (h2 c).symm⟩
  · change θ (i _) = _
    rw [d7, θj]; rfl
  · ext z
    constructor
    · rintro ⟨γ, rfl⟩
      change A'.N.π (θ (i γ)) ∈ H
      rw [(hθ _).1]; exact Subtype.property _
    · intro hz
      obtain ⟨e, he⟩ := A.N.surj ⟨A'.N.π z, hz⟩
      obtain ⟨q, hq⟩ := (A'.N.ex (z * (θ e)⁻¹)).1 (by simp [(hθ _).1, he])
      obtain ⟨q, rfl⟩ := α.surjective q
      obtain ⟨γ, hγ⟩ : A.N.j q * e ∈ i.range := by rw [d8]; trivial
      exact ⟨γ, by change θ (i γ) = z; rw [hγ, map_mul, θj]; exact (eq_mul_inv_iff_mul_eq.1 hq)⟩
end ProPGrothendieck.CuspidalExtension
