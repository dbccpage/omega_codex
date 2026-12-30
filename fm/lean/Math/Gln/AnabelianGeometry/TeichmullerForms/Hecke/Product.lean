import Gln.AnabelianGeometry.TeichmullerForms.Hecke.ThetaProducts
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Segre
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Ramification

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open Transfer Product
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F]

namespace Product
variable {X X' : IntermediateField Qbar F}

def galoisInclusion (h : X ≤ X') : (F ≃ₐ[X'] F) →* F ≃ₐ[X] F :=
  .mk' (fun σ => { σ.toRingEquiv with commutes' := fun a => σ.commutes ⟨a, h a.2⟩ }) fun _ _ => rfl

theorem continuous_of_apply_eq {K K' E : Type} [Field K] [Field K'] [Field E] [Algebra K E] [Algebra K' E]
    [IsGalois K' E] (j : (E ≃ₐ[K'] E) →* E ≃ₐ[K] E) (h : ∀ σ f, j σ f = σ f) : Continuous j := by
  refine continuous_of_continuousAt_one j fun U hU => ?_
  obtain ⟨L, _, hL⟩ := (krullTopology_mem_nhds_one_iff K E U).1 (map_one j ▸ hU)
  let b := Module.finBasis K L
  refine Filter.mem_map.2 <| Filter.mem_of_superset (Filter.iInter_mem.2 fun i =>
    (stabilizer_isOpen_of_isIntegral (K := K') (b i).1).mem_nhds (one_mem _)) fun σ hσ => hL fun y => ?_
  exact LinearMap.congr_fun (b.ext (f₁ := (j σ).toLinearMap ∘ₗ L.val.toLinearMap)
    (f₂ := L.val.toLinearMap) fun i => (h σ _).trans (Set.mem_iInter.1 hσ i)) y

end Product

namespace IsAbove
variable {A A' : Transfer.PeriodMap p F} (h : IsAbove A' A) (hψ : A'.ψ = A.ψ)

include h in
theorem isLinearSystem : IsLinearSystem A'.X A.t := A.isLinearSystem.mono h.le

include hψ in
theorem isThetaNull_prod (z : Point F) (s : F) (hz : z.InChart (A.t * A'.t) s) :
    (∀ y, A.θ (fst y) * A'.θ (snd y) / s ∈ z.ring) ∧
      ∀ ι : Qbar →+* ℂ, Siegel.IsThetaNull (ι ∘ A.ψ) fun y => ι (z (A.θ (fst y) * A'.θ (snd y) / s)) := by
  obtain ⟨s, hs, s', hs', rfl⟩ := Set.mem_mul.1 hz.1
  obtain ⟨m, k⟩ := A.isThetaNull z s (inChart_left A'.isLinearSystem hs hs' hz)
  obtain ⟨m', k'⟩ := A'.isThetaNull z s' (inChart_right A.isLinearSystem hs hs' hz)
  simp only [mul_div_mul_comm, z.value_mul (m _) (m' _), map_mul]
  exact ⟨fun y => mul_mem (m _) (m' _), fun ι => isThetaNull_mul (k ι) (hψ ▸ k' ι :)⟩

include h in
theorem theta_mem_prod (s : F) (hm : s ∈ A.t * A'.t) (y) : A.θ (fst y) * A'.θ (snd y) / s ∈ chart ⊤ (A.t * A'.t) s := by
  obtain ⟨s, hs, s', hs', rfl⟩ := Set.mem_mul.1 hm
  rw [mul_div_mul_comm]
  exact mul_mem (chart_left_le h.isLinearSystem A'.isLinearSystem hs hs' (A.θ_mem s hs _))
    (chart_right_le h.isLinearSystem A'.isLinearSystem hs hs' (A'.θ_mem s' hs' _))

include hψ in
theorem isThetaFamily_prod (s : F) (hm : s ∈ A.t * A'.t) : Siegel.IsThetaFamily (R := chart ⊤ (A.t * A'.t) s)
    (algebraMap Qbar _ ∘ A.ψ) fun y => ⟨_, h.theta_mem_prod s hm y⟩ := by
  obtain ⟨s, hs, s', hs', rfl⟩ := Set.mem_mul.1 hm
  refine isThetaFamily_mul (A.isThetaFamily s hs) (A'.isThetaFamily s' hs') hψ
    (Subalgebra.inclusion (chart_left_le h.isLinearSystem A'.isLinearSystem hs hs'))
    (Subalgebra.inclusion (chart_right_le h.isLinearSystem A'.isLinearSystem hs hs')) fun y => Subtype.ext ?_
  rw [Subalgebra.coe_mul, Subalgebra.coe_inclusion, Subalgebra.coe_inclusion]
  exact mul_div_mul_comm ..

def prod : Transfer.PeriodMap p F where
  X := A'.X
  t := A.t * A'.t
  genus := A.genus + A'.genus
  ψ := A.ψ
  θ y := A.θ (fst y) * A'.θ (snd y)
  ρ := sumRepresentation (A.ρ.comp (galoisInclusion h.le)) A'.ρ
  fg := A'.fg
  isGalois := A'.isGalois
  isLinearSystem := h.isLinearSystem.mul A'.isLinearSystem
  one_mem := ⟨1, A.one_mem, 1, A'.one_mem, mul_one 1⟩
  subset_range := Set.mul_subset_iff.2 fun s hs s' hs' => by
    obtain ⟨y₁, rfl⟩ := A.subset_range hs
    obtain ⟨y₂, rfl⟩ := A'.subset_range hs'
    obtain ⟨y, rfl, rfl⟩ := exists_fst_snd y₁ y₂
    exact ⟨y, rfl⟩
  isAlgebraic :=
    have hle := IntermediateField.adjoin.mono Qbar _ _ (Set.subset_mul_left A.t A'.one_mem)
    ⟨fun f => (A.isAlgebraic.isAlgebraic f).ringHom_of_comp_eq (IntermediateField.inclusion hle) (RingHom.id F)
      (IntermediateField.inclusion_injective hle) rfl⟩
  isThetaNull := isThetaNull_prod hψ
  θ_mem := h.theta_mem_prod
  isThetaFamily := h.isThetaFamily_prod hψ
  smooth _ hs := Ramification.smooth_chart A' (h.isLinearSystem.mul A'.isLinearSystem) hs fun z =>
    (stalk_mul h.isLinearSystem A'.isLinearSystem (h.stalk_eq z).ge).symm
  unramified := unramified_mul h.isLinearSystem A'.isLinearSystem (fun z => (h.stalk_eq z).ge) A'.unramified
  continuous :=
    have := A'.isGalois
    continuous_sumRepresentation (A.continuous.comp (continuous_of_apply_eq (galoisInclusion h.le) fun _ _ => rfl))
      A'.continuous
  isSimilitude σ := isSimilitude_sum (A.isSimilitude _) (A'.isSimilitude σ)
  congruent σ := dvd_sum_sub_one (A.congruent _) (A'.congruent σ)
  map_θ σ y := (map_mul σ _ _).trans (congrArg₂ (· * ·)
    ((A.map_θ (galoisInclusion h.le σ) _).trans (congrArg A.θ (fst_act y).symm))
    ((A'.map_θ σ _).trans (congrArg A'.θ (snd_act y).symm)))

theorem stalk_prod (z : Point F) : z.stalk (h.prod hψ).X (h.prod hψ).t = z.stalk A'.X A'.t :=
  stalk_mul h.isLinearSystem A'.isLinearSystem (h.stalk_eq z).ge

theorem exists_monodromy_prod {X₀ : Subfield F}
    (h₁ : ∃ ρ : (F ≃ₐ[X₀] F) →* SiegelZilberPink.Mat A.genus ℤ_[p], Continuous ρ ∧ ∀ σ y, σ (A.θ y) = A.θ (Siegel.act (ρ σ) y))
    (h₂ : ∃ ρ : (F ≃ₐ[X₀] F) →* SiegelZilberPink.Mat A'.genus ℤ_[p], Continuous ρ ∧ ∀ σ y, σ (A'.θ y) = A'.θ (Siegel.act (ρ σ) y)) :
    ∃ ρ : (F ≃ₐ[X₀] F) →* SiegelZilberPink.Mat (h.prod hψ).genus ℤ_[p],
      Continuous ρ ∧ ∀ σ y, σ ((h.prod hψ).θ y) = (h.prod hψ).θ (Siegel.act (ρ σ) y) := by
  obtain ⟨ρ₁, c₁, e₁⟩ := h₁
  obtain ⟨ρ₂, c₂, e₂⟩ := h₂
  exact ⟨_, continuous_sumRepresentation c₁ c₂, fun σ y => (map_mul σ _ _).trans (congrArg₂ (· * ·)
    ((e₁ σ _).trans (congrArg A.θ (fst_act y).symm)) ((e₂ σ _).trans (congrArg A'.θ (snd_act y).symm)))⟩

end IsAbove
end MainClauses.AnabelianReciprocity.Forms.Hecke
