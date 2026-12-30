import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearDescent.LinearProjection

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem linearDescentOfScalar_of_linear_descent (hLD : PlaceDivisorFirstStatement) : LinearDescentOfScalar := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC L U n w r ν₀ v hU hw hr hr0 hv
  obtain ⟨π, hπ⟩ := exists_linearMap_apply_one_eq_one L
  have hex : ∀ ν, ∃ (m : ℕ) (a : Fin m → Ω) (b : Fin m → ((U : Set C.F) ∩ C.FunctionSubfieldOver L : Set C.F)),
      ∑ i, a i • (b i : C.F) = w ν - v * r ν := by
    intro ν
    have h : w ν - v * r ν ∈ Submodule.span Ω ((U : Set C.F) ∩ C.FunctionSubfieldOver L) := by
      rw [← hU]; exact hv ν
    exact (Submodule.mem_span_set' ).1 h
  choose m a b hab using hex
  let u' : Fin n → C.F := fun ν => ∑ i, ((π (a ν i) : L) : Ω) • (b ν i : C.F)
  have hbU : ∀ ν i, (b ν i : C.F) ∈ U := fun ν i => (b ν i).2.1
  have hbL : ∀ ν i, (b ν i : C.F) ∈ C.FunctionSubfieldOver L := fun ν i => (b ν i).2.2
  have hu'U : ∀ ν, u' ν ∈ U := fun ν =>
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hbU ν i))
  have hu'L : ∀ ν, u' ν ∈ C.FunctionSubfieldOver L := fun ν =>
    Subfield.sum_mem _ (fun i _ => smul_mem_functionsOver C L _ (hbL ν i))
  have key : ∀ μ, (w ν₀ - u' ν₀) * r μ = (w μ - u' μ) * r ν₀ := by
    intro μ
    let x : Option (Fin (m ν₀) ⊕ Fin (m μ)) → C.F := fun o => match o with
      | none => w ν₀ * r μ - w μ * r ν₀
      | some (Sum.inl i) => (b ν₀ i : C.F) * r μ
      | some (Sum.inr j) => (b μ j : C.F) * r ν₀
    let c : Option (Fin (m ν₀) ⊕ Fin (m μ)) → Ω := fun o => match o with
      | none => 1
      | some (Sum.inl i) => -a ν₀ i
      | some (Sum.inr j) => a μ j
    have hx : ∀ o, x o ∈ C.FunctionSubfieldOver L := by
      rintro (_ | (i | j))
      · exact Subfield.sub_mem _ (Subfield.mul_mem _ (hw _) (hr _)) (Subfield.mul_mem _ (hw _) (hr _))
      · exact Subfield.mul_mem _ (hbL _ _) (hr _)
      · exact Subfield.mul_mem _ (hbL _ _) (hr _)
    have e1 : ∑ i, (-a ν₀ i) • ((b ν₀ i : C.F) * r μ) = -((w ν₀ - v * r ν₀) * r μ) := by
      rw [← hab ν₀, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [neg_smul, smul_mul_assoc]
    have e2 : ∑ j, a μ j • ((b μ j : C.F) * r ν₀) = (w μ - v * r μ) * r ν₀ := by
      rw [← hab μ, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [smul_mul_assoc]
    have h0 : ∑ o, c o • x o = 0 := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      change (1 : Ω) • (w ν₀ * r μ - w μ * r ν₀) + (∑ i, (-a ν₀ i) • ((b ν₀ i : C.F) * r μ) +
        ∑ j, a μ j • ((b μ j : C.F) * r ν₀)) = 0
      rw [e1, e2, one_smul]; ring
    have h1 := sum_projection_smul_eq_zero hLD hp hUm C hC L π c x hx h0
    rw [Fintype.sum_option, Fintype.sum_sum_type] at h1
    change ((π 1 : L) : Ω) • (w ν₀ * r μ - w μ * r ν₀) +
      (∑ i, ((π (-a ν₀ i) : L) : Ω) • ((b ν₀ i : C.F) * r μ) +
        ∑ j, ((π (a μ j) : L) : Ω) • ((b μ j : C.F) * r ν₀)) = 0 at h1
    have f1 : ∑ i, ((π (-a ν₀ i) : L) : Ω) • ((b ν₀ i : C.F) * r μ) = -(u' ν₀ * r μ) := by
      simp only [u', Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_neg, IntermediateField.coe_neg, neg_smul, smul_mul_assoc]
    have f2 : ∑ j, ((π (a μ j) : L) : Ω) • ((b μ j : C.F) * r ν₀) = u' μ * r ν₀ := by
      simp only [u', Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [smul_mul_assoc]
    rw [f1, f2, hπ, IntermediateField.coe_one, one_smul] at h1
    linear_combination h1
  refine ⟨(w ν₀ - u' ν₀) / r ν₀, Subfield.div_mem _ (Subfield.sub_mem _ (hw _) (hu'L _)) (hr _),
    fun μ => ?_⟩
  have : w μ - (w ν₀ - u' ν₀) / r ν₀ * r μ = u' μ := by
    rw [div_mul_eq_mul_div, key μ, mul_div_cancel_right₀ _ hr0]; ring
  rw [this]; exact hu'U μ

end PadicSections.G.Mv
