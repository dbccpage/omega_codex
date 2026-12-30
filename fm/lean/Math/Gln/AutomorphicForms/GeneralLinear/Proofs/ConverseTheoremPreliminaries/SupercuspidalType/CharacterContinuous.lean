import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.Compactness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TypeSubgroupCompact
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ} (v : Pl k) (δ ϖ : (v.adicCompletion k)ˣ)

def AffineCharacterArgument (x : GL (Fin m) (v.adicCompletion k)) : v.adicCompletion k := sup 0 x +
  ∑ a : Fin m, ∑ b : Fin m, if a.val + 1 = m ∧ b.val = 0 then x.val a b * δ ^ m / ϖ else 0

theorem continuous_affineCharacterArgument : Continuous (AffineCharacterArgument (m := m) v δ ϖ) := by
  unfold AffineCharacterArgument sup
  refine Continuous.add ?_ ?_
  · refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    split_ifs
    · exact cont_ent v a b
    · exact continuous_const
  · refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    split_ifs
    · exact ((cont_ent v a b).mul continuous_const).div_const _
    · exact continuous_const

theorem Lx_apply_one (hm : 2 ≤ m) : AffineCharacterArgument (m := m) v δ ϖ 1 = 0 := by
  unfold AffineCharacterArgument sup
  have e1 : ∀ a b : Fin m, (if 0 ≤ a.val ∧ a.val + 1 = b.val then (1 : GL (Fin m) (v.adicCompletion k)).val a b else 0) = 0 := by
    intro a b
    split_ifs with h
    · have : a ≠ b := fun e => by subst e; omega
      simp [this]
    · rfl
  have e2 : ∀ a b : Fin m, (if a.val + 1 = m ∧ b.val = 0 then
      (1 : GL (Fin m) (v.adicCompletion k)).val a b * (δ : v.adicCompletion k) ^ m / ϖ else 0) = 0 := by
    intro a b
    split_ifs with h
    · have : a ≠ b := fun e => by subst e; omega
      simp [this]
    · rfl
  simp only [e1, e2, Finset.sum_const_zero, add_zero]

theorem triv (hδ : HasAddCharConductorMaximalIdeal v δ) (z : v.adicCompletion k) (hz : ‖z‖ < ‖δ.val‖) : psi (ev v z) = 1 := by
  have h0 : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  have := hδ.1 (δ.val⁻¹ * z) (by rw [norm_mul, norm_inv, inv_mul_lt_iff₀ h0]; simpa using hz)
  rwa [mul_inv_cancel_left₀ δ.ne_zero] at this

theorem nhd (h1 : St_ty1) (hm : 2 ≤ m) (hδ : HasAddCharConductorMaximalIdeal v δ) :
    {x : GL (Fin m) (v.adicCompletion k) | InJ v δ 1 x ∧ chi v δ ϖ 1 x = 1} ∈ 𝓝 1 := by
  have ho : IsOpen ({x : GL (Fin m) (v.adicCompletion k) | InJ v δ 1 x} ∩ {x | ‖AffineCharacterArgument v δ ϖ x‖ < ‖δ.val‖}) :=
    (isOpen_typeSubgroup v δ 1).inter (open_lt v _ (continuous_affineCharacterArgument v δ ϖ) _)
  refine mem_of_superset (ho.mem_nhds ⟨(h1 k m v δ).1, ?_⟩) ?_
  · show ‖AffineCharacterArgument v δ ϖ 1‖ < ‖δ.val‖
    rw [Lx_apply_one v δ ϖ hm, norm_zero]; exact norm_pos_iff.2 δ.ne_zero
  · rintro x ⟨hx, hx'⟩
    refine ⟨hx, ?_⟩
    unfold chi
    rw [div_one]
    exact triv v δ hδ _ hx'

theorem main : St_base → St_ty1 → SimpleTypeSubgroupCompact := fun hb h1 k _ _ m v δ ϖ hm hδ _ =>
  ⟨cpt v δ hb.bas h1, nhd v δ ϖ h1 hm hδ⟩

end GeneralLinearForms.Proofs₂.TypeSubgroupCompact
