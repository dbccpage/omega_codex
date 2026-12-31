import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.AuxiliaryFields
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.PairingOfInductions
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big Lrg c1)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open BaseChangeAndInduction (ipI)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.TwoFieldGluing
variable {l : ℕ} [Fact l.Prime]

theorem irr_of_tr {H : Subgroup G} {r r' : Rep 2 (Ql l)} (h : IsHom H r) (h' : IsHom H r') (i : Irr H r)
    (t : ∀ g ∈ H, (r g).val.trace = (r' g).val.trace) : Irr H r' := fun V hV => by
  by_contra c
  push Not at c
  obtain ⟨v, v1, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot c.1
  have f2 : Module.finrank (Ql l) V < 2 := by
    simpa using Submodule.finrank_lt c.2
  have f1 : Module.finrank (Ql l) V = 1 := by
    have : 0 < Module.finrank (Ql l) V := Module.finrank_pos_iff.2 (by
      exact Submodule.nontrivial_iff_ne_bot.2 c.1)
    omega
  have ln : ∀ w ∈ V, ∃ a : Ql l, a • v = w := fun w hw => by
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, v1⟩ : V) (by simpa [Subtype.ext_iff] using v0)).1 f1 ⟨w, hw⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  have ev : ∀ g ∈ H, ∃ a : Ql l, (r' g).val *ᵥ v = a • v := fun g hg => by
    obtain ⟨a, e⟩ := ln _ (hV g hg v v1)
    exact ⟨a, e.symm⟩
  choose! a ha using ev
  have a0 : ∀ g ∈ H, a g ≠ 0 := fun g hg z => by
    have := ha g hg
    rw [z, zero_smul] at this
    have e : ((r' g)⁻¹ * r' g).val *ᵥ v = 0 := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero]
    rw [inv_mul_cancel] at e
    exact v0 (by simpa using e)
  have am : IsHom H a := fun x hx y hy => by
    have e := ha _ (mul_mem hx hy)
    rw [h' x hx y hy, Units.val_mul, ← Matrix.mulVec_mulVec, ha y hy, Matrix.mulVec_smul, ha x hx, smul_smul] at e
    exact (smul_left_injective _ v0 e).symm.trans (mul_comm _ _)
  have qd : ∀ g ∈ H, (r' g).val.trace = a g + (r' g).val.det / a g := fun g hg => by
    have z : ((r' g).val - a g • 1).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, v0, ?_⟩
      rw [Matrix.sub_mulVec, ha g hg, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    have := a0 g hg
    rw [Matrix.det_fin_two] at z
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at z
    simp only [Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
      mul_zero, sub_zero] at z
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    field_simp
    linear_combination -z
  refine ChebotarevDegreeOne₃.not_irr h i a (fun g => (r' g).val.det / a g) am (fun x hx y hy => ?_) fun g hg => ?_
  · show (r' (x * y)).val.det / a (x * y) = _
    rw [h' x hx y hy, am x hx y hy, Units.val_mul, Matrix.det_mul, mul_div_mul_comm]
  · rw [t g hg, qd g hg]

theorem iso_glue {H H₁ H₂ : Subgroup G} {r r' : Rep 2 (Ql l)} (h : IsHom H r) (h' : IsHom H r') (l₁ : H₁ ≤ H)
    (l₂ : H₂ ≤ H) (i : Irr (H₁ ⊓ H₂) r) (i₁ : Iso H₁ r r') (i₂ : Iso H₂ r r')
    (d : ∀ g ∈ H, ∃ a ∈ H₂, a⁻¹ * g ∈ H₁) : Iso H r r' := by
  obtain ⟨X, hX⟩ := i₁
  obtain ⟨Y, hY⟩ := i₂
  obtain ⟨c, hc⟩ := AutomorphyLiftingStatement.Irr.schur two_pos i (Y⁻¹ * X).val fun g hg => by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    have e : X * r g * X⁻¹ = Y * r g * Y⁻¹ := (hX g hg.1).symm.trans (hY g hg.2)
    calc Y⁻¹ * X * r g = Y⁻¹ * (X * r g * X⁻¹) * X := by group
      _ = Y⁻¹ * (Y * r g * Y⁻¹) * X := by rw [e]
      _ = r g * (Y⁻¹ * X) := by group
  have cm : ∀ y : GL (Fin 2) (Ql l), (Y⁻¹ * X) * y = y * (Y⁻¹ * X) := fun y => Units.ext (by
    show (Y⁻¹ * X).val * y.val = y.val * (Y⁻¹ * X).val
    rw [hc]; simp)
  have e2 : ∀ y : GL (Fin 2) (Ql l), X * y * X⁻¹ = Y * y * Y⁻¹ := fun y => by
    calc X * y * X⁻¹ = Y * ((Y⁻¹ * X) * y) * X⁻¹ := by group
      _ = Y * (y * (Y⁻¹ * X)) * X⁻¹ := by rw [cm]
      _ = Y * y * Y⁻¹ := by group
  refine ⟨X, fun g hg => ?_⟩
  obtain ⟨a, ha, b⟩ := d g hg
  have e : g = a * (a⁻¹ * g) := by group
  rw [e, h _ (l₂ ha) _ (l₁ b), h' _ (l₂ ha) _ (l₁ b), hX _ b, hY _ ha, ← e2]
  group
theorem exists_count_eq_one_of_ipI_eq_one {F : Fld} [NumberField F] {A B : Isob F} (h : ipI A B = 1) : ∃ a, A.count a = 1 ∧ B.count a = 1 := by
  induction A using Multiset.induction_on with
  | empty => simp [ipI] at h
  | cons a A ih =>
    have e : ipI (a ::ₘ A) B = B.count a + ipI A B := by simp [ipI]
    rw [e] at h
    by_cases c : B.count a = 1
    · refine ⟨a, ?_, c⟩
      have z : ipI A B = 0 := by omega
      have n : a ∉ A := fun m => by
        have := Multiset.single_le_sum (s := A.map fun x => B.count x) (by simp)
          (B.count a) (Multiset.mem_map_of_mem _ m)
        have z' : (A.map fun x => B.count x).sum = 0 := z
        omega
      rw [Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem n]
    · have c0 : B.count a = 0 := by omega
      obtain ⟨x, h1, h2⟩ := ih (by omega)
      have ne : x ≠ a := fun e => by rw [e] at h2; omega
      exact ⟨x, by rwa [Multiset.count_cons_of_ne ne], h2⟩
end TotallyRealModularity.TwoFieldGluing
