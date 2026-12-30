import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LocallyAlgebraicDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeGroupHomology.AbstractModel
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open Polynomial Topology Ch _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : CharactersWithLocalConditions.Fld} [NumberField K] [NumberField.IsTotallyComplex K] {O W : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℤ_[p] O] [AddCommGroup W] [Module ℂ W] {X : Side p K} {S V : Finset (Pl K)} {δ : Fin N → (Af K)ˣ →* Oˣ} {e : O →+* ℂ}

theorem IsModel.rank_eq {D : HidaTheory.Dat p N O ℂ (S : Set (Pl K))} {ξ} {ρ : Representation ℂ (ArithmeticGroupCohomology.GLq K N) W} (md : IsModel X S ξ ρ e D.ps) (h : D.For X δ) (inj : Function.Injective e)
    (le : S ⊆ V) {Q : Pl K → O[X]} {A} (hA : A = .univ ∨ A = ∅ ∧ Inner S V ξ (fun v => (Q v).map e) ρ) (k : ℤ) :
    rank (X.sys D.ps A) V Q k = if 0 ≤ k then dim S V ξ ρ (.id _) (fun v => (Q v).map e) k.toNat else 0 := by
  obtain ⟨Φ, iΦ, sp, eqv, op⟩ := md
  let s (j : {v // v ∉ V} × Fin N) : ℂ := (-1) ^ (j.2.1 + 1) * (Ideal.absNorm j.1.1.asIdeal : ℂ) ^ (j.2.1 + 1).choose 2
  have ne (j) : s j ≠ 0 := mul_ne_zero (by simp) (pow_ne_zero _ (Nat.cast_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 j.1.1.ne_bot)))
  refine LatticeGroupHomology.bridge h inj (Finset.coe_subset.2 le) (co S ξ ρ (.id _)) iΦ sp eqv (fun j => onCo S V ξ ρ (.id _) (.X j)) s (eigs N V fun v => (Q v).map e) ne
    (fun j => (mul_div_cancel₀ _ (ne j)).trans (coeff_map ..)) (fun j x => ?_) (hA.imp_right (And.imp_right fun gone σ m => ?_)) k
  · refine (congrArg (s j • ·) (op V le j x)).trans ?_
    rw [heckeP, ← Int.cast_smul_eq_zsmul ℂ]; push_cast; rfl
  refine ⟨co S ξ (ρ.comp (AutomorphicCohomology.standardParabolic K N σ).subtype) (AutomorphicCohomology.standardParabolic K N σ).subtype, fun _ => rfl, fun k => ?_⟩
  obtain ⟨t, nz, z⟩ := gone σ m k
  obtain ⟨a, ha⟩ := LatticeGroupHomology.exists_word ne t
  obtain ⟨f, hf⟩ := LatticeGroupHomology.exists_tens (Module.Dual ℂ W) ((series S ξ).rep ℂ)
  have := ha _ (f.comp (((series S ξ).exists_op ℂ).choose.comp (MvPolynomial.rename fun a => (a.1.1, a.2))))
  simp only [AlgHom.comp_apply, hf, ← Top.Chr.op_eq] at this
  exact ⟨a, onCo S V ξ _ _ t, by simpa only [MvPolynomial.aeval_X, smul_eq_mul] using (ha ℂ (MvPolynomial.aeval (eigs N V fun v => (Q v).map e))).trans_ne nz, this, z⟩

end ArtinAllFields.EF.Sh.PatchedCuspForms
