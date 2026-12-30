import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralPushforward
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinAllFields ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Filter IsLocalRing
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k : Kind O D}
variable {B : Type} [CommRing B] [IsCNL B] [Algebra O B] [PComplete p B]

theorem minorCont_max_le_jac (Λ : Type) [CommRing Λ] [IsLocalRing Λ] : maximalIdeal Λ ≤ Ring.jacobson Λ := by
  rw [← Ideal.jacobson_bot]; exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge

theorem L_expand {E : Scal O} {R : ArtinLocalAlgebra E.κ} (y : Tay E B R) {Q : Polynomial B} (d : Q.IsDistinguishedAt (maximalIdeal B))
    (L : AdjoinRoot Q →+* R) (hL : ∀ b, L (algebraMap B _ b) = y.f b) (u : AdjoinRoot Q) :
    L u = ∑ j, y.f ((AdjoinRoot.powerBasis' d.monic).basis.repr u j) * L ((AdjoinRoot.powerBasis' d.monic).basis j) := by
  conv_lhs => rw [← (AdjoinRoot.powerBasis' d.monic).basis.sum_repr u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul, hL]

theorem minor_cont {E : Scal O} {R : ArtinLocalAlgebra E.κ} (y : Tay E B R) [IsLocalHom y.pt] {Q : Polynomial B}
    (d : Q.IsDistinguishedAt (maximalIdeal B)) {G : Type} [TopologicalSpace G] (Ψ : G → AdjoinRoot Q)
    (hΨ : ∀ (j : Fin (AdjoinRoot.powerBasis' d.monic).dim) (e : ℕ) (t : G), ∀ᶠ t' in nhds t,
      (AdjoinRoot.powerBasis' d.monic).basis.repr (Ψ t') j - (AdjoinRoot.powerBasis' d.monic).basis.repr (Ψ t) j ∈ maximalIdeal B ^ e)
    (L : AdjoinRoot Q →+* R) (hL : ∀ b, L (algebraMap B _ b) = y.f b) : IsCont E.Λ fun g => L (Ψ g) := by
  classical
  obtain ⟨M, hM, hmem, hc⟩ := IntegralPushforward.good y
  let Nj : Fin (AdjoinRoot.powerBasis' d.monic).dim → Submodule E.Λ R := fun j =>
    M.map (LinearMap.mulRight E.Λ (L ((AdjoinRoot.powerBasis' d.monic).basis j)))
  refine ⟨⨆ j, Nj j, Submodule.fg_iSup _ fun j => hM.map _, fun t => ?_, fun n t => ?_⟩
  · show L (Ψ t) ∈ _
    rw [L_expand y d L hL]
    exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ⟨_, hmem _, rfl⟩
  · obtain ⟨N, hN⟩ := hc n
    have hev : ∀ᶠ t' in nhds t, ∀ j, (AdjoinRoot.powerBasis' d.monic).basis.repr (Ψ t') j -
        (AdjoinRoot.powerBasis' d.monic).basis.repr (Ψ t) j ∈ maximalIdeal B ^ N :=
      Filter.eventually_all.2 fun j => hΨ j N t
    filter_upwards [hev] with t' ht'
    show L (Ψ t') - L (Ψ t) ∈ _
    rw [L_expand y d L hL, L_expand y d L hL, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← sub_mul, ← map_sub]
    have h1 : y.f ((AdjoinRoot.powerBasis' d.monic).basis.repr (Ψ t') j -
        (AdjoinRoot.powerBasis' d.monic).basis.repr (Ψ t) j) ∈ maximalIdeal E.Λ ^ n • M := hN _ (ht' j)
    have h2 := Submodule.mem_map_of_mem (f := LinearMap.mulRight E.Λ (L ((AdjoinRoot.powerBasis' d.monic).basis j))) h1
    rw [Submodule.map_smul''] at h2
    exact Submodule.smul_mono (Ideal.pow_right_mono (minorCont_max_le_jac E.Λ) n) (le_iSup Nj j) h2


end ArtinAllFieldsProofs.KuranishiAtP
