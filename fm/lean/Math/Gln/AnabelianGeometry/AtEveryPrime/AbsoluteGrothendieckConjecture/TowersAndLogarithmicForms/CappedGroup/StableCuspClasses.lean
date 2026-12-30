import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.StableCuspClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology Filter

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X)

def gmEAtEveryPrime (c : Fin X.n) : Multiplicative ℤ_[p] →* X.F := Classical.choose (A.marked c)

theorem continuous_cuspParametrization_atEveryPrime (c : Fin X.n) : Continuous (gmEAtEveryPrime A c) := (Classical.choose_spec (A.marked c)).1

theorem cuspParametrization_one_atEveryPrime (c : Fin X.n) : gmEAtEveryPrime A c (Multiplicative.ofAdd 1) = X.x c :=
  (Classical.choose_spec (A.marked c)).2.1

theorem continuous_arithAction_atEveryPrime (σ : A.G1) : Continuous (A.ρ1 σ) :=
  A.cont.comp (continuous_const.prodMk continuous_id : Continuous fun z : X.F => ((σ, z) : A.G1 × X.F))

theorem action_cuspParametrization_eq_conj_atEveryPrime (σ : A.G1) (c : Fin X.n) : ∃ t : X.F, ∀ μ : ℤ_[p],
    A.ρ1 σ (gmEAtEveryPrime A c (Multiplicative.ofAdd μ)) =
      t * gmEAtEveryPrime A c (Multiplicative.ofAdd (μ * ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]))) * t⁻¹ := by
  obtain ⟨t, ht⟩ := (Classical.choose_spec (A.marked c)).2.2 σ
  refine ⟨t, fun μ => ?_⟩
  let χ : ℤ_[p] := ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])
  let m : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p] := AddMonoidHom.toMultiplicative (AddMonoidHom.mulRight χ)
  have hm : Continuous m := continuous_ofAdd.comp ((continuous_id.mul continuous_const).comp continuous_toAdd)
  have := padicHom_eq_of_apply_one_eq ((A.ρ1 σ).toMonoidHom.comp (gmEAtEveryPrime A c))
    ((MulAut.conj t).toMonoidHom.comp ((gmEAtEveryPrime A c).comp m)) ((continuous_arithAction_atEveryPrime A σ).comp (continuous_cuspParametrization_atEveryPrime A c))
    (((continuous_const.mul continuous_id).mul continuous_const).comp ((continuous_cuspParametrization_atEveryPrime A c).comp hm)) (by
      show A.ρ1 σ (gmEAtEveryPrime A c (Multiplicative.ofAdd 1)) = t * gmEAtEveryPrime A c (m (Multiplicative.ofAdd 1)) * t⁻¹
      rw [cuspParametrization_one_atEveryPrime, ht]
      show _ = t * gmEAtEveryPrime A c (Multiplicative.ofAdd (1 * χ)) * t⁻¹
      rw [one_mul]
      rfl) μ
  exact this

theorem exists_isOpen_nhds_one_of_eventually_atEveryPrime {P : A.G1 → Prop} (hP : ∀ᶠ σ in 𝓝 (1 : A.G1), P σ) :
    ∃ O : Set (padicAbsGaloisGroup p), IsOpen O ∧ (1 : padicAbsGaloisGroup p) ∈ O ∧ ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ O → P σ := by
  obtain ⟨O', hO'P, hO'o, hO'1⟩ := eventually_nhds_iff.1 hP
  refine ⟨Subtype.val '' O', A.G1_open.isOpenMap_subtype_val O' hO'o, ⟨1, hO'1, rfl⟩, ?_⟩
  rintro σ ⟨σ', hσ', he⟩
  have : σ' = σ := Subtype.ext he
  exact this ▸ hO'P σ' hσ'

theorem exists_isOpen_nhds_one_stabilizes_atEveryPrime (U : Subgroup X.F) (hU : IsOpen (U : Set X.F)) :
    ∃ O : Set (padicAbsGaloisGroup p), IsOpen O ∧ (1 : padicAbsGaloisGroup p) ∈ O ∧ ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ O →
      ∀ u ∈ U, A.ρ1 σ u ∈ U := by
  apply exists_isOpen_nhds_one_of_eventually_atEveryPrime A
  have hK : IsCompact (U : Set X.F) := (Subgroup.isClosed_of_isOpen _ hU).isCompact
  refine hK.eventually_forall_of_forall_eventually fun u hu => ?_
  have hc : ContinuousAt (fun q : A.G1 × X.F => A.ρ1 q.1 q.2) ((1 : A.G1), u) := A.cont.continuousAt
  have h1 : A.ρ1 (1 : A.G1) u ∈ (U : Set X.F) := by rw [map_one]; exact hu
  exact hc.preimage_mem_nhds (hU.mem_nhds h1)

end

end AbsoluteGrothendieck.CrossedProductTowers.GM
