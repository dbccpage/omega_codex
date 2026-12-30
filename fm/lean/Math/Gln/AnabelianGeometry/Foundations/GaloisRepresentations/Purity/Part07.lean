import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.CommonElement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceUniqueness.Chebotarev
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.FrobeniusLift
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.InertiaSubgroup
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE FunctionFieldLanglands CommonElement
theorem purity_central_lemma : LocalSystemEquidistribution.Cen → Z1 := by
  intro cen ka K _ _ _ _ l _ sq r hK _ _ N d σ ok
  obtain ⟨p, hp⟩ := CharP.exists ka
  have := Fact.mk (CharP.char_is_prime ka p)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨f, h1, h2⟩ := card ka p
  obtain ⟨F, hF⟩ := FunctionFieldLFunctionRoots.exists_galois_frobenius_on_constSet p Fact.out ka K hK
  have dF : ActsAsPowerOnRootsOfUnity (Nat.card ka) F := fun x hx => hF x (by rw [constSet, h2]; exact per p f hx)
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  let G₀ : Subgroup (GK K) := ⨅ x : {x : Cl K // IsOfFinOrder x}, MulAction.stabilizer (GK K) x.1
  have m : ∀ g, g ∈ G₀ ↔ ActsAsPowerOnRootsOfUnity 1 g := fun g => by simp [G₀, ActsAsPowerOnRootsOfUnity, Subgroup.mem_iInf]
  have : G₀.Normal := ⟨fun g hg c => (m _).2 (((m _).1 hg).conj c)⟩
  choose E fE hE using fun i => (σ i).fin
  obtain ⟨n, n1, g, hg, c⟩ := cen l (GK K) G₀ F N d (fun i => (σ i).ρ) (by
      rw [Subgroup.coe_iInf]
      exact isClosed_iInter fun x => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral x.1))
    (by
      refine eq_top_iff.2 fun x _ => dense_setOf_of_forall_frobAt hK (Q := fun g => g ∈ G₀ ⊔ Subgroup.zpowers F) ∅ Set.finite_empty (fun V _ u hu g hg => ?_) x
      have a : (F ^ V.deg)⁻¹ * g ∈ G₀ := (m _).2 fun y hy => by
        rw [AlgEquiv.mul_apply, actsAsPowerOnRootsOfUnity_of_frobAt hK V hu hg y hy, ← dF.pow V.deg y hy, pow_one]; exact (F ^ V.deg).symm_apply_apply y
      simpa using mul_mem (Subgroup.mem_sup_right (S := G₀) (Subgroup.npow_mem_zpowers F V.deg)) (Subgroup.mem_sup_left a))
    (fun i a b => (σ i).cont.matrix_elem a b) ⟨⨆ i, E i, inferInstance, fun i g a b => le_iSup E i (hE i g a b)⟩ fun i => (ok i).2.2.1
  have pz : Pos (F ^ n * g) := pos_of_dq_card_pow ka n1 (by simpa using (dF.pow n).mul ((m _).1 hg))
  generalize F ^ n * g = z at c pz
  have o : ∀ i, ∃ k, 0 < k ∧ (σ i).ρ z ^ k = 1 := fun i => by
    obtain ⟨k, k1, e⟩ := (ok i).2.2.2.exists_pow_eq_one
    have e' : ((σ i).ρ z).val.det ^ k = 1 := congrArg Units.val (DFunLike.congr_fun e z)
    obtain ⟨a, ha⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 (c i)
    refine ⟨d i * k, Nat.mul_pos (ok i).1 k1, Units.ext ?_⟩
    rw [← ha] at e'
    rw [Units.val_pow_eq_pow_val, ← ha, ← map_pow, pow_mul, show (a ^ d i) ^ k = 1 by simpa using e', map_one, Units.val_one]
  choose k k1 e using o
  refine ⟨z ^ ∏ i, k i, pos_pow pz (Finset.prod_pos fun i _ => k1 i), fun i => ?_⟩
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
  rw [map_pow, ht, pow_mul, e, one_pow]
end PadicSections.G.PurityGeneralLinear
