import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.SuccessiveRoots

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def BaseChangeCurveIsFunctionField : Prop :=
  ∀ (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F], IsBaseChangeFunctionField k L A F → IsFunField A F

theorem exists_twRoots_of_isAlgClosed {k A : Type} [Field k] [Field A] [Algebra k A] (l : ℕ) (hl : l.Prime)
    (hk : IsAlgClosed k) (hl0 : (l : k) ≠ 0) :
    ∃ z : ℕ → k, twRoots A l (fun a => algebraMap k A (z a)) := by
  obtain ⟨z, hz⟩ := exists_twRoots (k := k) l hl hl0
  refine ⟨z, fun a => ⟨(hz a).1.map_of_injective (algebraMap k A).injective, ?_⟩⟩
  rw [← map_pow, (hz a).2]

theorem frobenius_on_generic_inertia_of_function_field (hAd : GaloisConjHomeomorphism) (hFC : FrobeniusOnCanonicalGenerator)
    (hFun : BaseChangeCurveIsFunctionField) : FrobeniusActionOnInertia := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAlg hl hl0 S _ io _ q _ si hsi τ h1 h2 hτA
    Wη _ hτW σ σ' hσ hconj
  have hA : IsAlgClosed A := hB.2.2.1
  have hlA : (l : A) ≠ 0 := by
    rw [← map_natCast (algebraMap k A)]
    exact fun h => hl0 ((map_eq_zero_iff _ (algebraMap k A).injective).1 h)
  have hbase : twBase A F AA l := ⟨hA, hFun k L A F hB, hAA, hAlg, hl, hlA⟩
  obtain ⟨zk, hz⟩ := exists_twRoots_of_isAlgClosed (A := A) l hl hB.1 hl0
  set z : ℕ → A := fun a => algebraMap k A (zk a)
  have hroot : ∀ a : ℕ, τ (algebraMap F _ (algebraMap A F (z a))) =
      algebraMap F _ (algebraMap A F (z a)) ^ q := by
    intro a
    rw [hτA, hsi, map_pow, map_pow]
  obtain ⟨c, hc⟩ := hAd F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) τ h1 h2
  have hW : Wη.1.comap τ.toRingHom = Wη.1 := by
    ext m
    exact hτW m
  obtain ⟨⟨si0, hcan, _⟩, hgen⟩ := canonical_inertia_generators A F AA l (ConstantAndGenericPlaces k L A F S) hbase z hz Wη
  have hq : c si0 = si0 ^ q :=
    hFC A F AA l (ConstantAndGenericPlaces k L A F S) hbase z hz q τ h1 h2 hroot Wη hW si0 (c si0) hcan
      (fun x => hc si0 x)
  have : Algebra.IsAlgebraic F AA := hAlg
  have : Algebra.IsIntegral F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) := inferInstance
  have : T2Space (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) := krullTopology_t2
  have hclosed : IsClosed {g : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) | c g = g ^ q} :=
    isClosed_eq c.continuous (continuous_pow q)
  have hsub : ((Subgroup.zpowers si0 : Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) :
      Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) ⊆ {g | c g = g ^ q} := by
    rintro g ⟨n, rfl⟩
    show c (si0 ^ n) = (si0 ^ n) ^ q
    rw [map_zpow, hq, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hσc : c σ = σ ^ q := by
    have h3 : σ ∈ ((Subgroup.zpowers si0).topologicalClosure :
        Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) := by
      rw [← hgen si0 hcan]; exact hσ
    rw [Subgroup.topologicalClosure_coe] at h3
    exact closure_minimal hsub hclosed h3
  rw [← hσc]
  exact AlgEquiv.ext fun x => (hconj x).trans (hc σ x).symm

end G
end PadicSections
