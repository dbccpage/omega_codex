import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.WeilNumbers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Constants
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyConditions
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightL

open B HR

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  {π : E0 →* HE.GK K} {C : CurveFamilyAnyGenus p l n K π}

def TransportPreservesConstants (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K))) : Prop :=
  ∀ g s s' (h : HE.act g s = s'), s ∈ PL → ∀ x y : kF (K := K) p, (y : HE.Cl K) = g x →
    C.tr g s s' h (algebraMap _ _ x) = algebraMap _ _ y

variable [Fact p.Prime] [CharP (HE.Cl K) p] {PL : Set (ValuationSubring (HE.Cl K))}

def transportConstantAut (hk : TransportPreservesConstants C PL) {s : ValuationSubring (HE.Cl K)} (hs : s ∈ PL) (g : HE.GK K)
    (hg : HE.act g s = s) : ConstantPreservingAut₃ (kF (K := K) p) (C.L s) where
  σ := C.tr g s s hg
  keep c := ⟨CcHypTwoB.gk p g c, hk g s s hg hs c _ rfl⟩
  keep_symm c := by
    obtain ⟨c', hc'⟩ := CcHypTwoB.gk_surjective₂ p g c
    refine ⟨c', ?_⟩
    rw [RingEquiv.symm_apply_eq, hk g s s hg hs c' c (by rw [← hc']; rfl)]

theorem kaut_sigma_eq_tr (hk : TransportPreservesConstants C PL) {s : ValuationSubring (HE.Cl K)} (hs : s ∈ PL) (g : HE.GK K)
    (hg : HE.act g s = s) : (transportConstantAut hk hs g hg).σ = C.tr g s s hg := rfl

theorem kaut_frobenius_on_constants (hk : TransportPreservesConstants C PL) {s : ValuationSubring (HE.Cl K)} (hs : s ∈ PL) (g : HE.GK K)
    (hg : HE.act g s = s) {d : ℕ} (hF : HE.Fr p g s d) (c : kF (K := K) p) :
    (transportConstantAut hk hs g hg).σ (algebraMap _ (C.L s) c) = algebraMap _ (C.L s) (c ^ (p ^ d)) := by
  rw [kaut_sigma_eq_tr]
  refine hk g s s hg hs c _ ?_
  rw [SubmonoidClass.coe_pow, ← CcHypTwoB.gk_apply_of_frobenius p hF c]; rfl

instance charP_kF : CharP (kF (K := K) p) p :=
  ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff (HE.Cl K) p x, ← map_natCast (algebraMap (kF (K := K) p) (HE.Cl K)) x,
      map_eq_zero_iff _ (algebraMap (kF (K := K) p) (HE.Cl K)).injective]⟩

theorem w1_at (hW : WeilSchmidtFrobenius) (hk : TransportPreservesConstants C PL) {s : ValuationSubring (HE.Cl K)} (hs : s ∈ PL)
    (hfun : IsFunField (kF (K := K) p) (C.L s)) (hgen : IsGenus (kF (K := K) p) (C.L s) (C.g : ℤ))
    (horb : ∀ g (h : HE.act g s = s) x, {y | ∃ m : ℕ, (⇑(C.tr g s s h))^[m] x = y}.Finite)
    (g : HE.GK K) (hg : HE.act g s = s) {d : ℕ} (hF : HE.Fr p g s d) :
    ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = 2 * C.g ∧
      (∀ α ∈ (P.map (Int.castRingHom ℂ)).roots, ‖α‖ ^ 2 = ((p ^ d : ℕ) : ℝ)) ∧
      WeilFixedPlaceCount (p ^ d) (transportConstantAut hk hs g hg) P := by
  haveI := CcHypTwoB.isAlgClosed_closureConstants (K := K) p
  obtain ⟨P, h1, h2, h3, h4, -⟩ := hW p (Fact.out) (kF (K := K) p) (C.L s)
    (fun x => by
      obtain ⟨m, hm, h⟩ := (CcHypTwoB.mem_closureConstants p).1 x.2
      exact ⟨m, hm, Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact h)⟩)
    hfun C.g hgen d hF.1 (transportConstantAut hk hs g hg) (kaut_frobenius_on_constants hk hs g hg hF) (fun x => horb g hg x)
  exact ⟨P, h1, h2, h3, h4⟩

end CcGEightL
end G
end PadicSections

end
