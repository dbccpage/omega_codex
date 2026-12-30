import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Hypotheses
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPlaces.Membership

noncomputable section

namespace PadicSections
namespace G
namespace MemberLimitIsomorphism

open FrattiniFrame FamilyLimitIsomorphism ProjectiveLineFamily HR UltralimitFunctionField

theorem up_mk_inv {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ i, Field (R i)] (a : ∀ i, R i) :
    mk U (fun i => (a i)⁻¹) = (mk U a)⁻¹ := by
  by_cases h : ∀ᶠ i in (U : Filter ℕ), a i ≠ 0
  · have h1 : mk U a * mk U (fun i => (a i)⁻¹) = 1 := by
      rw [← map_mul, show (1 : UP U R) = mk U (1 : ∀ i, R i) from (map_one _).symm, UltraproductMembership.mk_eq_iff]
      filter_upwards [h] with i hi
      exact mul_inv_cancel₀ hi
    exact eq_inv_of_mul_eq_one_right h1
  · have h0 : ∀ᶠ i in (U : Filter ℕ), a i = 0 := by
      have := (Ultrafilter.eventually_not (f := U)).mpr h
      filter_upwards [this] with i hi
      exact not_not.mp hi
    have ha : mk U a = 0 := (UltraproductMembership.mk_eq_zero_iff a).mpr h0
    have hb : mk U (fun i => (a i)⁻¹) = 0 := by
      apply (UltraproductMembership.mk_eq_zero_iff _).mpr
      filter_upwards [h0] with i hi
      simp [hi]
    rw [ha, hb, inv_zero]

theorem definableFunctionRing_inv (F : Fam) (r : ℕ) (ta : MarkedFamilyMember F → F.k) (h : ta ∈ definableFunctionRing F r) :
    (fun o => (ta o)⁻¹) ∈ definableFunctionRing F r := by
  intro U hU s t Th hn
  have e := h U hU s t Th hn
  change Th.thK (mk U fun i => (ta (s i))⁻¹) = mk U fun i => (ta (t i))⁻¹
  rw [up_mk_inv, up_mk_inv, map_inv₀, e]


section Frame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

theorem galois_apply_mem_constantField₃ (g : HE.GK K) (x : HE.Cl K) (hx : x ∈ kF (K := K) p) : g x ∈ kF (K := K) p := by
  have h : kF (K := K) p ≤ (kF (K := K) p).comap (g : HE.Cl K →+* HE.Cl K) := by
    refine Subfield.closure_le.mpr ?_
    rintro y ⟨k, hk, hy⟩
    show g y ∈ kF (K := K) p
    exact Subfield.subset_closure ⟨k, hk, by rw [← map_pow, hy]⟩
  exact h hx

def kFmap (g : HE.GK K) (x : kF (K := K) p) : kF (K := K) p := ⟨g x, galois_apply_mem_constantField₃ g x x.2⟩

def objectLevelCast {a a' b b' : ℕ} (F : MarkedFamilyData p l n π) (o : MarkedFamilyMember (GenusZeroFamily F a b)) : MarkedFamilyMember (GenusZeroFamily F a' b') :=
  ⟨o.i, o.s, o.P, o.inj, o.off⟩

def FamilyLevelChange (F : MarkedFamilyData p l n π) : Prop :=
  ∀ (m : ℕ) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ (s t : ℕ → MarkedFamilyMember (GenusZeroFamily F (m + 3) 1)) (Th : LimIso (GenusZeroFamily F (m + 3) 1) U s t), Th.n0 = 0 →
      ∃ Th' : LimIso (GenusZeroFamily F (m + 2) 1) U (fun i => objectLevelCast F (s i)) (fun i => objectLevelCast F (t i)),
        Th'.n0 = 0 ∧ ∀ x, Th'.thK x = Th.thK x

def FamilyGaloisTransport (F : MarkedFamilyData p l n π) (hF : ∀ (g : HE.GK K) u, Mem F u → Mem F (HE.act g u)) : Prop :=
  ∀ (m : ℕ) (g : HE.GK K) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ (s t : ℕ → MarkedFamilyMember (GenusZeroFamily F (m + 2) 1)) (Th : LimIso (GenusZeroFamily F (m + 2) 1) U s t), Th.n0 = 0 →
      ∃ Th' : LimIso (GenusZeroFamily F (m + 2) 1) U
          (fun i => memberObject F (m + 2) 1 ((inOf F hF).act g⁻¹ (s i).i))
          (fun i => memberObject F (m + 2) 1 ((inOf F hF).act g⁻¹ (t i).i)),
        Th'.n0 = 0 ∧ ∀ f f' : ℕ → kF (K := K) p, Th'.thK (mk U f) = mk U f' →
          Th.thK (mk U fun i => kFmap g (f i)) = mk U fun i => kFmap g (f' i)

theorem o3_of (F : MarkedFamilyData p l n π) (hF : ∀ (g : HE.GK K) u, Mem F u → Mem F (HE.act g u))
    (hL : FamilyLevelChange F) (hT : FamilyGaloisTransport F hF) : (inOf F hF).O3 := by
  refine ⟨?_, ?_, ?_⟩
  · refine monotone_nat_of_le_succ fun m => ?_
    rintro _ ⟨ta, hta, rfl⟩
    refine ⟨fun o => ta (objectLevelCast (a' := m + 2) (b' := 1) F o), ?_, rfl⟩
    intro U hU s t Th hn
    obtain ⟨Th', h0, hK⟩ := hL m U hU s t Th hn
    exact (hK _).symm.trans (hta U hU _ _ Th' h0)
  · rintro m _ ⟨ta, hta, rfl⟩
    refine ⟨fun o => (ta o)⁻¹, definableFunctionRing_inv _ 0 ta hta, ?_⟩
    funext u
    exact Subfield.coe_inv _ _
  · rintro m g _ ⟨ta, hta, rfl⟩
    refine ⟨fun o => kFmap g (ta (memberObject F (m + 2) 1 ((inOf F hF).act g⁻¹ o.i))), ?_, rfl⟩
    intro U hU s t Th hn
    obtain ⟨Th', h0, hK⟩ := hT m g U hU s t Th hn
    exact hK _ _ (hta U hU _ _ Th' h0)

end Frame

end MemberLimitIsomorphism
end G
end PadicSections
