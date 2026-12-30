import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeRelations.Statement
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.IdeleRepresentative
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeRelations.Eigenvalues
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeRelations.Characters
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.LowDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.RiemannRochSpaces

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

abbrev repartitionAddSubgroup (D : B.HDiv ka K) : AddSubgroup (B.HPlace ka K → K) := (PadicSections.K.RrA D).toAddSubgroup

theorem repartitionAddSubgroup_mono {D₁ D₂ : B.HDiv ka K} (h : D₁ ≤ D₂) : repartitionAddSubgroup D₁ ≤ repartitionAddSubgroup D₂ := by
  intro η hη V t ht
  refine (hη V t ht).trans ?_
  rw [valuation_unif_zpow_le_iff₅ ht]
  have := Finsupp.le_def.1 h V
  omega

theorem valuation_eq_valuation_of_uniformizers {V : B.HPlace ka K} {t s : K} (ht : B.IsUnif V t) (hs : B.IsUnif V s) :
    V.1.valuation s = V.1.valuation t :=
  le_antisymm (ht.2 _ hs.1) (hs.2 _ ht.1)

end

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem relIndex_repartition_sub_single (D : B.HDiv ka K) (x : B.HPlace ka K) {t : K} (ht : B.IsUnif x t) :
    (repartitionAddSubgroup (D - Finsupp.single x 1)).relIndex (repartitionAddSubgroup D) = Nat.card (PlaceResidueField ka K x) := by
  have hv0 := valuation_unif_pos₂ ht
  have ht0 : t ≠ 0 := fun h => by rw [h, map_zero] at hv0; exact lt_irrefl _ hv0
  have hη : ∀ η : repartitionAddSubgroup D, ∀ V s, B.IsUnif V s → V.1.valuation ((η : B.HPlace ka K → K) V) ≤ V.1.valuation s ^ (-(D V)) :=
    fun η => (Submodule.mem_toAddSubgroup _).1 η.2
  have hmem : ∀ η : repartitionAddSubgroup D, t ^ (D x) * (η : B.HPlace ka K → K) x ∈ x.1 := by
    intro η
    refine (x.1.valuation_le_one_iff _).1 ?_
    rw [map_mul, map_zpow₀]
    calc x.1.valuation t ^ D x * x.1.valuation ((η : B.HPlace ka K → K) x)
        ≤ x.1.valuation t ^ D x * x.1.valuation t ^ (-(D x)) := by gcongr; exact hη η x t ht
      _ = 1 := by rw [← zpow_add₀ hv0.ne', add_neg_cancel, zpow_zero]
  let φ : repartitionAddSubgroup D →+ PlaceResidueField ka K x :=
    { toFun := fun η => IsLocalRing.residue x.1 ⟨_, hmem η⟩
      map_zero' := by
        rw [← map_zero (IsLocalRing.residue x.1)]
        congr 1
        ext
        simp
      map_add' := fun a b => by
        rw [← map_add]
        congr 1
        ext
        simp [mul_add] }
  have hφ : ∀ η, φ η = IsLocalRing.residue x.1 ⟨_, hmem η⟩ := fun η => rfl
  have hker : (repartitionAddSubgroup (D - Finsupp.single x 1)).addSubgroupOf (repartitionAddSubgroup D) = φ.ker := by
    ext η
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, hφ, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    show (∀ V s, B.IsUnif V s → V.1.valuation ((η : B.HPlace ka K → K) V) ≤
      V.1.valuation s ^ (-((D - Finsupp.single x 1 : B.HDiv ka K) V))) ↔ _
    constructor
    · intro h
      have h1 := h x t ht
      rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h1
      show x.1.valuation (t ^ (D x) * (η : B.HPlace ka K → K) x) < 1
      rw [map_mul, map_zpow₀]
      calc x.1.valuation t ^ D x * x.1.valuation ((η : B.HPlace ka K → K) x)
          ≤ x.1.valuation t ^ D x * x.1.valuation t ^ (-(D x - 1)) := by gcongr
        _ = x.1.valuation t := by rw [← zpow_add₀ hv0.ne']; ring_nf; rw [zpow_one]
        _ < 1 := ht.1
    · intro h V s hs
      by_cases hV : V = x
      · rw [hV] at hs ⊢
        rw [Finsupp.sub_apply, Finsupp.single_eq_same, valuation_eq_valuation_of_uniformizers ht hs]
        have hle := ht.2 _ h
        rw [map_mul, map_zpow₀] at hle
        have e : x.1.valuation ((η : B.HPlace ka K → K) x) =
            x.1.valuation t ^ (-(D x)) * (x.1.valuation t ^ D x * x.1.valuation ((η : B.HPlace ka K → K) x)) := by
          rw [← mul_assoc, ← zpow_add₀ hv0.ne', neg_add_cancel, zpow_zero, one_mul]
        rw [e]
        calc x.1.valuation t ^ (-(D x)) * (x.1.valuation t ^ D x * x.1.valuation ((η : B.HPlace ka K → K) x))
            ≤ x.1.valuation t ^ (-(D x)) * x.1.valuation t := by gcongr
          _ = x.1.valuation t ^ (-(D x - 1)) := by
            rw [show -(D x - 1) = -(D x) + 1 by ring, zpow_add₀ hv0.ne', zpow_one]
      · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hV, sub_zero]
        exact hη η V s hs
  have hsurj : Function.Surjective φ := by
    intro c
    obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective c
    let η : B.HPlace ka K → K := fun V => if V = x then t ^ (-(D x)) * (u : K) else 0
    have hηm : η ∈ repartitionAddSubgroup D := by
      refine (Submodule.mem_toAddSubgroup _).2 fun V s hs => ?_
      by_cases hV : V = x
      · rw [hV] at hs ⊢
        simp only [η, if_pos rfl]
        rw [map_mul, map_zpow₀, valuation_eq_valuation_of_uniformizers ht hs]
        calc x.1.valuation t ^ (-(D x)) * x.1.valuation (u : K) ≤ x.1.valuation t ^ (-(D x)) * 1 := by
              gcongr; exact (x.1.valuation_le_one_iff _).2 u.2
          _ = _ := mul_one _
      · simp only [η, if_neg hV, map_zero]; exact zero_le
    refine ⟨⟨η, hηm⟩, ?_⟩
    rw [hφ]
    congr 1
    ext
    simp only [η, if_pos rfl]
    rw [← mul_assoc, ← zpow_add₀ ht0, add_neg_cancel, zpow_zero, one_mul]
  rw [AddSubgroup.relIndex, hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj, AddSubgroup.card_top]

end

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem relIndex_repartitionAddSubgroup_sub (hB : FunctionFieldBasicProperties ka K) (N : ℕ) : ∀ E : B.HDiv ka K, 0 ≤ E → E.deg.toNat = N → ∀ D,
    (repartitionAddSubgroup (D - E)).relIndex (repartitionAddSubgroup D) = Nat.card ka ^ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro E hE hN D
  by_cases h0 : E = 0
  · subst h0
    have : N = 0 := by rw [← hN]; simp [B.HDiv.deg]
    subst this
    rw [sub_zero, AddSubgroup.relIndex_self, pow_zero]
  · obtain ⟨x, hx⟩ : ∃ x, E x ≠ 0 := by
      by_contra h
      push Not at h
      exact h0 (Finsupp.ext h)
    have hEx0 : 0 ≤ E x := by simpa using Finsupp.le_def.1 hE x
    have hEx : 1 ≤ E x := by omega
    have hE' : 0 ≤ E - Finsupp.single x 1 := Finsupp.le_def.2 fun w => by
      by_cases hw : w = x
      · rw [hw]; simp; omega
      · have := Finsupp.le_def.1 hE w
        simp only [Finsupp.coe_zero, Pi.zero_apply] at this
        simp [Finsupp.single_eq_of_ne hw, this]
    have hdx := (hB.2.2.2.2.2.2.1 x).1
    have hcard := (hB.2.2.2.2.2.2.1 x).2
    have hdeg : E.deg = (E - Finsupp.single x 1).deg + x.deg := by
      rw [deg_sub_eq_deg_sub_deg, deg_single_eq_mul_deg]; ring
    have hd' := deg_nonneg_of_effective₃ hE'
    have hlt : (E - Finsupp.single x 1).deg.toNat < N := by omega
    have h1 := ih _ hlt (E - Finsupp.single x 1) hE' rfl D
    obtain ⟨t, ht⟩ := hB.1 x
    have h2 := relIndex_repartition_sub_single (D - (E - Finsupp.single x 1)) x ht
    rw [show D - (E - Finsupp.single x 1) - Finsupp.single x 1 = D - E by abel] at h2
    have hle1 : repartitionAddSubgroup (D - E) ≤ repartitionAddSubgroup (D - (E - Finsupp.single x 1)) := repartitionAddSubgroup_mono (Finsupp.le_def.2 fun w => by
      by_cases hw : w = x
      · rw [hw]; simp; omega
      · simp [Finsupp.single_eq_of_ne hw])
    have hle2 : repartitionAddSubgroup (D - (E - Finsupp.single x 1)) ≤ repartitionAddSubgroup D := repartitionAddSubgroup_mono (Finsupp.le_def.2 fun w => by
      have := Finsupp.le_def.1 hE' w
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      simp only [Finsupp.sub_apply] at this ⊢
      omega)
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ hle1 hle2, h2, h1, hcard, ← pow_add]
    congr 1
    omega

end

theorem repartitionQuotientCard_holds : RepartitionQuotientCard := by
  intro ka K _ _ _ _ hK hU D E R hE hR1 hR2
  have hB := base_holds ka K hK
  rw [← relIndex_repartitionAddSubgroup_sub hB _ E hE rfl D, AddSubgroup.relIndex, AddSubgroup.index_eq_card, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun r : R =>
    (QuotientAddGroup.mk (⟨r.1, (Submodule.mem_toAddSubgroup _).2 (hR1 r.1 r.2)⟩ : repartitionAddSubgroup D) :
      repartitionAddSubgroup D ⧸ (repartitionAddSubgroup (D - E)).addSubgroupOf (repartitionAddSubgroup D))) ⟨fun r1 r2 h => ?_, fun q => ?_⟩)
  · rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
    have h' : -r1.1 + r2.1 ∈ PadicSections.K.RrA (D - E) := (Submodule.mem_toAddSubgroup _).1 h
    refine Subtype.ext ((hR2 r1.1 (hR1 r1.1 r1.2)).unique ⟨r1.2, by rw [sub_self]; exact zero_mem _⟩ ⟨r2.2, ?_⟩)
    have : r1.1 - r2.1 = -(-r1.1 + r2.1) := by abel
    rw [this]; exact neg_mem h'
  · induction q using QuotientAddGroup.induction_on with
    | H η =>
      obtain ⟨r, hr, hdiff⟩ := (hR2 η.1 ((Submodule.mem_toAddSubgroup _).1 η.2)).exists
      refine ⟨⟨r, hr⟩, ?_⟩
      show (QuotientAddGroup.mk _ : repartitionAddSubgroup D ⧸ (repartitionAddSubgroup (D - E)).addSubgroupOf (repartitionAddSubgroup D)) = QuotientAddGroup.mk η
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      refine (Submodule.mem_toAddSubgroup _).2 ?_
      have : ((-(⟨r, (Submodule.mem_toAddSubgroup _).2 (hR1 r hr)⟩ : repartitionAddSubgroup D) + η : repartitionAddSubgroup D) : B.HPlace ka K → K) = η.1 - r := by
        simp [neg_add_eq_sub]
      rw [this]; exact hdiff

theorem whittakerDataHeckeProperty_holds : WhittakerDataHeckeProperty := heckeIdentityReduction_holds heckeEigenvalueRelations_holds repartitionQuotientCard_holds repartitionCharacterSum_holds

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
