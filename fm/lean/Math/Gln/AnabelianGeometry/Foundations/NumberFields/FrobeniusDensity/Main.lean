import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.Reduction
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FiniteRamification
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.OffFinitePlaces
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.ResidueCardinality
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.CongruentRoot
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.InertFrobenius
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.CyclicFixedField
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.ValuationOverIdeal
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.ResidueCharacteristics
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.Main

noncomputable section

open NumberField

namespace PadicSections
namespace G

theorem density_frobenius_form_holds : Nf0DenFrob := by
  intro K _ _ N hN hNn h S hS
  classical
  have : CharZero (HE.Cl K) := charZero_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective
  let L : IntermediateField K (HE.Cl K) := IntermediateField.fixedField N
  have hfixN : L.fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N, Subgroup.isClosed_of_isOpen N hN⟩
  have : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).1 (by
    show IsOpen (L.fixingSubgroup : Set (HE.GK K)); rw [hfixN]; exact hN)
  have : IsGalois K L := (InfiniteGalois.normal_iff_isGalois L).1 (by rw [hfixN]; exact hNn)
  have : NumberField L := NumberField.of_module_finite K L
  have hker : ∀ g : HE.GK K, AlgEquiv.restrictNormalHom L g = 1 → g ∈ N := by
    intro g hg
    rw [← hfixN, ← IntermediateField.restrictNormalHom_ker L]
    exact hg
  have hker' : ∀ g ∈ N, AlgEquiv.restrictNormalHom L g = 1 := by
    intro g hg
    rw [← hfixN, ← IntermediateField.restrictNormalHom_ker L] at hg
    exact hg
  set τ := AlgEquiv.restrictNormalHom L h with hτ
  set M' := IntermediateField.fixedField (Subgroup.zpowers τ) with hM'
  obtain ⟨hcyc, hord, hzp⟩ := cyclicFixedField_holds K L τ
  have : NumberField M' := NumberField.of_module_finite K M'
  let bs := Module.finBasis K M'
  choose T hT hTx using fun i => Nf0Fix.fix_off (K := K) (((bs i : M') : L) : HE.Cl K)
  obtain ⟨TN, hTN, hTNi⟩ := finiteRamification_holds₂ K N hN hNn
  let Sb : Set (ValuationSubring K) := S ∪ (TN ∪ ⋃ i, T i)
  have hSb : Sb.Finite := hS.union (hTN.union (Set.finite_iUnion hT))
  obtain ⟨r, Q, hr, hrS, hQ, hP, hQn⟩ := AbsoluteGrothendieck.DegreeOnePrimeRigidity.frobeniusTheoremCyclic_holds M' L hcyc
    {l : ℕ | l.Prime ∧ ∃ v ∈ Sb, v.valuation (l : K) < 1}
    (AbsoluteGrothendieck.DegreeOnePrimeRigidity.DirichletDensity₂.th_fin_thin _ (residueCharacteristics_holds K Sb hSb))
  set m := Module.finrank M' L with hm
  have hQ0 : Q ≠ ⊥ := by
    intro h0; rw [h0, Ideal.absNorm_bot] at hQn; exact pow_ne_zero _ hr.ne_zero hQn.symm
  have : Q.IsMaximal := hQ.isMaximal hQ0
  obtain ⟨u, hu𝓞, huQ⟩ := valuationOverIdeal_holds (HE.Cl K) L (algebraMap L (HE.Cl K)) Q hQ.ne_top
  have hrQ : (r : 𝓞 L) ∈ Q := by
    have := Ideal.absNorm_mem Q
    rw [hQn, Nat.cast_pow] at this
    exact hQ.mem_of_pow_mem _ this
  have hr0 : u.valuation (r : HE.Cl K) < 1 := by
    have := huQ _ hrQ
    simpa using this
  have hu : u ≠ ⊤ := by
    intro ht
    exact ValuationSubringExists.inv_not_mem u (r : HE.Cl K) (Nat.cast_ne_zero.2 hr.ne_zero) hr0
      (ht ▸ ValuationSubring.mem_top _)
  have hbel : (HE.below u).valuation (r : K) < 1 := by
    rw [HE.below, Nf0DfC.valuation_comap_lt_one_iff₁₃, map_natCast]; exact hr0
  have hbS : HE.below u ∉ Sb := fun hmem => hrS ⟨hr, _, hmem, hbel⟩
  have hcardL : Nat.card (IsLocalRing.ResidueField (u.comap (algebraMap L (HE.Cl K)))) = r ^ m := by
    rw [Nf0Res.card_res _ (fun x => ValuationSubring.mem_comap.2 (hu𝓞 x)) Q
      (fun x hx => (Nf0DfC.valuation_comap_lt_one_iff₁₃ _ _ _).2 (huQ x hx)), hQn]
  have hcardM : Nat.card (IsLocalRing.ResidueField
      (u.comap ((algebraMap L (HE.Cl K)).comp (algebraMap M' L)))) = r := by
    rw [Nf0Res.card_res _ (fun x => ValuationSubring.mem_comap.2 (hu𝓞 (algebraMap (𝓞 M') (𝓞 L) x)))
      (Q.under (𝓞 M')) (fun x hx => (Nf0DfC.valuation_comap_lt_one_iff₁₃ _ _ _).2 (huQ _ hx)), hP]
  have hcardK : Nat.card (IsLocalRing.ResidueField (HE.below u)) = r := by
    have hK := normBelow_holds K M' L Q r hQ hQ0 hr hP
    have hmemK : ∀ x : 𝓞 K, algebraMap K (HE.Cl K) (x : K) =
        algebraMap L (HE.Cl K) ((algebraMap (𝓞 K) (𝓞 L) x : 𝓞 L) : L) := by
      intro x
      rw [IsScalarTower.algebraMap_apply K L (HE.Cl K)]
      rfl
    rw [HE.below, Nf0Res.card_res _ (fun x => ValuationSubring.mem_comap.2 (by
      rw [hmemK]; exact hu𝓞 _)) (Q.under (𝓞 K)) (fun x hx => (Nf0DfC.valuation_comap_lt_one_iff₁₃ _ _ _).2 (by
      rw [hmemK]; exact huQ _ hx)), hK]
  refine ⟨u, hu, fun hmem => hbS (Or.inl hmem), ?_⟩
  by_cases hex : ∃ g0 : HE.GK K, HE.FrobAt g0 u
  swap
  · exact ⟨1, le_rfl, fun g hg => absurd ⟨g, hg⟩ hex⟩
  obtain ⟨g0, hg0⟩ := hex
  have hb : ∀ i, (((bs i : M') : L) : HE.Cl K) ∈ u ∧ ∀ y : HE.Cl K,
      Polynomial.aeval y (minpoly K (((bs i : M') : L) : HE.Cl K)) = 0 →
      u.valuation ((((bs i : M') : L) : HE.Cl K) - y) < 1 → y = (((bs i : M') : L) : HE.Cl K) :=
    fun i => hTx i u (fun hmem => hbS (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨i, hmem⟩))))
  have hfix0 := Nf0DfM.restrictNormalHom_frobenius_fixes_subfield L M' u r hr hcardM hr0 bs hb g0 hg0
  have hmem : AlgEquiv.restrictNormalHom L g0 ∈ Subgroup.zpowers τ :=
    hzp _ (fun x hx => hfix0 ⟨x, hx⟩)
  have hk := Nf0DfM.le_of_restrictNormalHom_frobenius_pow_eq_one L u r m hr hcardL hcardK g0 hg0 _
    (orderOf_pos (AlgEquiv.restrictNormalHom L g0)) (pow_orderOf_eq_one _)
  have hm0 : 0 < m := Module.finrank_pos
  obtain ⟨j, hj, hτj⟩ := Nf0DfA.gen_of_order τ (AlgEquiv.restrictNormalHom L g0) hmem
    (by rw [hord]; exact hm0) (by rw [hord]; exact hk)
  refine ⟨j, hj, fun g hg => hker _ ?_⟩
  have hi : g0⁻¹ * g ∈ N :=
    hTNi u hu (fun hmem => hbS (Or.inr (Or.inl hmem))) _ (nf0DenLRed_inert g0 g u hg0 hg)
  have he : AlgEquiv.restrictNormalHom L g = AlgEquiv.restrictNormalHom L g0 := by
    have := hker' _ hi
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
  rw [map_mul, map_inv, map_pow, he, ← hτj, inv_mul_cancel]

theorem denL_holds : Nf0DenL := nf0DenL_of_frob density_frobenius_form_holds

end G
end PadicSections
