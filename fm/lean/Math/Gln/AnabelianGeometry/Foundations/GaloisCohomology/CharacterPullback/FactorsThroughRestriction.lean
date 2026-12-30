import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.PowerInKernel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.GroupStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE KummerReductionSourceData
open scoped Pointwise

theorem kummerCharacter_factors_through_finite (hg : TameCoverOfLine.OpenNormalSubgroupTameQuotient) {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Finite F]
    [CharP F p] {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) {kk : Type} [Field kk] (om : TeichmullerMapData kk p)
    {Q l : ℕ} (hl : l.Prime) (hlp : l ≠ p) (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Cl (RatFunc F) → AlgebraicClosure kk) (y : Cl (RatFunc F)) (hyM : y ∈ MaximalSolvablePrimeToPExtension₂ p c) {N : ℕ}
    (hN : 1 ≤ N) (hNp : ¬ p ∣ N) (e : Fin 3 → ℕ)
    (hy : y ^ N = algebraMap (RatFunc F) (Cl (RatFunc F)) (fz F c e))
    {ka : GK (RatFunc F) → ZMod l} (hka : ka ∈ ContinuousModLCharacterSet om io ep y ∅) :
    (∀ g1 g2 : GK (RatFunc F), (∀ x ∈ MaximalSolvablePrimeToPExtension₂ p c, g1 x = g2 x) → ka g1 = ka g2) ∧
    ∃ T : Finset (Cl (RatFunc F)), (∀ x ∈ T, x ∈ MaximalSolvablePrimeToPExtension₂ p c) ∧
      ∀ g : GK (RatFunc F), (∀ x ∈ T, g x = x) → ka g = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hy0 := ne_zero_of_pow_eq_algebraMap_fz hN e hy
  set Nn := KummerCharacterKernel om io ep y ∅ hka with hNn
  set Gb := (kz (F := F) p).fixingSubgroup with hGb
  obtain ⟨E, hEf, hE⟩ := hka.2.2.1
  haveI := hEf
  let E2 : IntermediateField (RatFunc F) (Cl (RatFunc F)) :=
    E ⊔ IntermediateField.adjoin (RatFunc F) {y}
  haveI : FiniteDimensional (RatFunc F) (IntermediateField.adjoin (RatFunc F) {y}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  haveI : FiniteDimensional (RatFunc F) E2 := IntermediateField.finiteDimensional_sup _ _
  have hU : ∀ g ∈ E2.fixingSubgroup, g ∈ Gb → g ∈ Nn := by
    intro g hgU hgb
    have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgU
    refine ⟨⟨hfix y ?_, (mem_kz_galois_criterion g).1 hgb⟩, hE g fun x hx => hfix x (le_sup_left (a := E) hx)⟩
    exact le_sup_right (b := IntermediateField.adjoin (RatFunc F) {y})
      (IntermediateField.mem_adjoin_simple_self _ y)
  have hNG : Nn ≤ Gb := fun g hg' => (mem_kz_galois_criterion g).2 hg'.1.2
  haveI : CompactSpace (GK (RatFunc F)) := absoluteGaloisCompact_holds _
  have hUo : IsOpen (E2.fixingSubgroup : Set (GK (RatFunc F))) := E2.fixingSubgroup_isOpen
  haveI hnorm : (Nn.subgroupOf Gb).Normal := ⟨fun n hn x => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact kummerCharacterKernel_conj om io ep y hNp hy0 hy hka x n ((mem_kz_galois_criterion _).1 x.2) hn⟩
  haveI : E2.fixingSubgroup.FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen E2.fixingSubgroup hUo
    exact Subgroup.finiteIndex_of_finite_quotient
  have hle : E2.fixingSubgroup.subgroupOf Gb ≤ Nn.subgroupOf Gb := fun g hg' => by
    rw [Subgroup.mem_subgroupOf] at hg' ⊢
    exact hU g hg' g.2
  haveI : (Nn.subgroupOf Gb).FiniteIndex := Subgroup.finiteIndex_of_le hle
  have hfinQ : Finite (Gb ⧸ Nn.subgroupOf Gb) := inferInstance
  have hroot := fun g => apply_div_root_mem_kSet hp hNp hy0 hy g
  let φ : Gb →* (Cl (RatFunc F))ˣ :=
    { toFun := fun g => Units.mk0 ((g : GK (RatFunc F)) y / y)
        (div_ne_zero ((map_ne_zero _).2 hy0) hy0)
      map_one' := by ext; simp [div_self hy0]
      map_mul' := fun a b => by
        ext
        simp only [Units.val_mk0, Units.val_mul, Subgroup.coe_mul, AlgEquiv.mul_apply]
        obtain ⟨h1, h2⟩ := hroot (b : GK (RatFunc F))
        generalize (b : GK (RatFunc F)) y / y = ζ at h1 h2 ⊢
        rw [h2, map_mul, (mem_kz_galois_criterion _).1 a.2 ζ h1]
        field_simp }
  have hker : Nn.subgroupOf Gb ≤ φ.ker := fun n hn => by
    rw [Subgroup.mem_subgroupOf] at hn
    rw [MonoidHom.mem_ker]
    ext
    simp [φ, hn.1.1, div_self hy0]
  let φQ := QuotientGroup.lift (Nn.subgroupOf Gb) φ hker
  have hkerφ : ∀ a : Gb, (QuotientGroup.mk a : Gb ⧸ Nn.subgroupOf Gb) ∈ φQ.ker →
      FixesGeneratorAndConstants p y (a : GK (RatFunc F)) := by
    intro a ha
    rw [MonoidHom.mem_ker, QuotientGroup.lift_mk] at ha
    have := congrArg Units.val ha
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Units.val_one] at this
    exact ⟨(div_eq_one_iff_eq hy0).1 this, (mem_kz_galois_criterion _).1 a.2⟩
  have hcomm : ∀ a b : φQ.ker, a * b = b * a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    apply Subtype.ext
    show (QuotientGroup.mk a : Gb ⧸ Nn.subgroupOf Gb) * QuotientGroup.mk b =
      QuotientGroup.mk b * QuotientGroup.mk a
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have haH := hkerφ a ha
    have hbH := hkerφ b hb
    have hab := fixesGeneratorAndConstants_mul haH hbH
    have hba := fixesGeneratorAndConstants_mul hbH haH
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    refine ⟨fixesGeneratorAndConstants_mul (fixesGeneratorAndConstants_inv hab) hba, ?_⟩
    rw [character_mul_of_fixesGeneratorAndConstants om io ep y ∅ hka (fixesGeneratorAndConstants_inv hab) hba, character_inv_of_fixesGeneratorAndConstants om io ep y ∅ hka hab,
      character_mul_of_fixesGeneratorAndConstants om io ep y ∅ hka haH hbH, character_mul_of_fixesGeneratorAndConstants om io ep y ∅ hka hbH haH]
    ring
  haveI : Group.IsSolvable φQ.ker := Group.isSolvable_of_comm hcomm
  have hsolv : Group.IsSolvable (Gb ⧸ Nn.subgroupOf Gb) :=
    Group.isSolvable_of_ker_le_range φQ.ker.subtype φQ (by rw [Subgroup.range_subtype])
  have hexp : ∀ q : Gb ⧸ Nn.subgroupOf Gb, q ^ (N * l) = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with | H a => ?_
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.coe_pow]
    exact pow_mem_kummerCharacter_kernel om io ep y hNp hy0 hy hka a ((mem_kz_galois_criterion _).1 a.2)
  have hcop : Nat.Coprime (Nat.card (Gb ⧸ Nn.subgroupOf Gb)) p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => ?_)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Gb ⧸ Nn.subgroupOf Gb) p hd
    have := orderOf_dvd_of_pow_eq_one (hexp x)
    rw [hx] at this
    rcases (Nat.Prime.dvd_mul hp).1 this with h | h
    · exact hNp h
    · exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm
  have hin : ∀ w : ValuationSubring (Cl (RatFunc F)), w ≠ ⊤ → OffFour c w →
      ∀ g ∈ Gb, InertAt g w → g ∈ Nn := by
    intro w hw hoff g hgb hI
    have hgk := (mem_kz_galois_criterion g).1 hgb
    have hgy := inertia_fixes_root_of_offFour hc0 hN hNp hy0 e hy w hoff g hgk hI
    exact ⟨⟨hgy, hgk⟩, hka.2.2.2.1 w hw (by simp) g ⟨hI.1, hI.2⟩⟩
  obtain ⟨hMV, -⟩ := hg p hp F c hc0 hc1 Nn hNG ⟨_, hUo, E2.fixingSubgroup.one_mem, hU⟩
    hfinQ hsolv hcop hin
  have hkz : ∀ x ∈ kSet (K := RatFunc F) p, x ∈ MaximalSolvablePrimeToPExtension₂ p c := characterPullback_forall_mem_kSet c
  refine ⟨fun g1 g2 h12 => ?_, ?_⟩
  · have hiff : FixesGeneratorAndConstants p y g1 ↔ FixesGeneratorAndConstants p y g2 := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [← h12 y hyM]; exact h1, fun x hx => by rw [← h12 x (hkz x hx)]; exact h2 x hx⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h12 y hyM]; exact h1, fun x hx => by rw [h12 x (hkz x hx)]; exact h2 x hx⟩
    by_cases hH1 : FixesGeneratorAndConstants p y g1
    · have hH2 := hiff.1 hH1
      have hm : g2⁻¹ * g1 ∈ Nn := by
        refine hMV _ ((mem_kz_galois_criterion _).2 fun x hx => ?_) fun x hx => ?_
        · simp only [AlgEquiv.mul_apply]
          rw [hH1.2 x hx]
          conv_lhs => rw [← hH2.2 x hx]
          exact g2.symm_apply_apply x
        · simp only [AlgEquiv.mul_apply]
          rw [h12 x hx]
          exact g2.symm_apply_apply x
      have := character_mul_of_fixesGeneratorAndConstants om io ep y ∅ hka hH2 hm.1
      rw [mul_inv_cancel_left, hm.2, add_zero] at this
      exact this
    · rw [character_eq_zero_of_not_fixesGeneratorAndConstants om io ep y ∅ hka hH1,
        character_eq_zero_of_not_fixesGeneratorAndConstants om io ep y ∅ hka (fun h => hH1 (hiff.2 h))]
  · have hGbc : IsClosed (Gb : Set (GK (RatFunc F))) := by
      have hGbeq : (Gb : Set (GK (RatFunc F))) =
          ⋂ x : kz (F := F) p, {g : GK (RatFunc F) | g (x : Cl (RatFunc F)) = x} := by
        ext g
        simp only [Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe]
        rw [hGb, IntermediateField.mem_fixingSubgroup_iff]
        exact ⟨fun h x => h x.1 x.2, fun h x hx => h ⟨x, hx⟩⟩
      rw [hGbeq]
      exact isClosed_iInter fun x => isClosed_setOf_algEquiv_apply_eq_self (x : Cl (RatFunc F))
    let O : Set (GK (RatFunc F)) :=
      ⋃ n : Nn, ((n : GK (RatFunc F)) • (E2.fixingSubgroup : Set (GK (RatFunc F))))
    have hOo : IsOpen O := isOpen_iUnion fun n => hUo.smul _
    let Sx : Set (GK (RatFunc F)) := (Gb : Set _) ∩ Oᶜ
    have hSc : IsCompact Sx := (hGbc.inter hOo.isClosed_compl).isCompact
    have hSx_iff : ∀ g, g ∈ Sx ↔ g ∈ Gb ∧ g ∉ Nn := by
      intro g
      constructor
      · rintro ⟨hgb, hgO⟩
        exact ⟨hgb, fun hgN => hgO (Set.mem_iUnion.2 ⟨⟨g, hgN⟩, ⟨1, E2.fixingSubgroup.one_mem, mul_one g⟩⟩)⟩
      · rintro ⟨hgb, hgN⟩
        refine ⟨hgb, fun hgO => hgN ?_⟩
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hgO
        obtain ⟨u, hu, hnu⟩ := hn
        have hg' : g = (n : GK (RatFunc F)) * u := hnu.symm
        have hub : u ∈ Gb := by
          have := Gb.mul_mem (Gb.inv_mem (hNG n.2)) hgb
          rwa [hg', inv_mul_cancel_left] at this
        rw [hg']
        exact Nn.mul_mem n.2 (hU u hu hub)
    have hempty : Sx ∩ ⋂ x : MaximalSolvablePrimeToPExtension₂ p c, {g : GK (RatFunc F) | g x = x} = ∅ := by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hgS hfix
      obtain ⟨hgb, hgN⟩ := (hSx_iff g).1 hgS
      exact hgN (hMV g hgb fun x hx => hfix ⟨x, hx⟩)
    obtain ⟨t, ht⟩ := hSc.elim_finite_subfamily_closed
      (fun x : MaximalSolvablePrimeToPExtension₂ p c => {g : GK (RatFunc F) | g x = x}) (fun x => isClosed_setOf_algEquiv_apply_eq_self _) (Set.disjoint_iff_inter_eq_empty.2 hempty)
    refine ⟨t.image (fun x : MaximalSolvablePrimeToPExtension₂ p c => (x : Cl (RatFunc F))), ?_, ?_⟩
    · intro x hx
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx
      exact z.2
    · intro g hgT
      by_cases hH : FixesGeneratorAndConstants p y g
      · by_contra hne
        have hgS : g ∈ Sx := (hSx_iff g).2 ⟨(mem_kz_galois_criterion g).2 hH.2, fun hgN => hne hgN.2⟩
        have hmem : g ∈ Sx ∩ ⋂ x ∈ t, {g : GK (RatFunc F) | g x = x} :=
          ⟨hgS, Set.mem_iInter₂.2 fun x hx => hgT _ (Finset.mem_image.2 ⟨x, hx, rfl⟩)⟩
        rw [ht.inter_eq] at hmem
        exact hmem
      · exact character_eq_zero_of_not_fixesGeneratorAndConstants om io ep y ∅ hka hH

end LFunctionModPrime
end G
end PadicSections
