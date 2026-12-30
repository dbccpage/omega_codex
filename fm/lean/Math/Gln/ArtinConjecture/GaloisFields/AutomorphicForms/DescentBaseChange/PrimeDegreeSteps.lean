import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.Matching
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.InducedHodgeTate
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescendedBaseChange
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine IsFrob)
open ArtinGalois.Data (CycExt)

theorem gal_anti {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := IntermediateField.fixingSubgroup_antitone h

theorem gal_sup {K L : Fld} {g : AbsGaloisRat} : g ∈ Gal (K ⊔ L) ↔ g ∈ Gal K ∧ g ∈ Gal L := by
  show g ∈ IntermediateField.fixingSubgroup _ ↔ _
  rw [IntermediateField.fixingSubgroup_sup]
  exact Subgroup.mem_inf

theorem fd_le {X K : Fld} [NumberField K] (h : X ≤ K) : FiniteDimensional ℚ X :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).toRingHom.injective

theorem nf_of_fd (X : Fld) [FiniteDimensional ℚ X] : NumberField X :=
  { to_charZero := inferInstance, to_finiteDimensional := inferInstance }

theorem mem_gal {X : Fld} {g : AbsGaloisRat} : g ∈ Gal X ↔ ∀ x ∈ X, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff X g

theorem stab_of {X : Fld} {g : AbsGaloisRat} (H : Subgroup AbsGaloisRat) (hX : Gal X = H) (hf : IntermediateField.fixedField H = X)
    (hn : ∀ h ∈ H, g⁻¹ * h * g ∈ H) : ∀ x ∈ X, g x ∈ X := fun x hx => by
  rw [← hf, IntermediateField.mem_fixedField_iff]
  intro h hh
  have := mem_gal.1 (hX.symm ▸ hn h hh) x hx
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at this
  have h2 := congrArg g this
  rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h2

theorem split_cyc {F E : Fld} [NumberField F] [NumberField E] {l m : ℕ} (hm : 0 < m) (hl : 0 < l)
    (hc : CycExt (l * m) F E) :
    ∃ X : Fld, X ≤ E ∧ CycExt l F X ∧ CycExt m X E := by
  have hc0 := hc
  obtain ⟨hle, -, hdeg, hst, σ, hσ, hgen⟩ := hc0
  let N := (Gal E).subgroupOf (Gal F)
  have hN : N.Normal := ⟨fun h hh g => ArtinGaloisProofs.b1_b91.gal_conj hc g.2 hh⟩
  let q : Gal F ⧸ N := QuotientGroup.mk ⟨σ, hσ⟩
  have hq : ∀ g : Gal F, ∃ i : ℕ, (QuotientGroup.mk g : Gal F ⧸ N) = q ^ i := fun g => by
    obtain ⟨i, hi⟩ := hgen g.1 g.2
    refine ⟨i, ?_⟩
    rw [← QuotientGroup.mk_pow, eq_comm, QuotientGroup.eq]
    show (σ ^ i)⁻¹ * g.1 ∈ Gal E
    refine mem_gal.2 fun x hx => ?_
    rw [AlgEquiv.mul_apply, hi x hx, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have card : Nat.card (Gal F ⧸ N) = l * m := ArtinGaloisProofs.b1_b91.relIndex_cyc hc
  have hfin : Finite (Gal F ⧸ N) := Nat.finite_of_card_ne_zero (by rw [card]; positivity)
  have htop : Subgroup.zpowers q = ⊤ := eq_top_iff.2 fun y _ => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨i, hi⟩ := hq g
    exact hi ▸ Subgroup.npow_mem_zpowers q i
  have ho : orderOf q = l * m := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, card]
  let Q := Subgroup.zpowers (q ^ l)
  have hQ : Q.index = l := by
    have h1 := Q.card_mul_index
    rw [Nat.card_zpowers, orderOf_pow, ho, Nat.gcd_eq_right (dvd_mul_right l m), Nat.mul_div_cancel_left _ hl,
      card, mul_comm l m] at h1
    exact Nat.eq_of_mul_eq_mul_left hm h1
  let H' := Q.comap (QuotientGroup.mk' N)
  let H : Subgroup AbsGaloisRat := H'.map (Gal F).subtype
  have hHF : H ≤ Gal F := Subgroup.map_subtype_le H'
  have hEH : Gal E ≤ H := fun g hg => ⟨⟨g, gal_anti hle hg⟩, by
    show QuotientGroup.mk' N ⟨g, gal_anti hle hg⟩ ∈ Q
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).2 (show (⟨g, gal_anti hle hg⟩ : Gal F) ∈ N from hg)]
    exact one_mem Q, rfl⟩
  have hopen : IsOpen (H : Set AbsGaloisRat) := Subgroup.isOpen_mono hEH (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_open inferInstance)
  let X : Fld := IntermediateField.fixedField H
  have hX : Gal X = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, Subgroup.isClosed_of_isOpen H hopen⟩
  have hXE : X ≤ E := by
    have := IntermediateField.fixedField_antitone hEH
    rwa [show IntermediateField.fixedField (Gal E) = E from InfiniteGalois.fixedField_fixingSubgroup E] at this
  have hFX : F ≤ X := by
    have := IntermediateField.fixedField_antitone hHF
    rwa [show IntermediateField.fixedField (Gal F) = F from InfiniteGalois.fixedField_fixingSubgroup F] at this
  haveI := fd_le hXE
  haveI := nf_of_fd X
  have hr : (Gal X).relIndex (Gal F) = l := by
    rw [hX]
    show (H.subgroupOf (Gal F)).index = l
    rw [show H.subgroupOf (Gal F) = H' from Subgroup.comap_map_eq_self_of_injective (Gal F).subtype_injective H',
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N), hQ]
  have hdX : Module.finrank ℚ X = l * Module.finrank ℚ F := by
    rw [← IntermediateField.finrank_bot_mul_relfinrank hFX, TotallyRealFunctoriality.QuadraticStepLifting.rf hFX, ← hr, mul_comm]
    rfl
  refine ⟨X, hXE, ⟨hFX, inferInstance, hdX, ?_, σ, hσ, fun g hg => ?_⟩, hXE, inferInstance, ?_, fun g hg => ?_,
    σ ^ l, ?_, fun g hg => ?_⟩
  · intro g hg
    refine stab_of H hX rfl fun h hh => ?_
    obtain ⟨h', hh', rfl⟩ := hh
    refine ⟨(⟨g, hg⟩ : Gal F)⁻¹ * h' * ⟨g, hg⟩, ?_, rfl⟩
    show QuotientGroup.mk' N _ ∈ Q
    rw [map_mul, map_mul, map_inv]
    obtain ⟨i, hi⟩ := hq h'
    obtain ⟨j, hj⟩ := hq ⟨g, hg⟩
    simp only [QuotientGroup.mk'_apply, hi, hj]
    rw [mul_assoc, (Commute.pow_pow_self q i j).eq, inv_mul_cancel_left]
    rw [← hi]
    exact hh'
  · obtain ⟨i, hi⟩ := hgen g hg
    exact ⟨i, fun x hx => hi x (hXE hx)⟩
  · rw [hdX, hdeg]; ring
  · exact hst g (gal_anti hFX hg)
  · rw [hX]
    refine ⟨⟨σ, hσ⟩ ^ l, ?_, rfl⟩
    show QuotientGroup.mk' N _ ∈ Q
    rw [map_pow]
    exact Subgroup.mem_zpowers _
  · rw [hX] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hg' : QuotientGroup.mk' N g' ∈ Q))
    refine ⟨i, fun x hx => ?_⟩
    rw [QuotientGroup.mk'_apply, ← pow_mul, ← QuotientGroup.mk_pow, QuotientGroup.eq] at hi
    have := mem_gal.1 (show ((σ ^ (l * i))⁻¹ * g'.1 : AbsGaloisRat) ∈ Gal E from hi) x hx
    rw [AlgEquiv.mul_apply] at this
    have h2 := congrArg (σ ^ (l * i)) this
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h2
    rw [← pow_mul]
    exact h2

theorem cyc_one {F E : Fld} [NumberField F] [NumberField E] (hc : CycExt 1 F E) : F = E :=
  IntermediateField.eq_of_le_of_finrank_eq hc.1 (by rw [hc.2.2.1, one_mul])

theorem frob_out {F E : Fld} [NumberField F] [NumberField E] (hle : F ≤ E)
    (hn : ∀ g ∈ Gal F, ∀ h ∈ Gal E, g * h * g⁻¹ ∈ Gal E) {τ : AbsGaloisRat} (hτ : τ ∈ Gal F) (hτE : τ ∉ Gal E)
    {Q : RamanujanSelberg.Pl F → Prop} (hQ : ∀ᶠ v in cofinite, Q v) :
    ∃ (w : RamanujanSelberg.Pl F) (P : Ideal Zb) (f : AbsGaloisRat), Q w ∧ ArtinGalois.Fam.Lies P w ∧ IsFrob F P f ∧ f ∉ Gal E := by
  obtain ⟨B, hB⟩ := ArtinGaloisProofs.b1_b91.ev_off hQ
  obtain ⟨P, hP, hoff, -, φ, hφ, hd⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ F E inferInstance ⟨hle, hn⟩ τ hτ
    (B.filter Nat.Prime) fun q hq => (Finset.mem_filter.1 hq).2
  refine ⟨TotallyRealModularity.pl F P hP, P, φ, hB P hP fun q hq hqp => hoff q (Finset.mem_filter.2 ⟨hq, hqp⟩), ⟨hP, rfl⟩, hφ,
    fun hm => hτE ?_⟩
  have := mul_mem hm (show φ⁻¹ * τ ∈ Gal E from hd)
  rwa [mul_inv_cancel_left] at this

theorem absNorm_eq_of_lies {K : Fld} [NumberField K] {P : Ideal Zb} {w : RamanujanSelberg.Pl K} (h : ArtinGalois.Fam.Lies P w) :
    Ideal.absNorm w.asIdeal = GaloisComparison.qq K P := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← h.2]
  rfl

theorem frob_diff {K : Fld} [NumberField K] {P : Ideal Zb} [P.IsMaximal] {f g : AbsGaloisRat} (hf : IsFrob K P f)
    (hg : IsFrob K P g) : f⁻¹ * g ∈ Ine P ⊓ Gal K := by
  have h := WeilDeligneTheory.frob_dec (k := K) hf (WeilDeligneTheory.mem_weilGroup_of_isFrob hg)
  rw [WeilDeligneTheory.deg_frob hg, zpow_one] at h
  exact h

end ArtinGaloisProofs.DescendedBaseChange
