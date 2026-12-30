import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.HeckePlaceValue
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.HeckeFrobeniusValues
open ArtinGalois.Fam ArtinGalois.Fam.FrobeniusPowerValuation ArtinGalois.Fam.BlockValuations ArtinGalois.Fam.HeckeFrobeniusValues
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Ine)
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam.GaloisReciprocityTransfer (compositeField)

theorem hecke_frob (hJ : SmallJ) (hVal : SmallVal) : HeckeFrob := by
  intro _ hIns _ B D A _ _ _ _ _ _ η τ0 hAri hSh
  obtain ⟨σ, P0, hP0, hs0, hV⟩ := hVal hJ hIns B D A η τ0 hAri hSh
  refine ⟨σ, fun Q hQ hpQ φ hφ => ?_⟩
  obtain ⟨_, _, hconj, hGv, -, hsq, hsmallp, -, hdist⟩ := ArtinGalois.Fam.GaloisReciprocityTransfer.compositumCMStructure_holds B D A
  have : IsTotallyComplex (compositeField A) := ArtinGaloisProofs.InertiaFiniteIndex.isTotallyComplex_sup A
  let cc : compositeField A ≃+* compositeField A := (IsCMField.complexConj (compositeField A)).toRingEquiv
  have hcc : ∀ x : compositeField A, ((cc x : compositeField A) : Qb) = A.c0 (x : Qb) := hconj
  have hcont := chi_cont A η hAri
  obtain ⟨F, hFc, hF1, hF2⟩ := WeilDeligneTheory.F.hecke_lift hcont
  have hpv : (B.p : Zb) ∈ A.Pv := (hsmallp A.Pv A.hPv.1 rfl).2
  have hpc : (B.p : Zb) ∈ A.c0 • A.Pv := nat_mem_smul A.c0 B.p hpv
  have hfin : {w : RamanujanSelberg.Pl (compositeField A) | (B.p : 𝓞 (compositeField A)) ∈ w.asIdeal}.Finite := by
    have hI : Ideal.span {(B.p : 𝓞 (compositeField A))} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast B.fp.out.ne_zero
    exact (Ideal.finite_factors hI).subset fun w hw => by
      show w.asIdeal ∣ _
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hw
  set T := hfin.toFinset with hT
  have memT : ∀ w : RamanujanSelberg.Pl (compositeField A), w ∈ T ↔ (B.p : 𝓞 (compositeField A)) ∈ w.asIdeal := fun w => Set.Finite.mem_toFinset _
  have pmem : ∀ (P : Ideal Zb) (w : RamanujanSelberg.Pl (compositeField A)), P.under (𝓞 (compositeField A)) = w.asIdeal → (B.p : Zb) ∈ P →
      w ∈ T := by
    intro P w hw hp
    rw [memT, ← hw]
    show algebraMap (𝓞 (compositeField A)) Zb B.p ∈ P
    rw [map_natCast]; exact hp
  have hFT : ∀ w, w ∉ T → ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 (compositeField A)) = w.asIdeal →
      ∀ g : Gal (compositeField A), (g : AbsGaloisRat) ∈ Ine P → F (WeilDeligneTheory.toAb g) = 1 := by
    intro w hw P hP hPw g hg
    exact (hF1 g).trans (chi_unr A η P hP (fun h => hw (pmem P w hPw (p_mem_of_samePl h B.p hpv)))
      (fun h => hw (pmem P w hPw (p_mem_of_samePl h B.p hpc))) g hg)
  let l : RamanujanSelberg.Pl (compositeField A) := AutomorphyLifting.SplitPrimesAndLiftingRestatement.plP (compositeField A) Q hQ
  have hlT : l ∉ T := by
    rw [memT]; intro h; apply hpQ
    have : algebraMap (𝓞 (compositeField A)) Zb B.p ∈ Q := h
    rwa [map_natCast] at this
  obtain ⟨α, hα⟩ := ArtinGaloisProofs.UnramifiedZpCharacter.exists_gen l
  have hα0 : (α : compositeField A) ≠ 0 := by
    intro h
    have : α = 0 := by exact_mod_cast h
    rw [this, Ideal.span_singleton_zero] at hα
    exact pow_ne_zero _ l.ne_bot hα.symm
  set u : (compositeField A)ˣ := Units.mk0 (α : compositeField A) hα0
  have hφ' : CharactersWithLocalConditions.IsFrob (compositeField A) Q φ := hφ
  have key := frob_prod F hFc T hFT Q hQ l rfl hlT φ hφ' u (classNumber (compositeField A)) α rfl hα
  have hpl : ∀ w ∈ T, ∃ ζ : Ql B.p, IsOfFinOrder ζ ∧
      ((ArtinGaloisProofs.UnramifiedZpCharacter.nu F (WeilDeligneTheory.F.atI w (WeilDeligneTheory.evI w (WeilDeligneTheory.principalIdele₄ (compositeField A) u))) : (Ql B.p)ˣ) : Ql B.p) =
      ζ * (if w.asIdeal = P0.under (𝓞 (compositeField A)) then σ ((α : compositeField A) : Qb) else 1) *
        (if w.asIdeal = (A.c0 • P0).under (𝓞 (compositeField A)) then (σ (A.c0 ((α : compositeField A) : Qb)))⁻¹ else 1) := by
    intro w hw
    have hwl : w ≠ l := fun e => hlT (e ▸ hw)
    exact place_val A η F hcont hF1 hF2 cc hcc hGv hsq hdist σ P0 hs0 hV w α _ rfl (val_ne' hα hwl)
  choose! ζ hζ hζe using hpl
  have key' := congrArg (fun z : (Ql B.p)ˣ => (z : Ql B.p)) key
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_prod, Units.val_one] at key'
  rw [Finset.prod_congr rfl hζe, Finset.prod_mul_distrib, Finset.prod_mul_distrib] at key'
  let w0 : RamanujanSelberg.Pl (compositeField A) := AutomorphyLifting.SplitPrimesAndLiftingRestatement.plP (compositeField A) P0 hP0
  have hP0' : (A.c0 • P0).IsMaximal := ArtinGaloisProofs.F8k_fwd.max_smul' hP0 A.c0
  let w1 : RamanujanSelberg.Pl (compositeField A) := AutomorphyLifting.SplitPrimesAndLiftingRestatement.plP (compositeField A) (A.c0 • P0) hP0'
  have hw0 : w0 ∈ T := pmem P0 w0 rfl (hsmallp P0 hP0 hs0).2
  have hw1 : w1 ∈ T := pmem _ w1 rfl (nat_mem_smul A.c0 B.p (hsmallp P0 hP0 hs0).2)
  have i0 : (∏ x ∈ T, if x.asIdeal = P0.under (𝓞 (compositeField A)) then σ ((α : compositeField A) : Qb) else 1) =
      σ ((α : compositeField A) : Qb) := by
    rw [Finset.prod_eq_single_of_mem w0 hw0]
    · exact if_pos rfl
    · intro w _ hne
      exact if_neg (fun e => hne (HeightOneSpectrum.ext e))
  have i1 : (∏ x ∈ T, if x.asIdeal = (A.c0 • P0).under (𝓞 (compositeField A)) then (σ (A.c0 ((α : compositeField A) : Qb)))⁻¹ else 1) =
      (σ (A.c0 ((α : compositeField A) : Qb)))⁻¹ := by
    rw [Finset.prod_eq_single_of_mem w1 hw1]
    · exact if_pos rfl
    · intro w _ hne
      exact if_neg (fun e => hne (HeightOneSpectrum.ext e))
  rw [i0, i1] at key'
  have hZ : IsOfFinOrder (∏ w ∈ T, ζ w) :=
    Finset.prod_induction _ IsOfFinOrder (fun a b ha hb => ha.mul hb)
      ((isOfFinOrder_iff_pow_eq_one).2 ⟨1, one_pos, one_pow 1⟩) fun w hw => hζ w hw
  refine ⟨classNumber (compositeField A), α, (∏ w ∈ T, ζ w)⁻¹, -1, Fintype.card_pos, fun h => hα0 (by simp [h]), hα,
    fin_inv hZ, Or.inr rfl, ?_⟩
  have e1 := eq_inv_of_mul_eq_one_left key'
  have e2 : ((F (WeilDeligneTheory.toAb (⟨φ, hφ'.1⟩ : Gal (compositeField A))) : (Ql B.p)ˣ) : Ql B.p) = (η (A.xi φ) : Ql B.p) := by
    exact congrArg (fun z : (Ql B.p)ˣ => (z : Ql B.p)) (hF1 _)
  refine ((congrArg (fun z : Ql B.p => z ^ classNumber (compositeField A)) e2).symm.trans e1).trans ?_
  simp only [zpow_neg, zpow_one, neg_neg, mul_inv, inv_inv]
end ArtinGaloisProofs.HeckeFrobeniusValues
