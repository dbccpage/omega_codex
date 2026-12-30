import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.PrimeRankMember
import Gln.Functoriality.Statements.AutomorphicForms.SatakeFamilies.MackeyFormula
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.RankOneMemberStabiliser
set_option linter.unusedSectionVars false

section three
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem cond_iff (g : Gal(L/F)) (w w' : Pl L) :
    (∀ x : 𝓞 L, x ∈ w.asIdeal ↔ g • x ∈ w'.asIdeal) ↔ w' = InducedFamilyMackeyFormula.act g w := by
  rw [← InducedFamilyMackeyFormula.act_eq_iff]
  constructor
  · intro h
    ext y
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, h (g⁻¹ • y), smul_inv_smul]
  · intro h x
    rw [h, Ideal.smul_mem_pointwise_smul_iff]

theorem fixed_iff (huniq : ∀ (f : Form L) v a a', Sat v f.φ a → Sat v f.φ a' → a = a') (Pi : Form L) (d : Fam L)
    (hP : Par Pi d) (g : Gal(L/F)) : NonSolubleDescent.FixedBy g Pi ↔ IsGaloisConjugate g d d := by
  rw [InducedFamilyMackeyFormula.conj_iff]
  have hP' : ∀ᶠ w in cofinite, Sat (InducedFamilyMackeyFormula.act g w) Pi.φ (d (InducedFamilyMackeyFormula.act g w)) := (InducedFamilyMackeyFormula.act_tendsto g).eventually hP
  unfold NonSolubleDescent.FixedBy
  constructor
  · intro h
    filter_upwards [h, hP, hP'] with w hw h1 h2
    obtain ⟨b, hb1, hb2⟩ := hw (InducedFamilyMackeyFormula.act g w) ((cond_iff g w _).2 rfl)
    rw [huniq _ _ _ _ h2 hb2, huniq _ _ _ _ h1 hb1]
  · intro h
    filter_upwards [h, hP, hP'] with w hw h1 h2
    intro w' hw'
    rw [cond_iff] at hw'
    subst hw'
    exact ⟨d w, h1, hw ▸ h2⟩

def stab (L0 : SatakeFamilyIdentities₂ L) (L2 : GaloisConjugateSatakeIdentities F L) (d : Fam L) : Subgroup Gal(L/F) where
  carrier := {g | IsGaloisConjugate g d d}
  one_mem' := (L2.one d d).2 (L0.refl d)
  mul_mem' := fun {g h} hg hh => L2.mul g h d d d hg hh
  inv_mem' := fun {g} hg => L2.inv g d d hg

theorem mem_stab (L0 : SatakeFamilyIdentities₂ L) (L2 : GaloisConjugateSatakeIdentities F L) (d : Fam L) (g : Gal(L/F)) : g ∈ stab L0 L2 d ↔ IsGaloisConjugate g d d := Iff.rfl
end three

end TransferCuspidality.RankOneMemberStabiliser

namespace TransferCuspidality

theorem primeRank_baseChange_not_cuspidal_induced : TransferCuspidality.CuspidalityInputs → TransferCuspidality.AdjunctionInExtensions → TransferCuspidality.AdmissibleTransfers → TransferCuspidality.SubfieldAdmissible → NonSolubleDescent.NonSolubleDescentTheorem → TransferCuspidality.PrimeRankNonCuspidalBaseChange := by
  intro kit adj trf suba ds F L _ _ _ _ _ hG hL f a hf hp hnc
  have hAF := suba F L hL
  have hAL := suba L L hL
  obtain ⟨h1, h6⟩ := trf.2 F L ⟨hAF, hAL⟩
  obtain ⟨d, hd, hd1, r, hr, hir⟩ := RankOneMemberStabiliser.member (kit.pr L) (kit.dec L) (kit.l0 L) (kit.l1 F L) (kit.l2 F L)
    (kit.pr F) (kit.dec F) (adj F L) h1 h6 hG a ⟨f, hf⟩ f.n ((kit.dec F).rankP f a hf) hp hnc
  obtain ⟨Pi, hPi⟩ := hd
  have hn1 : Pi.n = 1 := (kit.dec L).rankU _ _ _ ((kit.dec L).rankP Pi d hPi) hd1
  let H : Subgroup Gal(L/F) := RankOneMemberStabiliser.stab (kit.l0 L) (kit.l2 F L) d
  let K : IntermediateField F L := IntermediateField.fixedField H
  have hfix : ∀ g : Gal(L/F), NonSolubleDescent.FixedBy g Pi ↔ g ∈ H := fun g =>
    (RankOneMemberStabiliser.fixed_iff (kit.ops L).2.1 Pi d hPi g).trans (RankOneMemberStabiliser.mem_stab _ _ d g).symm
  obtain ⟨hDes, -, -⟩ := ds K L hL
  obtain ⟨-, -, hFib⟩ := ds F L hL
  have hres : ∀ g : L ≃ₐ[K] L, g.restrictScalars F ∈ H := by
    intro g
    rw [← IntermediateField.fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact g.commutes ⟨x, hx⟩
  have hfixK : ∀ g : L ≃ₐ[K] L, NonSolubleDescent.FixedBy g Pi := fun g => (hfix _).2 (hres g)
  obtain ⟨χ, π₀, hχc, -, hinv, hn, hbc⟩ := hDes Pi hfixK (Or.inr (by rw [hn1]; exact Nat.coprime_one_left _))
  have hstab : ∀ g : L ≃ₐ[F] L, NonSolubleDescent.FixedBy g Pi → ∀ x : K, g (algebraMap K L x) = algebraMap K L x :=
    fun g hg x => (IntermediateField.mem_fixedField_iff H _).1 x.2 g ((hfix g).1 hg)
  have hsum : NonSolubleDescent.Summand Pi f := by
    obtain ⟨S, hSu, hS⟩ := hr
    refine ⟨S, hSu, ?_⟩
    filter_upwards [hS, hPi, (kit.l1 F L).up _ hf, hir] with w h1 h2 h3 h4
    exact ⟨a (w.under (𝓞 F)), d w, r w, h3, h2, h1, h4⟩
  obtain ⟨e, θ, hO, hIL⟩ := (hFib K Pi π₀ χ hχc hinv hbc hstab).2 f hsum
  exact ⟨K, π₀, e, θ, χ, by rw [hn, hn1], hO, hIL⟩

end TransferCuspidality
