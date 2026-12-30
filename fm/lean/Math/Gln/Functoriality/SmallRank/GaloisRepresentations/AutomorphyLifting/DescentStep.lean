import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.SupercuspidalBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Conjugates
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.DescentStepTower
open PolarisedDeformation
set_option linter.unusedSectionVars false
variable {n : ℕ}

theorem regularAlgebraic_of_baseChange₃ (hUp : PolarisedDeformation.K.Up) {K K' : Fld} [NumberField K] [NumberField K'] (fa : Fd K) (tw : FieldTower₃ K K')
    {π' : Cusp K' (Fin n)} {a : Cusp K (Fin n)} (ua : a.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf a π') (ra : π'.IsRegularAlgebraic) :
    a.IsRegularAlgebraic := by
  have U := hUp n K K' a π' fa tw ua u' bc
  obtain ⟨wt', hw'⟩ := ra
  refine ⟨fun τ => wt' (rsC K' (Classical.choose (AutomorphicRepresentationsGL.exists_ext K τ))), fun τ => ⟨(hw' _).1, ?_⟩⟩
  have hφ := Classical.choose_spec (AutomorphicRepresentationsGL.exists_ext K τ)
  exact (congrArg a.inf hφ.symm).trans ((U.2.2.1 _).symm.trans (hw' _).2)

theorem wt_of (hUp : PolarisedDeformation.K.Up) {K K' : Fld} [NumberField K] [NumberField K'] (fa : Fd K) (tw : FieldTower₃ K K')
    {π' : Cusp K' (Fin n)} {a : Cusp K (Fin n)} (ua : a.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf a π') :
    π'.Wt 0 → a.Wt 0 := fun w0 => by
  have U := hUp n K K' a π' fa tw ua u' bc
  exact (PolarisedDeformation.kb.weight_zero_iff_arith_progression_one a).2 ((U.2.2.2.2.2.1 1).2 ((PolarisedDeformation.kb.weight_zero_iff_arith_progression_one π').1 w0))

theorem j0 (I : PolarisedDeformation.IsobaricInputs) {l d e : ℕ} [Fact l.Prime] {K K' : Fld} [NumberField K] [NumberField K'] {ι : Ql l ≃+* ℂ}
    {π' : Cusp K' (Fin n)} {R : Rep n (Ol l)} {s : G} {σ : K' ≃+* K'} {η : AutomorphicRepresentationsGL.Hecke K} {a : Cusp K (Fin n)}
    (st : Step d K K') (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) (hodd : Odd n) (conjSelfDual₂ : IsUnitaryConjSelfDual π') (ra : π'.IsRegularAlgebraic)
    (r : IsRep (Gal K) R) (hp : IsPolarisedOnTraces₂ (2 * e) (kp K) K (eps l) (gen R)) (hat : IsAttachedIntegerExponent π' ι e R) (u : a.Unitary)
    (bc : IsWeakBaseChangeOf a π') : ∃ k : ℤ, IsUnitaryConjSelfDual (a.tw (η.pow k)) := by
  obtain ⟨hle, hn, w⟩ := bc
  obtain ⟨⟨⟨i1, c1⟩, ⟨i2, c2⟩⟩, -⟩ := PolarisedDeformation.step_cyc st
  have hd : d.Prime := st.2.2.1
  obtain ⟨u', cm', ec⟩ := conjSelfDual₂
  by_cases h2 : d = 2
  · subst h2
    exact PolarisedDeformation.kj.two_case I.glob I.wops I.desc I.inf C c1 c2 hn hodd r hp hat u u' ec w ra
  · exact PolarisedDeformation.kj.odd_case I.wops I.desc I.p1 C hd h2 c1 c2 hn u u' ec w

theorem step (I : PolarisedDeformation.IsobaricInputs) (hG : AutomorphyLifting.GaloisRepresentationExistsOddRank) (hUp : PolarisedDeformation.K.Up) {l d e : ℕ} [Fact l.Prime] {K K' : Fld} [NumberField K]
    [NumberField K'] {ι : Ql l ≃+* ℂ} {π' : Cusp K' (Fin n)} {R : Rep n (Ol l)} (st : Step d K K') (hodd : Odd n)
    (h1n : 1 < n) (csd' : IsUnitaryConjSelfDual π') (ra' : π'.IsRegularAlgebraic) (r : IsRep (Gal K) R)
    (pol : IsPolarisedOnTraces₂ (2 * e) (kp K) K (eps l) (gen R)) (irr : Irr (Gal K') (gen R)) (h' : IsAttachedIntegerExponent π' ι e R) :
    ∃ π : Cusp K (Fin n), IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ IsAttachedIntegerExponent π ι e R ∧ (π'.Wt 0 → π.Wt 0) := by
  obtain ⟨⟨⟨i1, c1⟩, ⟨i2, c2⟩⟩, s, σ, η, C⟩ := PolarisedDeformation.step_cyc st
  have hd : d.Prime := st.2.2.1
  have hn : 0 < n := lt_trans zero_lt_one h1n
  have u' : π'.Unitary := csd'.1
  have tw : FieldTower₃ K K' := Relation.ReflTransGen.single ⟨d, st⟩
  have hfix := ka.conj_eq_self_of_attached_extends I.smo I.glob C hn u' r h'
  obtain ⟨a, ua, bca⟩ := ka.descent I.glob I.ai I.desc c1 c2 C hd hn u' hfix
  obtain ⟨k, csdk⟩ := j0 I st C hodd csd' ra' r pol h' ua bca
  obtain ⟨bc1, u1⟩ := ka.baseChange_twist_pow_and_unitary I.p1 C hd ua u' bca k
  have ra1 := regularAlgebraic_of_baseChange₃ hUp st.1 tw u1 u' bc1 ra'
  obtain ⟨⟨r₀, a0, -⟩, -⟩ := hG l n K ι _ hodd st.1 csdk ra1
  set R₁ := TensorProductLifting.tw R (ka.epsA l ((e : ℤ) - hf n))
  have r1 : IsRep (Gal K) R₁ := ka.isRep_tw r _
  have h1 : IsAttachedIntegerExponent π' ι (hf n) R₁ := by
    have := ka.isAttachedIntegerExponent_twist_cyclotomic h' ((e : ℤ) - hf n) (ka.coe_cyclotomicPower_eq_zpow _)
    rwa [sub_sub_cancel] at this
  have a0' : IsAttachedIntegerExponent π' ι (hf n) r₀ := (ka.baseChange_iff_isAttachedIntegerExponent hn a0 π' C.le).1 bc1
  have irr1 : Irr (Gal K') (gen R₁) := ka.irr_tw _ irr
  have iso := ((ka.uniq hn h1 r₀ a0').2.1 irr1)
  obtain ⟨X, c, hB, hc, hc1⟩ := ka.schur_tw (Gal_anti C.le) (ka.cyclicExtension_conj_mem_gal C) r1.1.gen a0.1.1.gen hn irr1 iso
  obtain ⟨χ, hχ, aη⟩ := C.eta
  obtain ⟨j, hj⟩ := ka.char_pow C hd hχ ι hc hc1
  have att2 := ka.isAttachedIntegerExponent_twist_pow_neg I.glob C hχ aη hn a0 r1 X hB j hj
  have att3 : IsAttachedIntegerExponent ((a.tw (η.pow k)).tw (η.pow (-(j : ℤ)))) ι e R := by
    have := ka.isAttachedIntegerExponent_twist_cyclotomic att2 (-((e : ℤ) - hf n)) (ka.coe_cyclotomicPower_eq_zpow _)
    rw [sub_neg_eq_add, add_sub_cancel] at this
    exact IsAttachedIntegerExponent.iso this r ⟨1, fun g _ => by rw [ka.gen_tw_tw R _ g]; simp⟩
  obtain ⟨bc2, u2⟩ := ka.baseChange_twist_pow_and_unitary I.p1 C hd u1 u' bc1 (-(j : ℤ))
  have csd2 := ka.isUnitaryConjSelfDual_of_attached_polarised I.smo I.glob st.1.1 hn u2 r pol att3
  exact ⟨_, csd2, regularAlgebraic_of_baseChange₃ hUp st.1 tw u2 u' bc2 ra', att3, wt_of hUp st.1 tw u2 u' bc2⟩

end AutomorphyLifting.DescentStepTower
