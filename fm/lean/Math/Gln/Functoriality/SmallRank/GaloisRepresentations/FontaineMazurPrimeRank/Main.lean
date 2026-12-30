import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicTower
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.BrauerDataLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.MackeyFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.MatchingUnderInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.TwistByHeckeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.FrobeniusOnRadicals
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.LucasSequences
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.QuadraticStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.MonodromyElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigMonodromyStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicSubgroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.DescentStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.FrobeniusData
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.RationalPolarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.HilbertIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.ChoiceOfFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.OddRank
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)

noncomputable section
namespace DworkFamily.F.CyclotomicInductionSwitch
open PolarisedDeformation DworkFamily DworkFamily.ClearedFamilyPolarisation DworkFamily.FiniteOrderTwist
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem exists_weight_zero_twist_finite_order {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (gl : BaseChangeAndInduction.Glob) (hCh : PolarisedDeformation.K.Ch) (hL : PadicHodge.T.HodgeTateDeRhamProperties l)
    (hT : PadicHodge.T.Trans l) (fK : Fd K) (hn : 0 < n) {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {χ : G → (Ol l)ˣ}
    (w0 : W0 π) (rχ : IsRep (Gal K) (c1 χ)) (sχ : Sm (Gal K) χ)
    (dχ : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K, χ (s * g * s⁻¹) * χ g = 1) (a : IsAttachedIntegerExponent π ι (hf n) R) :
    ∃ π₁ : Cusp K (Fin n), W0 π₁ ∧ IsAttachedIntegerExponent π₁ ι (hf n) (TensorProductLifting.tw R χ) := by
  obtain ⟨χ', cχ, aχ, iχ, lχ, -⟩ := hCh l K ι 0 χ 0 fK rχ (fun s hs hs' g hg' => by
    have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (dχ s hs hs' g hg')
    simp only [Units.val_mul, Units.val_one] at this
    simp only [mul_zero, zpow_zero, one_mul]
    rw [mul_comm]
    simpa using this) fun P hP hl => deRham_weight_zero_of_smooth hL hT hP hl rχ sχ
  obtain ⟨κ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke χ'
  have inf0 : ∀ τ, κ.cusp.inf τ = {0} := fun τ => by
    obtain ⟨j, rfl⟩ := emb_of ι τ
    simpa using iχ j
  obtain ⟨P₀, hP₀, -⟩ := ex_over (Fact.out : l.Prime)
  exact ⟨π.tw κ, ⟨conjSelfDual_twist_heckeChar w0.1 cχ, weight_twist_heckeChar fK w0.2 inf0⟩, attached_twist_heckeChar gl (pt K P₀ hP₀).v hn a aχ⟩

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

theorem b1_ex (S : PrimeSwitchHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e)
    (Rs : ResOut N L ∅ p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η')
    (Bo : BigOut p l (Lp ⊔ L) r (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) η η') (m0 : 0 < m) (ml : ¬ l ∣ m)
    (hc : (c₁ : Qb) = c * (m : Qb) ^ N) (hτ : (τ₁ : Qb) = τ * m) :
    ∃ B, B1 ιp ιl Fp Fl C L c r ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B := by
  have mne : (m : Qb) ≠ 0 := by exact_mod_cast m0.ne'
  have N0 : N ≠ 0 := by have := S.par.three; omega
  have hc' : algebraMap Zb Qb c₁ = c * (m : Qb) ^ N := hc
  have hτ' : algebraMap Zb Qb τ₁ = τ * m := hτ
  have z1 : c₁ ≠ 0 := fun e => by
    rw [e, map_zero] at hc'
    exact mul_ne_zero S.c0 (pow_ne_zero _ mne) hc'.symm
  have τne : τ ^ N ≠ c := by
    obtain ⟨P, hP, hl⟩ := ex_over (Fact.out : l.Prime)
    exact sub_ne_zero.1 (Rs.good P hP hl).2.1
  have z2 : τ₁ ^ N - c₁ ≠ 0 := fun e => by
    have h := congrArg (algebraMap Zb Qb) e
    rw [map_sub, map_pow, hτ', hc', map_zero, mul_pow, ← sub_mul] at h
    rcases mul_eq_zero.1 h with h | h
    · exact τne (sub_eq_zero.1 h)
    · exact pow_ne_zero _ mne h
  obtain ⟨B₁, h₁⟩ := good_off N z1 z2
  obtain ⟨B₂, h₂⟩ := S.ψcmp
  obtain ⟨M, fM, hM⟩ := (CharacterTwistImage.cd_teichmullerUnitLift Rs.cdL).sm
  obtain ⟨B₃, h₃⟩ := CharacterTwistImage.ram_B fM
  obtain ⟨M', fM', hM'⟩ := (CharacterTwistImage.cd_teichmullerUnitLift Rs.cdP).sm
  obtain ⟨B₄, h₄⟩ := CharacterTwistImage.ram_B fM'
  obtain ⟨B₅, h₅⟩ := S.unrAe
  refine ⟨B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ {l, p} ∪ N.primeFactors, S, Rs, Bo, m0, ml, hc, hτ, by simp, by simp,
    fun q hq d => Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hq, d, N0⟩), fun P hP o => ?_, fun P hP o => ?_⟩
  · have o1 : Off B₁ P := fun q hq => o q (by simp [hq])
    have o2 : Off B₂ P := fun q hq => o q (by simp [hq])
    have o3 : Off B₃ P := fun q hq => o q (by simp [hq])
    have pP : (p : Zb) ∉ P := o p (by simp) Fact.out
    have lP : (l : Zb) ∉ P := o l (by simp) Fact.out
    obtain ⟨a1, a2⟩ := h₁ P hP o1
    obtain ⟨a3, a4, a5⟩ := h₂ P hP o2 pP lP
    exact ⟨a1, a2, a3, a4, a5, fun g hg => hM g hg.2 (h₃ P hP o3 hg.1)⟩
  · have o4 : Off B₄ P := fun q hq => o q (by simp [hq])
    have o5 : Off B₅ P := fun q hq => o q (by simp [hq])
    exact ⟨h₅ P hP o5, fun g hg => hM' g hg.2 (h₄ P hP o4 hg.1)⟩

namespace B1
variable (b : B1 ιp ιl Fp Fl C L c r ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B)
include b

lemma cdE : IsConjDualFiniteOrderChar (Lp ⊔ L) fun g => CharacterTwistImage.teichmullerUnitLift p (η g) := CharacterTwistImage.cd_teichmullerUnitLift b.rs.cdP

lemma rT : IsRep (Gal (Lp ⊔ L)) (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) :=
  AutomorphicRepresentationsGL.rep_tw (b.sw.rep.mono (Gal_anti le_sup_right)) (CharacterTwistImage.isChar_of_isConjDualFiniteOrderChar b.cdE)

lemma polarised_teichmuller_twist : Pol (kp (Lp ⊔ L)) (Lp ⊔ L) (eps p) (gen (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g))) :=
  CharacterTwistImage.pol_tw b.cdE (BrauerDescentCMFields.pol_mono b.sw.fd b.fL le_sup_right b.sw.pol)

lemma aeT : AutomorphyLifting.UnrAe (Lp ⊔ L) (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) := ⟨B, fun P hP o g hg => by
  obtain ⟨u1, u2⟩ := b.off2 P hP o
  rw [CharacterTwistImage.tw_one (u2 g hg)]
  exact u1 g ⟨hg.1, Gal_anti le_sup_right hg.2⟩⟩

lemma finI_teichmuller_twist : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll (Lp ⊔ L) (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) := fun P hP hp => by
  obtain ⟨N₁, f₁, h₁⟩ := b.sw.finI P hP hp
  obtain ⟨N₀, f₀, h₀⟩ := b.cdE.sm
  haveI := f₁
  haveI := f₀
  refine ⟨N₁ ⊔ N₀, inferInstance, fun g hg => ?_⟩
  rw [CharacterTwistImage.tw_one (h₀ g hg.1.2 (Gal_anti le_sup_right hg.2))]
  exact h₁ g ⟨⟨hg.1.1, Gal_anti le_sup_right hg.1.2⟩, Gal_anti le_sup_left hg.2⟩

lemma pcT (hLw : LocalLiftingRing.Laws PadicHodge.D) (hS : PolarisedDeformation.K.Sim) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hT : PadicHodge.T.Trans p) [NumberField (Lp ⊔ L : Fld)]
    {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    PadicHodge.D.IsPotentiallyCrystalline₂ (Lp ⊔ L) P (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) ∧
      PadicHodge.D.dR n p (Lp ⊔ L) P (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) (eta p n) := by
  have sw := b.sw
  obtain ⟨⟨k', le, fk', cr⟩, dr⟩ := sw.pcr P hP hp
  obtain ⟨N₀, f₀, h₀⟩ := b.cdE.sm
  haveI := f₀
  haveI := fk'
  have fKK : FiniteDimensional ℚ (Lp ⊔ L : Fld) := inferInstance
  set k₂ : Fld := k' ⊔ ((Lp ⊔ L) ⊔ N₀) with hk₂
  have f₂ : FiniteDimensional ℚ k₂ := inferInstance
  have l1 : k' ≤ k₂ := le_sup_left
  have l2 : Lp ⊔ L ≤ k₂ := le_sup_left.trans le_sup_right
  have l3 : N₀ ≤ k₂ := le_sup_right.trans le_sup_right
  have rT := b.rT
  refine ⟨⟨k₂, l2, f₂, ?_⟩, ?_⟩
  · refine (hLw.res n p k' k₂ P r _ ⟨fk', hP, hp⟩ ⟨f₂, hP, hp⟩ (inf_le_inf_left _ (Gal_anti l1))
      ((sw.rep.mono (Gal_anti le)).mono loc_le) ((rT.mono (Gal_anti l2)).mono loc_le) ⟨1, fun h hh => ?_⟩).1 cr
    rw [CharacterTwistImage.gen_tw_one (h₀ h (Gal_anti l2 hh.2) (Gal_anti l3 hh.2))]
    simp
  · have tK : LocalLiftingRing.At p (Lp ⊔ L) P := ⟨fKK, hP, hp⟩
    have i1 : IsRep (loc (Lp ⊔ L) P) r := (sw.rep.mono (Gal_anti le_sup_right)).mono loc_le
    have rc : IsRep (Gal (Lp ⊔ L)) (c1 fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) := hf.rep_of (CharacterTwistImage.isChar_of_isConjDualFiniteOrderChar b.cdE)
    have d1 := (hLw.res n p L (Lp ⊔ L) P r r ⟨inferInstance, hP, hp⟩ tK (inf_le_inf_left _ (Gal_anti le_sup_right))
      (sw.rep.mono loc_le) i1 ⟨1, fun g _ => by simp⟩).2 _ dr
    have d2 := deRham_weight_zero_of_smooth hL hT hP hp rc b.cdE.sm
    have d3 := deRham_twist_weights_sum hS tK i1 (hu.isRep_mono loc_le rc) d1 d2
    have e0 : (fun j => multisetSumset (eta p n j) ({0} : Multiset ℤ)) = eta p n := by
      funext j
      simp only [multisetSumset, Multiset.map_singleton, add_zero]
      exact (Multiset.bind_singleton _ fun a => a).trans (Multiset.map_id' _)
    rwa [e0] at d3

end B1
end DworkFamily.F.CyclotomicInductionSwitch

namespace DworkFamily.F
open PolarisedDeformation DworkFamily DworkFamily.ClearedFamilyPolarisation DworkFamily.F.CyclotomicInductionSwitch
set_option backward.isDefEq.respectTransparency false

theorem automorphy_prime_switch_of_lifting (liftA : AutomorphyLifting.AutomorphyLiftingOddPrimeRank) (liftB : AutomorphyLifting.LiftB) (gal0 : AutomorphyLifting.GaloisRepresentationExistsOddRank) (cliff : DworkFamily.T.Cliff) (fw : DworkFamily.T.CrystallineLiftWeightsConstant) (S : da.Sp)
    (hD : BaseChangeAndInduction.Desc) (hAt : PolarisedDeformation.K.At) (hCh : PolarisedDeformation.K.Ch) (hLo : PolarisedDeformation.K.Lo) (hSim : PolarisedDeformation.K.Sim) (hLw : LocalLiftingRing.Laws PadicHodge.D)
    (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : SWc := by
  intro N n
  obtain ⟨C₂, h₂⟩ := liftB n
  obtain ⟨C₁, h₁⟩ := fw n (N - 2)
  refine ⟨C₂ + C₁, ?_⟩
  intro u p l _ _ jp jl ιp ιl Jp Jl Fp Fl L _ c r ψp ψl Lp τ η η' D₀ e sw Rs Bo
  have lp : l.Prime := Fact.out
  have lC := sw.lC
  have par := sw.par
  have hN := RootOfUnityExponent.one_lt par
  obtain ⟨m, c₁, τ₁, m0, ml, hc, hτ⟩ := scale_ex lp N (by omega) (c := c) (τ := τ)
    (fun P hP hl => (sw.cl P hP hl).2.1) (fun P hP hl => (Rs.good P hP hl).1)
  obtain ⟨B, b⟩ := b1_ex sw Rs Bo m0 ml hc hτ
  have fL := b.fL
  have nf : NumberField (Lp ⊔ L : Fld) := hu.nf fL
  refine ⟨nf, ?_⟩
  have od := par.np.odd_of_ne_two par.n2
  have one := par.np.one_lt
  have n0 := par.np.pos
  obtain ⟨π₀, w₀, a₀, s₀⟩ := b.seed S hD hAt hCh hLo (hL l) (hT l) hLw hSim
  have box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box n (n - 1) (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) :=
    fun P hP hl => b.box_fibre_twist hLw hP hl hSim fun R R' μ => h₁ l (Lp ⊔ L) P R R' μ (by omega)
  have lf : AutomorphyLifting.IsPolarisedLift (Lp ⊔ L) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) :=
    ⟨b.rVl fL le_rfl, b.polarised_twist_at_l fL le_rfl, b.iso_red_fibre_twist_zeroFibre_twist, ⟨B, fun P hP o => b.uVl hP o⟩, b.big_red_fibre_twist⟩
  obtain ⟨π₁, w₁, a₁⟩ := h₂ l (Lp ⊔ L) ιl π₀ _ _ od one fL ⟨by omega, fun P hP hl => b.decl hP hl⟩ w₀ s₀ a₀ lf box
  have lo := hLo n (Lp ⊔ L) π₁ ⊤ n0 fL w₁.1.1
  have ra := lo.2.1 1 one_pos od (lo.1.1 w₁).2
  obtain ⟨⟨R, aR, sR⟩, cmpR⟩ := gal0 p n (Lp ⊔ L) ιp π₁ od fL w₁.1 ra
  have cmp := cmpR R aR sR
  have cpM := b.charpoly_eq_over_cyclotomic_compositum aR a₁
  obtain ⟨σ, hσ, -⟩ := b.sig
  have k0 := b.k0 fL le_rfl
  have idx : (Gal ((Lp ⊔ L) ⊔ cyc N)).relIndex (Gal (Lp ⊔ L)) = n :=
    relIndex_of (fun i => (hσ i).1) (RootOfUnityExponent.cos_M par hN k0 hσ)
  have gal : GalOver (kp (Lp ⊔ L)) ((Lp ⊔ L) ⊔ cyc N) := ⟨inf_le_left.trans le_sup_left, fun g hg h hh =>
    mem_Gal_sup.2 ⟨mh1.conj_mem_gal_of_cm_kp fL.1 hg (Gal_sup_le_left hh), conj_mem_gal_cyclotomic g h (Gal_sup_le_right hh)⟩⟩
  have cm : ∀ s ∈ Gal (kp (Lp ⊔ L)), ∀ g ∈ Gal (Lp ⊔ L), s * g * s⁻¹ * g⁻¹ ∈ Gal ((Lp ⊔ L) ⊔ cyc N) := fun s hs g hg =>
    mem_Gal_sup.2 ⟨(Gal (Lp ⊔ L)).mul_mem (mh1.conj_mem_gal_of_cm_kp fL.1 hs hg) ((Gal (Lp ⊔ L)).inv_mem hg), comm_cyc' hN⟩
  obtain ⟨c', hc'⟩ := hu.conj_ex
  have rVp := b.rVp fL le_rfl
  have cl := cliff p n (n - 1) (Lp ⊔ L) ((Lp ⊔ L) ⊔ cyc N) _ R par.np par.n2 gal le_sup_left idx cm
    ⟨c', hu.conj_mem hc', fL.1.cx c' hc'⟩ rVp aR.1 (TensorProductLifting.irr_gen (mm1.irr_mono inf_le_left b.big_image_twisted_fibre_mod_p.1)) sR
    (b.polarised_twist_at_p fL le_rfl) cmp.1 fun g hg => (cpM g hg).symm
  have aV : IsAttachedIntegerExponent π₁ ιp (hf n) (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) :=
    (hAt p n (Lp ⊔ L) ιp π₁ (hf n) R n0 w₁.1.1 aR).2.2.2.2.1 _ rVp (fun g hg => (cl g hg).symm)
      ⟨B, fun P hP o => b.uVp hP o⟩
  have lf2 : AutomorphyLifting.IsPolarisedLift (Lp ⊔ L) (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) :=
    ⟨b.rT, b.polarised_teichmuller_twist, b.iV, b.aeT, b.bigr⟩
  obtain ⟨π₂, w₂, a₂⟩ := liftA p n (Lp ⊔ L) ιp π₁ _ _ par.np par.n2 sw.pn fL w₁.1 ra aV lf2 b.finI_teichmuller_twist
    fun P hP hp => b.pcT hLw hSim (hL p) (hT p) hP hp
  have cdχ := CharacterTwistImage.isConjDualFiniteOrderChar_inv b.cdE
  obtain ⟨π, w, a⟩ := exists_weight_zero_twist_finite_order S.glob hCh (hL p) (hT p) fL n0 w₂ (hf.rep_of (CharacterTwistImage.isChar_of_isConjDualFiniteOrderChar cdχ)) cdχ.sm cdχ.cd a₂
  rw [CharacterTwistImage.tw_inv] at a
  exact ⟨π, w, a⟩

end DworkFamily.F

end
end
section

open NumberField Filter
open scoped Classical Pointwise

noncomputable section
namespace DworkFamily.F
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers

theorem galoisAutomorphicDescent_holds (dt : DescTC) (wo : T.WtOps) (I : AutomorphicTensorProduct.In) (hA : MtA) (ar : SolubleTowers.ArtinReciprocityForCharacters) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K) (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (lo : K.Lo)
    (gl : BaseChangeAndInduction.Glob) (LG : BaseChangeAndInduction.GammaComparisonOverExtensions) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (ss : DworkFamily.BrauerDescentLocalParameters.SameRefl) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) : GaloisAutomorphicDescent := by
  intro l n _ L Lp _ _ ι r π' odd one fd tr gal ram rep pol irr unr au
  have nd : PrimeRankBrauerDescent.NilpotentAutomorphicDescent := PrimeRankBrauerDescent.nilpotentAutomorphicDescent_holds dt
  have hI : DworkFamily.BrauerGaloisStep.MtI := DworkFamily.BrauerGaloisStep.mtI I
  have tw : DworkFamily.BrauerGaloisStep.FiniteLevelCharacterTwist := DworkFamily.BrauerGaloisStep.tw gl ar
  have h : PrimeRankBrauerDescent.PrimeRankDescentHypotheses l n L Lp ι r π' := ⟨odd, one, fd, tr, gal, ram, rep, pol, irr, unr, au⟩
  obtain ⟨b⟩ := PrimeRankBrauerDescent.nonempty_primeRankBrauerData nd ar ai tw fc h
  exact PrimeRankBrauerDescent.main wo hA hI (PrimeRankBrauerDescent.pair nd px I ar hA hI) tw (DworkFamily.inducedInfinitesimalChar_of_functionalEquation LG gl FE ss G MS) lo fc h b
end DworkFamily.F

end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.F

theorem exists_primes_with_order_divisible (hC : CharactersWithLocalConditions.Chebotarev) : DworkFamily.F.PrimesWithOrderDivisible := by
  intro n p a B hn hn2 hp hpn ho hcan hna
  have a0 : 0 < a := ho.pos
  have nodd : Odd n := hn.odd_of_ne_two hn2
  have n3 : 3 ≤ n := by
    have := hn.two_le
    omega
  obtain ⟨ω, hω⟩ := FrobeniusOrderModulo.prim_ex a0
  rcases eq_or_ne p 2 with rfl | hp2
  · set m := n * a with hmd
    have hm : Odd m := nodd.mul ho
    have m0 : 0 < m := hm.pos
    have dnm : n ∣ m := Dvd.intro _ rfl
    have dam : a ∣ m := Dvd.intro_left _ rfl
    have hm1 : 1 < m := lt_of_lt_of_le hn.one_lt (Nat.le_of_dvd m0 dnm)
    obtain ⟨A, R, hAR, hR, hA⟩ := FrobeniusOnRadicals.split (2 * m) (n - 1) (by omega)
    have R0 : 0 < R := by
      rcases Nat.eq_zero_or_pos R with e | e
      · rw [e] at hAR
        simp at hAR
        omega
      · exact e
    obtain ⟨t, ct, t8, tm, tR⟩ := FrobeniusOnRadicals.pick 7 (by norm_num) hm R0 hR
    have M0 : 0 < 8 * m ^ 2 * R := by positivity
    have hωm : ω ^ m = 1 := by
      obtain ⟨d, hd⟩ := dam
      rw [hd, pow_mul, hω.pow_eq_one, one_pow]
    have dmM : m ∣ 8 * m ^ 2 * R := ((dvd_pow_self m two_ne_zero).mul_left 8).mul_right R
    obtain ⟨e, he, eW, c1, c2⟩ := FrobeniusOnRadicals.e_any hC (B + m + 5) (p := 2) Nat.prime_two M0 hm hm1 dmM ct hωm
    have : Fact e.Prime := ⟨he⟩
    have e8 : e % 8 = 7 := (c1.of_dvd (Dvd.dvd.mul_right (Dvd.intro _ rfl) R)).trans t8
    have em : e ≡ 1 + m [MOD m ^ 2] := (c1.of_dvd (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) R)).trans tm
    have eR : R ∣ e + 1 := by
      have := ((c1.of_dvd (Dvd.intro_left _ rfl)).trans tR).add_right 1
      rw [Nat.sub_add_cancel R0] at this
      exact (Nat.modEq_zero_iff_dvd).1 (this.trans (by simp [Nat.ModEq]))
    have m3 : e ≡ 1 [MOD n] := by
      have := em.of_dvd (dnm.trans (dvd_pow_self m two_ne_zero))
      exact this.trans ((Nat.modEq_zero_iff_dvd.2 dnm).add_left 1)
    refine ⟨e, he, by omega, m3, by omega, ?_⟩
    refine FrobeniusOnRadicals.fin2 hn hpn Nat.prime_two ho hcan hna dnm dam (Or.inl ⟨rfl, e8⟩) hm (by omega) em eR hR hA hAR hω ?_ c2
    intro k ek
    have sq : IsSquare (((2 : ℕ) : ZMod e)) := by
      have := (ZMod.exists_sq_eq_two_iff (p := e) (by omega)).2 (Or.inr e8)
      exact_mod_cast this
    have p0 : ((2 : ℕ) : ZMod e) ≠ 0 := fun h => by
      have d := (ZMod.natCast_eq_zero_iff _ _).1 h
      have := (Nat.prime_dvd_prime_iff_eq he Nat.prime_two).1 d
      omega
    have eu := (ZMod.euler_criterion e p0).1 sq
    have : e / 2 = m * k := by
      have : e - 1 = 2 * (m * k) := by
        rw [ek]
        ring
      omega
    rwa [this] at eu
  · have pod : Odd p := hp.odd_of_ne_two hp2
    set m := n * a * p with hmd
    have hm : Odd m := (nodd.mul ho).mul pod
    have m0 : 0 < m := hm.pos
    have dnm : n ∣ m := Dvd.dvd.mul_right (Dvd.intro _ rfl) p
    have dam : a ∣ m := Dvd.dvd.mul_right (Dvd.intro_left _ rfl) p
    have dpm : p ∣ m := Dvd.intro_left _ rfl
    have hm1 : 1 < m := lt_of_lt_of_le hn.one_lt (Nat.le_of_dvd m0 dnm)
    obtain ⟨A, R, hAR, hR, hA⟩ := FrobeniusOnRadicals.split (2 * m) (n - 1) (by omega)
    have R0 : 0 < R := by
      rcases Nat.eq_zero_or_pos R with e | e
      · rw [e] at hAR
        simp at hAR
        omega
      · exact e
    obtain ⟨t, ct, t8, tm, tR⟩ := FrobeniusOnRadicals.pick 5 (by norm_num) hm R0 hR
    have M0 : 0 < 8 * m ^ 2 * R := by positivity
    have hωm : ω ^ m = 1 := by
      obtain ⟨d, hd⟩ := dam
      rw [hd, pow_mul, hω.pow_eq_one, one_pow]
    have dmM : m ∣ 8 * m ^ 2 * R := ((dvd_pow_self m two_ne_zero).mul_left 8).mul_right R
    have dpm2 : p ∣ m ^ 2 := dpm.trans (dvd_pow_self m two_ne_zero)
    have h4 : 4 * p ∣ 8 * m ^ 2 * R := (mul_dvd_mul (by norm_num) dpm2).mul_right R
    have c4p : Nat.Coprime 4 p := by
      have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 pod)
      simpa using this
    have ht : t ≡ 1 [MOD 4 * p] := by
      refine (Nat.modEq_and_modEq_iff_modEq_mul c4p).1 ⟨?_, ?_⟩
      · exact (t8.of_dvd (by norm_num : 4 ∣ 8)).trans (by decide)
      · exact (tm.of_dvd dpm2).trans ((Nat.modEq_zero_iff_dvd.2 dpm).add_left 1)
    obtain ⟨e, he, eW, c1, c2, c3⟩ := FrobeniusOnRadicals.e_odd hC (B + m + p + 5) hp hp2 M0 hm hm1 dmM h4 ht ct hωm
    have e8 : e % 8 = 5 := (c1.of_dvd (Dvd.dvd.mul_right (Dvd.intro _ rfl) R)).trans t8
    have em : e ≡ 1 + m [MOD m ^ 2] := (c1.of_dvd (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) R)).trans tm
    have eR : R ∣ e + 1 := by
      have := ((c1.of_dvd (Dvd.intro_left _ rfl)).trans tR).add_right 1
      rw [Nat.sub_add_cancel R0] at this
      exact (Nat.modEq_zero_iff_dvd).1 (this.trans (by simp [Nat.ModEq]))
    have m3 : e ≡ 1 [MOD n] := by
      have := em.of_dvd (dnm.trans (dvd_pow_self m two_ne_zero))
      exact this.trans ((Nat.modEq_zero_iff_dvd.2 dnm).add_left 1)
    refine ⟨e, he, by omega, m3, by omega, ?_⟩
    refine FrobeniusOnRadicals.fin2 hn hpn hp ho hcan hna dnm dam (Or.inr ⟨rfl, e8⟩) hm (by omega) em eR hR hA hAR hω ?_ c2
    intro k ek
    exact c3 (m * k) (by rw [ek]; ring)

end DworkFamily.F

end
end
section

namespace DworkFamily.F

open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem fontaine_mazur_adequate_of_family (s : UnitaryTraceFormula.TwistedSpectralExpansion) (fam : DworkFamily.DworkFamilyAndJacobiCharsExist) : DworkFamily.F.FontaineMazurAdequateImage :=
  have h := LocalLanglandsCorrespondence.Top.coh
  have O : TotallyRealFunctoriality.Open := LocalLanglandsCorrespondence.LocalLanglandsMain.op h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := AutomorphicTensorProduct.TensorProductFromCohomology.lifting_hypotheses_bundle_of h
  have dT : DescTC := descTC (AutomorphyLifting.tower_descent s)
  have dC : GaloisAutomorphicDescent := galoisAutomorphicDescent_holds dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : BiquadraticCMDescent := biquadraticCMDescent_of_inputs O.op4.op1.dn (AutomorphyLifting.galoisRepresentationExistsOddRank_holds s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWc := automorphy_prime_switch_of_lifting (AutomorphyLifting.automorphy_lifting_odd_rank s) (AutomorphyLifting.automorphy_lifting_split s) (AutomorphyLifting.galoisRepresentationExistsOddRank_holds s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : AuxiliaryChoiceAdequateImage := step0g DworkFamily.Z.existsSplitPrime_holds DworkFamily.Z.omNeg DworkFamily.Z.cycTwr
    (DworkFamily.Z.psiEx_of DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    (exists_primes_with_order_divisible (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) bigl (DworkFamily.T.inducedRepIrreducibleAdequate_of_adequacy PolarisedDeformation.H.adequate₂)
  fontaine_mazur_adequate_assembly fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_of_big_monodromy_Fq (residualMatchAnyImage_of_hilbert_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT
    dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable s0

theorem fontaine_mazur_adequate_image (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.F.FontaineMazurAdequateImage := fontaine_mazur_adequate_of_family s DworkFamily.G.fam

end DworkFamily.F

end
