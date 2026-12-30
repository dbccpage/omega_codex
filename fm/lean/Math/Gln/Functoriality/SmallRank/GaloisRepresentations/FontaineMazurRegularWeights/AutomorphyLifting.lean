import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.CyclotomicData
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)

noncomputable section
namespace DworkFamily.X.PrimeSwitchCompositumData
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.ClearedFamilyPolarisation DworkFamily.FiniteOrderTwist
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

lemma attachment_iff_of_odd {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ}
    {R : Rep n (Ol l)} (od : Odd n) : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) R ↔ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) R := by
  have e : AutomorphyLifting.E.hf n = 2 * PolarisedDeformation.hf n := by
    obtain ⟨m, rfl⟩ := od
    simp only [AutomorphyLifting.E.hf, PolarisedDeformation.hf]
    omega
  rw [e]
  exact AutomorphyLifting.E.HalfExponentBaseChange.att_two_mul_iff π ι _ R

theorem exists_twist_infinityType_eq {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (gl : BaseChangeAndInduction.Glob) (hCh : PolarisedDeformation.K.Ch) (hL : PadicHodge.T.HodgeTateDeRhamProperties l)
    (hT : PadicHodge.T.Trans l) (fK : Fd K) (hn : 0 < n) {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {χ : G → (Ol l)ˣ}
    (cπ : IsUnitaryConjSelfDual π) (ra : π.IsRegularAlgebraic) (rχ : IsRep (Gal K) (c1 χ)) (sχ : Sm (Gal K) χ)
    (dχ : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K, χ (s * g * s⁻¹) * χ g = 1) (a : IsAttachedIntegerExponent π ι (hf n) R) :
    ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ (∀ τ, π₁.inf τ = π.inf τ) ∧ IsAttachedIntegerExponent π₁ ι (hf n) (TensorProductLifting.tw R χ) := by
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
  obtain ⟨w, ww⟩ := ra
  refine ⟨π.tw κ, conjSelfDual_twist_heckeChar cπ cχ, ⟨w, weight_twist_heckeChar fK ww inf0⟩, fun τ => ?_, attached_twist_heckeChar gl (pt K P₀ hP₀).v hn a aχ⟩
  obtain ⟨_, -⟩ := fd_cm K fK
  rw [da.inf_tw, inf0]
  simp only [multisetSumset, Multiset.map_singleton, add_zero]
  exact (Multiset.bind_singleton _ fun a => a).trans (Multiset.map_id' _)

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ} {μ : HodgeTateWeightFamily p}

theorem b1_ex (S : PrimeSwitchDataRegular N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e μ)
    (Rs : ResOut N L ∅ p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η')
    (Bo : BigOut p l (Lp ⊔ L) r (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) η η') (m0 : 0 < m) (ml : ¬ l ∣ m)
    (hc : (c₁ : Qb) = c * (m : Qb) ^ N) (hτ : (τ₁ : Qb) = τ * m) :
    ∃ B, B1 ιp ιl Fp Fl C L c r ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B μ := by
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
variable (b : B1 ιp ιl Fp Fl C L c r ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B μ)
include b

lemma cdE : IsConjDualFiniteOrderChar (Lp ⊔ L) fun g => CharacterTwistImage.teichmullerUnitLift p (η g) := CharacterTwistImage.cd_teichmullerUnitLift b.rs.cdP

lemma rT : IsRep (Gal (Lp ⊔ L)) (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) :=
  AutomorphicRepresentationsGL.rep_tw (b.sw.rep.mono (Gal_anti le_sup_right)) (CharacterTwistImage.isChar_of_isConjDualFiniteOrderChar b.cdE)

lemma polarised_teichmuller_twist_regular : Pol (kp (Lp ⊔ L)) (Lp ⊔ L) (eps p) (gen (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g))) :=
  CharacterTwistImage.pol_tw b.cdE (BrauerDescentCMFields.pol_mono b.sw.fd b.fL le_sup_right b.sw.pol)

lemma aeT : AutomorphyLifting.UnrAe (Lp ⊔ L) (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) := ⟨B, fun P hP o g hg => by
  obtain ⟨u1, u2⟩ := b.off2 P hP o
  rw [CharacterTwistImage.tw_one (u2 g hg)]
  exact u1 g ⟨hg.1, Gal_anti le_sup_right hg.2⟩⟩

lemma pcT (hLw : LocalLiftingRing.Laws PadicHodge.D) (hS : PolarisedDeformation.K.Sim) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hT : PadicHodge.T.Trans p) [NumberField (Lp ⊔ L : Fld)]
    {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    PadicHodge.D.IsPotentiallyCrystalline₂ (Lp ⊔ L) P (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) ∧
      PadicHodge.D.dR n p (Lp ⊔ L) P (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) μ := by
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
    have e0 : (fun j => multisetSumset (μ j) ({0} : Multiset ℤ)) = μ := by
      funext j
      simp only [multisetSumset, Multiset.map_singleton, add_zero]
      exact (Multiset.bind_singleton _ fun a => a).trans (Multiset.map_id' _)
    rwa [e0] at d3

end B1
end DworkFamily.X.PrimeSwitchCompositumData

namespace DworkFamily.X
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.X.PrimeSwitchCompositumData DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false

theorem primeSwitchRegular_of_lifting (liftM : AutomorphyLifting.X.LiftM) (liftB : AutomorphyLifting.LiftB) (gal0 : AutomorphyLifting.GaloisRepresentationExistsOddRank) (cliff : DworkFamily.T.Cliff) (fw : DworkFamily.T.CrystallineLiftWeightsConstant) (S : da.Sp)
    (hD : BaseChangeAndInduction.Desc) (hAt : PolarisedDeformation.K.At) (hCh : PolarisedDeformation.K.Ch) (hLo : PolarisedDeformation.K.Lo) (hSim : PolarisedDeformation.K.Sim) (hLw : LocalLiftingRing.Laws PadicHodge.D)
    (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : SWw := by
  intro n
  obtain ⟨Cp, hM⟩ := liftM n
  refine ⟨Cp, fun N => ?_⟩
  obtain ⟨C₂, h₂⟩ := liftB n
  obtain ⟨C₁, h₁⟩ := fw n (N - 2)
  refine ⟨C₂ + C₁, ?_⟩
  intro u p l _ _ jp jl ιp ιl Jp Jl Fp Fl L _ c r ψp ψl Lp τ η η' D₀ e μ cp sw Rs Bo dg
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
    fun P hP hl => b.box_twisted_family_fibre_regular hLw hP hl hSim fun R R' μ => h₁ l (Lp ⊔ L) P R R' μ (by omega)
  have lf : AutomorphyLifting.IsPolarisedLift (Lp ⊔ L) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) :=
    ⟨b.rVl fL le_rfl, b.polarised_twist_at_l fL le_rfl, b.residual_iso_twisted_fibres_regular, ⟨B, fun P hP o => b.uVl hP o⟩, b.big_residual_twisted_family_fibre_regular⟩
  obtain ⟨π₁, w₁, a₁⟩ := h₂ l (Lp ⊔ L) ιl π₀ _ _ od one fL ⟨by omega, fun P hP hl => b.decl hP hl⟩ w₀ s₀ a₀ lf box
  have lo := hLo n (Lp ⊔ L) π₁ ⊤ n0 fL w₁.1.1
  have ra := lo.2.1 1 one_pos od (lo.1.1 w₁).2
  obtain ⟨⟨R, aR, sR⟩, cmpR⟩ := gal0 p n (Lp ⊔ L) ιp π₁ od fL w₁.1 ra
  have cmp := cmpR R aR sR
  have cpM := b.charpoly_eq_over_cyclotomic_regular aR a₁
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
    ⟨b.rT, b.polarised_teichmuller_twist_regular, b.iV, b.aeT, b.bigr⟩
  obtain ⟨π₂, c₂, ra₂, i₂, a₂⟩ := hM p (Lp ⊔ L) ιp π₁ _ _ μ cp one fL dg w₁.1 ra ((attachment_iff_of_odd od).2 aV) lf2
    fun P hP hp => have h := b.pcT hLw hSim (hL p) (hT p) hP hp; ⟨h.1, h.2, fun j _ => sw.reg j⟩
  have cdχ := CharacterTwistImage.isConjDualFiniteOrderChar_inv b.cdE
  obtain ⟨π, cπ, rπ, iπ, a⟩ := exists_twist_infinityType_eq S.glob hCh (hL p) (hT p) fL n0 c₂ ra₂ (hf.rep_of (CharacterTwistImage.isChar_of_isConjDualFiniteOrderChar cdχ)) cdχ.sm cdχ.cd
    ((attachment_iff_of_odd od).1 a₂)
  rw [CharacterTwistImage.tw_inv] at a
  refine ⟨π, cπ, rπ, fun j => ?_, a⟩
  have ej : ιp.symm.toRingHom.comp (ιp.toRingHom.comp j) = j := RingHom.ext fun x => by simp
  rw [iπ, i₂, ej]

end DworkFamily.X
