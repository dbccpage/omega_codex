import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.SumOfTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.TypesUnderTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Induction
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistingAndInduction
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TwoTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ArchimedeanParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalDescent
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {c n e : ℕ} {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField Mt] [NumberField L₂] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ}

lemma sum_single {α I : Type*} (s : Finset I) (f : I → α) : ∑ j ∈ s, ({f j} : Multiset α) = s.val.map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.insert_val_of_notMem hi, Multiset.map_cons, ih]; rfl

lemma c1_hom {H : Subgroup G} {θ : G → (Ol l)ˣ} (hr : IsRep H (c1 θ)) : IsHom H θ :=
  fun a ha b hb => Units.ext (by
    have := congrArg (fun x : GL (Fin 1) (Ol l) => x.val 0 0) (hr.1 a ha b hb)
    simpa [TensorProductLifting.dg, Matrix.diagonal_mul_diagonal] using this)

theorem inertial_character_kj (hUp : K.Up) {ι : Ql l ≃+* ℂ} {e' : ℕ} {w D} {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} (har : HarrisFields c L M Mt L₂ σ)
    (fil : Fil L M Mt L₂ σ ι e' w D θ W χ) {κ : Hecke Mt} (uκ : κ.cusp.Unitary) (b : IsWeakBaseChangeOf χ κ.cusp) (S : da.Sp) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : ∀ g ∈ Gal L₂, (l : Zb) ∉ g • P) (j : Fin c) {x : G} (hx : x ∈ Ine P ⊓ Gal Mt) :
    chQ (pt Mt P hP) (lch (kj κ σ j) (pt Mt P hP).v) x = ι ((θ ((σ j)⁻¹ * x * σ j) : Ol l) : Ql l) := by
  have hθ := c1_hom fil.att.1
  let t : G → ℂˣ := fun g => Units.map (ι.toRingHom.comp (algebraMap (Ol l) (Ql l))).toMonoidHom (θ g)
  have ht : IsHom (Gal Mt) t := fun a ha b hb => by
    simp only [t]
    rw [hθ a (gal_le har ha) b (gal_le har hb), map_mul]
  have U := hUp 1 M Mt χ κ.cusp har.fdM (hi.tower_of_harrisField₂ har) fil.conjSelfDual₂.1 uκ b
  have H : ∀ g ∈ Gal L₂, IsUnlinkedPrincipalSeries κ.cusp (g • P) {fun g => ((t g : ℂˣ) : ℂ)} := fun g hg =>
    (U.2.2.2.2.2.2 _).2.2.2.1 _ (fil.auxiliary_property _ (WeilDeligneTheory.smul_max hP g) (hl g hg))
  have := da.cq_lch_hcj_inertia S (hu.le_of_fieldTower₂ (hu.tower_of_odd_steps har.twr)) (harrisField_normal_over_quadratic har) ht (Or.inr H) hP (har.mem j).1 hx
  exact this.trans rfl

theorem unramified_twist_tower {K K' : Fld} [NumberField K] [NumberField K'] {m : ℕ} (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (t : FieldTower₃ K K') (h : K ≤ K') {π π' : Cusp K (Fin m)}
    (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary) {P : Ideal Zb} (H : IsUnramifiedTwistAt π π' P) (hP : P.IsMaximal) {C C' : Isob K'}
    (uC : AutomorphicTensorProduct.Unit C) (uC' : AutomorphicTensorProduct.Unit C') (b : WBC h {cf π hm} C) (b' : WBC h {cf π' hm} C') :
    ∃ z : ℂ, (∀ a, ‖(nu (ptV K' (pt K' P hP).v) z a : ℂ)‖ = 1) ∧
      isobaricSupport C (pt K' P hP).v = (isobaricSupport C' (pt K' P hP).v).map (tw (nu _ z)) := by
  obtain ⟨_, z, e⟩ := H
  obtain ⟨F, f⟩ := kb2.exists_localBaseChange_tower S B2 t h (pt K' P hP).v _ (ka.under_place_point h P hP)
  have ek : localComponentClass π (pt K P hP).v = tw (nu _ z) (localComponentClass π' (pt K P hP).v) := (kb.classAtPrime_eq_localComponentClass π P hP).symm.trans
    (e.trans (by rw [kb.classAtPrime_eq_localComponentClass, kb.nu_eq]; rfl))
  have nz := kb3.nu_unit S hm u u' ek
  have cν : Continuous (nu (ptV K (pt K P hP).v) z) := BaseChangeAndInduction.nu_cont z
  have d' : 0 < dm (localComponentClass π' (pt K P hP).v) := by rw [(S.glob K m π' _ hm).2.2.2.1]; exact hm
  have hw := ka.under_place_point h P hP
  refine ⟨z, fun a => ?_, ?_⟩
  · rw [← BaseChangeAndInduction.characterCompNorm_nu hw z]; exact nz _
  · have s1 := f.sup _ _ (kb3.unitary_singleton_of_unitary hm u) uC b
    have s2 := f.sup _ _ (kb3.unitary_singleton_of_unitary hm u') uC' b'
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅] at s1 s2
    rw [s1, s2, ek, BaseChangeAndInduction.supp_tw cν d', Multiset.bind_map,
      Multiset.bind_congr (g := fun c => (F c).map (tw (cN h (pt K' P hP).v (nu _ z))))
        fun c m => f.tw c (LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp d' c m) _ cν, ← Multiset.map_bind, BaseChangeAndInduction.characterCompNorm_nu hw z]

theorem k2 (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (fdL : Fd L) (t : FieldTower₃ L Mt) (h : L ≤ Mt) {K₁ : Fld} [NumberField K₁] (h₁ : L ≤ K₁)
    (t₁ : FieldTower₃ L K₁) {P : Ideal Zb} (i₁ : Ine P ⊓ Gal L ≤ Gal K₁) {A : Isob L} {Am : Isob Mt} {A₁ : Isob K₁} (uAm : AutomorphicTensorProduct.Unit Am)
    (u₁ : AutomorphicTensorProduct.Unit A₁) (bm : WBC h A Am) (b₁ : WBC h₁ A A₁) {X} (ps : IsUnlinkedPrincipalSeriesIsobaric A₁ P X) :
    ∃ (K₂ : Fld) (_ : NumberField K₂) (h₂ : Mt ≤ K₂) (A₂ : Isob K₂), FieldTower₃ Mt K₂ ∧ Ine P ⊓ Gal Mt ≤ Gal K₂ ∧ AutomorphicTensorProduct.Unit A₂ ∧
      WBC h₂ Am A₂ ∧ IsUnlinkedPrincipalSeriesIsobaric A₂ P X := by
  have fK₁ := (ke.fieldTower_isUnramifiedCMField_and_le t₁ fdL).1
  have t₂ : FieldTower₃ K₁ (K₁ ⊔ Mt) := ke.fieldTower_sup_of_towers fdL t t₁
  have t₃ : FieldTower₃ Mt (K₁ ⊔ Mt) := by rw [sup_comm]; exact ke.fieldTower_sup_of_towers fdL t₁ t
  have := da.nf (ke.fieldTower_isUnramifiedCMField_and_le t₂ fK₁).1
  obtain ⟨A₂, u₂, b₂⟩ := da.exists_weakBaseChange_of_fieldTower S t₂ le_sup_left A₁ u₁
  obtain ⟨B₂, uB₂, bB₂⟩ := da.exists_weakBaseChange_of_fieldTower S t₃ le_sup_right Am uAm
  obtain rfl := da.weakBaseChange_unique₃ S u₂ uB₂ (da.weakBaseChange_trans S b₁ b₂) (da.weakBaseChange_trans S bm bB₂)
  exact ⟨_, inferInstance, le_sup_right, A₂, t₃, fun g hg => mem_Gal_sup.2 ⟨i₁ ⟨hg.1, Gal_anti h hg.2⟩, hg.2⟩, u₂, bB₂,
    kb2.psi_up S B2 t₂ le_sup_left u₁ u₂ b₂ ps⟩
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {c n e : ℕ} {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField Mt] [NumberField L₂] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ θ' : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w w' : Fin c → ℤ} {D X : Set (Ideal Zb)}
  {W W' : Rep c (Ol l)} {χ χ' : Cusp M (Fin 1)} {B B' : Cusp L (Fin (n * c))} {A' : Cusp L (Fin n)} {ρ ρ' : Rep n (Ol l)}

lemma th_p (har : HarrisFields c L M Mt L₂ σ) (hθ : IsHom (Gal M) θ) {P : Ideal Zb} (hw : Wild L M Mt L₂ σ θ P) {p : ℕ}
    (hp : ∀ h ∈ Ine P ⊓ Gal Mt, θ h ^ p = 1) (j : Fin c) {g : G} (hg : g ∈ Ine P ⊓ Gal Mt) :
    (ι ((θ ((σ j)⁻¹ * g * σ j) : Ol l) : Ql l)) ^ p = 1 := by
  obtain ⟨γ, hγ, -, e⟩ := exists_decomposition_rep_conj_char_eq har hθ hw j
  have hg' := Subgroup.mem_inf.1 hg
  have hγ' := Subgroup.mem_inf.1 hγ
  have m : γ⁻¹ * g * γ ∈ Ine P ⊓ Gal Mt := Subgroup.mem_inf.2 ⟨by
    simpa using LocalLiftingRing.B.conj_mem_inertia₅ (P := P) (inv_mem hγ'.1) hg'.1, by
    simpa using har.nor _ (harrisFields_mem_gal_maximalReal har (inv_mem hγ'.2)) _ hg'.2⟩
  have t : ((θ (γ⁻¹ * g * γ) : Ol l) : Ql l) ^ p = 1 := by
    have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (hp _ m)
    simpa using this
  rw [e g hg'.2, ← map_pow, t, map_one]

theorem sup_at' (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hUp : K.Up) (hLo : K.Lo)
    (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hn : 0 < n) (hnc : 0 < n * c) (h : L ≤ Mt)
    (tLM : FieldTower₃ L Mt) {C C' Am : Isob Mt} (uC : AutomorphicTensorProduct.Unit C) (uC' : AutomorphicTensorProduct.Unit C') (uAm : AutomorphicTensorProduct.Unit Am)
    (bC : WBC h {cf B hnc} C) (bC' : WBC h {cf B' hnc} C') (bAm : WBC h {cf A' hn} Am) {κ' : Hecke Mt} (uκ' : BaseChangeAndInduction.UH κ')
    (aκ' : IsAttachedIntegerExponent κ'.cusp ι e' (c1 θ')) (bκ' : IsWeakBaseChangeOf χ' κ'.cusp) {P : Ideal Zb} (hPD : P ∈ D) (hPX : P ∉ X) (hP : P.IsMaximal) :
    ∃ (a₁ : Cl (ptV Mt (pt Mt P hP).v)) (z : ℂ), isobaricSupport Am (pt Mt P hP).v = {a₁} ∧ Cu a₁ ∧ dm a₁ = n ∧
      (∀ a, ‖(nu (ptV Mt (pt Mt P hP).v) z a : ℂ)‖ = 1) ∧
      isobaricSupport C (pt Mt P hP).v = Finset.univ.val.map (fun j => tw (nu _ z) (tw (lch (kj κ' σ j) (pt Mt P hP).v) a₁)) ∧
      Function.Injective (fun j => tw (nu (ptV Mt (pt Mt P hP).v) z) (tw (lch (kj κ' σ j) (pt Mt P hP).v) a₁)) := by
  have har := x.har
  have fil := x.fil
  have fil' := x.fil'
  have fdL := har.fdL
  have hθ := c1_hom fil.att.1
  obtain ⟨e₀, ϑ, -, hty, htm, hord⟩ := x.ty P hPD
  have hsc := (hLo n L A' P hn fdL x.uA').2.2.2.2.2.2.2.2.1 e₀ ϑ hty
  obtain ⟨tmL, cop, ordL, K₁, _, h₁, hn₁, A₁, t₁, i₁, u₁, b₁, ps⟩ := hty
  have cu : Cu (localComponentClass A' (pt L P hP).v) := hsc.2
  have sA : isobaricSupport {cf A' hn} (pt L P hP).v = {localComponentClass A' (pt L P hP).v} := by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅]; exact cu.supp
  have dc := (S.glob L n A' (pt L P hP).v hn).2.2.2.1
  obtain ⟨a₁, sa, cua, dA⟩ := exists_support_singleton_tower S B2 tLM h fdL hP htm ordL hn ordL hord (kb3.unitary_singleton_of_unitary hn x.uA') sA cu dc
    ⟨K₁, inferInstance, h₁, A₁, t₁, i₁, u₁, b₁, ps⟩ uAm bAm
  have fA := hasFrobenius_of_weakBaseChange h (AutomorphicRepresentationsGL.isRep_genericFibre x.attA'.1) (hasFrobenius_of_isAttachedIntegerExponent hn x.attA') bAm
  have fC := hasFrobenius_of_weakBaseChange h (AutomorphicRepresentationsGL.isRep_genericFibre x.attachedTensor.1) (hasFrobenius_of_isAttachedIntegerExponent hnc x.attachedTensor) bC'
  rw [← x.ee] at fC
  have dcmp := dec (e := e) (e' := e') S (harrisField_normal_over_quadratic har) (fun j => (har.mem j).1) (hi.harrisFields_existsUnique_coset har) (hi.harrisFields_isInduced_intermediate har fil'.ind)
    (hu.le_of_fieldTower₂ (hu.tower_of_odd_steps har.twr)) (hu.isRep_mono (Gal_anti h) x.attA'.1) (hu.isRep_mono (Gal_anti h) fil'.rep) uκ' aκ' uAm uC'
    fA fC
  obtain ⟨z, nz, ez⟩ := unramified_twist_tower S B2 tLM h hnc x.w0.1.1 x.uB' (x.ut P hPD hPX) hP uC uC' bC bC'
  have e1 : isobaricSupport C' (pt Mt P hP).v = Finset.univ.val.map fun j => tw (lch (kj κ' σ j) (pt Mt P hP).v) a₁ := by
    rw [dcmp, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_finset_sum]
    simp only [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_isobaricTwist, sa, Multiset.map_singleton]
    exact sum_single _ _
  refine ⟨a₁, z, sa, cua, dA, nz, by rw [ez, e1, Multiset.map_map]; rfl, ?_⟩
  · intro i j E
    set μi := lch (kj κ' σ i) (pt Mt P hP).v with hμi
    set μj := lch (kj κ' σ j) (pt Mt P hP).v with hμj
    have E1 : tw μi a₁ = tw μj a₁ := by
      have := congrArg (tw (nu (ptV Mt (pt Mt P hP).v) z)⁻¹) E
      simpa only [BaseChangeAndInduction.tw_inv] using this
    have stb : tw (μj⁻¹ * μi) a₁ = a₁ := by rw [← BaseChangeAndInduction.tw_tw, E1, BaseChangeAndInduction.tw_inv]
    have cμ : Continuous (μj⁻¹ * μi) := by
      have c1 := BaseChangeAndInduction.continuous_heckeChar_localChar (kj κ' σ i) (pt Mt P hP).v
      have c2 := BaseChangeAndInduction.continuous_heckeChar_localChar (kj κ' σ j) (pt Mt P hP).v
      exact (show Continuous fun x => (μj x)⁻¹ * μi x from c2.inv.mul c1)
    obtain ⟨K₂, _, h₂, A₂, t₂, i₂, u₂, b₂, ps₂⟩ := k2 S B2 fdL tLM h h₁ t₁ i₁ uAm u₁ bAm b₁ ps
    obtain ⟨r, -, key⟩ := inertial_character_of_stabilising_twist S B2 hP uAm sa cua cμ stb h₂ t₂ i₂ u₂ b₂ ps₂ hn
    have hw := fil.wild P hPD
    obtain ⟨p, hp, hpP, -, hθp, -⟩ := hw.2.2
    refine wild_inj har hθ hw fun g hg => ?_
    have hg' := Subgroup.mem_inf.1 hg
    have hl : ∀ g ∈ Gal L₂, (l : Zb) ∉ g • P := fun g hg =>
      x.dv.ne _ (x.dv.inv P hPD g (harrisFields_mem_gal_maximalReal har (Gal_anti (hi.le2 har) hg)))
    have uc := κ'.unitary_iff.2 uκ'
    have a1 := inertial_character_kj hUp har fil' uc bκ' S hP hl i hg
    have a2 := inertial_character_kj hUp har fil' uc bκ' S hP hl j hg
    have ee : ∀ j, θ' ((σ j)⁻¹ * g * σ j) = θ ((σ j)⁻¹ * g * σ j) := fun j => by
      have s := Gal_anti (hi.le2 har) (har.mem j).1
      exact (x.eqθ P hPD _ (inv_mem s) _ (Subgroup.mem_inf.2 ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.2 (by simpa [mul_assoc] using hg'.1),
        by simpa using har.nor _ (harrisFields_mem_gal_maximalReal har (inv_mem s)) _ hg'.2⟩)).symm
    rw [ee] at a1 a2
    have m := da.localCharacterOnGalois_mul hP μj (μj⁻¹ * μi) g
    have e0 : μj * (μj⁻¹ * μi) = μi := MonoidHom.ext fun a => by simp
    rw [e0] at m
    have m' : chQ (pt Mt P hP) μi g = chQ (pt Mt P hP) μj g * chQ (pt Mt P hP) (μj⁻¹ * μi) g := m
    have k := key g hg
    have d1 : ((ϑ g : ℂˣ) : ℂ) * ι ((θ ((σ i)⁻¹ * g * σ i) : Ol l) : Ql l) =
        ((ϑ g ^ GaloisComparison.qq L P ^ r : ℂˣ) : ℂ) * ι ((θ ((σ j)⁻¹ * g * σ j) : Ol l) : Ql l) := by
      rw [← a1, ← a2, m', ← k]; ring
    have tor : ∀ y : ℕ, ((ϑ g ^ y : ℂˣ) : ℂ) ^ e₀ = 1 := fun y => by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, htm.2.2.1 g hg, one_pow, Units.val_one]
    have hcop : e₀.Coprime p := Nat.Coprime.coprime_dvd_right (hi.prime_dvd_qq₂ hP hp hpP) cop
    have := hi.dist_core hcop hp.pos (by simpa using tor 1) (tor _) (th_p har hθ hw hθp i hg) (th_p har hθ hw hθp j hg) d1
    exact Units.ext (Subtype.ext (ι.injective this))

theorem sup_at (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hUp : K.Up) (hLo : K.Lo)
    (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hn : 0 < n) (hnc : 0 < n * c) (h : L ≤ Mt)
    (tLM : FieldTower₃ L Mt) {C C' Am : Isob Mt} (uC : AutomorphicTensorProduct.Unit C) (uC' : AutomorphicTensorProduct.Unit C') (uAm : AutomorphicTensorProduct.Unit Am)
    (bC : WBC h {cf B hnc} C) (bC' : WBC h {cf B' hnc} C') (bAm : WBC h {cf A' hn} Am) {κ' : Hecke Mt} (uκ' : BaseChangeAndInduction.UH κ')
    (aκ' : IsAttachedIntegerExponent κ'.cusp ι e' (c1 θ')) (bκ' : IsWeakBaseChangeOf χ' κ'.cusp) {P : Ideal Zb} (hPD : P ∈ D) (hPX : P ∉ X) (hP : P.IsMaximal) :
    ∃ f : Fin c → Cl (ptV Mt (pt Mt P hP).v), isobaricSupport C (pt Mt P hP).v = Finset.univ.val.map f ∧ Function.Injective f ∧
      ∀ j, Cu (f j) ∧ dm (f j) = n := by
  obtain ⟨a₁, z, -, cua, dA, -, e, inj⟩ := sup_at' S B2 hUp hLo x hn hnc h tLM uC uC' uAm bC bC' bAm uκ' aκ' bκ' hPD hPX hP
  refine ⟨_, e, inj, fun j => ⟨(cua.tw (BaseChangeAndInduction.continuous_heckeChar_localChar _ _)).tw (BaseChangeAndInduction.nu_cont z), ?_⟩⟩
  rw [BaseChangeAndInduction.rank_class_twist (BaseChangeAndInduction.nu_cont z), BaseChangeAndInduction.rank_class_twist (BaseChangeAndInduction.continuous_heckeChar_localChar _ _), dA]
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {c n e : ℕ} {K : Fld} [NumberField K]

lemma nodup_of_bind {α β : Type*} {S : α → Multiset β} (h0 : ∀ a, S a ≠ 0) :
    ∀ {C : Multiset α}, (C.bind S).Nodup → C.Nodup := by
  intro C
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro h
    rw [Multiset.cons_bind, Multiset.nodup_add] at h
    refine Multiset.nodup_cons.2 ⟨fun m => ?_, ih h.2.1⟩
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (h0 a)
    exact Multiset.disjoint_left.1 h.2.2 hb (Multiset.mem_bind.2 ⟨a, m, hb⟩)

lemma isobaricInner_self_eq_card_of_nodup {C : Isob K} (h : C.Nodup) : ipI C C = Multiset.card C := by
  have : C.map (fun a => C.count a) = C.map fun _ => 1 :=
    Multiset.map_congr rfl fun a ha => Multiset.count_eq_one_of_mem h ha
  rw [ipI, this]; simp

lemma rk_all {C : Isob K} {m : ℕ} (hn : 0 < n) (h : ∀ π ∈ C, n ≤ π.rk) (hc : m ≤ Multiset.card C) (hr : AutomorphicTensorProduct.rank C = n * m) :
    Multiset.card C = m ∧ ∀ π ∈ C, π.rk = n := by
  have key : (C.map AutomorphicTensorProduct.CF.rk).sum = n * Multiset.card C + (C.map fun π => π.rk - n).sum := by
    clear hc hr
    induction C using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have := ih fun π m => h π (Multiset.mem_cons_of_mem m)
      have ha := h a (Multiset.mem_cons_self _ _)
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, this, mul_add]
      omega
  have e1 : (C.map AutomorphicTensorProduct.CF.rk).sum = n * m := hr
  have le : n * m ≤ n * Multiset.card C := Nat.mul_le_mul_left _ hc
  have z : (C.map fun π => π.rk - n).sum = 0 := by omega
  have ce : n * Multiset.card C = n * m := by omega
  refine ⟨Nat.eq_of_mul_eq_mul_left hn ce, fun π m' => ?_⟩
  have := Multiset.sum_eq_zero_iff.1 z _ (Multiset.mem_map_of_mem _ m')
  have := h π m'
  omega

theorem count {C : Isob K} {v : AutomorphicTensorProduct.Pl K} {m : ℕ} (hn : 0 < n) {f : Fin m → Cl (ptV K v)} (sC : isobaricSupport C v = Finset.univ.val.map f)
    (inj : Function.Injective f) (hf : ∀ j, Cu (f j) ∧ dm (f j) = n) (hm : m ≤ ipI C C) (hr : AutomorphicTensorProduct.rank C = n * m) :
    C.Nodup ∧ Multiset.card C = m ∧ (∀ π ∈ C, π.rk = n) ∧ ∀ π ∈ C, ∃ j, supp (localComponentClass π.f v) = {f j} := by
  have ne : ∀ π : AutomorphicTensorProduct.CF K, supp (localComponentClass π.f v) ≠ 0 := fun π e0 => by
    have := BaseChangeAndInduction.rk_supp (BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent_pos π v)
    rw [e0] at this
    exact (BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent_pos π v).ne this
  have nd : (C.bind fun π => supp (localComponentClass π.f v)).Nodup := by
    have : (C.bind fun π => supp (localComponentClass π.f v)) = Finset.univ.val.map f := sC
    rw [this]
    exact Multiset.Nodup.map inj Finset.univ.nodup
  have nC : C.Nodup := nodup_of_bind ne nd
  have mem : ∀ π ∈ C, ∀ a ∈ supp (localComponentClass π.f v), ∃ j, a = f j := fun π m' a ha => by
    have : a ∈ isobaricSupport C v := Multiset.mem_bind.2 ⟨π, m', ha⟩
    rw [sC] at this
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 this
    exact ⟨j, rfl⟩
  have rk1 : ∀ π ∈ C, π.rk = n * Multiset.card (supp (localComponentClass π.f v)) := fun π m' => by
    have h1 := BaseChangeAndInduction.rk_supp (BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent_pos π v)
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent] at h1
    have dmn : ∀ a ∈ supp (localComponentClass π.f v), dm a = n := fun a ha => by
      obtain ⟨j, rfl⟩ := mem π m' a ha
      exact (hf j).2
    have e2 : BaseChangeAndInduction.rk (supp (localComponentClass π.f v)) = n * Multiset.card (supp (localComponentClass π.f v)) := by
      rw [BaseChangeAndInduction.rk, Multiset.map_congr rfl dmn, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_comm]
    exact h1.symm.trans e2
  have ge : ∀ π ∈ C, n ≤ π.rk := fun π m' => by
    rw [rk1 π m']
    exact Nat.le_mul_of_pos_right _ (Multiset.card_pos.2 (ne π))
  obtain ⟨cc, ra⟩ := rk_all hn ge (by rw [← isobaricInner_self_eq_card_of_nodup nC]; exact hm) hr
  refine ⟨nC, cc, ra, fun π m' => ?_⟩
  have c1 : Multiset.card (supp (localComponentClass π.f v)) = 1 := by
    have t := (ra π m').symm.trans (rk1 π m')
    exact Nat.eq_of_mul_eq_mul_left hn (by rw [mul_one]; exact t.symm)
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 c1
  obtain ⟨j, rfl⟩ := mem π m' a (by rw [ha]; simp)
  exact ⟨j, ha⟩

variable {c n e : ℕ} {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField Mt] [NumberField L₂] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ θ' : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w w' : Fin c → ℤ} {D X : Set (Ideal Zb)}
  {W W' : Rep c (Ol l)} {χ χ' : Cusp M (Fin 1)} {B B' : Cusp L (Fin (n * c))} {A' : Cusp L (Fin n)} {ρ ρ' : Rep n (Ol l)}

theorem le_isobaricInner_self_baseChange (S : da.Sp) (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hnc : 0 < n * c) (h : L ≤ Mt)
    (C : Isob Mt) (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) : c ≤ ipI C C := by
  have har := x.har
  have le2 := hi.le2 har
  have t12 := hi.tower_of_harrisField har
  have t2 : FieldTower₃ L₂ Mt := hu.tower_of_odd_steps har.twr
  have uB := kb3.unitary_singleton_of_unitary hnc x.w0.1.1
  obtain ⟨C₂, u₂, b₂⟩ := da.exists_weakBaseChange_of_fieldTower S t12 le2 _ uB
  obtain ⟨C₃, u₃, b₃⟩ := da.exists_weakBaseChange_of_fieldTower S t2 (hu.le_of_fieldTower₂ t2) C₂ u₂
  obtain rfl := da.weakBaseChange_unique₃ S uC u₃ bC (da.weakBaseChange_trans S b₂ b₃)
  have rT := AutomorphicRepresentationsGL.isRep_genericFibre (hu.isRep_mono (Gal_anti le2) x.att.1)
  have f₂ := hasFrobenius_of_weakBaseChange le2 (AutomorphicRepresentationsGL.isRep_genericFibre x.att.1) (hasFrobenius_of_isAttachedIntegerExponent hnc x.att) b₂
  have h0 : ∀ g ∈ Gal L₂, g ∉ Gal Mt → (gen (tn ρ W) g).val.trace = 0 := fun g hg hn => by
    have : (gen W g).val.trace = 0 := by
      have t : ∑ i, (W g).val i i = 0 := tr_W har x.fil.ind hg hn
      show ∑ i, (algebraMap (Ol l) (Ql l)) ((W g).val i i) = 0
      rw [← map_sum, t, map_zero]
    rw [kf.generic_tensorRep, ka.tensorRep_val₃, ka.trace_kr₂, this, mul_zero]
  have e1 := isobaricInner_tower_eq_relIndex_mul S t2 (hu.le_of_fieldTower₂ t2) rT h0 u₂ uC f₂ b₃
  rw [e1, rel_c har]
  have c0 : C₂ ≠ 0 := fun z => by
    have := ((S.wops L L₂ le2 {cf B hnc} {cf B hnc} C₂ C₂).2 b₂).2.1
    have r0 : AutomorphicTensorProduct.rank (0 : Isob L₂) = 0 := by simp [AutomorphicTensorProduct.rank]
    have r1 : AutomorphicTensorProduct.rank ({cf B hnc} : Isob L) = n * c := by simp [AutomorphicTensorProduct.rank]
    rw [z, r0, r1] at this
    omega
  have : 1 ≤ ipI C₂ C₂ := by
    have t := Multiset.card_nsmul_le_sum (s := C₂.map fun a => C₂.count a) (a := 1) (fun y hy => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
      exact Multiset.one_le_count_iff_mem.2 ha)
    have p := Multiset.card_pos.2 c0
    simp only [Multiset.card_map, smul_eq_mul, mul_one] at t
    exact p.trans_le t
  exact Nat.le_mul_of_pos_right _ this
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
variable {K K' a a' : Fld} [NumberField K] [NumberField K'] [NumberField a] [NumberField a']

def cjF (τ : K ≃+* K) (π : AutomorphicTensorProduct.CF K) : AutomorphicTensorProduct.CF K := cf (π.f.cj τ) π.2
lemma cuspFormConj_conj (σ τ : K ≃+* K) (π : AutomorphicTensorProduct.CF K) : cjF σ (cjF τ π) = cjF (τ * σ) π :=
  congrArg (cf · π.2) (BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_conj π.f σ τ)
lemma cuspFormConj_one (π : AutomorphicTensorProduct.CF K) : cjF 1 π = π := congrArg (cf · π.2) (BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_one π.f)
lemma exists_eq_conj_of_mem_isobaricConj {τ : K ≃+* K} {A : Isob K} {π : AutomorphicTensorProduct.CF K} (h : π ∈ cjI τ A) : ∃ π₁ ∈ A, π = cjF τ π₁ := by
  obtain ⟨π₁, m, rfl⟩ := Multiset.mem_map.1 h
  exact ⟨π₁, m, rfl⟩

theorem conjugate_of_mem_baseChange_tower (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (t : FieldTower₃ K K') (h : K ≤ K') (N : da.Nor K K') {π₀ : AutomorphicTensorProduct.CF K} {A' : Isob K'}
    (u₀ : AutomorphicTensorProduct.Unit {π₀}) (uA' : AutomorphicTensorProduct.Unit A') (b : WBC h {π₀} A') {π π' : AutomorphicTensorProduct.CF K'} (m : π ∈ A') (m' : π' ∈ A') :
    ∃ g ∈ Gal K, π' = cjF (da.rs K' g) π := by
  refine da.fieldTower_induction_bottom (Q := fun a _ h => da.Nor a K' → ∀ {π₀ : AutomorphicTensorProduct.CF a} {A' : Isob K'}, AutomorphicTensorProduct.Unit {π₀} → AutomorphicTensorProduct.Unit A' → WBC h {π₀} A' →
      ∀ {π π' : AutomorphicTensorProduct.CF K'}, π ∈ A' → π' ∈ A' → ∃ g ∈ Gal a, π' = cjF (da.rs K' g) π)
    (fun _ π₀ A' u₀ uA' b π π' m m' => ?_) (fun a a' _ _ _ _ d s σ η C h st u u' t ih N π₀ A' u₀ uA' b π π' m m' => ?_)
    t h N u₀ uA' b m m'
  · obtain rfl := da.weakBaseChange_unique₃ S uA' u₀ b (da.weakBaseChange_refl _ _)
    obtain rfl := Multiset.mem_singleton.1 m
    obtain rfl := Multiset.mem_singleton.1 m'
    exact ⟨1, one_mem _, by rw [da.restrictAut_eq_one (one_mem _), cuspFormConj_one]⟩
  have hd := st.2.2.1
  have F := hD a a' d s σ η C hd u u'
  obtain ⟨A₁, uA₁, b₁, -⟩ := S.bc a a' d s σ η C hd u u' {π₀} u₀
  obtain ⟨f1, f2⟩ := F.1 π₀ A₁ u₀ uA₁ b₁
  have N' := N.mono C.le
  by_cases st' : AutomorphicTensorProduct.twI η {π₀} = {π₀}
  · obtain ⟨β, ub, eA, -, -⟩ := f2 st'
    obtain ⟨T, uT, bT⟩ := da.exists_weakBaseChange_of_fieldTower S t h {β} ub
    have bs : WBC h (orb σ d {β}) (∑ j ∈ Finset.range d, cjI (da.rs K' (s ^ j)) T) :=
      da.weakBaseChange_sum S _ fun j _ => da.weakBaseChange_isobaricConj_pow C S N bT j
    have uS : AutomorphicTensorProduct.Unit (∑ j ∈ Finset.range d, cjI (da.rs K' (s ^ j)) T) := da.unit_sum _ fun j _ => da.unitary_isobaricConj _ uT
    rw [← eA] at bs
    obtain rfl := da.weakBaseChange_unique₃ S uA' uS b (da.weakBaseChange_trans S b₁ bs)
    obtain ⟨i, -, mi⟩ := Multiset.mem_sum.1 m
    obtain ⟨j, -, mj⟩ := Multiset.mem_sum.1 m'
    obtain ⟨π₁, m₁, rfl⟩ := exists_eq_conj_of_mem_isobaricConj mi
    obtain ⟨π₂, m₂, rfl⟩ := exists_eq_conj_of_mem_isobaricConj mj
    obtain ⟨g, hg, rfl⟩ := ih N' ub uT bT m₁ m₂
    have hs := C.mem
    have hg' := Gal_anti C.le hg
    refine ⟨(s ^ i)⁻¹ * g * s ^ j, mul_mem (mul_mem (inv_mem (pow_mem hs i)) hg') (pow_mem hs j), ?_⟩
    rw [cuspFormConj_conj, cuspFormConj_conj, ← da.restrictAut_mul₂ N hg' (pow_mem hs j), ← da.restrictAut_mul₂ N (pow_mem hs i)
      (mul_mem (mul_mem (inv_mem (pow_mem hs i)) hg') (pow_mem hs j))]
    congr 2
    group
  · obtain ⟨β, rfl⟩ := Multiset.card_eq_one.1 (f1 st')
    obtain ⟨g, hg, e⟩ := ih N' uA₁ uA' (by
      obtain ⟨T, uT, bT⟩ := da.exists_weakBaseChange_of_fieldTower S t h {β} uA₁
      obtain rfl := da.weakBaseChange_unique₃ S uA' uT b (da.weakBaseChange_trans S b₁ bT)
      exact bT) m m'
    exact ⟨g, Gal_anti C.le hg, e⟩

variable {c n e : ℕ} {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField Mt] [NumberField L₂] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ θ' : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w w' : Fin c → ℤ} {D X : Set (Ideal Zb)}
  {W W' : Rep c (Ol l)} {χ χ' : Cusp M (Fin 1)} {B B' : Cusp L (Fin (n * c))} {A' : Cusp L (Fin n)} {ρ ρ' : Rep n (Ol l)}

theorem exists_cuspidal_weakBaseChange_of_odd (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (har : HarrisFields c L M Mt L₂ σ) (hnc : 0 < n * c) (ho : Odd (n * c)) (uB : B.Unitary) :
    ∃ π₂ : AutomorphicTensorProduct.CF L₂, AutomorphicTensorProduct.Unit {π₂} ∧ WBC (hi.le2 har) {cf B hnc} {π₂} := by
  rcases har.two with ⟨e₁, -⟩ | ⟨st, -⟩
  · subst e₁
    exact ⟨cf B hnc, kb3.unitary_singleton_of_unitary hnc uB, da.weakBaseChange_refl _ _⟩
  · obtain ⟨⟨⟨_, u⟩, _, u'⟩, s, σ', η, C⟩ := step_cyc st
    have hd := Nat.prime_two
    have F := hD L L₂ 2 s σ' η C hd u u'
    have u₀ := kb3.unitary_singleton_of_unitary hnc uB
    obtain ⟨A₁, uA₁, b₁, -⟩ := S.bc L L₂ 2 s σ' η C hd u u' _ u₀
    obtain ⟨f1, f2⟩ := F.1 (cf B hnc) A₁ u₀ uA₁ b₁
    have hr := ((S.wops L L₂ C.le _ 0 _ 0).2 b₁).2.1
    by_cases st' : AutomorphicTensorProduct.twI η {cf B hnc} = {cf B hnc}
    · obtain ⟨β, -, eA, -, -⟩ := f2 st'
      exfalso
      rw [eA] at hr
      have : AutomorphicTensorProduct.rank (orb σ' 2 {β}) = 2 * β.rk := by
        simp [orb, Finset.sum_range_succ, cjI, AutomorphicTensorProduct.rank, cf, two_mul]
      have r1 : AutomorphicTensorProduct.rank ({cf B hnc} : Isob L) = n * c := by simp [AutomorphicTensorProduct.rank]
      rw [this, r1] at hr
      exact (Nat.not_even_iff_odd.2 ho) ⟨β.rk, by omega⟩
    · obtain ⟨β, rfl⟩ := Multiset.card_eq_one.1 (f1 st')
      exact ⟨β, uA₁, b₁⟩

lemma eq_form_of_cuspForm_mk_eq {π : AutomorphicTensorProduct.CF K} {x : Cusp K (Fin π.rk)} (h : cf x π.2 = π) : x = π.f := by
  obtain ⟨⟨m, f⟩, hm⟩ := π
  exact eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 h)).2

lemma comm_cc [IsCMField Mt] (har : HarrisFields c L M Mt L₂ σ) {g : G} (hg : g ∈ Gal L₂) :
    (IsCMField.complexConj Mt).toRingEquiv * da.rs Mt g = da.rs Mt g * (IsCMField.complexConj Mt).toRingEquiv := by
  have Nk : da.Nor (kp L) Mt := har.nor
  have lk : kp L ≤ Mt := inf_le_left.trans (hi.le2 har |>.trans (hu.le_of_fieldTower₂ (hu.tower_of_odd_steps har.twr)))
  have m2 : ∀ {y}, y ∈ Gal L₂ → y ∈ Gal (kp L) := fun h => harrisFields_mem_gal_maximalReal har (Gal_anti (hi.le2 har) h)
  obtain ⟨j, hj, -⟩ := hi.harrisFields_existsUnique_coset har g hg
  have e1 : da.rs Mt g = da.rs Mt (σ j) := da.restrictAut_eq_of_mul_inv_mem Nk lk (m2 (har.mem j).1) (Nk.comm (m2 (inv_mem (har.mem j).1)) hj)
  obtain ⟨c₀, hc₀⟩ := ke.conj_ex
  have mc : c₀ ∈ Gal (kp L) := hu.conj_mem hc₀
  have e2 : da.rs Mt c₀ = (IsCMField.complexConj Mt).toRingEquiv := RingEquiv.ext fun x => Subtype.ext
    ((da.coe_rs_apply Nk mc x).trans (AutomorphicRepresentationsGL.La.cc_eq hc₀ x).symm)
  have sq : c₀ * c₀ = 1 := AutomorphicRepresentationsGL.La.complexConjugation_sq hc₀
  have ms := m2 (har.mem j).1
  have e3 := da.restrictAut_eq_one (har.real j c₀ hc₀)
  rw [da.restrictAut_mul₂ Nk (mul_mem (mul_mem (inv_mem ms) mc) ms) mc, da.restrictAut_mul₂ Nk (mul_mem (inv_mem ms) mc) ms,
    da.restrictAut_mul₂ Nk (inv_mem ms) mc, e2] at e3
  have e4 : da.rs Mt (σ j)⁻¹ = (da.rs Mt (σ j))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← da.restrictAut_mul₂ Nk (inv_mem ms) ms, inv_mul_cancel]; exact da.restrictAut_eq_one (one_mem _)
  have e5 : (IsCMField.complexConj Mt).toRingEquiv * (IsCMField.complexConj Mt).toRingEquiv = (1 : Mt ≃+* Mt) := by
    rw [← e2, ← da.restrictAut_mul₂ Nk mc mc, sq]; exact da.restrictAut_eq_one (one_mem _)
  rw [e4] at e3
  rw [e1]
  set γ := (IsCMField.complexConj Mt).toRingEquiv
  set τ := da.rs Mt (σ j)
  have e6 : τ⁻¹ * γ * τ = γ := by
    calc τ⁻¹ * γ * τ = τ⁻¹ * γ * τ * γ * γ := by rw [mul_assoc _ γ γ, e5, mul_one]
      _ = γ := by rw [e3, one_mul]
  calc γ * τ = τ * (τ⁻¹ * γ * τ) := by group
    _ = τ * γ := by rw [e6]
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
variable {c n e : ℕ} {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField Mt] [NumberField L₂] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ θ' : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w w' : Fin c → ℤ} {D X : Set (Ideal Zb)}
  {W W' : Rep c (Ol l)} {χ χ' : Cusp M (Fin 1)} {B B' : Cusp L (Fin (n * c))} {A' : Cusp L (Fin n)} {ρ ρ' : Rep n (Ol l)}

def dF {K : Fld} [NumberField K] (π : AutomorphicTensorProduct.CF K) : AutomorphicTensorProduct.CF K := cf π.f.dual π.2
lemma cuspFormDual_dual {K : Fld} [NumberField K] (π : AutomorphicTensorProduct.CF K) : dF (dF π) = π := congrArg (cf · π.2) (Cusp.dual_dual π.f)
lemma cuspFormDual_conj {K : Fld} [NumberField K] (τ : K ≃+* K) (π : AutomorphicTensorProduct.CF K) : dF (cjF τ π) = cjF τ (dF π) :=
  congrArg (cf · π.2) (kj.cusp_dual_conj π.f τ).symm

lemma fix_inv {α : Type*} {s : Finset α} (ho : Odd s.card) (T : α → α) (mem : ∀ a ∈ s, T a ∈ s) (inv : ∀ a ∈ s, T (T a) = a) :
    ∃ a ∈ s, T a = a := by
  by_contra H
  push Not at H
  have := Finset.sum_involution (s := s) (f := fun _ => (1 : ZMod 2)) (fun a _ => T a) (fun _ _ => by decide)
    (fun a ha _ => H a ha) (fun a ha => mem a ha) (fun a ha => inv a ha)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact (Nat.not_even_iff_odd.2 ho) ((ZMod.natCast_eq_zero_iff_even).1 this)

theorem complexConj_eq_dual_of_mem_baseChange (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (har : HarrisFields c L M Mt L₂ σ) (hnc : 0 < n * c) (ho : Odd (n * c)) (cB : IsUnitaryConjSelfDual B) (h : L ≤ Mt)
    {C : Isob Mt} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) (nC : C.Nodup) (hc : Multiset.card C = c) [IsCMField Mt] {π : AutomorphicTensorProduct.CF Mt}
    (hπ : π ∈ C) : π.f.cj (IsCMField.complexConj Mt).toRingEquiv = π.f.dual := by
  obtain ⟨uB, _, eB⟩ := cB
  set cc := (IsCMField.complexConj Mt).toRingEquiv with hcc
  obtain ⟨c₀, hc₀⟩ := ke.conj_ex
  obtain ⟨-, -, d, -, cjb, -⟩ := (S.wops L Mt h _ 0 _ 0).2 bC
  have cb := cjb (IsCMField.complexConj L).toRingEquiv cc fun x => Subtype.ext
    ((AutomorphicRepresentationsGL.La.cc_eq hc₀ _).trans (AutomorphicRepresentationsGL.La.cc_eq hc₀ x).symm)
  have e0 : cjI (IsCMField.complexConj L).toRingEquiv {cf B hnc} = AutomorphicTensorProduct.dualI {cf B hnc} :=
    congrArg (fun x => ({cf x hnc} : Isob L)) eB
  rw [e0] at cb
  have e1 : cjI cc C = AutomorphicTensorProduct.dualI C := da.weakBaseChange_unique₃ S (da.unitary_isobaricConj _ uC) (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual uC) cb d
  have cl : ∀ π ∈ C, dF (cjF cc π) ∈ C := fun π m => by
    have : cjF cc π ∈ AutomorphicTensorProduct.dualI C := e1 ▸ Multiset.mem_map_of_mem _ m
    obtain ⟨π₁, m₁, e⟩ := Multiset.mem_map.1 this
    have e' : dF π₁ = cjF cc π := e
    rw [← e', cuspFormDual_dual]; exact m₁
  have sq : cc * cc = 1 := by
    refine RingEquiv.ext fun x => Subtype.ext ?_
    show ((cc (cc x) : Mt) : Qb) = x
    rw [hcc]
    exact (AutomorphicRepresentationsGL.La.cc_eq hc₀ _).trans ((congrArg c₀ (AutomorphicRepresentationsGL.La.cc_eq hc₀ x)).trans (congr($(AutomorphicRepresentationsGL.La.complexConjugation_sq hc₀) (x : Qb))))
  have iv : ∀ π : AutomorphicTensorProduct.CF Mt, dF (cjF cc (dF (cjF cc π))) = π := fun π => by
    rw [← cuspFormDual_conj, cuspFormDual_dual, cuspFormConj_conj, sq, cuspFormConj_one]
  obtain ⟨π₀, m₀, f₀⟩ := fix_inv (s := C.toFinset) (T := fun π => dF (cjF cc π))
    (by rw [Multiset.toFinset_card_of_nodup nC, hc]; exact har.odd) (fun a ha => Multiset.mem_toFinset.2 (cl a (Multiset.mem_toFinset.1 ha)))
    (fun a _ => iv a)
  have m₀ := Multiset.mem_toFinset.1 m₀
  obtain ⟨π₂, u₂, b₂⟩ := exists_cuspidal_weakBaseChange_of_odd S hD har hnc ho uB
  have t2 : FieldTower₃ L₂ Mt := hu.tower_of_odd_steps har.twr
  obtain ⟨C₃, u₃, b₃⟩ := da.exists_weakBaseChange_of_fieldTower S t2 (hu.le_of_fieldTower₂ t2) _ u₂
  obtain rfl := da.weakBaseChange_unique₃ S uC u₃ bC (da.weakBaseChange_trans S b₂ b₃)
  obtain ⟨g, hg, e⟩ := conjugate_of_mem_baseChange_tower S hD t2 (hu.le_of_fieldTower₂ t2) (harrisField_normal_over_quadratic har) u₂ u₃ b₃ m₀ hπ
  have fx : dF (cjF cc π) = π := by
    have cm : cc * da.rs Mt g = da.rs Mt g * cc := comm_cc har hg
    have f₀' : dF (cjF cc π₀) = π₀ := f₀
    rw [e, cuspFormConj_conj, ← cm, ← cuspFormConj_conj, cuspFormDual_conj, f₀']
  have t : (π.f.cj cc).dual = π.f := eq_form_of_cuspForm_mk_eq (π := π) (x := (π.f.cj cc).dual) fx
  have e2 := congrArg Cusp.dual t
  rwa [Cusp.dual_dual] at e2
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
variable {K : Fld} [NumberField K] {n : ℕ}

lemma enum {α : Type*} {s : Multiset α} {m : ℕ} (h : Multiset.card s = m) : ∃ p : Fin m → α, s = Finset.univ.val.map p := by
  subst h
  have hl : s.toList.length = Multiset.card s := Multiset.length_toList s
  refine ⟨fun j => s.toList.get (Fin.cast hl.symm j), ?_⟩
  rw [Fin.univ_val_map]
  conv_lhs => rw [← Multiset.coe_toList s]
  congr 1
  refine List.ext_get ?_ fun i h1 h2 => ?_
  · simp [hl]
  · simp

theorem regularAlgebraic_of_infChar_int_nodup (π : Cusp K (Fin n)) (ho : Odd n) (hc : ∀ τ, Multiset.card (π.inf τ) = n)
    (h : ∀ τ, ∃ T : Multiset ℤ, T.Nodup ∧ π.inf τ = T.map (Int.cast : ℤ → ℂ)) : π.IsRegularAlgebraic := by
  choose T nd eT using h
  obtain ⟨m, rfl⟩ := ho
  have cT : ∀ τ, (T τ).card = 2 * m + 1 := fun τ => by rw [← hc τ, eT, Multiset.card_map]
  let l := fun τ => (T τ).sort (· ≤ ·)
  have ll : ∀ τ, (l τ).length = 2 * m + 1 := fun τ => by simp [l, cT]
  let z : (K →+* ℂ) → Fin (2 * m + 1) → ℤ := fun τ i => (l τ).get (Fin.cast (ll τ).symm i)
  have sm : ∀ τ, StrictMono (z τ) := fun τ => by
    have : (l τ).Pairwise (· < ·) := by
      have p := Multiset.pairwise_sort (T τ) (· ≤ ·)
      have d : (l τ).Nodup := by
        have := Multiset.coe_nodup.1 (by rw [Multiset.sort_eq]; exact nd τ : ((l τ : List ℤ) : Multiset ℤ).Nodup)
        exact this
      exact (p.and d).imp fun ⟨a, b⟩ => lt_of_le_of_ne a b
    intro a b hab
    exact (List.pairwise_iff_get.1 this) _ _ (by simpa using hab)
  refine ⟨fun τ i => -z τ i - m + i, fun τ => ⟨Fin.antitone_iff_succ_le.2 fun i => ?_, ?_⟩⟩
  · have s1 : z τ i.castSucc < z τ i.succ := sm τ (Fin.castSucc_lt_succ)
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    linarith
  · have : T τ = Finset.univ.val.map (z τ) := by
      rw [Fin.univ_val_map]
      conv_lhs => rw [← Multiset.sort_eq (T τ) (· ≤ ·)]
      congr 1
      refine List.ext_get ?_ fun i h1 h2 => ?_
      · simpa [l] using cT τ
      · simp only [z, l, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
    rw [eT, this, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [AutomorphicRepresentationsGL.rhoB, Function.comp_def]
    push_cast
    ring

lemma int_sub {N : ℕ} (ho : Odd N) {S : Multiset ℂ} {t : ℤ} (h : S.map (· + (t : ℂ)) ≤ apM N 1) :
    ∃ T : Multiset ℤ, T.Nodup ∧ S = T.map (Int.cast : ℤ → ℂ) := by
  obtain ⟨m, rfl⟩ := ho
  have e : apM (2 * m + 1) 1 = ((Multiset.range (2 * m + 1)).map fun i : ℕ => (i : ℤ) - m).map (Int.cast : ℤ → ℂ) := by
    rw [apM, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp_def]
    push_cast
    ring
  have nd : ((Multiset.range (2 * m + 1)).map fun i : ℕ => (i : ℤ) - m).Nodup :=
    Multiset.Nodup.map (fun a b e => by simpa using e) (Multiset.nodup_range _)
  have nS : (S.map (· + (t : ℂ))).Nodup := Multiset.nodup_of_le h (by
    rw [e]; exact Multiset.Nodup.map Int.cast_injective nd)
  have nS' := Multiset.Nodup.of_map _ nS
  have ex : ∀ s ∈ S, ∃ z : ℤ, s = z := fun s hs => by
    have m1 := Multiset.mem_of_le h (Multiset.mem_map_of_mem (· + (t : ℂ)) hs)
    rw [e] at m1
    obtain ⟨u, -, eu⟩ := Multiset.mem_map.1 m1
    exact ⟨u - t, by push_cast; rw [eu]; ring⟩
  let r : ℂ → ℤ := fun s => Classical.epsilon fun z : ℤ => s = z
  have er : ∀ s ∈ S, s = (r s : ℂ) := fun s hs => Classical.epsilon_spec (p := fun z : ℤ => s = z) (ex s hs)
  have eS : S = (S.map r).map (Int.cast : ℤ → ℂ) := by
    rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id S]
    exact Multiset.map_congr rfl fun s hs => er s hs
  refine ⟨S.map r, ?_, eS⟩
  rw [eS] at nS'
  exact Multiset.Nodup.of_map _ nS'
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
variable {c n e : ℕ} {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField Mt] [NumberField L₂] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ θ' : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w w' : Fin c → ℤ} {D X : Set (Ideal Zb)}
  {W W' : Rep c (Ol l)} {χ χ' : Cusp M (Fin 1)} {B B' : Cusp L (Fin (n * c))} {A' : Cusp L (Fin n)} {ρ ρ' : Rep n (Ol l)}

lemma inf_card {K : Fld} [NumberField K] [IsTotallyComplex K] (π : Cusp K (Fin n)) (τ) : Multiset.card (π.inf τ) = n := by
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, AutomorphicRepresentationsGL.pz, Multiset.card_map, BaseChangeAndInduction.Ar.card_embeddingParam LocalHarmonicAnalysis.locAll.2.1]

lemma odd_rank_mul_degree (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') : Odd (n * c) := x.odd.mul x.har.odd

lemma inf_le (S : da.Sp) (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hn : 0 < n) (hnc : 0 < n * c)
    (h : L ≤ Mt) (tLM : FieldTower₃ L Mt) {C : Isob Mt} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) {f : Cusp Mt (Fin n)}
    (m : cf f hn ∈ C) (τ : Mt →+* ℂ) : f.inf τ ≤ apM (n * c) 1 := by
  have up := (da.spherical_and_infinitesimal_up_tower S tLM h _ _ (kb3.unitary_singleton_of_unitary hnc x.w0.1.1) uC bC).1 τ
  have e1 : isobaricInfinitesimalCharacter ({cf B hnc} : Isob L) (τ.comp (incl h)) = apM (n * c) 1 := by
    simp only [isobaricInfinitesimalCharacter, Multiset.singleton_bind]
    exact hu.infinitesimalCharacter_of_weight_zero x.w0.2 _
  rw [e1] at up
  rw [← up]
  obtain ⟨C₁, rfl⟩ := Multiset.exists_cons_of_mem m
  simp only [isobaricInfinitesimalCharacter, Multiset.cons_bind]
  exact Multiset.le_add_right _ _

theorem inDefiniteUnitaryRangeOdd_of_mem_baseChange (S : da.Sp) (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hn : 0 < n) (hnc : 0 < n * c)
    (h : L ≤ Mt) (tLM : FieldTower₃ L Mt) {C : Isob Mt} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) {f : Cusp Mt (Fin n)}
    (m : cf f hn ∈ C) (cs : IsUnitaryConjSelfDual f) : Rg f := by
  have fM := hu.harrisFields_isUnramifiedCMField x.har
  obtain ⟨_, -⟩ := fd_cm Mt fM
  refine ⟨x.odd, x.one, fM, cs, regularAlgebraic_of_infChar_int_nodup f x.odd (inf_card f) fun τ => int_sub (odd_rank_mul_degree x) (t := 0) ?_, fun P hP => ?_⟩
  · simpa using inf_le S x hn hnc h tLM uC bC m τ
  · rcases x.gd P hP with s | s
    · exact .inl (hu.spl_mono x.har.fdL fM h s)
    · obtain ⟨hP', s⟩ := s
      have := (da.spherical_and_infinitesimal_up_tower S tLM h _ _ (kb3.unitary_singleton_of_unitary hnc x.w0.1.1) uC bC).2 P hP (fun π mm => by
        obtain rfl := Multiset.mem_singleton.1 mm; exact s)
      exact .inr ⟨hP, this _ m⟩
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
variable {n : ℕ} {Mt : Fld} [NumberField Mt] {l : ℕ} [Fact l.Prime]

lemma tw_inv_tw (q : Cusp Mt (Fin n)) (Q : Hecke Mt) : (q.tw (Q.pow (-1))).tw Q = q := by
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.tw_mul]
  exact Cusp.tw_triv q fun x => by simp [Hecke.mul, Hecke.pow]

theorem attached_of_twist (S : da.Sp) (hn : 0 < n) {ι : Ql l ≃+* ℂ} {e e' : ℤ} {q : Cusp Mt (Fin n)} {Q : Hecke Mt} {U : Rep n (Ql l)}
    {ρ : Rep n (Ol l)} {θ₀ : G → (Ol l)ˣ} (rU : AutomorphicRepresentationsGL.IsRepQ (Gal Mt) U) (fU : AutomorphicRepresentationsGL.HasFr Mt ι U (ka.tF q (e + e')))
    (rρ : IsRep (Gal Mt) ρ) (hθ : IsHom (Gal Mt) (gen (c1 θ₀))) (iT : Irr (Gal Mt) (gen (TensorProductLifting.tw ρ θ₀)))
    (hT : IsHom (Gal Mt) (gen (TensorProductLifting.tw ρ θ₀))) (tr : ∀ g ∈ Gal Mt, (U g).val.trace = (gen (TensorProductLifting.tw ρ θ₀) g).val.trace)
    (fQ : AutomorphicRepresentationsGL.HasFr Mt ι (gen (c1 θ₀)) (ka.tF Q.cusp e')) : IsAttachedIntegerExponent (q.tw (Q.pow (-1))) ι e ρ := by
  set Ψ := q.tw (Q.pow (-1)) with hΨ
  have eq : Ψ.tw Q = q := tw_inv_tw q Q
  have iU := ka.irr_of_tr hn rU.1 hT iT tr
  have iso : Iso (Gal Mt) U (gen (TensorProductLifting.tw ρ θ₀)) := brauer_nesbitt hn rU.1 hT iU iT tr
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l Mt ι U _ inferInstance rU fU
  have fT := F.1 _ iso
  have un : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => Unram Mt P (gen ρ) := (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and fT fQ).mono fun P hP H g hg => by
    obtain ⟨a1, a2⟩ := H
    have t1 := a1.1 g hg
    have t2 := a2.1 g hg
    have c0 : ((θ₀ g : Ol l) : Ql l) = 1 := by
      have := congrArg (fun x : GL (Fin 1) (Ql l) => x.val 0 0) t2
      simpa [quotientKrullDim.c1_val] using this
    refine Units.ext ?_
    have := congrArg Units.val t1
    rw [hu.gen_tw_val, c0, one_smul] at this
    exact this
  obtain ⟨t, ft, -⟩ := AutomorphicRepresentationsGL.exists_fr WeilDeligneTheory.weil inferInstance ι (AutomorphicRepresentationsGL.isRep_genericFibre rρ).1 un
  refine ka.isAttachedIntegerExponent_iff.2 ⟨rρ, ka.sph_AE _, ?_⟩
  refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l Mt ι _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rρ) ft).2.1 _ ?_
  refine (((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and ft fT).and fQ).and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (sat_tens S.glob {cf Ψ hn} Q))).mono fun P hP' H => ?_
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := H
  have hP := hP'
  have := hP
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob Mt P
  have a4 : satI {cf (Ψ.tw Q) hn} (pt Mt P hP).v = AutomorphicTensorProduct.tens (satI {cf Ψ hn} (pt Mt P hP).v) (satI {cf Q.cusp one_pos} (pt Mt P hP).v) := a4 hP
  have a5 : AutomorphicTensorProduct.sat (q.loc (pt Mt P hP).v) = AutomorphicTensorProduct.tens (AutomorphicTensorProduct.sat (Ψ.loc (pt Mt P hP).v)) (AutomorphicTensorProduct.sat (Q.cusp.loc (pt Mt P hP).v)) := by
    rw [ka.satake_isobaric_singleton, ka.satake_isobaric_singleton, ka.satake_isobaric_singleton, eq] at a4
    exact a4
  have e1 : ka.tF q (e + e') P = AutomorphicTensorProduct.tens (ka.tF Ψ e P) (ka.tF Q.cusp e' P) := by
    rw [ka.tF, ka.tF, ka.tF, dif_pos hP, dif_pos hP, dif_pos hP, ka.tens_map, a5,
      zpow_add₀ (by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ Mt P)).ne')]
  refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
  have hφ' := inv_mem hφ.1
  have t1 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a1.2 φ hφ) m
  have t2 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a2.2 φ hφ) m
  have t3 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a3.2 φ hφ) m
  rw [← Units.val_pow_eq_pow_val, ← (AutomorphicRepresentationsGL.isRep_genericFibre rρ).1.pow hφ'] at t1
  rw [← Units.val_pow_eq_pow_val, ← hT.pow hφ', e1, ka.psum_tens, hu.gen_tw_val, Matrix.trace_smul, smul_eq_mul, map_mul] at t2
  rw [← Units.val_pow_eq_pow_val, ← hθ.pow hφ', Matrix.trace_fin_one, quotientKrullDim.c1_val] at t3
  rw [t3] at t2
  have z : ((ka.tF Q.cusp e' P).map (· ^ m)).sum ≠ 0 := by
    rw [← t3]
    exact fun h0 => (θ₀ (φ⁻¹ ^ m)).ne_zero (Subtype.ext (ι.injective (h0.trans (map_zero _).symm)))
  rw [← t1]
  exact mul_right_cancel₀ z (by rw [mul_comm]; exact t2)
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
variable {c n e : ℕ} {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField Mt] [NumberField L₂] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ θ' : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w w' : Fin c → ℤ} {D X : Set (Ideal Zb)}
  {W W' : Rep c (Ol l)} {χ χ' : Cusp M (Fin 1)} {B B' : Cusp L (Fin (n * c))} {A' : Cusp L (Fin n)} {ρ ρ' : Rep n (Ol l)}

lemma form_of {K : Fld} [NumberField K] {π : AutomorphicTensorProduct.CF K} (h : π.rk = n) (hn : 0 < n) : ∃ q : Cusp K (Fin n), π = cf q hn := by
  obtain ⟨⟨m, f⟩, hm⟩ := π
  dsimp only [AutomorphicTensorProduct.CF.rk] at h
  subst h
  exact ⟨f, rfl⟩

def θj (θ : G → (Ol l)ˣ) (σ : Fin c → G) (j : Fin c) : G → (Ol l)ˣ := fun g => θ ((σ j)⁻¹ * g * σ j)

lemma θj_hom (N : da.Nor L₂ Mt) (hσ : ∀ j, σ j ∈ Gal L₂) (h : IsHom (Gal Mt) θ) (j : Fin c) : IsHom (Gal Mt) (θj θ σ j) := fun a ha b hb => by
  have m : ∀ g ∈ Gal Mt, (σ j)⁻¹ * g * σ j ∈ Gal Mt := fun g hg => by simpa using N _ (inv_mem (hσ j)) g hg
  have := h _ (m a ha) _ (m b hb)
  simp only [θj]
  rw [← this]
  congr 1
  group

lemma c1_hom' {H : Subgroup G} {t : G → (Ol l)ˣ} (h : IsHom H t) : IsHom H (gen (c1 t)) := fun a ha b hb => Units.ext (by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.mul_apply, quotientKrullDim.c1_val, h a ha b hb])

lemma tw_hom {H : Subgroup G} {t : G → (Ol l)ˣ} (h : IsHom H t) {r : Rep n (Ol l)} (hr : IsRep H r) : IsHom H (gen (TensorProductLifting.tw r t)) :=
  fun a ha b hb => Units.ext (by
    rw [Units.val_mul, hu.gen_tw_val, hu.gen_tw_val, hu.gen_tw_val, hr.1.gen a ha b hb, h a ha b hb, Units.val_mul, smul_mul_smul_comm]
    simp)

lemma hasFr_kj (S : da.Sp) (N : da.Nor L₂ Mt) (hσ : ∀ j, σ j ∈ Gal L₂) {κ : Hecke Mt} {e' : ℤ} (aκ : IsAttachedIntegerExponent κ.cusp ι e' (c1 θ)) (j : Fin c) :
    AutomorphicRepresentationsGL.HasFr Mt ι (gen (c1 (θj θ σ j))) (ka.tF (kj κ σ j).cusp e') := by
  obtain ⟨r1, -, f1⟩ := ka.isAttachedIntegerExponent_iff.1 aκ
  have := hasFrobenius_conj S.glob N (inv_mem (hσ j)) one_pos (AutomorphicRepresentationsGL.isRep_genericFibre r1) f1
  rw [LocalCoefficients.BaseChangeRankOne.cusp_conj_eq_cjH_cusp] at this
  have e : (fun g => gen (c1 θ) ((σ j)⁻¹ * g * ((σ j)⁻¹)⁻¹)) = gen (c1 (θj θ σ j)) := funext fun g => by
    rw [inv_inv]; rfl
  rwa [e] at this

lemma frobeniusEigenvalues_eq_sum_of_eq_map {K : Fld} [NumberField K] {m : ℕ} {C : Isob K} {p : Fin m → AutomorphicTensorProduct.CF K} {q : Fin m → Cusp K (Fin n)} (hn : 0 < n)
    (ep : C = Finset.univ.val.map p) (hq : ∀ j, p j = cf (q j) hn) (e : ℤ) {P : Ideal Zb} (hP : P.IsMaximal) :
    tI C e P = ∑ j, ka.tF (q j) e P := by
  have : C = ∑ j, ({cf (q j) hn} : Isob K) := by
    rw [ep, sum_single, show p = fun j => cf (q j) hn from funext hq]
  rw [this, frobeniusEigenvalues_isobaric_sum _ _ _ hP]
  exact Finset.sum_congr rfl fun j _ => congrFun (frobeniusEigenvalues_isobaric_singleton _ hn e) P

lemma tF_map_mul_qq_zpow {K : Fld} [NumberField K] (f : Cusp K (Fin n)) (a b : ℤ) (P : Ideal Zb) :
    (ka.tF f a P).map (· * (GaloisComparison.qq K P : ℂ) ^ (-(a - b))) = ka.tF f b P := by
  by_cases hP : P.IsMaximal
  · rw [ka.tF, ka.tF, dif_pos hP, dif_pos hP, Multiset.map_map]
    refine Multiset.map_congr rfl fun α _ => ?_
    have q0 : (GaloisComparison.qq K P : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne'
    simp only [Function.comp_def]
    rw [show -(a - b) = b - a by ring, zpow_sub₀ q0]
    field_simp [zpow_ne_zero a q0]
  · rw [ka.tF, ka.tF, dif_neg hP, dif_neg hP]; rfl

theorem psi_ex (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hD : BaseChangeAndInduction.Desc) (hGal : GaloisRepresentationAtSplitPlace) (hBc : K.BaseChangeExistsAlongTower) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo)
    (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hn : 0 < n) (hnc : 0 < n * c) (h : L ≤ Mt)
    (tLM : FieldTower₃ L Mt) {C : Isob Mt} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) {κ : Hecke Mt} (uκ : BaseChangeAndInduction.UH κ)
    (aκ : IsAttachedIntegerExponent κ.cusp ι e' (c1 θ)) : ∃ (Ψ : Cusp Mt (Fin n)) (i : Fin c), Ψ.Unitary ∧ IsAttachedIntegerExponent Ψ ι e ρ ∧
      cf (Ψ.tw (kj κ σ i)) hn ∈ C ∧ IsUnitaryConjSelfDual (Ψ.tw (kj κ σ i)) := by
  have har := x.har
  have hc : 0 < c := har.odd.pos
  have fM := hu.harrisFields_isUnramifiedCMField har
  have fL := har.fdL
  obtain ⟨P₁, hP₁, P₂, hP₂, far, n1, n2⟩ := x.two
  have hP := x.dv.max P₁ hP₁
  obtain ⟨C', uC', bC'⟩ := da.exists_weakBaseChange_of_fieldTower S tLM h _ (kb3.unitary_singleton_of_unitary hnc x.uB')
  obtain ⟨Am, uAm, bAm⟩ := da.exists_weakBaseChange_of_fieldTower S tLM h _ (kb3.unitary_singleton_of_unitary hn x.uA')
  obtain ⟨κ', uκ', aκ', bκ'⟩ := ex_kappa hBc hAt hUp har x.fil'
  obtain ⟨f, sC, inj, hfc⟩ := sup_at S B2 hUp hLo x hn hnc h tLM uC uC' uAm bC bC' bAm uκ' aκ' bκ' hP₁ n1 hP
  have rC : AutomorphicTensorProduct.rank C = n * c := (((S.wops L Mt h _ 0 _ 0).2 bC).2.1).trans (by simp [AutomorphicTensorProduct.rank])
  obtain ⟨nC, cC, rk, sg⟩ := count hn sC inj hfc (le_isobaricInner_self_baseChange S x hnc h C uC bC) rC
  obtain ⟨p, ep⟩ := enum cC
  have mp : ∀ j, p j ∈ C := fun j => ep ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  choose q hq using fun j => form_of (rk _ (mp j)) hn
  obtain ⟨_, -⟩ := fd_cm Mt fM
  have mem : ∀ j, cf (q j) hn ∈ C := fun j => hq j ▸ mp j
  have cs : ∀ j, IsUnitaryConjSelfDual (q j) := fun j => ⟨uC _ (mem j), inferInstance,
    complexConj_eq_dual_of_mem_baseChange S hD har hnc (odd_rank_mul_degree x) x.w0.1 h uC bC nC cC (mem j)⟩
  have rg := fun j => inDefiniteUnitaryRangeOdd_of_mem_baseChange S x hn hnc h tLM uC bC (mem j) (cs j)
  have sc : ∀ j, IsSupercuspidalAt₂ (q j) P₁ := fun j => by
    obtain ⟨i, ei⟩ := sg _ (mem j)
    exact ⟨hP, da.supercuspidal_of_support_eq_singleton S hn (β := f i) (by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅]; exact ei)⟩
  have G := fun j => hGal l n Mt ι (q j) P₁ (rg j) (.inr fun P m hl => hu.spl_mono fL fM h (x.ell P m hl))
    (hu.spl_mono fL fM h (x.dv.spl _ hP₁)) (sc j) (x.dv.ne _ hP₁)
  choose R aR sR _ using G
  set a : ℤ := hf n - (e + e') with ha
  have fR := fun j => (ka.isAttachedIntegerExponent_iff.1 (aR j)).2.2
  have rR := fun j => AutomorphicRepresentationsGL.isRep_genericFibre (aR j).1
  have Fj := fun j => (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l Mt ι _ _ inferInstance (rR j) (fR j)).2.2.2.2.1 a
  have fU : ∀ j, AutomorphicRepresentationsGL.HasFr Mt ι (AutomorphicRepresentationsGL.twE (gen (R j)) a) (ka.tF (q j) (e + e')) := fun j =>
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l Mt ι _ _ inferInstance (Fj j).1 (Fj j).2.2).2.1 _ ⟨∅, fun P _ _ => tF_map_mul_qq_zpow _ _ _ _⟩
  have fT : AutomorphicRepresentationsGL.HasFr Mt ι (gen (tn ρ W)) (tI C (e + e')) := by
    have := hasFrobenius_of_weakBaseChange h (AutomorphicRepresentationsGL.isRep_genericFibre x.att.1) (hasFrobenius_of_isAttachedIntegerExponent hnc x.att) bC
    rwa [← x.ee] at this
  have rT : IsRep (Gal Mt) (tn ρ W) := hu.isRep_mono (Gal_anti h) x.att.1
  have dn : ∀ g ∈ Gal Mt, (gen (tn ρ W) g).val.trace = ∑ j, (AutomorphicRepresentationsGL.twE (gen (R j)) a g).val.trace := fun g hg => by
    refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob ka.cheb inferInstance (f := fun g => (gen (tn ρ W) g).val.trace)
      (f' := fun g => ∑ j, (AutomorphicRepresentationsGL.twE (gen (R j)) a g).val.trace)
      (continuous_id.matrix_trace.comp_continuousOn (AutomorphicRepresentationsGL.isRep_genericFibre rT).2)
      (continuousOn_finset_sum _ fun j _ => continuous_id.matrix_trace.comp_continuousOn (Fj j).1.2)
      (((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and fT (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.all Finset.univ fun j => fU j))).mono fun P hP' H φ hφ => ?_) hg
    obtain ⟨a1, a2⟩ := H
    apply ι.injective
    have t1 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a1.2 φ hφ) 1
    rw [frobeniusEigenvalues_eq_sum_of_eq_map hn ep hq _ hP', da.multiset_map_finset_sum₂₃, Multiset.sum_sum, pow_one] at t1
    refine t1.trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have t2 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom ((a2 j (Finset.mem_univ _)).2 φ hφ) 1
    rw [pow_one] at t2
    exact t2.symm
  have hθ : IsHom (Gal Mt) θ := c1_hom aκ.1
  have N := harrisField_normal_over_quadratic har
  have hσ := fun j => (har.mem j).1
  have rρ : IsRep (Gal Mt) ρ := hu.isRep_mono (Gal_anti h) x.rep
  have hTh := fun i => θj_hom N hσ hθ i
  have hT := fun i => tw_hom (hTh i) rρ
  have iM : Irr (Gal Mt) (gen ρ) := hu.irr_mono inf_le_right (x.irr P₁ hP₁)
  have iT := fun i => hu.irr_tw (θj θ σ i) iM
  have le2 : L₂ ≤ Mt := hu.le_of_fieldTower₂ (hu.tower_of_odd_steps har.twr)
  have hs : ∀ g ∈ Gal Mt, ∑ i, (gen (TensorProductLifting.tw ρ (θj θ σ i)) g).val.trace = (gen (tn ρ W) g).val.trace := fun g hg => by
    rw [kf.generic_tensorRep, ka.tensorRep_val₃, ka.trace_kr₂, da.ind_diag N le2 hσ (hi.harrisFields_existsUnique_coset har) (hi.harrisFields_isInduced_intermediate har x.fil.ind) hg, Matrix.trace_diagonal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu.gen_tw_val, Matrix.trace_smul, smul_eq_mul, mul_comm]
    rfl
  obtain ⟨j, hj⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.pick (ρ := fun i => AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (hT i)) (ρ' := fun j => AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (Fj j).1.1)
    (fun i => ⟨hn, fun V hV => iT i V fun g hg v hv => hV ⟨g, hg⟩ v hv⟩)
    (fun j U hU => ((Fj j).2.1 (sR j) U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (fun g => (hs g g.2).trans (dn g g.2)) ⟨0, hc⟩
  set i : Fin c := ⟨0, hc⟩ with hi0
  have tr : ∀ g ∈ Gal Mt, (AutomorphicRepresentationsGL.twE (gen (R j)) a g).val.trace = (gen (TensorProductLifting.tw ρ (θj θ σ i)) g).val.trace := fun g hg =>
    (congrFun hj ⟨g, hg⟩).symm
  have at₁ := attached_of_twist S hn (Fj j).1 (fU j) rρ (c1_hom' (hTh i)) (iT i) (hT i) tr (hasFr_kj S N hσ aκ i)
  have uj : BaseChangeAndInduction.UH (kj κ σ i) := fun x => uκ _
  refine ⟨(q j).tw ((kj κ σ i).pow (-1)), i, BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ (fun y => ?_) (cs j).1, at₁, ?_, ?_⟩
  · simp [AutomorphicRepresentationsGL.Hecke.pow, uj y]
  · rw [tw_inv_tw]; exact mem j
  · rw [tw_inv_tw]; exact cs j
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
variable {c n e : ℕ} {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField Mt] [NumberField L₂] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ θ' : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w w' : Fin c → ℤ} {D X : Set (Ideal Zb)}
  {W W' : Rep c (Ol l)} {χ χ' : Cusp M (Fin 1)} {B B' : Cusp L (Fin (n * c))} {A' : Cusp L (Fin n)} {ρ ρ' : Rep n (Ol l)}

lemma infChar_conjHecke_eq_comp (N : da.Nor L₂ Mt) (hσ : ∀ j, σ j ∈ Gal L₂) (κ : Hecke Mt) (j : Fin c) (φ : Qb →+* ℂ) :
    (kj κ σ j).cusp.inf (rsC Mt φ) = κ.cusp.inf (rsC Mt (φ.comp (σ j : Qb →+* Qb))) := by
  have e1 : (kj κ σ j).cusp = κ.cusp.cj (da.rs Mt (σ j)⁻¹) := (LocalCoefficients.BaseChangeRankOne.cusp_conj_eq_cjH_cusp _ κ).symm
  have e2 : (rsC Mt (φ.comp (σ j : Qb →+* Qb))).comp (da.rs Mt (σ j)⁻¹).toRingHom = rsC Mt φ := RingHom.ext fun x => by
    show φ (σ j (((da.rs Mt (σ j)⁻¹ x : Mt) : Qb))) = φ x
    rw [da.coe_rs_apply N (inv_mem (hσ j))]
    exact congrArg φ ((σ j).apply_symm_apply _)
  rw [e1, AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, ← e2, UnitarySimilitudeShimura.HeckePolynomialTransfer.archimedeanParameter_conj]

lemma multisetSumset_singleton (S : Multiset ℂ) (b : ℂ) : multisetSumset S {b} = S.map (· + b) := by
  simp [multisetSumset]

theorem tile (S : da.Sp) (hUp : K.Up) (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hn : 0 < n)
    (hnc : 0 < n * c) (h : L ≤ Mt) (tLM : FieldTower₃ L Mt) {C : Isob Mt} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) {κ : Hecke Mt}
    (uκ : κ.cusp.Unitary) (bκ : IsWeakBaseChangeOf χ κ.cusp) {Ψ : Cusp Mt (Fin n)} (eC : C = ∑ j, AutomorphicTensorProduct.twI (kj κ σ j) {cf Ψ hn}) (φ : Qb →+* ℂ) :
    multisetSumset (Ψ.inf (rsC Mt φ)) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = B.inf (rsC L φ) := by
  have har := x.har
  obtain ⟨_, -⟩ := fd_cm Mt (hu.harrisFields_isUnramifiedCMField har)
  obtain ⟨bb, hbb⟩ := x.fil.inf
  have U := hUp 1 M Mt χ κ.cusp har.fdM (hi.tower_of_harrisField₂ har) x.fil.conjSelfDual₂.1 uκ bκ
  have e1 : ∀ j, (kj κ σ j).cusp.inf (rsC Mt φ) = {bb (φ.comp (σ j : Qb →+* Qb))} := fun j => by
    rw [infChar_conjHecke_eq_comp (harrisField_normal_over_quadratic har) (fun j => (har.mem j).1), U.2.2.1, (hbb _).1]
  have up := (da.spherical_and_infinitesimal_up_tower S tLM h _ _ (kb3.unitary_singleton_of_unitary hnc x.w0.1.1) uC bC).1 (rsC Mt φ)
  have e2 : isobaricInfinitesimalCharacter ({cf B hnc} : Isob L) ((rsC Mt φ).comp (incl h)) = B.inf (rsC L φ) := Multiset.singleton_bind _ _
  rw [e2] at up
  rw [← up, eC, ← (hbb φ).2, ← hi.sum_multisetSumset_singleton, isobaricInfinitesimalCharacter, da.multiset_bind_finset_sum₄]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← e1 j]
  exact ((Multiset.singleton_bind _ _).trans (da.inf_tw Ψ _ _)).symm

theorem regularAlgebraic_of_sumset_infChar_eq (S : da.Sp) (hUp : K.Up) (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hn : 0 < n)
    (hnc : 0 < n * c) {κ : Hecke Mt} (uκ : κ.cusp.Unitary) (bκ : IsWeakBaseChangeOf χ κ.cusp) {Ψ : Cusp Mt (Fin n)}
    (ti : ∀ φ : Qb →+* ℂ, multisetSumset (Ψ.inf (rsC Mt φ)) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = B.inf (rsC L φ)) : Ψ.IsRegularAlgebraic := by
  have har := x.har
  obtain ⟨_, -⟩ := fd_cm Mt (hu.harrisFields_isUnramifiedCMField har)
  have hc : 0 < c := har.odd.pos
  refine regularAlgebraic_of_infChar_int_nodup Ψ x.odd (inf_card Ψ) fun τ => ?_
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb τ
  have e1 : rsC Mt φ = τ := RingHom.ext hφ
  rw [← e1]
  refine int_sub (odd_rank_mul_degree x) (t := e' - w ⟨0, hc⟩) ?_
  have := ti φ
  rw [hu.infinitesimalCharacter_of_weight_zero x.w0.2] at this
  rw [← this]
  obtain ⟨U, hU⟩ : ∃ U, Finset.univ.val.map (fun j => ((e' - w j : ℤ) : ℂ)) = ((e' - w ⟨0, hc⟩ : ℤ) : ℂ) ::ₘ U :=
    Multiset.exists_cons_of_mem (Multiset.mem_map_of_mem _ (Finset.mem_univ_val _))
  rw [hU, show ((e' - w ⟨0, hc⟩ : ℤ) : ℂ) ::ₘ U = {((e' - w ⟨0, hc⟩ : ℤ) : ℂ)} + U from (Multiset.singleton_add _ _).symm,
    hi.multisetSumset_add, multisetSumset_singleton]
  exact Multiset.le_add_right _ _
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {c n e : ℕ} {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField Mt] [NumberField L₂] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ θ' : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w w' : Fin c → ℤ} {D X : Set (Ideal Zb)}
  {W W' : Rep c (Ol l)} {χ χ' : Cusp M (Fin 1)} {B B' : Cusp L (Fin (n * c))} {A' : Cusp L (Fin n)} {ρ ρ' : Rep n (Ol l)}

lemma tw_tw_inv (q : Cusp Mt (Fin n)) (Q : Hecke Mt) : (q.tw Q).tw (Q.pow (-1)) = q := by
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.tw_mul]
  exact Cusp.tw_triv q fun x => by simp [AutomorphicRepresentationsGL.Hecke.mul, AutomorphicRepresentationsGL.Hecke.pow]

theorem isUnitaryConjSelfDual_of_twist_conjHecke (har : HarrisFields c L M Mt L₂ σ) {κ : Hecke Mt} (cκ : IsUnitaryConjSelfDual κ.cusp) {Ψ : Cusp Mt (Fin n)} (uΨ : Ψ.Unitary) (i : Fin c)
    (cs : IsUnitaryConjSelfDual (Ψ.tw (kj κ σ i))) : IsUnitaryConjSelfDual Ψ := by
  obtain ⟨-, _, e1⟩ := cκ
  obtain ⟨-, _, e2⟩ := cs
  refine ⟨uΨ, inferInstance, ?_⟩
  set cc := (IsCMField.complexConj Mt).toRingEquiv with hcc
  set Q := kj κ σ i with hQ
  set τ := da.rs Mt (σ i)⁻¹ with hτ
  have eQ : Q.cusp = κ.cusp.cj τ := (LocalCoefficients.BaseChangeRankOne.cusp_conj_eq_cjH_cusp _ κ).symm
  have cm : cc * τ = τ * cc := comm_cc har (inv_mem (har.mem i).1)
  have hc : Q.cusp.cj cc = Q.cusp.dual := by
    rw [eQ, BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_conj, ← cm, ← BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_conj, e1, kj.cusp_dual_conj]
  have hq : hcj Q cc = Q.pow (-1) := AutomorphicRepresentationsGL.Hecke.hecke_cusp_injective (by
    rw [← LocalCoefficients.Lift.cusp_dual, ← hc]; exact (LocalCoefficients.BaseChangeRankOne.cusp_conj_eq_cjH_cusp _ Q).symm)
  rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.cusp_conj_twist, AutomorphicRepresentationsGL.dual_tw, hq] at e2
  have := congrArg (fun y => y.tw ((Q.pow (-1)).pow (-1))) e2
  simpa only [tw_tw_inv] using this

lemma kj_spherical_of_notMem (hUp : K.Up) (S : da.Sp) (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') {κ : Hecke Mt}
    (uκ : κ.cusp.Unitary) (bκ : IsWeakBaseChangeOf χ κ.cusp) {P : Ideal Zb} (hP : P.IsMaximal) (hD : P ∉ D) (j : Fin c) :
    ((kj κ σ j).cusp.loc (pt Mt P hP).v).Sph := by
  have har := x.har
  have N := harrisField_normal_over_quadratic har
  have m := (har.mem j).1
  have hQ := WeilDeligneTheory.smul_max hP (σ j)⁻¹
  obtain ⟨_, -, -, -, q⟩ := da.isobaricConj_local_support S _ (da.below_restrictAut_smul_place N (inv_mem m) P hP hQ)
  have U := hUp 1 M Mt χ κ.cusp har.fdM (hi.tower_of_harrisField₂ har) x.fil.conjSelfDual₂.1 uκ bκ
  have nD : (σ j)⁻¹ • P ∉ D := fun h => hD (by
    simpa using x.dv.inv _ h _ (harrisFields_mem_gal_maximalReal har (Gal_anti (hi.le2 har) m)))
  obtain ⟨hQ', s⟩ := (U.2.2.2.2.2.2 _).2.1 (x.fil.out _ hQ nD).1
  have := (q {cf κ.cusp one_pos}).2 (fun π m => Multiset.mem_singleton.1 m ▸ s) _ (Multiset.mem_singleton_self _)
  rw [show (cf ((cf κ.cusp one_pos).f.cj _) _).f = κ.cusp.cj _ from rfl, LocalCoefficients.BaseChangeRankOne.cusp_conj_eq_cjH_cusp] at this
  exact this

lemma unr_inv {K : Fld} [NumberField K] {Q : Hecke K} {v : AutomorphicTensorProduct.Pl K} (h : (Q.cusp.loc v).Sph) : ((Q.pow (-1)).cusp.loc v).Sph := by
  have u := (LocalCoefficients.BaseChangeRankOne.one_loc Q v).sph.1 h
  refine (LocalCoefficients.BaseChangeRankOne.one_loc _ v).sph.2 fun y hy => ?_
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply]
  have := u y hy
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply] at this
  simp [AutomorphicRepresentationsGL.Hecke.pow, this]

theorem sph_psi (S : da.Sp) (hUp : K.Up) (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hn : 0 < n)
    (hnc : 0 < n * c) (h : L ≤ Mt) (tLM : FieldTower₃ L Mt) {C : Isob Mt} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) {κ : Hecke Mt}
    (uκ : κ.cusp.Unitary) (bκ : IsWeakBaseChangeOf χ κ.cusp) {Ψ : Cusp Mt (Fin n)} {i : Fin c} (m : cf (Ψ.tw (kj κ σ i)) hn ∈ C)
    {P : Ideal Zb} (hP : P.IsMaximal) (hD : P ∉ D) (hs : Sph B P) : Sph Ψ P := by
  obtain ⟨hP', s⟩ := hs
  have up := (da.spherical_and_infinitesimal_up_tower S tLM h _ _ (kb3.unitary_singleton_of_unitary hnc x.w0.1.1) uC bC).2 P hP (fun π mm => by
    obtain rfl := Multiset.mem_singleton.1 mm; exact s)
  have s1 : ((Ψ.tw (kj κ σ i)).loc (pt Mt P hP).v).Sph := up _ m
  have s2 := kj_spherical_of_notMem hUp S x uκ bκ hP hD i
  have := (da.sph_tw s1 (unr_inv s2)).1
  exact ⟨hP, by simpa only [tw_tw_inv] using this⟩

theorem mem_sc (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hBc : K.BaseChangeExistsAlongTower) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo)
    (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hn : 0 < n) (hnc : 0 < n * c) (h : L ≤ Mt)
    (tLM : FieldTower₃ L Mt) {C : Isob Mt} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) {P : Ideal Zb} (hPD : P ∈ D) (hPX : P ∉ X)
    (hP : P.IsMaximal) {f : Cusp Mt (Fin n)} (m : cf f hn ∈ C) : Cu (localComponentClass f (pt Mt P hP).v) := by
  have har := x.har
  obtain ⟨C', uC', bC'⟩ := da.exists_weakBaseChange_of_fieldTower S tLM h _ (kb3.unitary_singleton_of_unitary hnc x.uB')
  obtain ⟨Am, uAm, bAm⟩ := da.exists_weakBaseChange_of_fieldTower S tLM h _ (kb3.unitary_singleton_of_unitary hn x.uA')
  obtain ⟨κ', uκ', aκ', bκ'⟩ := ex_kappa hBc hAt hUp har x.fil'
  obtain ⟨g, sC, inj, hg⟩ := sup_at S B2 hUp hLo x hn hnc h tLM uC uC' uAm bC bC' bAm uκ' aκ' bκ' hPD hPX hP
  have rC : AutomorphicTensorProduct.rank C = n * c := (((S.wops L Mt h _ 0 _ 0).2 bC).2.1).trans (by simp [AutomorphicTensorProduct.rank])
  obtain ⟨-, -, -, sg⟩ := count hn sC inj hg (le_isobaricInner_self_baseChange S x hnc h C uC bC) rC
  obtain ⟨i, ei⟩ := sg _ m
  exact da.supercuspidal_of_support_eq_singleton S hn (β := g i) (by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅]; exact ei)

lemma cu_of_cu_twist {f : Cusp Mt (Fin n)} {Q : Hecke Mt} {v : AutomorphicTensorProduct.Pl Mt} (h : Cu (localComponentClass (f.tw Q) v)) : Cu (localComponentClass f v) := by
  have e := BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_twist (f.tw Q) v (Q.pow (-1))
  rw [tw_tw_inv] at e
  rw [e]
  exact h.tw (BaseChangeAndInduction.continuous_heckeChar_localChar _ _)

def IsClassOfBoundedExponentCharacter {x : WeilDeligneTheory.Pt} (y : WeilDeligneTheory.Pt) (a : Cl x) (χ : BaseChangeAndInduction.Chr x) : Prop :=
  Continuous χ ∧ (∃ z : ℂ, |z.re| < 1 / 2 ∧ ∀ u, ‖(χ u : ℂ)‖ = ‖(nu x z u : ℂ)‖) ∧ a = ch χ

lemma exists_principalSeries_of_support {K : Fld} [NumberField K] {A : Isob K} {P : Ideal Zb} (hP : P.IsMaximal)
    (h : ∀ a ∈ isobaricSupport A (pt K P hP).v, ∃ χ, IsClassOfBoundedExponentCharacter (ptV K (pt K P hP).v) a χ) : ∃ X, IsobaricPrincipalSeriesAt A P hP X := by
  let r : Cl (ptV K (pt K P hP).v) → BaseChangeAndInduction.Chr (ptV K (pt K P hP).v) := fun a => Classical.epsilon fun χ => IsClassOfBoundedExponentCharacter (ptV K (pt K P hP).v) a χ
  have er : ∀ a ∈ isobaricSupport A (pt K P hP).v, IsClassOfBoundedExponentCharacter _ a (r a) := fun a ha => Classical.epsilon_spec (h a ha)
  refine ⟨((isobaricSupport A (pt K P hP).v).map r).map (chQ (pt K P hP)), (isobaricSupport A (pt K P hP).v).map r, ?_, fun χ m => ?_, ?_⟩
  · rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id (isobaricSupport A (pt K P hP).v)]
    exact Multiset.map_congr rfl fun a ha => (er a ha).2.2
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨(er a ha).1, (er a ha).2.1⟩
  · rw [Multiset.rel_map_right]
    exact (Multiset.rel_eq.2 rfl).mono fun χ _ ξ _ e g _ => by rw [e]

lemma gc_tw {x : WeilDeligneTheory.Pt} {a : Cl x} {μ χ : BaseChangeAndInduction.Chr x} (cμ : Continuous μ) (uμ : ∀ u, ‖(μ u : ℂ)‖ = 1) (h : IsClassOfBoundedExponentCharacter x (tw μ a) χ) :
    ∃ χ', IsClassOfBoundedExponentCharacter x a χ' := by
  obtain ⟨c, ⟨z, hz, e⟩, ea⟩ := h
  refine ⟨μ⁻¹ * χ, (show Continuous fun x => (μ x)⁻¹ * χ x from cμ.inv.mul c), ⟨z, hz, fun u => ?_⟩, ?_⟩
  · rw [← e u]
    simp [uμ u]
  · have := congrArg (tw μ⁻¹) ea
    rwa [BaseChangeAndInduction.tw_inv, BaseChangeAndInduction.twist_charClass] at this
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {c n e : ℕ} {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField Mt] [NumberField L₂] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ θ' : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w w' : Fin c → ℤ} {D X : Set (Ideal Zb)}
  {W W' : Rep c (Ol l)} {χ χ' : Cusp M (Fin 1)} {B B' : Cusp L (Fin (n * c))} {A' : Cusp L (Fin n)} {ρ ρ' : Rep n (Ol l)}

theorem exists_principalSeries_of_induced_principalSeries (S : da.Sp) (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hn : 0 < n)
    (hnc : 0 < n * c) (h : L ≤ Mt) (tLM : FieldTower₃ L Mt) {C : Isob Mt} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) {Q : Hecke Mt}
    (uQ : BaseChangeAndInduction.UH Q) {Ψ : Cusp Mt (Fin n)} (m : cf (Ψ.tw Q) hn ∈ C) {P : Ideal Zb} (sp : loc L P ≤ Gal Mt) {Y} (hs : IsUnlinkedPrincipalSeries B P Y) :
    ∃ Y', IsUnlinkedPrincipalSeries Ψ P Y' := by
  obtain ⟨hP, psv⟩ := exists_isobaricPrincipalSeriesAt_of_unlinked ((kb2.isUnlinkedPrincipalSeries_iff_isobaric hnc).1 hs)
  obtain ⟨Yc, e0, b0, -⟩ := psv
  obtain ⟨ε, te, g⟩ := da.support_baseChange_tower_of_split S tLM h P hP sp
  have e1 := g _ _ (kb3.unitary_singleton_of_unitary hnc x.w0.1.1) uC bC
  have g1 : ∀ a ∈ isobaricSupport C (pt Mt P hP).v, ∃ χ, IsClassOfBoundedExponentCharacter (ptV Mt (pt Mt P hP).v) a χ := fun a ha => by
    rw [e1, e0] at ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨χ₀, m₀, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨c₀, z, hz, nz⟩ := b0 χ₀ m₀
    refine ⟨BaseChangeAndInduction.cU ε.symm χ₀, ?_, ⟨z, hz, fun u => ?_⟩, BaseChangeAndInduction.pull_character_class _⟩
    · exact c₀.comp (Continuous.units_map _ te.symm.cont)
    · rw [← BaseChangeAndInduction.nu_pull te.symm z]
      exact nz _
  have cμ := BaseChangeAndInduction.continuous_heckeChar_localChar Q (pt Mt P hP).v
  have d0 : 0 < dm (localComponentClass Ψ (pt Mt P hP).v) := by rw [(S.glob Mt n Ψ _ hn).2.2.2.1]; exact hn
  have g2 : ∀ a ∈ isobaricSupport {cf Ψ hn} (pt Mt P hP).v, ∃ χ, IsClassOfBoundedExponentCharacter (ptV Mt (pt Mt P hP).v) a χ := fun a ha => by
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅] at ha
    have m2 : tw (lch Q (pt Mt P hP).v) a ∈ isobaricSupport C (pt Mt P hP).v := Multiset.mem_bind.2 ⟨_, m, by
      show _ ∈ supp (localComponentClass (Ψ.tw Q) (pt Mt P hP).v)
      rw [BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_twist, BaseChangeAndInduction.supp_tw cμ d0]
      exact Multiset.mem_map_of_mem _ ha⟩
    obtain ⟨χ, hχ⟩ := g1 _ m2
    exact gc_tw cμ (BaseChangeAndInduction.norm_localCharacter_eq_one uQ _) hχ
  obtain ⟨X', pv⟩ := exists_principalSeries_of_support hP g2
  exact ⟨X', (kb2.isUnlinkedPrincipalSeries_iff_isobaric hn).2 (unlinkedIsobaric_of_isobaricPrincipalSeriesAt pv)⟩

lemma hook_mat {r : ℕ} {β : SymplecticTransfer.Blocks n} {d : ℕ} (k : Fin r → ℕ) (hd : d ≤ r) (need : Fin r → ℕ)
    (hneed : ∀ j : Fin r, need j + (if (j : ℕ) < d then 1 else 0) = k j + 1) (hr : β.r = (∑ j, need j) + 1)
    (s0 : AutomorphicTensorProduct.sz β 0 = d) (s1 : ∀ i : Fin β.r, 0 < (i : ℕ) → AutomorphicTensorProduct.sz β i = 1) :
    ∃ N : Fin r → Finset (Fin β.r), (∀ j, (N j).card = k j + 1) ∧
      ∀ i : Fin β.r, (Finset.univ.filter fun j => i ∈ N j).card = AutomorphicTensorProduct.sz β i := by
  have hr0 : 0 < β.r := by omega
  let z0 : Fin β.r := ⟨0, hr0⟩
  let sc : Fin (∑ j, need j) → Fin β.r := fun x => ⟨x + 1, by omega⟩
  have sci : Function.Injective sc := fun a b e => Fin.ext (by simpa [sc] using e)
  let g : Fin (∑ j, need j) → Fin r := fun x => (finSigmaFinEquiv.symm x).1
  have fib : ∀ j, (Finset.univ.filter fun x => g x = j).card = need j := fun j => by
    have : (Finset.univ.filter fun x => g x = j) = (Finset.univ : Finset (Fin (need j))).map
        ⟨fun y => finSigmaFinEquiv ⟨j, y⟩, fun a b e => by simpa using e⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro rfl
        exact ⟨(finSigmaFinEquiv.symm x).2, by simp [g]⟩
      · rintro ⟨y, rfl⟩
        simp [g]
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let N : Fin r → Finset (Fin β.r) := fun j => (if (j : ℕ) < d then {z0} else ∅) ∪ (Finset.univ.filter fun x => g x = j).image sc
  have z0n : ∀ x, z0 ≠ sc x := fun x e => by simpa [z0, sc, Fin.ext_iff] using e
  refine ⟨N, fun j => ?_, fun i => ?_⟩
  · have dj : Disjoint (if (j : ℕ) < d then ({z0} : Finset (Fin β.r)) else ∅) ((Finset.univ.filter fun x => g x = j).image sc) := by
      split_ifs
      · simp only [Finset.disjoint_singleton_left, Finset.mem_image, not_exists, not_and]
        exact fun x _ e => z0n x e.symm
      · simp
    rw [Finset.card_union_of_disjoint dj, Finset.card_image_of_injective _ sci, fib, ← hneed j]
    split_ifs <;> simp [add_comm]
  · by_cases hi : (i : ℕ) = 0
    · have ei : i = z0 := Fin.ext hi
      have : (Finset.univ.filter fun j => i ∈ N j) = Finset.univ.filter fun j : Fin r => (j : ℕ) < d := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, N, ei, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (h | ⟨x, -, e⟩)
          · by_contra c
            simp [c] at h
          · exact absurd e.symm (z0n x)
        · intro h
          left
          simp [h]
      rw [this, show (AutomorphicTensorProduct.sz β i) = d by rw [ei, show ((z0 : Fin β.r) : ℕ) = 0 from rfl]; exact s0]
      have e2 : (Finset.univ.filter fun j : Fin r => (j : ℕ) < d) = (Finset.range d).attachFin fun m hm => by
          have := Finset.mem_range.1 hm; omega := by
        ext a
        simp
      rw [e2, Finset.card_attachFin, Finset.card_range]
    · have hx : (i : ℕ) - 1 < ∑ j, need j := by have := i.2; omega
      let y : Fin (∑ j, need j) := ⟨i - 1, hx⟩
      have ei : i = sc y := Fin.ext (by simp [sc, y]; omega)
      have : (Finset.univ.filter fun j => i ∈ N j) = {g y} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, N, ei, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro (h | ⟨x, hx', e⟩)
          · split_ifs at h with c0
            · exact absurd (Finset.mem_singleton.1 h).symm (z0n y)
            · simp at h
          · rw [← sci e]; exact hx'.symm
        · rintro rfl
          exact .inr ⟨y, rfl, rfl⟩
      rw [this, Finset.card_singleton, s1 i (Nat.pos_of_ne_zero hi)]
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {c n e : ℕ} {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField Mt] [NumberField L₂] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ θ' : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w w' : Fin c → ℤ} {D X : Set (Ideal Zb)}
  {W W' : Rep c (Ol l)} {χ χ' : Cusp M (Fin 1)} {B B' : Cusp L (Fin (n * c))} {A' : Cusp L (Fin n)} {ρ ρ' : Rep n (Ol l)}

lemma str_pull {x y : WeilDeligneTheory.Pt} {ε : x.K ≃+* y.K} (te : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso ε) (a : ℂ) (k : ℕ) :
    (AutomorphicTensorProduct.str (ch (nu x a), k)).map (pull ε.symm.toRingHom) = AutomorphicTensorProduct.str (ch (nu y a), k) := by
  simp only [AutomorphicTensorProduct.str, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun i _ => ?_
  rw [BaseChangeAndInduction.twist_charClass, ← BaseChangeAndInduction.nu_add, BaseChangeAndInduction.pull_character_class, BaseChangeAndInduction.nu_pull te.symm, BaseChangeAndInduction.twist_charClass, ← BaseChangeAndInduction.nu_add]

lemma segment_map_twist_normPower {y : WeilDeligneTheory.Pt} (a b : ℂ) (k : ℕ) : (AutomorphicTensorProduct.str (ch (nu y a), k)).map (tw (nu y b)) = AutomorphicTensorProduct.str (ch (nu y (b + a)), k) := by
  rw [← AutomorphicTensorProduct.str_tw]
  show AutomorphicTensorProduct.str (tw (nu y b) (ch (nu y a)), k) = _
  rw [BaseChangeAndInduction.twist_charClass, ← BaseChangeAndInduction.nu_add]

lemma isUnlinkedSegmentProduct_of_support_sum {K K' : Fld} [NumberField K] [NumberField K'] {N : ℕ} (S : da.Sp) {ψ : Cusp K' (Fin n)} {b : Cusp K (Fin N)} (hN : 0 < N)
    {v : AutomorphicTensorProduct.Pl K} {u : AutomorphicTensorProduct.Pl K'} {ε : (ptV K v).K ≃+* (ptV K' u).K} (te : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso ε) {Mg : Multiset (Cl (ptV K' u) × ℕ)}
    (sm : AutomorphicTensorProduct.Sm Mg) (hS : supp (localComponentClass ψ u) = Mg.bind AutomorphicTensorProduct.str) {zf : Cl (ptV K' u) × ℕ → ℂ} (hz : ∀ p ∈ Mg, p.1 = ch (nu _ (zf p)))
    {z : Fin c → ℂ} (nz : ∀ j a, ‖(nu (ptV K' u) (z j) a : ℂ)‖ = 1)
    (eB : (supp (localComponentClass b v)).map (pull ε.symm.toRingHom) = ∑ j, (supp (localComponentClass ψ u)).map (tw (nu _ (z j)))) :
    AutomorphicTensorProduct.IsUnlinkedSegmentProduct (localComponentClass b v) (∑ j, Mg.map fun p => (ch (nu (ptV K v) (z j + zf p)), p.2)) := by
  obtain ⟨-, -, G, d, gp, -⟩ := S.glob K N b v hN
  refine (AutomorphicTensorProduct.segment_first_statement_holds _ _ _ G (d.symm ▸ hN) gp).2.2.1 _ (fun p' hp' => ?_) (Multiset.map_injective (BaseChangeAndInduction.pull_inj ε.symm) ?_)
  · obtain ⟨j, -, m⟩ := Multiset.mem_sum.1 hp'
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨-, t, ht, ht'⟩ := sm p hp
    rw [hz p hp] at ht
    refine ⟨BaseChangeAndInduction.cuspidal_charClass (WeilDeligneTheory.E.continuous_normQuasicharacter _), _, kb2.exponent_normPowerChar _, ?_⟩
    have r0 : (z j).re = 0 := by
      have := kb.re_eq (ptV K' u) (z := z j) (z' := 0) fun a => by rw [nz j a]; simp [BaseChangeAndInduction.nu_zero]
      simpa using this
    rw [Complex.add_re, r0, zero_add, AutomorphicTensorProduct.TensorLocalData.re_eq_of_hasCentralExponent_character ht]
    exact ht'
  · rw [eB, hS, da.multiset_bind_finset_sum₄, da.multiset_map_finset_sum₂₃]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Multiset.map_bind, Multiset.bind_map, Multiset.map_bind]
    refine Multiset.bind_congr fun p hp => ?_
    rw [str_pull te]
    conv_lhs => rw [show p = (ch (nu _ (zf p)), p.2) from Prod.ext (hz p hp) rfl]
    exact segment_map_twist_normPower _ _ _

lemma card_sum {α β : Type*} (Mg : Multiset α) (f : Fin c → α → β) : Multiset.card (∑ j, Mg.map (f j)) = c * Multiset.card Mg := by
  have : ∀ s : Finset (Fin c), Multiset.card (∑ j ∈ s, Mg.map (f j)) = s.card * Multiset.card Mg := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Multiset.card_add, ih, Multiset.card_map, Finset.card_insert_of_notMem hi]
      ring
  simpa using this Finset.univ

theorem hook_psi (S : da.Sp) (hUp : K.Up) (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hn : 0 < n)
    (hnc : 0 < n * c) (h : L ≤ Mt) (tLM : FieldTower₃ L Mt) {C : Isob Mt} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) {κ : Hecke Mt}
    (uκ : BaseChangeAndInduction.UH κ) (bκ : IsWeakBaseChangeOf χ κ.cusp) {Ψ : Cusp Mt (Fin n)} (uΨ : Ψ.Unitary) (eC : C = ∑ j, AutomorphicTensorProduct.twI (kj κ σ j) {cf Ψ hn})
    {P : Ideal Zb} (hP : P.IsMaximal) (hD : P ∉ D) (sp : loc L P ≤ Gal Mt) {s : ℕ} {b : Fin (s + 1) → ℕ} {d : ℕ} (pf : HasParahoricFixedVector B P b)
    (hd : 0 < d) (cd : c * d ≤ b 0) : HasHookParahoricFixedVector Ψ P d := by
  have har := x.har
  have hc : 0 < c := har.odd.pos
  obtain ⟨hP2, β, hr, hbz, fB⟩ := pf
  obtain rfl := Subsingleton.elim hP hP2
  set v := (pt L P hP).v with hv
  set u := (pt Mt P hP).v with hu'
  obtain ⟨ε, te, g⟩ := da.support_baseChange_tower_of_split S tLM h P hP sp
  have uj : ∀ j, BaseChangeAndInduction.UH (kj κ σ j) := fun j x => uκ _
  have un : ∀ j, ∃ z, lch (kj κ σ j) u = nu _ z := fun j => SimpleTraceFormula.Glob.unr_nu (ptV Mt u) (lch (kj κ σ j) u) fun y hy =>
    (LocalCoefficients.BaseChangeRankOne.one_loc _ u).sph.1 (kj_spherical_of_notMem hUp S x (κ.unitary_iff.2 uκ) bκ hP hD j) y (kb.norm_one hy)
  choose z hz using un
  have nz : ∀ j a, ‖(nu (ptV Mt u) (z j) a : ℂ)‖ = 1 := fun j a => by rw [← hz]; exact BaseChangeAndInduction.norm_localCharacter_eq_one (uj j) _ _
  have e1 := g _ _ (kb3.unitary_singleton_of_unitary hnc x.w0.1.1) uC bC
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅] at e1
  have e2 : isobaricSupport C u = ∑ j, (supp (localComponentClass Ψ u)).map (tw (nu _ (z j))) := by
    rw [eC, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_isobaricTwist, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅, hz]
  have eB : (supp (localComponentClass B v)).map (pull ε.symm.toRingHom) = ∑ j, (supp (localComponentClass Ψ u)).map (tw (nu _ (z j))) := e1.symm.trans e2
  obtain ⟨gB, -, -, -, -, -, -, -, -, -, -, iB, -⟩ := S.glob L _ B v hnc
  obtain ⟨gA, -, GA, dA, pA, -, -, -, -, -, -, iA, -⟩ := S.glob Mt n Ψ u hn
  have fB' := kb.fixes_mono (kb.iwahori_le_parahoric₃ v β) fB
  have uA : BaseChangeAndInduction.UnrS (supp (localComponentClass Ψ u)) := fun a ha => by
    have m1 : tw (nu (ptV Mt u) (z ⟨0, hc⟩)) a ∈ ∑ j, (supp (localComponentClass Ψ u)).map (tw (nu _ (z j))) :=
      Multiset.mem_sum.2 ⟨⟨0, hc⟩, Finset.mem_univ _, Multiset.mem_map_of_mem _ ha⟩
    rw [← eB] at m1
    obtain ⟨y, hy, ey⟩ := Multiset.mem_map.1 m1
    obtain ⟨t, rfl⟩ := iB.2 fB' y hy
    rw [BaseChangeAndInduction.pull_character_class, BaseChangeAndInduction.nu_pull te.symm] at ey
    refine ⟨-z ⟨0, hc⟩ + t, ?_⟩
    have := congrArg (tw (nu (ptV Mt u) (z ⟨0, hc⟩))⁻¹) ey
    rw [BaseChangeAndInduction.tw_inv, BaseChangeAndInduction.twist_charClass, ← BaseChangeAndInduction.nu_neg, ← BaseChangeAndInduction.nu_add] at this
    exact this.symm
  have fA := iA.1 uA
  obtain ⟨Mg, s₀, sm⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global S.glob S.exp Mt (cf Ψ hn) u uΨ
  have hS : supp (localComponentClass Ψ u) = Mg.bind AutomorphicTensorProduct.str := ((AutomorphicTensorProduct.segment_first_statement_holds _ _ _ GA (dA.symm ▸ hn) pA).2.1 Mg s₀).1
  let zf : Cl (ptV Mt u) × ℕ → ℂ := fun p => if hz : ∃ z, p.1 = ch (nu _ z) then hz.choose else 0
  have hzf : ∀ p ∈ Mg, p.1 = ch (nu _ (zf p)) := fun p hp => by
    simp only [zf, dif_pos (kb2.eq_ch_nu_of_unrS_bind_str hS uA hp)]; exact (kb2.eq_ch_nu_of_unrS_bind_str hS uA hp).choose_spec
  have hMB := isUnlinkedSegmentProduct_of_support_sum S hnc te sm hS hzf nz eB
  obtain ⟨r, k, l₁, e₁⟩ := da.segL_of gA s₀
  obtain ⟨r', k', l₂, e₂⟩ := da.segL_of gB hMB
  have c1 : Multiset.card Mg = r := by simpa using congrArg Multiset.card e₁
  have c2 : r' = c * r := by
    have t := (Multiset.card_map _ _).symm.trans (congrArg Multiset.card e₂)
    rw [card_sum, c1] at t
    simpa using t.symm
  obtain ⟨Nm, -, n2⟩ := (AutomorphicTensorProduct.iwahori_segment_product_holds L v (n * c) r' _ _ β hnc gB l₂ fB').1 fB
  have hr0 : 0 < β.r := by omega
  have b0 : b 0 ≤ r' := by
    have t1 := hbz 0
    have t2 := n2 ⟨0, hr0⟩
    have t3 : (Finset.univ.filter fun j => (⟨0, hr0⟩ : Fin β.r) ∈ Nm j).card ≤ r' := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun j => (⟨0, hr0⟩ : Fin β.r) ∈ Nm j)
    rw [t2] at t3
    exact t1.symm.le.trans t3
  have dr : d ≤ r := Nat.le_of_mul_le_mul_left (cd.trans (b0.trans c2.le)) hc
  have sumk : ∑ j, (k j + 1) = n := by
    have r1 := BaseChangeAndInduction.rk_supp (a := localComponentClass Ψ u) (by rw [dA]; exact hn)
    rw [dA] at r1
    have r2 : BaseChangeAndInduction.rk (supp (localComponentClass Ψ u)) = Multiset.card (supp (localComponentClass Ψ u)) := by
      have : ∀ a ∈ supp (localComponentClass Ψ u), dm a = 1 := fun a ha => by
        obtain ⟨t, rfl⟩ := uA a ha
        exact BaseChangeAndInduction.dim_charClass (WeilDeligneTheory.E.continuous_normQuasicharacter t)
      rw [BaseChangeAndInduction.rk, Multiset.map_congr rfl this, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
    rw [← r1, r2, hS, Multiset.card_bind]
    have : (Mg.map (Multiset.card ∘ AutomorphicTensorProduct.str)) = (Mg.map Prod.snd).map (· + 1) := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun p _ => by simp [AutomorphicTensorProduct.str]
    rw [this, e₁, Multiset.map_map]
    rfl
  have rn : r ≤ n := by
    rw [← sumk, Finset.sum_add_distrib]
    simp
  have dn : d ≤ n := dr.trans rn
  let need : Fin r → ℕ := fun j => k j + 1 - (if (j : ℕ) < d then 1 else 0)
  have hneed : ∀ j : Fin r, need j + (if (j : ℕ) < d then 1 else 0) = k j + 1 := fun j => by
    simp only [need]; split_ifs <;> omega
  have ind : ∑ j : Fin r, (if (j : ℕ) < d then 1 else 0) = d := by
    rw [Finset.sum_boole]
    have e2 : (Finset.univ.filter fun j : Fin r => (j : ℕ) < d) = (Finset.range d).attachFin fun m hm => by
        have := Finset.mem_range.1 hm; omega := by
      ext a
      simp
    rw [e2, Finset.card_attachFin, Finset.card_range]; simp
  have sn : ∑ j, need j + d = n := by
    rw [← sumk, ← ind, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hneed j
  have hk := kb.hook_hk n d hd dn
  obtain ⟨N, a1, a2⟩ := hook_mat (β := kb.hk n d hd dn) k dr need hneed (by show n - d + 1 = _; omega) hk.1 (fun i hi => by
    refine le_antisymm (hk.2 _ hi) (Finset.card_pos.2 ?_)
    obtain ⟨a, ha⟩ := (kb.hk n d hd dn).surj i
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [ha]⟩⟩)
  exact ⟨hP, kb.hk n d hd dn, hk, (AutomorphicTensorProduct.iwahori_segment_product_holds Mt u n r _ _ _ hn gA l₁ fA).2 ⟨N, a1, a2⟩⟩
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {c n e : ℕ} {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField Mt] [NumberField L₂] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ θ' : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w w' : Fin c → ℤ} {D X : Set (Ideal Zb)}
  {W W' : Rep c (Ol l)} {χ χ' : Cusp M (Fin 1)} {B B' : Cusp L (Fin (n * c))} {A' : Cusp L (Fin n)} {ρ ρ' : Rep n (Ol l)}

theorem galoisChar_eq_one_of_twist_fixes_type (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hn : 0 < n)
    (h : L ≤ Mt) (tLM : FieldTower₃ L Mt) {Am : Isob Mt} (uAm : AutomorphicTensorProduct.Unit Am) (bAm : WBC h {cf A' hn} Am) {P : Ideal Zb} (hPD : P ∈ D)
    (hP : P.IsMaximal) {a₁ : Cl (ptV Mt (pt Mt P hP).v)} (sa : isobaricSupport Am (pt Mt P hP).v = {a₁}) (cua : Cu a₁)
    {μ : BaseChangeAndInduction.Chr (ptV Mt (pt Mt P hP).v)} (cμ : Continuous μ) (stb : tw μ a₁ = a₁) {p : ℕ} (hp : p.Prime) (hpP : (p : Zb) ∈ P)
    (tp : ∀ g ∈ Ine P ⊓ Gal Mt, (chQ (pt Mt P hP) μ g) ^ p = 1) : ∀ g ∈ Ine P ⊓ Gal Mt, chQ (pt Mt P hP) μ g = 1 := by
  obtain ⟨e₀, ϑ, -, hty, htm, hord⟩ := x.ty P hPD
  obtain ⟨tmL, cop, ordL, K₁, _, h₁, hn₁, A₁, t₁, i₁, u₁, b₁, ps⟩ := hty
  obtain ⟨K₂, _, h₂, A₂, t₂, i₂, u₂, b₂, ps₂⟩ := k2 S B2 x.har.fdL tLM h h₁ t₁ i₁ uAm u₁ bAm b₁ ps
  obtain ⟨r, -, key⟩ := inertial_character_of_stabilising_twist S B2 hP uAm sa cua cμ stb h₂ t₂ i₂ u₂ b₂ ps₂ hn
  intro g hg
  have tor : ∀ y : ℕ, ((ϑ g ^ y : ℂˣ) : ℂ) ^ e₀ = 1 := fun y => by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, htm.2.2.1 g hg, one_pow, Units.val_one]
  have hcop : e₀.Coprime p := Nat.Coprime.coprime_dvd_right (hi.prime_dvd_qq₂ hP hp hpP) cop
  exact hi.dist_core hcop hp.pos (by simpa using tor 1) (tor _) (tp g hg) (one_pow _) (by
    rw [mul_one, mul_comm]; exact key g hg)

theorem top_rel (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hUp : K.Up) (hLo : K.Lo)
    (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hn : 0 < n) (hnc : 0 < n * c) (h : L ≤ Mt)
    (tLM : FieldTower₃ L Mt) {C C' Am : Isob Mt} (uC : AutomorphicTensorProduct.Unit C) (uC' : AutomorphicTensorProduct.Unit C') (uAm : AutomorphicTensorProduct.Unit Am)
    (bC : WBC h {cf B hnc} C) (bC' : WBC h {cf B' hnc} C') (bAm : WBC h {cf A' hn} Am) {κ κ' : Hecke Mt} (uκ : BaseChangeAndInduction.UH κ)
    (bκ : IsWeakBaseChangeOf χ κ.cusp) (uκ' : BaseChangeAndInduction.UH κ') (aκ' : IsAttachedIntegerExponent κ'.cusp ι e' (c1 θ')) (bκ' : IsWeakBaseChangeOf χ' κ'.cusp) {Ψ : Cusp Mt (Fin n)}
    (eC : C = ∑ j, AutomorphicTensorProduct.twI (kj κ σ j) {cf Ψ hn}) {P : Ideal Zb} (hPD : P ∈ D) (hPX : P ∉ X) (hP : P.IsMaximal)
    (cψ : Cu (localComponentClass Ψ (pt Mt P hP).v)) :
    ∃ (a₁ : Cl (ptV Mt (pt Mt P hP).v)) (z : ℂ), isobaricSupport Am (pt Mt P hP).v = {a₁} ∧ Cu a₁ ∧ localComponentClass Ψ (pt Mt P hP).v = tw (nu _ z) a₁ := by
  have har := x.har
  have hc : 0 < c := har.odd.pos
  have hθ := c1_hom x.fil.att.1
  obtain ⟨a₁, z, sa, cua, dA, nz, eS, -⟩ := sup_at' S B2 hUp hLo x hn hnc h tLM uC uC' uAm bC bC' bAm uκ' aκ' bκ' hPD hPX hP
  have eS2 : isobaricSupport C (pt Mt P hP).v = Finset.univ.val.map fun i => tw (lch (kj κ σ i) (pt Mt P hP).v) (localComponentClass Ψ (pt Mt P hP).v) := by
    rw [eC, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_finset_sum]
    simp only [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_isobaricTwist, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅]
    have : supp (localComponentClass (cf Ψ hn).f (pt Mt P hP).v) = {(localComponentClass Ψ (pt Mt P hP).v)} := cψ.supp
    simp only [this, Multiset.map_singleton]
    exact sum_single _ _
  obtain ⟨π, hπ⟩ := da.ex_equiv (eS2.symm.trans eS)
  let μ : Fin c → BaseChangeAndInduction.Chr (ptV Mt (pt Mt P hP).v) := fun i => lch (kj κ σ i) (pt Mt P hP).v
  let μ' : Fin c → BaseChangeAndInduction.Chr (ptV Mt (pt Mt P hP).v) := fun i => lch (kj κ' σ i) (pt Mt P hP).v
  let ν : BaseChangeAndInduction.Chr (ptV Mt (pt Mt P hP).v) := nu _ z
  have cm : ∀ i, Continuous (μ i) := fun i => BaseChangeAndInduction.continuous_heckeChar_localChar _ _
  have cm' : ∀ i, Continuous (μ' i) := fun i => BaseChangeAndInduction.continuous_heckeChar_localChar _ _
  have cν : Continuous ν := BaseChangeAndInduction.nu_cont z
  let ω : Fin c → BaseChangeAndInduction.Chr (ptV Mt (pt Mt P hP).v) := fun i => (μ i)⁻¹ * (ν * μ' (π i))
  have cω : ∀ i, Continuous (ω i) := fun i =>
    (show Continuous fun x => ((μ i) x)⁻¹ * (ν x * μ' (π i) x) from (cm i).inv.mul (cν.mul (cm' _)))
  have hω : ∀ i, (localComponentClass Ψ (pt Mt P hP).v) = tw (ω i) a₁ := fun i => by
    have := congrArg (tw (μ i)⁻¹) (hπ i)
    rw [BaseChangeAndInduction.tw_inv, BaseChangeAndInduction.tw_tw, BaseChangeAndInduction.tw_tw] at this
    have e0 : ω i = (μ i)⁻¹ * nu _ z * lch (kj κ' σ (π i)) (pt Mt P hP).v := MonoidHom.ext fun a => by simp [ω, ν, μ', mul_assoc]
    rw [e0]
    exact this.symm
  let T : Fin c → G → ℂ := fun i g => ι ((θ ((σ i)⁻¹ * g * σ i) : Ol l) : Ql l)
  have hw := x.fil.wild P hPD
  obtain ⟨p, hp, hpP, cop, hθp, -⟩ := hw.2.2
  have hl : ∀ g ∈ Gal L₂, (l : Zb) ∉ g • P := fun g hg =>
    x.dv.ne _ (x.dv.inv P hPD g (harrisFields_mem_gal_maximalReal har (Gal_anti (hi.le2 har) hg)))
  have a1 : ∀ i, ∀ g ∈ Ine P ⊓ Gal Mt, chQ (pt Mt P hP) (μ i) g = T i g := fun i g hg =>
    inertial_character_kj hUp har x.fil (κ.unitary_iff.2 uκ) bκ S hP hl i hg
  have a2 : ∀ i, ∀ g ∈ Ine P ⊓ Gal Mt, chQ (pt Mt P hP) (μ' i) g = T i g := fun i g hg => by
    have := inertial_character_kj hUp har x.fil' (κ'.unitary_iff.2 uκ') bκ' S hP hl i hg
    have hg' := Subgroup.mem_inf.1 hg
    have s := Gal_anti (hi.le2 har) (har.mem i).1
    have ee : θ' ((σ i)⁻¹ * g * σ i) = θ ((σ i)⁻¹ * g * σ i) :=
      (x.eqθ P hPD _ (inv_mem s) _ (Subgroup.mem_inf.2 ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.2 (by simpa [mul_assoc] using hg'.1),
        by simpa using har.nor _ (harrisFields_mem_gal_maximalReal har (inv_mem s)) _ hg'.2⟩)).symm
    rw [ee] at this
    exact this
  have tp : ∀ i, ∀ g ∈ Ine P ⊓ Gal Mt, (T i g) ^ p = 1 := fun i g hg => th_p har hθ hw hθp i hg
  have t0 : ∀ i g, T i g ≠ 0 := fun i g h0 =>
    (θ ((σ i)⁻¹ * g * σ i)).ne_zero (Subtype.ext (ι.injective (h0.trans (map_zero _).symm)))
  have comparison_identity : ∀ g ∈ Ine P ⊓ Gal Mt, chQ (pt Mt P hP) ν g = 1 := fun g hg => by
    show chQ (pt Mt P hP) (nu (ptV Mt (pt Mt P hP).v) z) g = 1
    rw [← kb.nu_eq]
    exact kb.chQ_nu_inertia_eq_one _ z g hg
  have eR : ∀ i, ∀ g ∈ Ine P ⊓ Gal Mt, T i g * chQ (pt Mt P hP) (ω i) g = T (π i) g := fun i g hg => by
    have e0 : μ i * ω i = ν * μ' (π i) := MonoidHom.ext fun a => by simp [ω]
    have m1 := da.localCharacterOnGalois_mul hP (μ i) (ω i) g
    have m2 := da.localCharacterOnGalois_mul hP ν (μ' (π i)) g
    rw [e0, m2] at m1
    have m3 : chQ (pt Mt P hP) ν g * chQ (pt Mt P hP) (μ' (π i)) g = chQ (pt Mt P hP) (μ i) g * chQ (pt Mt P hP) (ω i) g := m1
    rw [comparison_identity g hg, one_mul, a2 _ g hg, a1 i g hg] at m3
    exact m3.symm
  have tR : ∀ i, ∀ g ∈ Ine P ⊓ Gal Mt, (chQ (pt Mt P hP) (ω i) g) ^ p = 1 := fun i g hg => by
    have := congrArg (· ^ p) (eR i g hg)
    simp only [mul_pow, tp i g hg, tp (π i) g hg, one_mul] at this
    exact this
  have cst : ∀ i j, ∀ g ∈ Ine P ⊓ Gal Mt, chQ (pt Mt P hP) (ω i) g = chQ (pt Mt P hP) (ω j) g := fun i j g hg => by
    have stb : tw ((ω i)⁻¹ * ω j) a₁ = a₁ := by
      rw [← BaseChangeAndInduction.tw_tw, ← hω j, hω i, BaseChangeAndInduction.tw_inv]
    have cD : Continuous ((ω i)⁻¹ * ω j) := (show Continuous fun x => ((ω i) x)⁻¹ * ω j x from (cω i).inv.mul (cω j))
    have mD : ∀ g ∈ Ine P ⊓ Gal Mt, chQ (pt Mt P hP) (ω j) g =
        chQ (pt Mt P hP) (ω i) g * chQ (pt Mt P hP) ((ω i)⁻¹ * ω j) g := fun g hg => by
      have e0 : ω i * ((ω i)⁻¹ * ω j) = ω j := MonoidHom.ext fun a => by simp
      have := da.localCharacterOnGalois_mul hP (ω i) ((ω i)⁻¹ * ω j) g
      rw [e0] at this
      exact this
    have r0 : ∀ i, ∀ g ∈ Ine P ⊓ Gal Mt, chQ (pt Mt P hP) (ω i) g ≠ 0 := fun i g hg h0 => by
      have := tR i g hg
      rw [h0, zero_pow hp.ne_zero] at this
      exact zero_ne_one this
    have D1 := galoisChar_eq_one_of_twist_fixes_type S B2 x hn h tLM uAm bAm hPD hP sa cua cD stb hp hpP (fun g hg => by
      have t1 := congrArg (· ^ p) (mD g hg)
      simp only [mul_pow, tR i g hg, tR j g hg, one_mul] at t1
      exact t1.symm)
    rw [mD g hg, D1 g hg, mul_one]
  have i0 : Fin c := ⟨0, hc⟩
  have R1 : ∀ g ∈ Ine P ⊓ Gal Mt, chQ (pt Mt P hP) (ω i0) g = 1 := fun g hg => by
    have pr : (∏ i, T i g) * (chQ (pt Mt P hP) (ω i0) g) ^ c = ∏ i, T i g := by
      have e1 := Equiv.prod_comp π (fun j => T j g)
      have e2 : ∏ i, T (π i) g = ∏ i, (T i g * chQ (pt Mt P hP) (ω i0) g) :=
        Finset.prod_congr rfl fun i _ => by rw [← eR i g hg, cst i i0 g hg]
      rw [e2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e1
      exact e1
    have n0 : (∏ i, T i g) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => t0 i g
    have x1 : (chQ (pt Mt P hP) (ω i0) g) ^ c = 1 := mul_left_cancel₀ n0 (by rw [pr, mul_one])
    have x2 := tR i0 g hg
    have := pow_gcd_eq_one.2 ⟨x2, x1⟩
    rwa [show p.gcd c = 1 from cop, pow_one] at this
  have h1 := (kb.chQ_inertia_trivial_iff_units (pt Mt P hP) (ω i0)).1 R1
  obtain ⟨z', hz'⟩ := SimpleTraceFormula.Glob.unr_nu (ptV Mt (pt Mt P hP).v) (ω i0) fun y hy => h1 y (kb.norm_one hy)
  exact ⟨a₁, z', sa, cua, (hω i0).trans (by rw [hz'])⟩
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
variable {K K' a a' Kt : Fld} [NumberField K] [NumberField K'] [NumberField a] [NumberField a'] [NumberField Kt]

lemma artin_local_reciprocity_apply {ξ : Gal K →* ℂˣ} {η : Hecke K} (hc : Continuous ξ) (ha : AutomorphicRepresentationsGL.IsArt ξ η) {P : Ideal Zb} (hP : P.IsMaximal)
    (w : (pt K P hP).W) (hw : (w : G) ∈ Gal K) : η.loc (pt K P hP).v (WeilDeligneTheory.weilReciprocityMap (pt K P hP) w) = ξ ⟨w, hw⟩ := by
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply, ha]
  exact WeilDeligneTheory.F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity hc (pt K P hP).v P hP (pt K P hP).ov w ⟨w, hw⟩ _ rfl (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion _ _)

lemma W_gal {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ (pt K P hP).W) : g ∈ Gal K := ((WeilDeligneTheory.weil.le (pt K P hP)).2 hg).2

lemma lch_restriction_eq_cN (le : K ≤ K') {ξ : Gal K →* ℂˣ} {ξ' : Gal K' →* ℂˣ} {η : Hecke K} {η' : Hecke K'} (hc : Continuous ξ) (hc' : Continuous ξ')
    (ha : AutomorphicRepresentationsGL.IsArt ξ η) (ha' : AutomorphicRepresentationsGL.IsArt ξ' η') (e : ∀ (g : Gal K') (hg : (g : G) ∈ Gal K), ξ' g = ξ ⟨g, hg⟩) {P : Ideal Zb}
    (hP : P.IsMaximal) : lch η' (pt K' P hP).v = cN le (pt K' P hP).v (lch η (pt K P hP).v) := by
  refine MonoidHom.ext fun z => ?_
  obtain ⟨w, rfl⟩ := LocalCoefficients.Loc.WeilGroupRankOne.rc.surj (pt K' P hP) z
  have hw' := W_gal (K := K') hP w.2
  have l := LocalCoefficients.BaseChangeRankOne.lePt le P hP
  have hw : (w : G) ∈ (pt K P hP).W := ((LocalCoefficients.wlf.weil.sub _ _ l).1.le w.2).1
  refine Units.ext ?_
  have a1 := DefiniteUnitaryGroup.weilCharacter_apply (x := pt K' P hP) (lch η' (pt K' P hP).v) w
  have a2 := DefiniteUnitaryGroup.weilCharacter_apply (x := pt K' P hP) (kb2.nc le P hP (lch η (pt K P hP).v)) w
  have a3 := kb2.galoisChar_compNorm_apply_weil le P hP (lch η (pt K P hP).v) w.2
  have a4 := DefiniteUnitaryGroup.weilCharacter_apply (x := pt K P hP) (lch η (pt K P hP).v) ⟨w, hw⟩
  have a5 := artin_local_reciprocity_apply hc ha hP ⟨w, hw⟩ (Gal_anti le hw')
  have a6 := artin_local_reciprocity_apply hc' ha' hP w hw'
  calc ((lch η' (pt K' P hP).v (WeilDeligneTheory.weilReciprocityMap (pt K' P hP) w) : ℂˣ) : ℂ) = ((ξ' ⟨w, hw'⟩ : ℂˣ) : ℂ) := congrArg _ a6
    _ = ((ξ ⟨w, Gal_anti le hw'⟩ : ℂˣ) : ℂ) := by rw [e ⟨w, hw'⟩ (Gal_anti le hw')]
    _ = ((lch η (pt K P hP).v (WeilDeligneTheory.weilReciprocityMap (pt K P hP) ⟨w, hw⟩) : ℂˣ) : ℂ) := congrArg _ a5.symm
    _ = chQ (pt K P hP) (lch η (pt K P hP).v) w := a4.symm
    _ = chQ (pt K' P hP) (kb2.nc le P hP (lch η (pt K P hP).v)) w := a3.symm
    _ = _ := a2

lemma ext_char (N : da.Nor a Kt) (cm : ∀ x ∈ Gal a, ∀ y ∈ Gal a, x * y * x⁻¹ * y⁻¹ ∈ Gal Kt) (h1 : a ≤ a') (h2 : a' ≤ Kt)
    (ξ' : Gal a' →* ℂˣ) (tr : ∀ g : Gal a', (g : G) ∈ Gal Kt → ξ' g = 1) :
    ∃ ξ : Gal a →* ℂˣ, (∀ g : Gal a, (g : G) ∈ Gal Kt → ξ g = 1) ∧ ∀ (g : Gal a') (hg : (g : G) ∈ Gal a), ξ' g = ξ ⟨g, hg⟩ := by
  let Nn : Subgroup (Gal a) := (Gal Kt).subgroupOf (Gal a)
  have nn : Nn.Normal := ⟨fun n hn g => Subgroup.mem_subgroupOf.2 (N g g.2 n (Subgroup.mem_subgroupOf.1 hn))⟩
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional Kt
  letI : CommGroup (Gal a ⧸ Nn) := { (inferInstance : Group (Gal a ⧸ Nn)) with
    mul_comm := fun x y => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      refine (QuotientGroup.eq_iff_div_mem (N := Nn)).2 (Subgroup.mem_subgroupOf.2 ?_)
      have := cm x x.2 y y.2
      simpa [div_eq_mul_inv, mul_assoc] using this }
  have : Finite (Gal a ⧸ Nn) := inferInstance
  let A₁ : Subgroup (Gal a) := (Gal a').subgroupOf (Gal a)
  let ξ₁ : A₁ →* ℂˣ := ξ'.comp ⟨⟨fun g => ⟨g.1.1, Subgroup.mem_subgroupOf.1 g.2⟩, rfl⟩, fun _ _ => rfl⟩
  let f : A₁ →* Gal a ⧸ Nn := (QuotientGroup.mk' Nn).comp A₁.subtype
  have hk : f.rangeRestrict.ker ≤ ξ₁.ker := fun g hg => by
    rw [MonoidHom.ker_rangeRestrict] at hg
    have : (QuotientGroup.mk (g : Gal a) : Gal a ⧸ Nn) = 1 := hg
    have m := (QuotientGroup.eq_one_iff _).1 this
    exact tr _ (Subgroup.mem_subgroupOf.1 m)
  let ψ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨ξ₁, hk⟩
  obtain ⟨Φ, hΦ⟩ := MonoidHom.domRestrict_surjective ℂ f.range ψ
  refine ⟨Φ.comp (QuotientGroup.mk' Nn), fun g hg => ?_, fun g hg => ?_⟩
  · show Φ (QuotientGroup.mk g) = 1
    rw [(QuotientGroup.eq_one_iff g).2 (Subgroup.mem_subgroupOf.2 hg), map_one]
  · have m : (⟨g, hg⟩ : Gal a) ∈ A₁ := Subgroup.mem_subgroupOf.2 g.2
    have e1 : ψ (f.rangeRestrict ⟨_, m⟩) = ξ₁ ⟨_, m⟩ :=
      f.rangeRestrict.liftOfRightInverse_comp_apply _ _ ⟨ξ₁, hk⟩ _
    rw [← hΦ] at e1
    exact e1.symm
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
variable {K K' a a' Kt : Fld} [NumberField K] [NumberField K'] [NumberField a] [NumberField a'] [NumberField Kt]

lemma artin_localChar_mul_pow {ξ ξ₁ ξ₂ : Gal K →* ℂˣ} {Λ Λ₁ Λ₂ : Hecke K} (hc : Continuous ξ) (h₁ : Continuous ξ₁) (h₂ : Continuous ξ₂)
    (ha : AutomorphicRepresentationsGL.IsArt ξ Λ) (ha₁ : AutomorphicRepresentationsGL.IsArt ξ₁ Λ₁) (ha₂ : AutomorphicRepresentationsGL.IsArt ξ₂ Λ₂) {j : ℕ} (e : ξ = ξ₁ * ξ₂ ^ j) {P : Ideal Zb} (hP : P.IsMaximal) :
    lch Λ (pt K P hP).v = lch Λ₁ (pt K P hP).v * (lch Λ₂ (pt K P hP).v) ^ j := by
  refine MonoidHom.ext fun z => ?_
  obtain ⟨w, rfl⟩ := LocalCoefficients.Loc.WeilGroupRankOne.rc.surj (pt K P hP) z
  have hw := W_gal (K := K) hP w.2
  have a1 := artin_local_reciprocity_apply hc ha hP w hw
  have a2 := artin_local_reciprocity_apply h₁ ha₁ hP w hw
  have a3 := artin_local_reciprocity_apply h₂ ha₂ hP w hw
  have key : (lch Λ₁ (pt K P hP).v * (lch Λ₂ (pt K P hP).v) ^ j) (WeilDeligneTheory.weilReciprocityMap (pt K P hP) w) =
      Λ₁.loc (pt K P hP).v (WeilDeligneTheory.weilReciprocityMap (pt K P hP) w) * (Λ₂.loc (pt K P hP).v (WeilDeligneTheory.weilReciprocityMap (pt K P hP) w)) ^ j := by
    rw [MonoidHom.mul_apply, MonoidHom.pow_apply]; rfl
  rw [key]
  refine a1.trans ?_
  rw [a2, a3, e, MonoidHom.mul_apply, MonoidHom.pow_apply]

lemma artin_localChar_eq_one {Λ : Hecke K} {ξ : Gal K →* ℂˣ} (hc : Continuous ξ) (e : ξ = 1) (ha : AutomorphicRepresentationsGL.IsArt ξ Λ) {P : Ideal Zb} (hP : P.IsMaximal) :
    lch Λ (pt K P hP).v = 1 := by
  refine MonoidHom.ext fun z => ?_
  obtain ⟨w, rfl⟩ := LocalCoefficients.Loc.WeilGroupRankOne.rc.surj (pt K P hP) z
  show Λ.loc _ _ = 1
  rw [artin_local_reciprocity_apply hc ha hP w (W_gal (K := K) hP w.2), e]
  rfl

lemma single_bind {α β : Type*} {S : Multiset α} {F : α → Multiset β} {p : β} (hF : ∀ c ∈ S, F c ≠ 0) (h : S.bind F = {p}) : ∃ x, S = {x} := by
  have c1 := congrArg Multiset.card h
  rw [Multiset.card_bind, Multiset.card_singleton] at c1
  have le : Multiset.card S ≤ 1 := by
    have := Multiset.card_nsmul_le_sum (s := S.map (Multiset.card ∘ F)) (a := 1) (fun y hy => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
      exact Multiset.card_pos.2 (hF a ha))
    simp only [Multiset.card_map, smul_eq_mul, mul_one] at this
    exact this.trans c1.le
  have ne : S ≠ 0 := fun z => by
    rw [z] at h
    simp at h
  exact Multiset.card_eq_one.1 (le_antisymm le (Multiset.card_pos.2 ne))

lemma single_up (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (t : FieldTower₃ a' Kt) (h : a' ≤ Kt) {P : Ideal Zb} (hP : P.IsMaximal) {T : Isob a'} {Tm : Isob Kt}
    (uT : AutomorphicTensorProduct.Unit T) (uTm : AutomorphicTensorProduct.Unit Tm) (b : WBC h T Tm) {p : Cl (ptV Kt (pt Kt P hP).v)} (sp : isobaricSupport Tm (pt Kt P hP).v = {p}) :
    ∃ x, isobaricSupport T (pt a' P hP).v = {x} ∧ Cu x := by
  obtain ⟨F, f⟩ := kb2.exists_localBaseChange_tower S B2 t h (pt Kt P hP).v _ (ka.under_place_point h P hP)
  have e := f.sup _ _ uT uTm b
  rw [sp] at e
  have cuspCondition₂ := BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport T (pt a' P hP).v
  obtain ⟨x, hx⟩ := single_bind (S := isobaricSupport T (pt a' P hP).v) (F := F) (fun c hc z => by
    have := f.rk c (cuspCondition₂ c hc)
    rw [z] at this
    simp [BaseChangeAndInduction.rk] at this
    exact (cuspCondition₂ c hc).pos.ne this) e.symm
  exact ⟨x, hx, cuspCondition₂ x (by rw [hx]; simp)⟩
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
variable {K K' a a' Kt : Fld} [NumberField K] [NumberField K'] [NumberField a] [NumberField a'] [NumberField Kt]

def TwistData (a Kt : Fld) [NumberField a] {P : Ideal Zb} (hP : P.IsMaximal) (μ : BaseChangeAndInduction.Chr (ptV a (pt a P hP).v)) : Prop :=
  ∃ (ξ : Gal a →* ℂˣ) (Λ : Hecke a) (z : ℂ), Continuous ξ ∧ AutomorphicRepresentationsGL.IsArt ξ Λ ∧ (∀ g : Gal a, (g : G) ∈ Gal Kt → ξ g = 1) ∧
    μ = nu _ z * lch Λ (pt a P hP).v

lemma compNorm_mul {h : K ≤ K'} {v : AutomorphicTensorProduct.Pl K} {w : AutomorphicTensorProduct.Pl K'} (χ χ' : BaseChangeAndInduction.Chr (ptV K v)) : cN h w (χ * χ') = cN h w χ * cN h w χ' :=
  MonoidHom.ext fun _ => rfl

theorem down (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (t : FieldTower₃ K Kt) (h : K ≤ Kt) (N : da.Nor K Kt)
    (cm : ∀ x ∈ Gal K, ∀ y ∈ Gal K, x * y * x⁻¹ * y⁻¹ ∈ Gal Kt) {P : Ideal Zb} (hP : P.IsMaximal) {T T' : Isob K}
    {x y : Cl (ptV K (pt K P hP).v)} (uT : AutomorphicTensorProduct.Unit T) (uT' : AutomorphicTensorProduct.Unit T') (sT : isobaricSupport T (pt K P hP).v = {x})
    (sT' : isobaricSupport T' (pt K P hP).v = {y}) (cx : Cu x) (cy : Cu y) {Tm Tm' : Isob Kt} (uTm : AutomorphicTensorProduct.Unit Tm) (uTm' : AutomorphicTensorProduct.Unit Tm')
    (b : WBC h T Tm) (b' : WBC h T' Tm') {p p' : Cl (ptV Kt (pt Kt P hP).v)} (sp : isobaricSupport Tm (pt Kt P hP).v = {p})
    (sp' : isobaricSupport Tm' (pt Kt P hP).v = {p'}) {z : ℂ} (e : p = tw (nu _ z) p') :
    ∃ μ : BaseChangeAndInduction.Chr (ptV K (pt K P hP).v), TwistData K Kt hP μ ∧ x = tw μ y := by
  refine da.fieldTower_induction_bottom (Q := fun a _ h => da.Nor a Kt → (∀ x ∈ Gal a, ∀ y ∈ Gal a, x * y * x⁻¹ * y⁻¹ ∈ Gal Kt) →
      ∀ {T T' : Isob a} {x y : Cl (ptV a (pt a P hP).v)}, AutomorphicTensorProduct.Unit T → AutomorphicTensorProduct.Unit T' → isobaricSupport T (pt a P hP).v = {x} →
      isobaricSupport T' (pt a P hP).v = {y} → Cu x → Cu y → WBC h T Tm → WBC h T' Tm' →
      ∃ μ : BaseChangeAndInduction.Chr (ptV a (pt a P hP).v), TwistData a Kt hP μ ∧ x = tw μ y)
    (fun _ _ T T' x y uT uT' sT sT' cx cy b b' => ?_)
    (fun a a' _ _ _ _ d s σ η C h st u u' t ih N cm T T' x y uT uT' sT sT' cx cy b b' => ?_) t h N cm uT uT' sT sT' cx cy b b'
  · obtain rfl := da.weakBaseChange_unique₃ S uTm uT b (da.weakBaseChange_refl _ _)
    obtain rfl := da.weakBaseChange_unique₃ S uTm' uT' b' (da.weakBaseChange_refl _ _)
    obtain rfl : x = p := Multiset.singleton_inj.1 (sT.symm.trans sp)
    obtain rfl : y = p' := Multiset.singleton_inj.1 (sT'.symm.trans sp')
    obtain ⟨Λ, hΛ⟩ := AutomorphicRepresentationsGL.exists_artin_heckeCharacter ClassFieldsTheory.classFieldTheory_of_reciprocity (χ := (1 : Gal Kt →* ℂˣ)) continuous_const
    exact ⟨_, ⟨1, Λ, z, continuous_const, hΛ, fun _ _ => rfl, rfl⟩, by
      rw [artin_localChar_eq_one continuous_const rfl hΛ hP, show nu _ z * (1 : BaseChangeAndInduction.Chr (ptV Kt (pt Kt P hP).v)) = nu _ z from MonoidHom.ext fun _ => by simp]
      exact e⟩
  have hd := st.2.2.1
  obtain ⟨T₁, uT₁, b₁, -⟩ := S.bc a a' d s σ η C hd u u' T uT
  obtain ⟨T₁', uT₁', b₁', -⟩ := S.bc a a' d s σ η C hd u u' T' uT'
  obtain ⟨T₃, u₃, b₃⟩ := da.exists_weakBaseChange_of_fieldTower S t h T₁ uT₁
  obtain ⟨T₃', u₃', b₃'⟩ := da.exists_weakBaseChange_of_fieldTower S t h T₁' uT₁'
  obtain rfl := da.weakBaseChange_unique₃ S uTm u₃ b (da.weakBaseChange_trans S b₁ b₃)
  obtain rfl := da.weakBaseChange_unique₃ S uTm' u₃' b' (da.weakBaseChange_trans S b₁' b₃')
  obtain ⟨x', sx, cx'⟩ := single_up S B2 t h hP uT₁ uTm b₃ sp
  obtain ⟨y', sy, cy'⟩ := single_up S B2 t h hP uT₁' uTm' b₃' sp'
  obtain ⟨μ', ⟨ξ', Λ', z', hc', ha', tr', rfl⟩, ex'⟩ := ih (N.mono C.le) (fun x hx y hy => cm x (Gal_anti C.le hx) y (Gal_anti C.le hy))
    uT₁ uT₁' sx sy cx' cy' b₃ b₃'
  obtain ⟨ξ, trξ, ext⟩ := ext_char N cm C.le h ξ' tr'
  have hc : Continuous ξ := AutomorphicRepresentationsGL.cont_fin (N := Kt) inferInstance trξ
  obtain ⟨Λ, hΛ⟩ := AutomorphicRepresentationsGL.exists_artin_heckeCharacter ClassFieldsTheory.classFieldTheory_of_reciprocity hc
  have lc := lch_restriction_eq_cN C.le hc hc' hΛ ha' ext hP
  set μ : BaseChangeAndInduction.Chr (ptV a (pt a P hP).v) := nu _ z' * lch Λ (pt a P hP).v with hμ
  have cμ : Continuous μ := (show Continuous fun q => nu (ptV a (pt a P hP).v) z' q * lch Λ (pt a P hP).v q from
    (BaseChangeAndInduction.nu_cont z').mul (BaseChangeAndInduction.continuous_heckeChar_localChar _ _))
  have hw := ka.under_place_point C.le P hP
  have cNμ : cN C.le (pt a' P hP).v μ = nu _ z' * lch Λ' (pt a' P hP).v := by
    rw [hμ, compNorm_mul, BaseChangeAndInduction.characterCompNorm_nu hw, lc]
  by_cases spl : AutomorphicTensorProduct.SplitIn C.le (pt a P hP).v
  · obtain ⟨ε, hε⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd hw spl
    have e1 := ((S.locS a a' d s σ η C hd u u' T T₁ uT uT₁).2 b₁).1 _ _ ε hε
    have e2 := ((S.locS a a' d s σ η C hd u u' T' T₁' uT' uT₁').2 b₁').1 _ _ ε hε
    rw [sT, sx, Multiset.map_singleton] at e1
    rw [sT', sy, Multiset.map_singleton] at e2
    have e1' := Multiset.singleton_inj.1 e1
    have e2' := Multiset.singleton_inj.1 e2
    refine ⟨μ, ⟨ξ, Λ, z', hc, hΛ, trξ, rfl⟩, BaseChangeAndInduction.pull_inj ε.symm ?_⟩
    rw [← e1', BaseChangeAndInduction.tw_pull, da.cU_symm_eq_cN_of_split hε, cNμ, ← e2']
    exact ex'
  · obtain ⟨w, hw'⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd _).1 spl
    obtain rfl : (pt a' P hP).v = w := Finset.mem_singleton.1 (hw' ▸ BaseChangeAndInduction.mem_placesOver₆.2 hw)
    obtain ⟨B, f1, f2, f3, -, -⟩ := B2 a a' d s σ η C hd u u' _ _ hw'
    have e1 := f1 T T₁ uT uT₁ b₁
    have e2 := f1 T' T₁' uT' uT₁' b₁'
    rw [sT, sx, Multiset.singleton_bind] at e1
    rw [sT', sy, Multiset.singleton_bind] at e2
    have cty := cy.tw cμ
    have e3 : B (tw μ y) = {x'} := by
      rw [(f2 y cy).2.2 μ cμ, ← e2, Multiset.map_singleton, cNμ, ← ex']
    have i3 := f3 x (tw μ y) cx cty
    rw [← e1, e3] at i3
    have i4 : BaseChangeAndInduction.ip ({x'} : Multiset _) {x'} = 1 := by simp [BaseChangeAndInduction.ip]
    rw [i4] at i3
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (by rw [← i3]; exact one_pos)
    have ej := (Finset.mem_filter.1 hj).2
    obtain ⟨χ₀, hχ₀, ar⟩ := C.eta
    have hc₀ : Continuous χ₀ := AutomorphicRepresentationsGL.cont_fin (N := a') inferInstance fun g hg => (hχ₀ g).2 hg
    have hc₂ : Continuous (ξ * χ₀ ^ j) := (show Continuous fun g => ξ g * χ₀ g ^ j from hc.mul (hc₀.pow j))
    obtain ⟨Λ₂, hΛ₂⟩ := AutomorphicRepresentationsGL.exists_artin_heckeCharacter ClassFieldsTheory.classFieldTheory_of_reciprocity hc₂
    have lmul := artin_localChar_mul_pow hc₂ hc hc₀ hΛ₂ hΛ ar rfl hP
    refine ⟨lch η (pt a P hP).v ^ j * μ, ⟨ξ * χ₀ ^ j, Λ₂, z', hc₂, hΛ₂, fun g hg => ?_, ?_⟩, ej.trans (BaseChangeAndInduction.tw_tw _ _ _)⟩
    · rw [MonoidHom.mul_apply, MonoidHom.pow_apply, trξ g hg, (hχ₀ g).2 (Gal_anti h hg), one_pow, one_mul]
    · rw [lmul, hμ]
      exact MonoidHom.ext fun q => by simp [mul_comm, mul_left_comm, mul_assoc]
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
variable {c n e : ℕ} {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField Mt] [NumberField L₂] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ θ' : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w w' : Fin c → ℤ} {D X : Set (Ideal Zb)}
  {W W' : Rep c (Ol l)} {χ χ' : Cusp M (Fin 1)} {B B' : Cusp L (Fin (n * c))} {A' : Cusp L (Fin n)} {ρ ρ' : Rep n (Ol l)}

theorem chr_unit {K : Fld} [NumberField K] {π π' : Cusp K (Fin n)} (S : da.Sp) (hn : 0 < n) (u : π.Unitary) (u' : π'.Unitary)
    {v : AutomorphicTensorProduct.Pl K} {lam : BaseChangeAndInduction.Chr (ptV K v)} (cl : Continuous lam) (e : localComponentClass π v = tw lam (localComponentClass π' v)) (a : (ptV K v).Kˣ) :
    ‖(lam a : ℂ)‖ = 1 := by
  have d := (S.glob K n π v hn).2.2.2.1
  have d' := (S.glob K n π' v hn).2.2.2.1
  have c1 := AutomorphicTensorProduct.cc_unit u v a
  have c2 := AutomorphicTensorProduct.cc_unit u' v a
  rw [e, BaseChangeAndInduction.cc_tw cl (by rw [d']; exact hn), d'] at c1
  simp only [d', ← e, d] at c1 c2
  simp only [mul_zero, Real.rpow_zero] at c1 c2
  rw [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, norm_mul, c2, mul_one, Units.val_pow_eq_pow_val, norm_pow] at c1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 c1

theorem exists_potentiallyPrincipalSeries_of_twist {K : Fld} [NumberField K] {π π' : Cusp K (Fin n)} (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hn : 0 < n) (u : π.Unitary) (u' : π'.Unitary)
    {P : Ideal Zb} (hP : P.IsMaximal) {lam : BaseChangeAndInduction.Chr (ptV K (pt K P hP).v)} (cl : Continuous lam) (cu' : Cu (localComponentClass π' (pt K P hP).v))
    (e : localComponentClass π (pt K P hP).v = tw lam (localComponentClass π' (pt K P hP).v)) {Y} (h : IsPotentiallyPrincipalSeries π' P Y) : ∃ Y', IsPotentiallyPrincipalSeries π P Y' := by
  obtain ⟨K₁, _, h₁, hn₁, A₁, t₁, i₁, u₁, b₁, ps⟩ := h
  obtain ⟨A₄, u₄, b₄⟩ := da.exists_weakBaseChange_of_fieldTower S t₁ h₁ _ (kb3.unitary_singleton_of_unitary hn u)
  have hw := ka.under_place_point h₁ P hP
  obtain ⟨F, f⟩ := kb2.exists_localBaseChange_tower S B2 t₁ h₁ (pt K₁ P hP).v _ hw
  have s1 := f.sup _ _ (kb3.unitary_singleton_of_unitary hn u') u₁ b₁
  have s4 := f.sup _ _ (kb3.unitary_singleton_of_unitary hn u) u₄ b₄
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅] at s1 s4
  have sup' : supp (localComponentClass (cf π' hn).f (pt K P hP).v) = {localComponentClass π' (pt K P hP).v} := cu'.supp
  have cu : Cu (localComponentClass π (pt K P hP).v) := by rw [e]; exact cu'.tw cl
  have sup : supp (localComponentClass (cf π hn).f (pt K P hP).v) = {localComponentClass π (pt K P hP).v} := cu.supp
  rw [sup', Multiset.singleton_bind] at s1
  rw [sup, Multiset.singleton_bind, e, f.tw _ cu' lam cl, ← s1] at s4
  obtain ⟨hP2, psv⟩ := exists_isobaricPrincipalSeriesAt_of_unlinked ps
  obtain rfl := Subsingleton.elim hP hP2
  obtain ⟨Yc, e0, b0, -⟩ := psv
  have nu1 := chr_unit S hn u u' cl e
  have g : ∀ a ∈ isobaricSupport A₄ (pt K₁ P hP).v, ∃ χ₁, IsClassOfBoundedExponentCharacter (ptV K₁ (pt K₁ P hP).v) a χ₁ := fun a ha => by
    rw [s4, e0, Multiset.map_map] at ha
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨cy, z, hz, nz⟩ := b0 y hy
    refine ⟨cN h₁ (pt K₁ P hP).v lam * y, (show Continuous fun q => cN h₁ (pt K₁ P hP).v lam q * y q from
      (BaseChangeAndInduction.continuous_compNorm hw cl).mul cy), ⟨z, hz, fun q => ?_⟩, BaseChangeAndInduction.twist_charClass _ _⟩
    rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, nz]
    have : ‖((cN h₁ (pt K₁ P hP).v lam q : ℂˣ) : ℂ)‖ = 1 := nu1 _
    rw [this, one_mul]
  obtain ⟨X', pv⟩ := exists_principalSeries_of_support hP g
  exact ⟨X', K₁, inferInstance, h₁, hn, A₄, t₁, i₁, u₄, b₄, unlinkedIsobaric_of_isobaricPrincipalSeriesAt pv⟩

theorem exists_potentiallyPrincipalSeries_descent (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo)
    (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') (hn : 0 < n) (hnc : 0 < n * c) (h : L ≤ Mt)
    (tLM : FieldTower₃ L Mt) {C C' Am : Isob Mt} (uC : AutomorphicTensorProduct.Unit C) (uC' : AutomorphicTensorProduct.Unit C') (uAm : AutomorphicTensorProduct.Unit Am)
    (bC : WBC h {cf B hnc} C) (bC' : WBC h {cf B' hnc} C') (bAm : WBC h {cf A' hn} Am) {κ κ' : Hecke Mt} (uκ : BaseChangeAndInduction.UH κ)
    (bκ : IsWeakBaseChangeOf χ κ.cusp) (uκ' : BaseChangeAndInduction.UH κ') (aκ' : IsAttachedIntegerExponent κ'.cusp ι e' (c1 θ')) (bκ' : IsWeakBaseChangeOf χ' κ'.cusp) {Ψ : Cusp Mt (Fin n)}
    (uΨ : Ψ.Unitary) (attΨ : IsAttachedIntegerExponent Ψ ι e ρ) (eC : C = ∑ j, AutomorphicTensorProduct.twI (kj κ σ j) {cf Ψ hn}) {A : Cusp L (Fin n)} (uA : A.Unitary)
    (aA : IsAttachedIntegerExponent A ι e ρ) {P : Ideal Zb} (hPD : P ∈ D) (hPX : P ∉ X) (hP : P.IsMaximal) (cψ : Cu (localComponentClass Ψ (pt Mt P hP).v)) :
    ∃ Y, IsPotentiallyPrincipalSeries A P Y := by
  have har := x.har
  obtain ⟨a₁, z, sa, cua, eψ⟩ := top_rel S B2 hUp hLo x hn hnc h tLM uC uC' uAm bC bC' bAm uκ bκ uκ' aκ' bκ' eC hPD hPX hP cψ
  have t12 := hi.tower_of_harrisField har
  have le2 := hi.le2 har
  have t2 : FieldTower₃ L₂ Mt := hu.tower_of_odd_steps har.twr
  have le2M := hu.le_of_fieldTower₂ t2
  obtain ⟨h', hn', wb⟩ := ((hAt l n L ι A e ρ hn uA aA).1 Mt Ψ h).2 attΨ
  have uA1 := kb3.unitary_singleton_of_unitary hn uA
  have uA'1 := kb3.unitary_singleton_of_unitary hn x.uA'
  have uΨ1 := kb3.unitary_singleton_of_unitary hn uΨ
  obtain ⟨A₂, uA₂, bA₂⟩ := da.exists_weakBaseChange_of_fieldTower S t12 le2 _ uA1
  obtain ⟨A₃, u₃, b₃⟩ := da.exists_weakBaseChange_of_fieldTower S t2 le2M A₂ uA₂
  obtain rfl := da.weakBaseChange_unique₃ S uΨ1 u₃ wb (da.weakBaseChange_trans S bA₂ b₃)
  obtain ⟨A'₂, uA'₂, bA'₂⟩ := da.exists_weakBaseChange_of_fieldTower S t12 le2 _ uA'1
  obtain ⟨A'₃, u₃', b₃'⟩ := da.exists_weakBaseChange_of_fieldTower S t2 le2M A'₂ uA'₂
  obtain rfl := da.weakBaseChange_unique₃ S uAm u₃' bAm (da.weakBaseChange_trans S bA'₂ b₃')
  have sp : isobaricSupport {cf Ψ hn} (pt Mt P hP).v = {localComponentClass Ψ (pt Mt P hP).v} := by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅]; exact cψ.supp
  obtain ⟨x₂, sx, cx⟩ := single_up S B2 t2 le2M hP uA₂ uΨ1 b₃ sp
  obtain ⟨y₂, sy, cy⟩ := single_up S B2 t2 le2M hP uA'₂ u₃' b₃' sa
  obtain ⟨μ, ⟨ξ, Λ, z', -, -, -, rfl⟩, ex⟩ := down S B2 t2 le2M (harrisField_normal_over_quadratic har) har.comm hP uA₂ uA'₂ sx sy cx cy uΨ1 u₃' b₃ b₃' sp sa eψ
  have cμ : Continuous (nu (ptV L₂ (pt L₂ P hP).v) z' * lch Λ (pt L₂ P hP).v) :=
    (show Continuous fun q => nu (ptV L₂ (pt L₂ P hP).v) z' q * lch Λ (pt L₂ P hP).v q from (BaseChangeAndInduction.nu_cont z').mul (BaseChangeAndInduction.continuous_heckeChar_localChar _ _))
  obtain ⟨ε, te, g⟩ := da.support_baseChange_tower_of_split S t12 le2 P hP (x.fil.wild P hPD).1
  have e1 := g _ _ uA1 uA₂ bA₂
  have e2 := g _ _ uA'1 uA'₂ bA'₂
  rw [sx] at e1
  rw [sy] at e2
  obtain ⟨xA, sA, pA⟩ := Multiset.map_eq_singleton.1 e1.symm
  obtain ⟨yA, sA', pA'⟩ := Multiset.map_eq_singleton.1 e2.symm
  obtain ⟨e₀, ϑ, -, hty, -, -⟩ := x.ty P hPD
  have hsc := (hLo n L A' P hn x.har.fdL x.uA').2.2.2.2.2.2.2.2.1 e₀ ϑ hty
  have cu' : Cu (localComponentClass A' (pt L P hP).v) := hsc.2
  have eY : yA = localComponentClass A' (pt L P hP).v := by
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅] at sA'
    have : supp (localComponentClass (cf A' hn).f (pt L P hP).v) = {localComponentClass A' (pt L P hP).v} := cu'.supp
    exact Multiset.singleton_inj.1 (sA'.symm.trans this)
  have cuA : Cu (localComponentClass A (pt L P hP).v) := da.supercuspidal_of_support_eq_singleton S hn sA
  have eX : xA = localComponentClass A (pt L P hP).v := by
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅] at sA
    have : supp (localComponentClass (cf A hn).f (pt L P hP).v) = {localComponentClass A (pt L P hP).v} := cuA.supp
    exact Multiset.singleton_inj.1 (sA.symm.trans this)
  subst eY eX
  have cl : Continuous (BaseChangeAndInduction.cU ε (nu (ptV L₂ (pt L₂ P hP).v) z' * lch Λ (pt L₂ P hP).v)) := cμ.comp (Continuous.units_map _ te.cont)
  refine exists_potentiallyPrincipalSeries_of_twist S B2 hn uA x.uA' hP cl cu' (BaseChangeAndInduction.pull_inj ε.symm ?_) hty.2.2.2
  rw [pA, ex, BaseChangeAndInduction.tw_pull, pA']
  congr 1
  exact MonoidHom.ext fun q => congrArg _ (Units.ext (ε.apply_symm_apply _).symm)
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hu
open PolarisedDeformation.hv

variable {c n e : ℕ} {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField Mt] [NumberField L₂] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ θ' : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w w' : Fin c → ℤ} {D X : Set (Ideal Zb)}
  {W W' : Rep c (Ol l)} {χ χ' : Cusp M (Fin 1)} {B B' : Cusp L (Fin (n * c))} {A' : Cusp L (Fin n)} {ρ ρ' : Rep n (Ol l)}

theorem core (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hD : BaseChangeAndInduction.Desc) (hGal : GaloisRepresentationAtSplitPlace) (hBc : K.BaseChangeExistsAlongTower) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo)
    (x : Cx l n c e L M Mt L₂ σ ι e' w D X θ W χ B B' A' ρ ρ' W' θ' χ' w') :
    ∃ Ψ : Cusp Mt (Fin n), Rg Ψ ∧ IsAttachedIntegerExponent Ψ ι e ρ ∧
    (∀ φ : Qb →+* ℂ, multisetSumset (Ψ.inf (rsC Mt φ)) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) =
      B.inf (rsC L φ)) ∧
    (∀ P ∈ D, P ∉ X → IsSupercuspidalAt₂ Ψ P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph B P → Sph Ψ P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → loc L P ≤ Gal Mt →
      (∀ Y, IsUnlinkedPrincipalSeries B P Y → ∃ Y', IsUnlinkedPrincipalSeries Ψ P Y') ∧
      ∀ s (b : Fin (s + 1) → ℕ) d, HasParahoricFixedVector B P b → 0 < d → c * d ≤ b 0 → HasHookParahoricFixedVector Ψ P d) ∧
    ∀ A : Cusp L (Fin n), A.Unitary → IsAttachedIntegerExponent A ι e ρ → ∀ P ∈ D, P ∉ X → ∃ Y, IsPotentiallyPrincipalSeries A P Y := by
  have har := x.har
  have fil := x.fil
  have fil' := x.fil'
  have odd := x.odd
  have one := x.one
  have dv := x.dv
  have w0 := x.w0
  have gd := x.gd
  have att := x.att
  have rep := x.rep
  have uA' := x.uA'
  have uB' := x.uB'
  have ee := x.ee
  have hn : 0 < n := by omega
  have hc : 0 < c := har.odd.pos
  have hnc : 0 < n * c := Nat.mul_pos hn hc
  have tLM := hu.harrisFields_fieldTower har
  have h : L ≤ Mt := hu.le_of_fieldTower₂ tLM
  have fM := hu.harrisFields_isUnramifiedCMField har
  obtain ⟨C, uC, bC⟩ := da.exists_weakBaseChange_of_fieldTower S tLM h _ (kb3.unitary_singleton_of_unitary hnc w0.1.1)
  obtain ⟨C', uC', bC'⟩ := da.exists_weakBaseChange_of_fieldTower S tLM h _ (kb3.unitary_singleton_of_unitary hnc uB')
  obtain ⟨Am, uAm, bAm⟩ := da.exists_weakBaseChange_of_fieldTower S tLM h _ (kb3.unitary_singleton_of_unitary hn uA')
  obtain ⟨κ, uκ, aκ, bκ⟩ := ex_kappa hBc hAt hUp har fil
  obtain ⟨κ', uκ', aκ', bκ'⟩ := ex_kappa hBc hAt hUp har fil'
  obtain ⟨Ψ, i, uΨ, attΨ, mi, csi⟩ := psi_ex S B2 hD hGal hBc hAt hUp hLo x hn hnc h tLM uC bC uκ aκ
  have fT : AutomorphicRepresentationsGL.HasFr Mt ι (gen (tn ρ W)) (tI C ((e : ℤ) + e')) := by
    have := hasFrobenius_of_weakBaseChange h (AutomorphicRepresentationsGL.isRep_genericFibre att.1) (hasFrobenius_of_isAttachedIntegerExponent hnc att) bC
    rwa [← ee] at this
  have eC : C = ∑ j, AutomorphicTensorProduct.twI (kj κ σ j) {cf Ψ hn} := dec (e := e) (e' := e') S (harrisField_normal_over_quadratic har) (fun j => (har.mem j).1) (hi.harrisFields_existsUnique_coset har)
    (hi.harrisFields_isInduced_intermediate har fil.ind) (hu.le_of_fieldTower₂ (hu.tower_of_odd_steps har.twr)) (hu.isRep_mono (Gal_anti h) rep) (hu.isRep_mono (Gal_anti h) fil.rep) uκ aκ
    (kb3.unitary_singleton_of_unitary hn uΨ) uC (hasFrobenius_of_isAttachedIntegerExponent hn attΨ) fT
  have uc := κ.unitary_iff.2 uκ
  have ti := tile S hUp x hn hnc h tLM uC bC uc bκ eC
  have ra := regularAlgebraic_of_sumset_infChar_eq S hUp x hn hnc uc bκ ti
  have U := hUp 1 M Mt χ κ.cusp har.fdM (hi.tower_of_harrisField₂ har) fil.conjSelfDual₂.1 uc bκ
  have cs := isUnitaryConjSelfDual_of_twist_conjHecke har (U.2.1 fil.conjSelfDual₂) uΨ i csi
  have sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph B P → Sph Ψ P := fun P hP hD' hs =>
    sph_psi S hUp x hn hnc h tLM uC bC uc bκ mi hP hD' hs
  have rg : Rg Ψ := ⟨odd, one, fM, cs, ra, fun P hP => by
    by_cases s : Spl Mt P
    · exact .inl s
    · have s' : ¬ Spl L P := fun q => s (hu.spl_mono har.fdL fM h q)
      exact .inr (sph P hP (fun m => s' (dv.spl P m)) ((gd P hP).resolve_left s'))⟩
  have cu : ∀ P ∈ D, P ∉ X → ∀ hP : P.IsMaximal, Cu (localComponentClass Ψ (pt Mt P hP).v) := fun P hD' hX hP =>
    cu_of_cu_twist (mem_sc S B2 hBc hAt hUp hLo x hn hnc h tLM uC bC hD' hX hP mi)
  have ui : BaseChangeAndInduction.UH (kj κ σ i) := fun y => uκ _
  refine ⟨Ψ, rg, attΨ, ti, fun P hD' hX => ?_, sph, fun P hP hD' sp => ⟨fun Y hY => ?_, fun s b d pf hd cd => ?_⟩,
    fun A uA aA P hD' hX => ?_⟩
  · have hP := dv.max P hD'
    have t : Cu (clP Ψ P hP) := cu P hD' hX hP
    exact ⟨hP, t⟩
  · exact exists_principalSeries_of_induced_principalSeries S x hn hnc h tLM uC bC ui mi sp hY
  · exact hook_psi S hUp x hn hnc h tLM uC bC uκ bκ uΨ eC hP hD' sp pf hd cd
  · have hP := dv.max P hD'
    exact exists_potentiallyPrincipalSeries_descent S B2 hAt hUp hLo x hn hnc h tLM uC uC' uAm bC bC' bAm uκ bκ uκ' aκ' bκ' uΨ attΨ eC uA aA hD' hX hP (cu P hD' hX hP)

theorem uMt (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hD : BaseChangeAndInduction.Desc) (hGal : GaloisRepresentationAtSplitPlace) (hBc : K.BaseChangeExistsAlongTower) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) : UMt := by
  intro l n c e _ L M Mt L₂ _ _ _ σ ι e' w D X θ W χ B B' A' ρ ρ' har fil odd one dv two ell ee w0 gd att rep pol uA' uB' attA'
    ⟨W', θ', χ', w', fil', attachedTensor, eqθ⟩ H
  have := da.nf (hi.fd2 har)
  exact core S B2 hD hGal hBc hAt hUp hLo ⟨har, fil, odd, one, dv, two, ell, ee, w0, gd, att, rep, pol, uA', uB', attA', fil', attachedTensor, eqθ,
    fun P h => (H P h).1, fun P h => (H P h).2.1, fun P h => (H P h).2.2.1, fun P h => (H P h).2.2.2⟩
end PolarisedDeformation.hu
end
end
