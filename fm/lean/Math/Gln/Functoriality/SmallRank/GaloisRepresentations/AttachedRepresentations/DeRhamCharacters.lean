import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.HeckeCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke)

noncomputable section
namespace PolarisedDeformation.quotientKrullDim
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem norm_loc (χ : Hecke K) (hu : χ.cusp.Unitary) (v : AutomorphicTensorProduct.Pl K) (a) : ‖((χ.loc v a : ℂˣ) : ℂ)‖ = 1 := by
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply]; exact (AutomorphicRepresentationsGL.Hecke.unitary_iff χ).1 hu _

theorem isUnlinkedPrincipalSeries_heckeChar (χ : Hecke K) (hu : χ.cusp.Unitary) (P : Ideal Zb) (hP : P.IsMaximal) (ξ : G → ℂ)
    (h : ∀ g ∈ Ine P ⊓ Gal K, WeilDeligneTheory.chQ (pt K P hP) (χ.loc (pt K P hP).v) g = ξ g) : IsUnlinkedPrincipalSeries χ.cusp P {ξ} := by
  refine ⟨hP, {χ.loc (pt K P hP).v}, ?_, ?_, ?_⟩
  · show LocalHarmonicAnalysis.LinkedSegments.supp (x := WeilDeligneTheory.ptV K _) (AutomorphicTensorProduct.localComponentClass χ.cusp _) = _
    rw [BaseChangeAndInduction.Ar.localComponentClass_heckeChar₂, (BaseChangeAndInduction.cuspidal_charClass (χ.loc_cont _)).supp]
    rfl
  · intro c hc
    have e : c = _ := Multiset.mem_singleton.1 hc
    subst e
    refine ⟨χ.loc_cont _, 0, by simp, fun a => ?_⟩
    exact (norm_loc χ hu _ a).trans (by rw [BaseChangeAndInduction.nu_zero]; simp)
  · exact Multiset.Rel.cons h Multiset.Rel.zero


theorem cyclotomic_eq_one_on_inertia {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {g : G} (hg : g ∈ Ine P ⊓ Gal K) :
    eps l g = 1 := by
  have m : g ∈ (AutomorphicRepresentationsGL.ptk K P hP).W := (WeilDeligneTheory.weil.le _).1 hg
  rw [AutomorphicRepresentationsGL.La.eps_W (AutomorphicRepresentationsGL.ptk K P hP) hl m]
  exact (congrArg _ (((WeilDeligneTheory.weil.ker _ g m).1).2 hg)).trans (zpow_zero _)

theorem galoisChar_eq_reciprocityChar_on_inertia {ι : Ql l ≃+* ℂ} {χ : Hecke K} {μ : G → Ql l} (hc : IsGaloisCharacterOfHecke ι χ μ) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) {g : G} (hg : g ∈ Ine P ⊓ Gal K) :
    WeilDeligneTheory.chQ (pt K P hP) (χ.loc (pt K P hP).v) g = ι (μ g) := by
  have m : g ∈ (AutomorphicRepresentationsGL.ptk K P hP).W := (WeilDeligneTheory.weil.le _).1 hg
  exact (DefiniteUnitaryGroup.weilCharacter_apply (χ.loc (pt K P hP).v) (⟨g, m⟩ : (AutomorphicRepresentationsGL.ptk K P hP).W)).trans (hc.2 P hP hl ⟨g, m⟩).symm

theorem setup (ι : Ql l ≃+* ℂ) (θ : G → (Ol l)ˣ) (hr : IsRep (Gal K) (c1 θ))
    (hd : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ M, PadicHodge.deRhamWithHodgeTateWeights 1 l K P (c1 θ) M) :
    ∃ (η : Hecke K) (a : (K →+* ℂ) → ℤ) (ν : G → (Ol l)ˣ), IsGaloisCharacterOfHecke ι η (fun g => ((θ g : Ol l) : Ql l)) ∧
      η.cusp.Wt (fun τ _ => a τ) ∧ LocalCoefficients.IsRChar ι η a ν ∧ ∀ g ∈ Gal K, ν g = θ g := by
  have h := LocalCoefficients.Lift.c1_chr hr
  have e : LocalCoefficients.Lift.c1 (gen (c1 θ)) = fun g => ((θ g : Ol l) : Ql l) := funext (c1_val θ)
  obtain ⟨η, a, A⟩ := LocalCoefficients.Lift.exists_algebraicHeckeChar ι h (LocalCoefficients.Lift.HodgeTateCharacter.la h (LocalCoefficients.Lift.hodgeTateCharacter_of_deRham hd))
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar η a (LocalCoefficients.alg_of_wt A.wt) ι
  refine ⟨η, a, ν, e ▸ A.rc, A.wt, hν, fun g hg => Units.ext (Subtype.ext ?_)⟩
  exact (LocalCoefficients.Gal.rc_uniq hν.rc A.rc g hg).trans (congrFun e g)

end PolarisedDeformation.quotientKrullDim
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke)

noncomputable section
namespace PolarisedDeformation.quotientKrullDim
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem alg_mul {η : Hecke K} {a : (K →+* ℂ) → ℤ} (h : LocalCoefficients.Alg η a) (e : ℤ) :
    LocalCoefficients.Alg (η.mul (AutomorphicRepresentationsGL.Hecke.abs K (e : ℂ))) fun τ => a τ - e := fun x h2 hx => by
  have h1 := h x h2 hx
  have h3 := LocalCoefficients.Gal.alg_norm K e x h2 hx
  show η.χ x * (AutomorphicRepresentationsGL.Hecke.abs K (e : ℂ)).χ x = _
  rw [h1, h3, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [← zpow_add]; congr 1; ring

theorem wt_chi {η : Hecke K} {a : (K →+* ℂ) → ℤ} (hw : η.cusp.Wt fun τ _ => a τ) (e : ℤ) :
    (η.mul (AutomorphicRepresentationsGL.Hecke.abs K (e : ℂ))).cusp.Wt fun τ _ => a τ - e :=
  LocalCoefficients.Lift.wt_of (alg_mul (LocalCoefficients.alg_of_wt hw) e)

theorem inf_chi {η : Hecke K} {a : (K →+* ℂ) → ℤ} (hw : η.cusp.Wt fun τ _ => a τ) (e : ℤ) (τ : K →+* ℂ) :
    (η.mul (AutomorphicRepresentationsGL.Hecke.abs K (e : ℂ))).cusp.inf τ = {((e - a τ : ℤ) : ℂ)} := by
  rw [((wt_chi hw e) τ).2]
  simp [AutomorphicRepresentationsGL.rhoB]

theorem pull_eq {ν θ : G → (Ol l)ˣ} (he : ∀ g ∈ Gal K, ν g = θ g) {j : Qb →+* Ql l} {P : Ideal Zb}
    {g : PadicHodge.Γ l} (hg : g ∈ PadicHodge.localGaloisComap j K P) : PadicHodge.localPullbackRep j (WeilDeligneTheory.r1 ν) g = 1 * PadicHodge.localPullbackRep j (c1 θ) g * 1⁻¹ := by
  have : PadicHodge.res j g ∈ Gal K := hg.2
  have e : WeilDeligneTheory.r1 ν (PadicHodge.res j g) = c1 θ (PadicHodge.res j g) :=
    Units.ext (by ext i k; simp [WeilDeligneTheory.r1, c1, TensorProductLifting.dg, he _ this])
  simp only [PadicHodge.localPullbackRep, mul_one, one_mul, inv_one]
  unfold AutomorphyLiftingStatement.gen; rw [e]

theorem ht_eq {ι : Ql l ≃+* ℂ} {η : Hecke K} {a : (K →+* ℂ) → ℤ} {ν θ : G → (Ol l)ˣ} (hν : LocalCoefficients.IsRChar ι η a ν)
    (he : ∀ g ∈ Gal K, ν g = θ g) {w : (Qb →+* Ql l) → ℤ}
    (hd : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights 1 l K P (c1 θ) fun j => {w j}) (j : Qb →+* Ql l) :
    a (ι.toRingHom.comp (j.comp (algebraMap K Qb))) = w j := by
  obtain ⟨P, hP, hl, hj⟩ := (PadicHodge.trans l).ind j
  have h1 := ((LocalCoefficients.rChar_at_l hν P hP hl).1.2 j hj).2
  have h2 := (hd P hP hl).2 j hj
  have o := ((PadicHodge.trans l).op P j K hj inferInstance).1
  have t := (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws l) o le_rfl (fun g hg => pull_eq he hg)).2.2.2.1
    ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ h2.1)
  exact Multiset.singleton_inj.1 (PadicHodge.HasHT.uniq h1 ((t.2 1 _).1 h2.2))

end PolarisedDeformation.quotientKrullDim
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke)

noncomputable section
namespace PolarisedDeformation.quotientKrullDim
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem unr_of_cris {ι : Ql l ≃+* ℂ} {η : Hecke K} {a : (K →+* ℂ) → ℤ} {ν θ : G → (Ol l)ˣ}
    (hν : LocalCoefficients.IsRChar ι η a ν) (he : ∀ g ∈ Gal K, ν g = θ g) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) (hc : PadicHodge.cris 1 l K P (c1 θ)) : η.Unr (AutomorphicRepresentationsGL.ptk K P hP).v := by
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex P hP hl
  have n : TensorProductLifting.IsCh (AutomorphicRepresentationsGL.ptk K P hP).D ν :=
    ⟨fun s hs t ht => hν.ch.1 s hs.2 t ht.2, hν.ch.2.mono fun _ h => h.2⟩
  have c := LocalCoefficients.Gal.core (x := AutomorphicRepresentationsGL.ptk K P hP) hl hj (LocalCoefficients.Gal.hasLocalBlocksAboveEll_all ι K a P hP j hl hj) ι (η.loc_cont _) n
    (hν.loc P hP)
  have o := ((PadicHodge.trans l).op P j K hj inferInstance).1
  have cr : PadicHodge.Crys (PadicHodge.localGaloisComap j K P) (PadicHodge.localPullbackRep j (WeilDeligneTheory.r1 ν)) :=
    (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws l) o le_rfl (fun g hg => pull_eq he hg)).1 (hc.2 j hj)
  have r1 := ((PadicHodge.weilDeligneProperties_holds l).cris _ _ _ _ _ c.1).2.1 (PadicHodge.semistable_of_crystalline cr)
  intro u hu
  refine (PolarisedDeformation.kb.chQ_inertia_trivial_iff_units (AutomorphicRepresentationsGL.ptk K P hP) (η.loc _)).1 (fun g hg => ?_) u hu
  have m : g ∈ (AutomorphicRepresentationsGL.ptk K P hP).W := (WeilDeligneTheory.weil.le _).1 hg
  have hD : g ∈ (AutomorphicRepresentationsGL.ptk K P hP).D := (WeilDeligneTheory.weil.le _).2 m
  obtain ⟨γ, rfl⟩ : g ∈ (PadicHodge.res j).range := ((PadicHodge.trans l).range P j hj).symm ▸ hD.1
  have hγ : γ ∈ PadicHodge.localGaloisComap j K P := hD
  have h1 := r1 γ hγ (((PadicHodge.trans l).ine P j γ hj).1 hg.1)
  simp only [WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ m] at h1
  have h00 := congrFun (congrFun h1 0) 0
  have h3 := (LocalCoefficients.Gal.wdOf_val ι (AutomorphicRepresentationsGL.ptk K P hP) (η.loc _) (η.loc_cont _) ⟨_, m⟩).symm.trans
    (h00.trans (Matrix.one_apply_eq 0))
  rw [DefiniteUnitaryGroup.weilCharacter_apply (η.loc _) (⟨_, m⟩ : (AutomorphicRepresentationsGL.ptk K P hP).W)]
  have := congrArg ι h3
  simpa using this

end PolarisedDeformation.quotientKrullDim
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke)

noncomputable section
namespace PolarisedDeformation.quotientKrullDim
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem abs_unr (z : ℂ) (v : AutomorphicTensorProduct.Pl K) : (AutomorphicRepresentationsGL.Hecke.abs K z).Unr v := fun u hu => by
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply]
  apply Units.ext
  simp [AutomorphicRepresentationsGL.Hecke.abs, AutomorphicRepresentationsGL.Hecke.mk', AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, hu]

theorem complexConj_not_mem_gal₄ [IsCMField K] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) : c ∉ Gal K := fun m =>
  IsCMField.complexConj_ne_one K (AlgEquiv.ext fun a => Subtype.ext ((AutomorphicRepresentationsGL.La.cc_eq hc a).trans (mem_Gal.1 m a a.2)))

theorem eps_conj (c g : G) : eps l (c * g * c⁻¹) = eps l g := by
  rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, ← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, map_mul, map_mul, map_inv, mul_comm (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l c), mul_assoc,
    mul_inv_cancel, mul_one]


theorem _root_.PolarisedDeformation.K.ch : PolarisedDeformation.K.Ch := by
  intro l _ K _ ι e θ w hF hr polarization_condition hdR
  obtain ⟨η, a, ν, hc, hw, hν, he⟩ := setup ι θ hr fun P hP hl => ⟨_, hdR P hP hl⟩
  have hm : IsGaloisCharacterOfHecke ι (η.mul (AutomorphicRepresentationsGL.Hecke.abs K (e : ℂ))) (fun g => ((θ g : Ol l) : Ql l) * eps l g ^ e) :=
    LocalCoefficients.Lift.rc_mul hc (LocalCoefficients.Gal.rc_abs e)
  obtain ⟨cm, -⟩ := PolarisedDeformation.fd_cm K hF
  have hcsd : IsUnitaryConjSelfDual (η.mul (AutomorphicRepresentationsGL.Hecke.abs K (e : ℂ))).cusp := conjSelfDual₂ hF hm fun c hc' g hg => by
    have h := polarization_condition c (PolarisedDeformation.kb.conj_mem hc') (complexConj_not_mem_gal₄ hc') g hg
    rw [eps_conj, ← h, two_mul, zpow_add₀ (AutomorphicRepresentationsGL.eps_ne g)]; ring
  refine ⟨_, hcsd, attached_of_heckeCharacter ι e θ hr hm fun g _ => rfl, fun j => ?_, fun P hP => ⟨fun hl => ?_, fun hl => ?_⟩,
    fun l' _ ι' => ?_⟩
  · rw [inf_chi hw e]
    have := ht_eq hν he hdR j
    show {((e - a (ι.toRingHom.comp (j.comp (algebraMap K Qb))) : ℤ) : ℂ)} = _
    rw [this]
  · exact isUnlinkedPrincipalSeries_heckeChar _ hcsd.1 P hP _ fun g hg => (galoisChar_eq_reciprocityChar_on_inertia hm hP hl hg).trans (by rw [cyclotomic_eq_one_on_inertia hP hl hg]; simp)
  · refine ⟨⟨_, isUnlinkedPrincipalSeries_heckeChar _ hcsd.1 P hP _ fun _ _ => rfl⟩, fun hcr => ⟨hP, ?_⟩⟩
    refine (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc _ _)).2 fun u hu => ?_
    have h1 := unr_of_cris hν he hP hl hcr u hu
    have h2 := abs_unr (K := K) (e : ℂ) _ u hu
    exact (LocalCoefficients.Lift.mul_loc η (AutomorphicRepresentationsGL.Hecke.abs K (e : ℂ)) _ u).trans ((congrArg₂ (· * ·) h1 h2).trans (mul_one 1))
  · obtain ⟨ν', hν'⟩ := LocalCoefficients.rChar _ _ (alg_mul (LocalCoefficients.alg_of_wt hw) e) ι'
    refine ⟨fun g => ν' g * WeilDeligneTheory.A.integralCyclotomicCharacter₂ l' g ^ (-e), attached_of_heckeCharacter ι' e _
      (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (WeilDeligneTheory.A.isWeilCharacter_mul hν'.ch (WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter (-e)))) hν'.rc fun g _ => ?_⟩
    have h3 : ∀ (u : (Ol l')ˣ) (n : ℤ), (((u ^ n : (Ol l')ˣ) : Ol l') : Ql l') = ((u : Ol l') : Ql l') ^ n :=
      fun u n => by
        let f : (Ol l')ˣ →* (Ql l')ˣ := Units.map (Ol l').subtype.toMonoidHom
        calc (((u ^ n : (Ol l')ˣ) : Ol l') : Ql l') = ((f (u ^ n) : (Ql l')ˣ) : Ql l') := rfl
          _ = ((f u ^ n : (Ql l')ˣ) : Ql l') := by rw [map_zpow]
          _ = _ := Units.val_zpow_eq_zpow_val _ _
    rw [Units.val_mul, MulMemClass.coe_mul, h3, WeilDeligneTheory.A.coe_integralCyclotomicCharacter, mul_assoc, ← zpow_add₀ (AutomorphicRepresentationsGL.eps_ne g),
      neg_add_cancel, zpow_zero, mul_one]

end PolarisedDeformation.quotientKrullDim
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke)

noncomputable section
namespace PolarisedDeformation.kj
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {n : ℕ}

theorem prod_sat (gl : BaseChangeAndInduction.Glob) (π : Cusp K (Fin n)) (hn : 0 < n) {ω : Hecke K} (c : π.IsCC ω) {v : AutomorphicTensorProduct.Pl K}
    (s : (π.loc v).Sph) : (AutomorphicTensorProduct.sat (π.loc v)).prod = (ω.loc v (SymplecticTransfer.unif v) : ℂˣ) := by
  obtain ⟨Z, e, a⟩ := BaseChangeAndInduction.SupportCharacterSeparation.sat_ex gl π hn s
  have d : 0 < LocalHarmonicAnalysis.LinkedSegments.dm (AutomorphicTensorProduct.localComponentClass π v) := by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent]; exact hn
  have c1 : BaseChangeAndInduction.cc (AutomorphicTensorProduct.localComponentClass π v) = ω.loc v := BaseChangeAndInduction.cc_cl (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v) ((LocalCoefficients.locF_holds K n π v).2.2.2.2.2.1 ω c)
  have c2 := BaseChangeAndInduction.multisetCentralChar_support d
  rw [c1, a] at c2
  rw [← c2, e]
  clear a c2 e
  have m : ∀ (a b : BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV K v)) u, ((a * b) u : ℂˣ) = a u * b u := fun _ _ _ => rfl
  induction Z using Multiset.induction_on with
  | empty => rfl
  | cons z Z ih =>
    have : BaseChangeAndInduction.ccM ((z ::ₘ Z).map fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K v) z)) =
        BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K v) z * BaseChangeAndInduction.ccM (Z.map fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K v) z)) := by
      simp only [BaseChangeAndInduction.ccM, Multiset.map_cons, Multiset.prod_cons, BaseChangeAndInduction.centralChar_charClass (BaseChangeAndInduction.nu_cont _)]
    rw [this]
    refine Eq.trans ?_ (congrArg Units.val (m _ _ (SymplecticTransfer.unif v)).symm)
    rw [Multiset.map_cons, Multiset.prod_cons, Units.val_mul]
    exact congrArg₂ (· * ·) (BaseChangeAndInduction.SupportCharacterSeparation.nu_unif (x := WeilDeligneTheory.ptV K v) z).symm ih

lemma det_eq_prod_of_charpoly {E : Type} [Field E] (ι : E →+* ℂ) {A : Matrix (Fin n) (Fin n) E} {M : Multiset ℂ}
    (h : A.charpoly.map ι = AutomorphicRepresentationsGL.polyOf M) : ι A.det = M.prod := by
  have hc : M.card = n := by
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_map, Matrix.charpoly_natDegree_eq_dim, AutomorphicRepresentationsGL.polyOf,
      Polynomial.natDegree_multiset_prod_X_sub_C_eq_card] at this
    simpa using this.symm
  have e := congrArg (Polynomial.eval 0) h
  rw [Polynomial.eval_map, AutomorphicRepresentationsGL.polyOf, Polynomial.eval_multiset_prod, Multiset.map_map] at e
  have e2 : (M.map ((Polynomial.eval (0 : ℂ)) ∘ fun a => X - C a)).prod = (-1) ^ n * M.prod := by
    rw [← hc]
    clear hc h e
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih => simp [ih, pow_succ]; ring
  rw [e2, Polynomial.eval₂_at_zero] at e
  rw [Matrix.det_eq_sign_charpoly_coeff, map_mul, e, map_pow, map_neg, map_one, Fintype.card_fin, ← mul_assoc,
    ← mul_pow]
  simp

lemma gen_one {R : Rep n (Ol l)} {H : Subgroup G} (r : IsRep H R) : gen R 1 = 1 := by
  have := r.1.gen 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact left_eq_mul.1 this

lemma gen_pow {R : Rep n (Ol l)} {H : Subgroup G} (r : IsRep H R) {x : G} (hx : x ∈ H) (k : ℕ) :
    gen R (x ^ k) = gen R x ^ k := by
  induction k with
  | zero => simpa using gen_one r
  | succ k ih => rw [pow_succ, pow_succ, r.1.gen _ (pow_mem hx k) _ hx, ih]

lemma eps_pow (g : G) (k : ℕ) : eps l (g ^ k) = eps l g ^ k := by
  rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, ← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, map_pow]
  simp

lemma eps_mul (g h : G) : eps l (g * h) = eps l g * eps l h := by
  rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, ← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, ← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, map_mul]
  simp

theorem det_pol {e : ℕ} {R : Rep n (Ol l)} (ι : Ql l ≃+* ℂ) (r : IsRep (Gal K) R) {F : Fld}
    (hp : IsPolarisedOnTraces₂ (2 * e) F K (eps l) (gen R)) {s g : G} (hs : s ∈ Gal F) (hs' : s ∉ Gal K) (hg : g ∈ Gal K)
    (nrm : s * g * s⁻¹ ∈ Gal K) :
    eps l g ^ (2 * e * n) * ((gen R (s * g * s⁻¹)).val.det * (gen R g).val.det) = 1 := by
  have tr : ∀ k : ℕ, (((eps l g ^ (2 * e)) • (gen R (s * g * s⁻¹)).val) ^ k).trace = ((gen R g⁻¹).val ^ k).trace := fun k => by
    have h := hp s hs hs' (g ^ k) (pow_mem hg k)
    rw [eps_pow, ← conj_pow, gen_pow r nrm, ← inv_pow, gen_pow r (inv_mem hg)] at h
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h
    rw [_root_.smul_pow, Matrix.trace_smul, smul_eq_mul, ← pow_mul, mul_comm (2 * e) k, pow_mul]
    exact h
  have cp := PolarisedDeformation.ka.charpoly_eq_of_trace_pow_eq₂ ι.toRingHom tr
  have d : ((eps l g ^ (2 * e)) • (gen R (s * g * s⁻¹)).val).det = (gen R g⁻¹).val.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, cp, ← Matrix.det_eq_sign_charpoly_coeff]
  rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul] at d
  have i : (gen R g⁻¹).val.det * (gen R g).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, ← r.1.gen _ (inv_mem hg) _ hg, inv_mul_cancel, gen_one r]
    simp
  rw [← mul_assoc, d, i]

end PolarisedDeformation.kj
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke CycExt incl)
open AutomorphicTensorProduct (WBC cf dualI twI)
open BaseChangeAndInduction (cjI)

noncomputable section
namespace PolarisedDeformation.kj
set_option linter.unusedSectionVars false
variable {K K' : Fld} [NumberField K] [NumberField K'] {n d : ℕ} {s : G} {σ : K' ≃+* K'} {η : Hecke K}

lemma cusp_dual_conj (x : Cusp K (Fin n)) (τ : K ≃+* K) : x.dual.cj τ = (x.cj τ).dual := Subtype.ext (by
  rw [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.cusp_conj_val, Cusp.dual_val, Cusp.dual_val, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.cusp_conj_val, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1)

def T [IsCMField K] (x : Cusp K (Fin n)) : Cusp K (Fin n) := (x.cj (IsCMField.complexConj K).toRingEquiv).dual

lemma conj_sq [IsCMField K] : (IsCMField.complexConj K).toRingEquiv * (IsCMField.complexConj K).toRingEquiv =
    (1 : K ≃+* K) := RingEquiv.ext fun x => IsCMField.complexConj_apply_apply K x

lemma T_T [IsCMField K] (x : Cusp K (Fin n)) : T (T x) = x := by
  rw [T, T, cusp_dual_conj, Cusp.dual_dual, BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_conj, conj_sq, BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_one]

lemma T_unit [IsCMField K] {x : Cusp K (Fin n)} (u : x.Unitary) : (T x).Unitary := (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u _).dual

lemma conj_incl [IsCMField K] [IsCMField K'] (h : K ≤ K') (x : K) :
    (IsCMField.complexConj K').toRingEquiv (incl h x) = incl h ((IsCMField.complexConj K).toRingEquiv x) := by
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  exact Subtype.ext ((AutomorphicRepresentationsGL.La.cc_eq hc _).trans (AutomorphicRepresentationsGL.La.cc_eq hc x).symm)

lemma weakBaseChange_conj_dual (hW : BaseChangeAndInduction.WeakLiftFormalProperties) [IsCMField K] [IsCMField K'] {h : K ≤ K'} (hn : 0 < n) {x : Cusp K (Fin n)}
    {π' : Cusp K' (Fin n)} (e : π'.cj (IsCMField.complexConj K').toRingEquiv = π'.dual)
    (w : WBC h {cf x hn} {cf π' hn}) : WBC h {cf (T x) hn} {cf π' hn} := by
  have w1 := ((hW K K' h _ {cf x hn} _ {cf π' hn}).2 w).2.2.2.2.1 _ _ (conj_incl h)
  have w2 := ((hW K K' h _ {cf x hn} _ {cf π' hn}).2 w1).2.2.1
  change WBC h {cf (T x) hn} {cf (π'.cj (IsCMField.complexConj K').toRingEquiv).dual hn} at w2
  rwa [e, Cusp.dual_dual] at w2

lemma isUnitaryConjSelfDual_of_fixed [IsCMField K] {x : Cusp K (Fin n)} (u : x.Unitary) (h : T x = x) : IsUnitaryConjSelfDual x :=
  ⟨u, inferInstance, by
    have := congrArg Cusp.dual h
    rwa [T, Cusp.dual_dual] at this⟩

lemma eta_pow (C : CycExt K K' d s σ η) (x) : η.χ x ^ d = 1 := by
  obtain ⟨χ, hχ, art⟩ := C.eta
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have hc := AutomorphicRepresentationsGL.cont_fin (k := K) (inferInstance : FiniteDimensional ℚ K') fun g hg => (hχ g).2 hg
  refine AutomorphicRepresentationsGL.IsArt.pow hc art d (fun g => ?_) x
  rw [← map_pow, hχ]
  refine (hξ _).1 ?_
  rw [map_pow]
  exact Multiplicative.toAdd.injective (by simp)

lemma unitaryHecke_of_cyclic_prime_degree (C : CycExt K K' d s σ η) (hd : d.Prime) : BaseChangeAndInduction.UH η := fun x =>
  Complex.norm_eq_one_of_pow_eq_one (by rw [← Units.val_pow_eq_pow_val, eta_pow C, Units.val_one]) hd.ne_zero

lemma eq_of_singleton_cuspForm_eq {hn : 0 < n} {x y : Cusp K (Fin n)} (h : ({cf x hn} : AutomorphicTensorProduct.Isob K) = {cf y hn}) : x = y :=
  eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 h))).2

theorem odd_case (hW : BaseChangeAndInduction.WeakLiftFormalProperties) (hD : BaseChangeAndInduction.Desc) (h1 : BaseChangeAndInduction.P1) (C : CycExt K K' d s σ η) (hd : d.Prime) (h2 : d ≠ 2)
    [IsCMField K] [IsCMField K'] (c1 : AutomorphicTensorProduct.IsUnramifiedCMField K) (c2 : AutomorphicTensorProduct.IsUnramifiedCMField K') (hn : 0 < n) {a : Cusp K (Fin n)}
    {π' : Cusp K' (Fin n)} (u : a.Unitary) (u' : π'.Unitary)
    (e : π'.cj (IsCMField.complexConj K').toRingEquiv = π'.dual) (w : WBC C.le {cf a hn} {cf π' hn}) :
    ∃ k : ℤ, IsUnitaryConjSelfDual (a.tw (η.pow k)) := by
  have unit1 : ∀ {x : Cusp K (Fin n)}, x.Unitary → AutomorphicTensorProduct.Unit {cf x hn} := fun h => by simpa [AutomorphicTensorProduct.Unit] using h
  have up : AutomorphicTensorProduct.Unit {cf π' hn} := by simpa [AutomorphicTensorProduct.Unit] using u'
  have hF : BaseChangeAndInduction.Formal C := hD K K' d s σ η C hd c1 c2
  let D : Cusp K (Fin n) → Prop := fun x => x.Unitary ∧ WBC C.le {cf x hn} {cf π' hn}
  have Dtw : ∀ x, D x → D (x.tw η) := fun x hx => ⟨BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary x η (unitaryHecke_of_cyclic_prime_degree C hd) hx.1, by
    have := ((h1 K K' d s σ η C hd _ _ _ _ (unit1 hx.1) (unit1 hx.1) up up).1 hx.2).2.1
    simpa [twI] using this⟩
  have DT : ∀ x, D x → D (T x) := fun x hx => ⟨T_unit hx.1, weakBaseChange_conj_dual hW hn e hx.2⟩
  have fib : ∀ x y, D x → D y → ∃ j : ℕ, y = x.tw (η.pow j) := fun x y hx hy => by
    obtain ⟨j, hj⟩ := hF.2.2.2.2 (cf x hn) (cf y hn) (cf π' hn) (unit1 hx.1) (unit1 hy.1) up hx.2 hy.2
    exact ⟨j, eq_of_singleton_cuspForm_eq (hn := hn) (by simpa [twI] using hj)⟩
  have ne : a.tw η ≠ a := fun ht => by
    obtain ⟨b, -, hb, -⟩ := (hF.1 (cf a hn) {cf π' hn} (unit1 u) up w).2 (show ({cf (a.tw η) hn} : AutomorphicTensorProduct.Isob K) = _ by rw [ht])
    have := congrArg Multiset.card hb
    rw [BaseChangeAndInduction.TwistActionPoleCount.card_orb, Multiset.card_singleton, Multiset.card_singleton, mul_one] at this
    exact hd.one_lt.ne this
  let t : Cusp K (Fin n) → Cusp K (Fin n) := fun x => x.tw η
  have tit : ∀ i : ℕ, t^[i] a = a.tw (η.pow i) := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_iter a η
  have hper : Function.IsPeriodicPt t d a := by
    show t^[d] a = a
    rw [tit]
    exact AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one a fun x => by simpa [AutomorphicRepresentationsGL.Hecke.pow] using eta_pow C x
  have hmin : Function.minimalPeriod t a = d := by
    rcases (Nat.dvd_prime hd).1 hper.minimalPeriod_dvd with h | h
    · exact absurd (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h) ne
    · exact h
  have : NeZero d := ⟨hd.ne_zero⟩
  have : Fact d.Prime := ⟨hd⟩
  let g : ZMod d → Cusp K (Fin n) := fun i => t^[i.val] a
  have ginj : Function.Injective g := fun i j h => ZMod.val_injective d
    (Function.iterate_injOn_Iio_minimalPeriod (by rw [Set.mem_Iio, hmin]; exact ZMod.val_lt i)
      (by rw [Set.mem_Iio, hmin]; exact ZMod.val_lt j) h)
  have Dit : ∀ i : ℕ, D (t^[i] a) := fun i => by
    induction i with
    | zero => exact ⟨u, w⟩
    | succ i ih => rw [Function.iterate_succ_apply']; exact Dtw _ ih
  have ex : ∀ i, ∃ j, T (g i) = g j := fun i => by
    obtain ⟨j, hj⟩ := fib a _ ⟨u, w⟩ (DT _ (Dit i.val))
    refine ⟨(j : ZMod d), hj.trans ?_⟩
    show _ = t^[((j : ℕ) : ZMod d).val] a
    rw [ZMod.val_natCast, ← hmin, Function.iterate_mod_minimalPeriod_eq, tit]
  choose J hJ using ex
  have inv : Function.Involutive J := fun i => ginj (by rw [← hJ, ← hJ, T_T])
  obtain ⟨i, hi⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) (α := ZMod d) (σ := inv.toPerm) (by
      rw [ZMod.card]
      exact fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hd).1 h).symm)
    (by ext x; simp [pow_two, inv x])
  have fx : T (g i) = g i := (hJ i).trans (congrArg g hi)
  exact ⟨i.val, tit i.val ▸ isUnitaryConjSelfDual_of_fixed (Dit _).1 fx⟩

end PolarisedDeformation.kj
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke CycExt incl)
open AutomorphicTensorProduct (WBC cf dualI twI)

noncomputable section
namespace PolarisedDeformation.kj
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ} {s : G} {σ : K' ≃+* K'}
  {η : Hecke K}

lemma prod_frobeniusEigenvalues (gl : BaseChangeAndInduction.Glob) (π : Cusp K (Fin n)) (hn : 0 < n) (e : ℤ) {P : Ideal Zb} (m : P.IsMaximal)
    (s : (π.loc (pt K P m).v).Sph) :
    (ka.tF π e P).prod = (GaloisComparison.qq K P : ℂ) ^ (e * n) * (AutomorphicTensorProduct.sat (π.loc (pt K P m).v)).prod := by
  rw [ka.tF, dif_pos m, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id',
    ka.card_sat gl π hn _ s, ← zpow_natCast, ← zpow_mul]

theorem nu_det (gl : BaseChangeAndInduction.Glob) {ι : Ql l ≃+* ℂ} {ω : Hecke K} {wts} {ν : G → (Ol l)ˣ} (hν : LocalCoefficients.IsRChar ι ω wts ν)
    (hK : K ≤ K') (hn : 0 < n) {a : Cusp K (Fin n)} (ca : a.IsCC ω) {π' : Cusp K' (Fin n)} {R : Rep n (Ol l)} {e : ℕ}
    (hat : IsAttachedIntegerExponent π' ι e R) (w : WBC hK {cf a hn} {cf π' hn}) {g : G} (hg : g ∈ Gal K') :
    ((ν g : Ol l) : Ql l) = (gen R g).val.det * eps l g ^ (e * n) := by
  have r1 : IsRep (Gal K) (c1 ν) := WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 hν.ch
  have A1 : IsAttachedIntegerExponent ω.cusp ι (0 : ℤ) (c1 ν) := quotientKrullDim.attached_of_heckeCharacter ι 0 ν r1 hν.rc fun g _ => by simp
  obtain ⟨-, -, f1⟩ := ka.isAttachedIntegerExponent_iff.1 A1
  obtain ⟨r, -, f2⟩ := ka.isAttachedIntegerExponent_iff.1 hat
  have fb := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps 1 l K ι (gen (c1 ν)) (ka.tF ω.cusp 0) inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r1) f1).2.2.2.1 K' hK inferInstance
  have ev := (w.and (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π')).and ((BaseChangeAndInduction.eventually_placeUnder (h := hK) (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae a)).and
    (BaseChangeAndInduction.eventually_placeUnder (h := hK) (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ω.cusp)))
  have c0 : ContinuousOn (fun g => ((ν g : Ol l) : Ql l)) (Gal K') := hν.rc.1.2.2.mono (Gal_anti hK)
  have c1' : ContinuousOn (fun g => (gen R g).val.det * eps l g ^ (e * n)) (Gal K') :=
    (continuous_id.matrix_det.comp_continuousOn r.2).mul ((GaloisComparison.eps_cont l).pow _).continuousOn
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob ka.cheb inferInstance c0 c1' (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and fb f2)
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance ev) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_l (l := l)))) fun P m hP φ hφ => ?_) hg
  obtain ⟨⟨⟨-, F1⟩, ⟨-, F2⟩⟩, E, hl⟩ := hP
  obtain ⟨⟨e1, s1⟩, s2, s3⟩ := E m
  rw [ka.under_place_point hK P m] at s2 s3
  have e2 := (ka.satake_baseChange_iff_at_prime hK a π' hn P m _ rfl).1 e1
  have pa := prod_sat gl a hn ca s2
  have pw := prod_sat gl ω.cusp one_pos (Cusp.IsChar.isCentralCharacter_of_isChar rfl) s3
  have d1 := det_eq_prod_of_charpoly ι.toRingHom (F1 φ hφ)
  have d2 := det_eq_prod_of_charpoly ι.toRingHom (F2 φ hφ)
  rw [Multiset.prod_map_pow, Multiset.map_id', prod_frobeniusEigenvalues gl ω.cusp one_pos 0 m s3, pw] at d1
  rw [prod_frobeniusEigenvalues gl π' hn e m s1, e2, Multiset.prod_map_pow, Multiset.map_id', pa] at d2
  rw [Matrix.det_fin_one, quotientKrullDim.c1_val] at d1
  have m1 : φ ∈ (AutomorphicRepresentationsGL.ptk K' P m).W := Subgroup.subset_closure hφ
  have dg := ((WeilDeligneTheory.weil.ker _ φ m1).2).2 hφ
  have dg2 : WeilDeligneTheory.deg K' P φ⁻¹ = -1 := (WeilDeligneTheory.weil_deg_inv₂ WeilDeligneTheory.weil (AutomorphicRepresentationsGL.ptk K' P m) m1).trans (congrArg Neg.neg dg)
  have ee : eps l φ⁻¹ = (GaloisComparison.qq K' P : Ql l)⁻¹ := by
    have ee0 : eps l φ⁻¹ = (GaloisComparison.qq K' P : Ql l) ^ WeilDeligneTheory.deg K' P φ⁻¹ := AutomorphicRepresentationsGL.La.eps_W (AutomorphicRepresentationsGL.ptk K' P m) hl (inv_mem m1)
    rw [ee0, dg2]; simp
  have q0 : (GaloisComparison.qq K' P : ℂ) ≠ 0 := by
    have := WeilDeligneTheory.one_lt_residueCard₁₃ K' P
    exact_mod_cast (zero_lt_one.trans this).ne'
  apply ι.injective
  change ι.toRingHom _ = ι.toRingHom _
  rw [d1, map_mul, d2, map_pow, ee, map_inv₀, map_natCast]
  simp only [zero_mul, zpow_zero, one_mul]
  have h1 : (GaloisComparison.qq K' P : ℂ) ^ ((e : ℤ) * (n : ℤ)) * ((GaloisComparison.qq K' P : ℂ)⁻¹) ^ (e * n) = 1 := by
    rw [inv_pow, ← zpow_natCast _ (e * n), Nat.cast_mul]
    exact mul_inv_cancel₀ (zpow_ne_zero _ q0)
  rw [mul_right_comm, h1, one_mul]

theorem regularAlgebraic_of_baseChange (hI : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) {d : ℕ} (C : CycExt K K' d s σ η) (hd : d.Prime) [IsCMField K] (hn : 0 < n)
    {a : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (u : a.Unitary) (u' : π'.Unitary) (w : WBC C.le {cf a hn} {cf π' hn})
    (h : π'.IsRegularAlgebraic) : a.IsRegularAlgebraic := by
  obtain ⟨wt, hw⟩ := h
  have ex : ∀ τ : K →+* ℂ, ∃ φ : K' →+* ℂ, φ.comp (incl C.le) = τ := fun τ => by
    obtain ⟨j, hj⟩ := AutomorphicRepresentationsGL.exists_ext K τ
    exact ⟨j.comp (algebraMap K' Qb), hj⟩
  choose φ hφ using ex
  refine ⟨fun τ => wt (φ τ), fun τ => ⟨(hw _).1, ?_⟩⟩
  have := (hI K K' d s σ η C hd inferInstance {cf a hn} {cf π' hn} (by simpa [AutomorphicTensorProduct.Unit] using u)
    (by simpa [AutomorphicTensorProduct.Unit] using u')).1 w (φ τ)
  rw [hφ] at this
  simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.singleton_bind] at this
  exact this.symm.trans (hw _).2

theorem nu_pol (gl : BaseChangeAndInduction.Glob) {ι : Ql l ≃+* ℂ} {ω : Hecke K} {wts} {ν : G → (Ol l)ˣ} (hν : LocalCoefficients.IsRChar ι ω wts ν)
    (C : CycExt K K' 2 s σ η) [IsCMField K] [IsCMField K'] (hn : 0 < n) {a : Cusp K (Fin n)} (ca : a.IsCC ω)
    {π' : Cusp K' (Fin n)} {R : Rep n (Ol l)} {e : ℕ} (hat : IsAttachedIntegerExponent π' ι e R) (w : WBC C.le {cf a hn} {cf π' hn})
    (r : IsRep (Gal K) R) (hp : IsPolarisedOnTraces₂ (2 * e) (kp K) K (eps l) (gen R)) {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {g : G}
    (hg : g ∈ Gal K) : ((ν g : Ol l) : Ql l) * ((ν (c * g * c⁻¹) : Ol l) : Ql l) = 1 := by
  have hcg := quotientKrullDim.conj_mem_gal_of_isCx hc hg
  have hcg' : ∀ h ∈ Gal K', c * h * c⁻¹ ∈ Gal K' := fun h hh => quotientKrullDim.conj_mem_gal_of_isCx hc hh
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have hh : g * (c * g * c⁻¹) ∈ Gal K' := by
    by_cases m : g ∈ Gal K'
    · exact mul_mem m (hcg' g m)
    · have m' : c * g * c⁻¹ ∉ Gal K' := fun m2 => m (by
        have := hcg' _ m2
        have cc : c⁻¹ = c := inv_eq_of_mul_eq_one_right (AutomorphicRepresentationsGL.La.complexConjugation_sq hc)
        simpa [mul_assoc, cc, AutomorphicRepresentationsGL.La.complexConjugation_sq hc, ← mul_assoc c c] using this)
      have key : ∀ x y : Multiplicative (ZMod 2), x ≠ 1 → y ≠ 1 → x * y = 1 := by decide
      have := key (ξ ⟨g, hg⟩) (ξ ⟨_, hcg⟩) (fun e => m ((hξ _).1 e)) (fun e => m' ((hξ _).1 e))
      rw [← map_mul] at this
      exact (hξ _).1 this
  have e1 := nu_det gl hν C.le hn ca hat w hh
  have hm : ((ν (g * (c * g * c⁻¹)) : Ol l) : Ql l) = ((ν g : Ol l) : Ql l) * ((ν (c * g * c⁻¹) : Ol l) : Ql l) :=
    hν.rc.1.1 g hg _ hcg
  rw [hm] at e1
  rw [e1, r.1.gen _ hg _ hcg, Units.val_mul, Matrix.det_mul, eps_mul, quotientKrullDim.eps_conj]
  have := det_pol ι r hp (PolarisedDeformation.kb.conj_mem hc) (quotientKrullDim.complexConj_not_mem_gal₄ hc) hg hcg
  rw [← this]
  ring

end PolarisedDeformation.kj
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke CycExt incl)
open AutomorphicTensorProduct (WBC cf dualI twI)

noncomputable section
namespace PolarisedDeformation.kj
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ} {s : G} {σ : K' ≃+* K'}
  {η : Hecke K}

theorem two_case (gl : BaseChangeAndInduction.Glob) (hW : BaseChangeAndInduction.WeakLiftFormalProperties) (hD : BaseChangeAndInduction.Desc) (hI : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (C : CycExt K K' 2 s σ η)
    [IsCMField K] [IsCMField K'] (q1 : AutomorphicTensorProduct.IsUnramifiedCMField K) (q2 : AutomorphicTensorProduct.IsUnramifiedCMField K') (hn : 0 < n) (hodd : Odd n)
    {a : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} {R : Rep n (Ol l)} {ι : Ql l ≃+* ℂ} {e : ℕ} (r : IsRep (Gal K) R)
    (hp : IsPolarisedOnTraces₂ (2 * e) (kp K) K (eps l) (gen R)) (hat : IsAttachedIntegerExponent π' ι e R) (u : a.Unitary) (u' : π'.Unitary)
    (ec : π'.cj (IsCMField.complexConj K').toRingEquiv = π'.dual) (w : WBC C.le {cf a hn} {cf π' hn})
    (hra : π'.IsRegularAlgebraic) : ∃ k : ℤ, IsUnitaryConjSelfDual (a.tw (η.pow k)) := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  obtain ⟨ω, ca⟩ := a.exists_cc
  obtain ⟨b, hb⟩ := regularAlgebraic_of_baseChange hI C h2 hn u u' w hra
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar ω _ (LocalCoefficients.Det.alg_cc hb ca) ι
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have E : AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ω (IsCMField.complexConj K).toRingEquiv = ω.pow (-1) :=
    LocalCoefficients.Lift.rc_inj (LocalCoefficients.Lift.isRC_conj hν.rc (AutomorphicRepresentationsGL.La.cc_eq hc) fun g hg => quotientKrullDim.conj_mem_gal_of_isCx hc hg) (LocalCoefficients.Lift.rc_inv hν.rc)
      fun g hg => eq_inv_of_mul_eq_one_right (nu_pol gl hν C hn ca hat w r hp hc hg)
  have hF : BaseChangeAndInduction.Formal C := hD K K' 2 s σ η C h2 q1 q2
  obtain ⟨j, hj⟩ := hF.2.2.2.2 (cf a hn) (cf (T a) hn) (cf π' hn) (by simpa [AutomorphicTensorProduct.Unit] using u)
    (by simpa [AutomorphicTensorProduct.Unit] using T_unit u) (by simpa [AutomorphicTensorProduct.Unit] using u') w (weakBaseChange_conj_dual hW hn ec w)
  have hj : T a = a.tw (η.pow j) := eq_of_singleton_cuspForm_eq (hn := hn) (by simpa [twI] using hj)
  have cT : (T a).IsCC ((AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ω (IsCMField.complexConj K).toRingEquiv).pow (-1)) :=
    AutomorphicRepresentationsGL.cc_dual (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.isCentralCharacter_conj ca _)
  have cw := AutomorphicRepresentationsGL.cc_tw ca (η.pow j)
  rw [← hj] at cw
  have un := (T a).cc_unique cT cw
  rw [E] at un
  have p : ∀ (κ : Hecke K) (m : ℤ) y, (κ.pow m).χ y = κ.χ y ^ m := fun κ m y => by simp [AutomorphicRepresentationsGL.Hecke.pow]
  have q : ∀ (κ κ' : Hecke K) y, (κ.mul κ').χ y = κ.χ y * κ'.χ y := fun _ _ _ => rfl
  have hx : ∀ x, η.χ x ^ (j * n) = 1 := fun x => by
    have := congr(($un).χ x)
    rw [p, p, q, p, p, zpow_neg_one, zpow_neg_one, inv_inv, zpow_natCast, zpow_natCast, ← pow_mul] at this
    exact left_eq_mul.1 this
  have sq : ∀ x, η.χ x ^ 2 = 1 := eta_pow C
  rcases Nat.even_or_odd j with ⟨t, ht⟩ | hjo
  · have e0 : a.tw (η.pow j) = a := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one a fun x => by
      rw [p, zpow_natCast, ht, ← two_mul, pow_mul, sq, one_pow]
    refine ⟨0, ?_⟩
    rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one a (a := η.pow 0) fun x => by rw [p, zpow_zero]]
    exact isUnitaryConjSelfDual_of_fixed u (hj.trans e0)
  · exfalso
    obtain ⟨m, hm⟩ := hjo.mul hodd
    have h1 : ∀ x, η.χ x = 1 := fun x => by
      have := hx x
      rwa [hm, pow_succ, pow_mul, sq, one_pow, one_mul] at this
    obtain ⟨χ, hχ, art⟩ := C.eta
    obtain ⟨ξ, hξ, hs⟩ := C.hom
    have r1 : IsRep (Gal K) (c1 ν) := WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 hν.ch
    have A1 : IsAttachedIntegerExponent ω.cusp ι (0 : ℤ) (c1 ν) := quotientKrullDim.attached_of_heckeCharacter ι 0 ν r1 hν.rc fun g _ => by simp
    have s1 : s ∉ Gal K' := fun m => by
      have := (hξ ⟨s, C.mem⟩).2 m
      rw [hs] at this
      exact one_ne_zero (ofAdd_eq_one.1 this)
    have tz := ka.tr_zero gl inferInstance one_pos A1 hχ art (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one _ h1) s C.mem s1
    rw [Matrix.trace_fin_one, quotientKrullDim.c1_val] at tz
    exact (ν s).ne_zero (Subtype.ext tz)

end PolarisedDeformation.kj

theorem PolarisedDeformation.ka.j0 (gl : BaseChangeAndInduction.Glob) (hW : BaseChangeAndInduction.WeakLiftFormalProperties) (hD : BaseChangeAndInduction.Desc) (hI : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (h1 : BaseChangeAndInduction.P1) : PolarisedDeformation.ka.J0 := by
  intro l n d e _ K K' _ _ ι π' R P₁ s σ η a st C rg _ r hp _ hat _ _ _ _ u ⟨hle, hn, w⟩
  obtain ⟨⟨⟨i1, c1⟩, ⟨i2, c2⟩⟩, -⟩ := PolarisedDeformation.step_cyc st
  have hd : d.Prime := st.2.2.1
  obtain ⟨u', cm', ec⟩ := rg.conjSelfDual₂
  by_cases h2 : d = 2
  · subst h2
    exact PolarisedDeformation.kj.two_case gl hW hD hI C c1 c2 hn rg.odd r hp hat u u' ec w rg.ra
  · exact PolarisedDeformation.kj.odd_case hW hD h1 C hd h2 c1 c2 hn u u' ec w
end
end
