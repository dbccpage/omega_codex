import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.PolarisationForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.ChoiceOfFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.BrauerNesbitt
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.RationalStructure
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.PolarisationOverFiniteField
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.ReferencePointClass
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.SymmetricForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.TraceIdentityImpossible
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicDegreeStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.OddPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.BigMonodromy
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.Goursat
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.FromLocalPicardLefschetz
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.QuadricCharts
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.StatementComparison
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.SystemsAndTotallyReal
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.TraceIdentity
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.PrimeSwitchFiniteInertia
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.X DworkFamily.FontaineMazurAllRanks DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction DworkFamily.ClearedFamilyPolarisation DworkFamily.FiniteOrderTwist
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ} {μ : HodgeTateWeightFamily p}

theorem finiteInertia_teichmuller_twist (b : B1 ιp ιl Fp Fl C L c r ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B μ) (hF : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L r) :
    AutomorphyLifting.HasFiniteInertiaImageAwayFromEll (Lp ⊔ L) (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) := by
  intro P hP hp
  obtain ⟨N₁, f₁, h₁⟩ := hF P hP hp
  obtain ⟨N₀, f₀, h₀⟩ := b.cdE.sm
  have := f₀
  have := f₁
  refine ⟨N₁ ⊔ N₀, inferInstance, fun g hg => ?_⟩
  have g1 : g ∈ Gal N₁ := Gal_anti le_sup_left hg.2
  have g0 : g ∈ Gal N₀ := Gal_anti le_sup_right hg.2
  rw [CharacterTwistImage.tw_one (h₀ g hg.1.2 g0)]
  exact h₁ g ⟨⟨hg.1.1, Gal_anti le_sup_right hg.1.2⟩, g1⟩

theorem swS (clif : DworkFamily.ResidualMatchingAllRanks.CliffordCentralExtension) (liftW : AutomorphyLifting.X.LiftW) (liftB : AutomorphyLifting.E.LiftB) (gal0 : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (seed : SeedX)
    (fw : DworkFamily.T.CrystallineLiftWeightsConstant) (hAt : AutomorphyLifting.E.At) (hCh : PolarisedDeformation.K.Ch) (hSim : PolarisedDeformation.K.Sim) (hLw : LocalLiftingRing.Laws PadicHodge.D)
    (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : PrimeSwitchSmallPrime := by
  intro n hn3 N
  obtain ⟨C₂, h₂⟩ := liftB n
  obtain ⟨C₁, h₁⟩ := fw n (N - 2)
  refine ⟨C₂ + C₁, ?_⟩
  intro u p l _ _ jp jl ιp ιl Jp Jl Fp Fl L _ c r ψp ψl Lp τ η η' D₀ e μ hp2 hF sw Rs Bo hX
  have lp : l.Prime := Fact.out
  have lC := sw.lC
  have par := sw.par
  have hN := one_lt par
  obtain ⟨m, c₁, τ₁, m0, ml, hc, hτ⟩ := scale_ex lp N (by omega) (c := c) (τ := τ)
    (fun P hP hl => (sw.cl P hP hl).2.1) (fun P hP hl => (Rs.good P hP hl).1)
  obtain ⟨B, b⟩ := b1_ex sw Rs Bo m0 ml hc hτ
  have fL := b.fL
  have nf : NumberField (Lp ⊔ L : Fld) := hu.nf fL
  refine ⟨nf, ?_⟩
  have one := par.np.one_lt
  have n0 := par.np.pos
  obtain ⟨π₀, w₀, a₀, s₀⟩ := b.seed seed hLw hSim
  have box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box n (n - 1) (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) :=
    fun P hP hl => b.box_twisted_family_fibre hLw hP hl hSim fun R R' μ => h₁ l (Lp ⊔ L) P R R' μ (by omega)
  have lf : AutomorphyLifting.IsPolarisedLift (Lp ⊔ L) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) :=
    ⟨b.rVl fL le_rfl, b.polarised_twist_at_l fL le_rfl, b.residual_iso_twisted_fibres, ⟨B, fun P hP o => b.uVl hP o⟩, b.big_residual_twisted_family_fibre⟩
  obtain ⟨π₁, w₁, a₁⟩ := h₂ l (Lp ⊔ L) ιl π₀ _ _ one fL ⟨by omega, fun P hP hl => b.decl hP hl⟩ w₀ s₀ a₀ lf box
  have ra : π₁.IsRegularAlgebraic := ⟨0, w₁.2⟩
  obtain ⟨⟨R, aR, sR⟩, cmpR⟩ := gal0 p n (Lp ⊔ L) ιp π₁ n0 fL w₁.1 ra
  have cmp := cmpR R aR sR
  have cpM := b.charpoly_eq_over_cyclotomic aR a₁
  have gal : GalOver (kp (Lp ⊔ L)) ((Lp ⊔ L) ⊔ cyc N) := ⟨inf_le_left.trans le_sup_left, fun g hg h hh =>
    mem_Gal_sup.2 ⟨mh1.conj_mem_gal_of_cm_kp fL.1 hg (Gal_sup_le_left hh), conj_mem_gal_cyclotomic g h (Gal_sup_le_right hh)⟩⟩
  have cm : ∀ s ∈ Gal (kp (Lp ⊔ L)), ∀ g ∈ Gal (Lp ⊔ L), s * g * s⁻¹ * g⁻¹ ∈ Gal ((Lp ⊔ L) ⊔ cyc N) := fun s hs g hg =>
    mem_Gal_sup.2 ⟨(Gal (Lp ⊔ L)).mul_mem (mh1.conj_mem_gal_of_cm_kp fL.1 hs hg) ((Gal (Lp ⊔ L)).inv_mem hg), comm_cyc' hN⟩
  have rVp := b.rVp fL le_rfl
  have iV : Iso (Gal (Lp ⊔ L)) (TensorProductLifting.tw (red r) η) (red (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹)) := b.reduction_twist_teichmuller ▸ b.iV
  obtain ⟨π₃, c₃, ra₃, i₃, aV⟩ := twistM_of clif hAt hCh hL hT p n (Lp ⊔ L) ((Lp ⊔ L) ⊔ cyc N) ιp π₁ R
    (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) n0 fL gal le_sup_left b.fM.1.fd cm w₁.1 ra aR sR
    cmp.1 rVp ⟨B, fun P hP o => b.uVp hP o⟩ (TensorProductLifting.irr_gen (irr_iso (iso_mono Gal_sup_le_left iV) hX))
    (b.polarised_twist_at_p fL le_rfl) cpM
  have lf2 : AutomorphyLifting.IsPolarisedLift (Lp ⊔ L) (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) :=
    ⟨b.rT, b.polarised_teichmuller_twist₂, b.iV, b.aeT, b.bigr⟩
  obtain ⟨π₂, c₂, ra₂, i₂, a₂⟩ := liftW p n (Lp ⊔ L) ιp π₃ _ _ μ one hp2 fL c₃ ra₃ aV lf2 (finiteInertia_teichmuller_twist b hF)
    fun P hP hp => have h := b.pcT hLw hSim (hL p) (hT p) hP hp; ⟨h.1, h.2, fun j _ => sw.reg j⟩
  have cdχ := CharacterTwistImage.isConjDualFiniteOrderChar_inv b.cdE
  obtain ⟨π, cπ, rπ, iπ, a⟩ := exists_twist_infinityType_eq_tower hAt hCh (hL p) (hT p) fL n0 c₂ ra₂ (hf.rep_of (CharacterTwistImage.isChar_of_isConjDualFiniteOrderChar cdχ)) cdχ.sm cdχ.cd a₂
  rw [CharacterTwistImage.tw_inv] at a
  refine ⟨π, ⟨cπ, rπ, fun j => ?_, a⟩⟩
  have ej : ιp.symm.toRingHom.comp (ιp.toRingHom.comp j) = j := RingHom.ext fun x => by simp
  rw [iπ, i₂, ej]

end DworkFamily.FontaineMazurCoprimeCase.PrimeSwitchFiniteInertia

namespace DworkFamily.FontaineMazurCoprimeCase
open DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks

open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem primeSwitchIrreducible_smallPrime : PrimeSwitchSmallPrime :=
  have h := LocalLanglandsCorrespondence.Top.coh
  have K : PolarisedDeformation.ChainHypotheses := AutomorphicTensorProduct.TensorProductFromCohomology.lifting_hypotheses_bundle_of h
  have seed : SeedX := DworkFamily.AutomorphicInductionAllRanks.seedX_of K.S.sp K.S.desc AutomorphyLifting.E.at' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  PrimeSwitchFiniteInertia.swS DworkFamily.ResidualMatchingAllRanks.cliffordCentralExtension_holds AutomorphyLifting.X.liftWMain (AutomorphyLifting.E.automorphy_lifting_split (AutomorphyLifting.E.inp AutomorphyLifting.spec)) AutomorphyLifting.E.gal0Main seed (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille K.R.flirr)
    AutomorphyLifting.E.at' PolarisedDeformation.K.ch PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)

end DworkFamily.FontaineMazurCoprimeCase

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur

theorem residualTwistRationalModel_smallPrime : AuxiliaryRepresentationSmallPrime := by
  intro N n p f a _ F _ _ L r ψ h3 hN hp2 hnp ha haf h2 hpw hFL fd rep pol sym fixr hψ1 hψ ok
  have hn : 0 < n := by omega
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have le : Gal L ≤ Gal F := Gal_anti hFL
  have hom : IsHom (Gal F) r := rep.1
  have homb : IsHom (Gal L) (red r) := fun x hx y hy => by
    simp only [red, hom x (le hx) y (le hy), map_mul]
  have irrL : Irr (Gal L) (red r) := fun V hV => ok.irr V fun x hx v hv => by
    rw [InitialDataFieldChoice.red_tw_val, Matrix.smul_mulVec]
    exact V.smul_mem _ (hV x hx v hv)
  have irrF : Irr (Gal F) (red r) := fun V hV => irrL V fun x hx v hv => hV x (le hx) v hv
  have irrG : Irr (Gal F) (gen r) :=
    ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.lat n p F inferInstance).2 (Gal F) r r hom hom ⟨1, fun g _ => by simp⟩).2 irrF
  have hd1 : n * (p ^ a - 1) ∣ p ^ f - 1 := Dvd.dvd.trans ⟨4 * n, by ring⟩ hpw
  have hd2 : 2 * (p ^ a - 1) ∣ p ^ f - 1 := Dvd.dvd.trans ⟨2 * n ^ 2, by ring⟩ hpw
  have hc0 : ∀ g ∈ Gal L, ec p g ^ (n - 1) ≠ 0 := fun g _ => pow_ne_zero _ (ec_ne_zero g)
  have core : Even n → ∀ s ∈ Gal (kp L), s ∉ Gal L → GreenbergWilesCohomology.Conj s →
      ∃ B : Matrix (Fin n) (Fin n) (kl p), IsUnit B.det ∧ Bᵀ = B ∧ C.Fix (p ^ a) B ∧
        Sol (Gal L) (fun g => ec p g ^ (n - 1)) (fun g => red r (s * g * s⁻¹)) (red r) B := by
    intro ev s hs ho hc
    have sF : s ∈ Gal (kp F) := kb.conj_mem hc
    have oF : s ∉ Gal F := AutomorphyLifting.X.HodgeTatePolarisationCM.complexConj_not_mem_gal_of_isCMField₂ F hc
    obtain ⟨A, hA⟩ := exA hn hom pol irrG sF oF
    obtain ⟨B, b0, bs, bt⟩ := exBar hn A hA
    have bt' := bt (sym ev s sF hc A hA)
    have bL : Sol (Gal L) (fun g => ec p g ^ (n - 1)) (fun g => red r (s * g * s⁻¹)) (red r) B :=
      fun g hg => bs g (le hg)
    have ub := unit_of_sol hc0 irrL b0 bL
    have fS := sol_frob (p := p) (a := a) (fun g _ => by rw [← pow_mul, mul_comm, pow_mul, frobenius_ec_pow_prime_pow])
      (fun g hg => fixr g (le hg)) (fun g hg => fixr _ (conj_mem_gal_of_cm₅ sF oF (le hg))) bL
    obtain ⟨b, hb⟩ := sol_uniq hn hc0 irrL bL fS ub
    obtain ⟨t, t0, ht⟩ := frob_scale ha b0 hb
    refine ⟨t • B, ?_, ?_, ht, fun g hg => ?_⟩
    · rw [Matrix.det_smul]
      exact (IsUnit.mk0 _ (pow_ne_zero _ t0)).mul ub
    · rw [Matrix.transpose_smul, bt']
    · have := bL g hg
      simp only at this ⊢
      conv_rhs => rw [← this]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      rw [smul_comm]
  have uniq : Even n → ∀ s ∈ Gal (kp L), s ∉ Gal L → GreenbergWilesCohomology.Conj s → ∀ Jm : GL (Fin n) (kl p),
      (∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b →
        ((b.val : ℕ) : kl p) ^ (N - 2) • (red (TensorProductLifting.tw r ψ) (s * g * s⁻¹)).val =
          Jm.val * ((red (TensorProductLifting.tw r ψ) g)⁻¹.val)ᵀ * Jm⁻¹.val) →
      ∃ (B : Matrix (Fin n) (Fin n) (kl p)) (c : kl p), c ≠ 0 ∧ IsUnit B.det ∧ Bᵀ = B ∧ C.Fix (p ^ a) B ∧
        Jm.val = c • B := by
    intro ev s hs ho hc Jm hJ
    obtain ⟨B, u, bt, bf, bs⟩ := core ev s hs ho hc
    obtain ⟨c, hc'⟩ := sol_uniq hn hc0 irrL bs (polarisation_solves_residual_equation hn hN (hψ s hs ho) hJ) u
    refine ⟨B, c, ?_, u, bt, bf, hc'⟩
    rintro rfl
    have := Matrix.GeneralLinearGroup.det_ne_zero Jm
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    apply Matrix.GeneralLinearGroup.det_ne_zero Jm
    rw [hc', zero_smul, Matrix.det_zero]
  refine ⟨ok.hom, ok.sm, ⟨red r, residualCharacter ψ, homb, fun g hg => fix_mono (fixr g (le hg)) haf,
    fun g _ => InitialDataFieldChoice.red_tw_val r ψ g, fun g hg => ?_⟩, ok.irr, ok.pol, ?_, ?_⟩
  · exact root_fix hn ha (Matrix.GeneralLinearGroup.det_ne_zero _) (det_fix (fixr g (le hg))) hd1
  · intro ev s hs ho hc Jm hJ
    obtain ⟨B, c, -, -, bt, -, e⟩ := uniq ev s hs ho hc Jm hJ
    rw [e, Matrix.transpose_smul, bt]
  · intro ev s hs ho hc Jm hJ μ hμ
    obtain ⟨B, c, c0, u, -, bf, e⟩ := uniq ev s hs ho hc Jm hJ
    rw [e, smul_smul] at hμ ⊢
    exact det_sq ev ha haf hd2 bf u (mul_ne_zero μ.ne_zero c0) hμ

end DworkFamily.FontaineMazurCoprimeCase

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.AuxiliaryFieldSmallPrime
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields DworkFamily.Q DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.X.RegularWeightBaseExtension DworkFamily.X.RegularWeightInitialReduction DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData DworkFamily.FontaineMazurCoprimeCase
set_option backward.isDefEq.respectTransparency false

variable {N e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {L₀ L : Fld} {c : Qb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)}

theorem res_ofS (hRho : AuxiliaryRepresentationSmallPrime) (hPolM : Z.MatrixPolarisationOfTraces) {Cc f a : ℕ} {F : Fld} [NumberField F] [IsCMField F] [NumberField L]
    {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p}
    (sw : PrimeSwitchInput N n u p l jp jl ιp ιl Jp Jl Fp Fl Cc L c R ψp ψl D₀ e μ) (le : L₀ ≤ L) (FL : F ≤ L)
    (pf : p ^ f ≡ 1 [MOD N]) (a0 : 0 < a) (af : a ∣ f) (d2 : 2 * n * n.totient * a ∣ f)
    (pw : 4 * n ^ 2 * (p ^ a - 1) ∣ p ^ f - 1) (p2 : p ≠ 2) (np : ¬ p ∣ n)
    (repF : IsRep (Gal F) R) (polF : PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen R)) (symF : Even n → SymPol F R)
    (fixF : ∀ g ∈ Gal F, C.Fix (p ^ a) (red R g).val)
    (fix : ∀ g ∈ Gal L, C.Fix (p ^ a) (red R g).val)
    (irr : Irr (Gal L) (red R))
    (atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Dec P ⊓ Gal L₀,
      red (TensorProductLifting.tw R ψp) g = 1 ∧ red (Fp.R c 0) g = 1)
    {Y : Fld} (fY : FiniteDimensional ℚ Y) (gY : GalOver ⊥ Y) (lY : L ≤ Y) :
    DworkCurveStepHypSmallPrime N n u p f l Fp Fl L c (red (TensorProductLifting.tw R ψp)) Y := by
  have fL := sw.fd
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have ψhom := hf.c1_hom sw.ψrp
  have hom : IsHom (Gal L) (red (TensorProductLifting.tw R ψp)) := hom_tw sw.rep.1 ψhom
  have irrρ : Irr (Gal L) (red (TensorProductLifting.tw R ψp)) := irr_tw _ irr
  have n1 : 1 ≤ n := sw.par.np.pos
  have ne1 : n + 1 ≤ N := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.n_lt sw.par
  have rho : ResidualRepHypothesesFq N n p (p ^ f) L (red (TensorProductLifting.tw R ψp)) := ⟨hom, smooth_red_twist fd sw.rep sw.ψrp,
    ⟨red R, fun g => M.TwistedCountIntegrality.rU p (ψp g), QuadraticStepLemmas.hom_red sw.rep, fun g hg => fix_dvd af (fix g hg), fun g hg => by
      rw [red_tw_val]
      rfl⟩, irrρ,
    hPolM p n N L _ fL hom irrρ (pol_tr ne1 n1 ψhom sw.pol sw.psiConjugateDual)⟩
  exact { par := sw.par, pl := sw.pl, pN := sw.pN, lN := sw.lN, pf := pf, l1 := sw.l1N, p2 := p2
          np := np, fd := fL, k0 := sw.k0, om := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.acts_through_neg_memPowersMod fL sw.par sw.k0
          const_mem_plusField := sw.const_mem_plusField, c0 := sw.c0
          rho := hRho N n p f a F L R ψp sw.par.n3 (by omega) p2 np a0 af d2 pw FL fL repF polF symF fixF sw.ψrp sw.psiConjugateDual rho
          atl := fun P hP lP => ⟨sw.cl P hP lP, fun x hx => sw.lsplit P hP lP hx.1, fun g hg => by
            have m : g ∈ Dec P ⊓ Gal L₀ := ⟨hg.1, Gal_anti le hg.2⟩
            exact ⟨⟨1, by rw [(atl P hP lP g m).1]; simp⟩, ⟨1, by rw [(atl P hP lP g m).2]; simp⟩⟩⟩
          fY := fY, gY := gY, lY := lY }

theorem after_L0S (h0 : Z.ExistsSplitPrime) (hPsi : TwistingCharacterExists) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hPolM : Z.MatrixPolarisationOfTraces) (hQU : T.GrothendieckQuasiUnipotence)
    (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : DworkBigImageWeight) (hRho : AuxiliaryRepresentationSmallPrime) {f a : ℕ} {F X₁ : Fld} [NumberField F] [IsCMField F]
    {φ₀ : Qb →+* ℂ} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} (hpar : IsDworkParameterAnyRank N n u) (nn : IsPrimeDivisorOfSquarefree N e) (hu : orderOf (u : ZMod e) = n)
    (hp : ¬ p ∣ N) (hJ : PrimeOrderBound n < e)
    (pn : p ≠ n) (fL : Fd L₀) (k0 : K0 N n u ≤ L₀)
    (hRU : ∀ L, L₀ ≤ L → Fd L → RegularDeRhamOverExtension p L R μ)
    (FL₀ : F ≤ L₀) (dF : LinearlyDisjointFromGalois F L₀ X₁) (dC : LinearlyDisjointFromGalois F (L₀ ⊔ cyc N : Fld) X₁) (fX₁ : FiniteDimensional ℚ X₁)
    (gX₁ : GalOver ⊥ X₁)
    (hom : IsHom (Gal F) (red R)) (ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red R g = 1) (cX : cyc p ≤ X₁)
    (fix : ∀ g ∈ Gal F, C.Fix (p ^ a) (red R g).val)
    (repF : IsRep (Gal F) R) (polF : PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen R)) (symF : Even n → SymPol F R)
    (bigF : Big F (red R))
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u)
    (pf : p ^ f ≡ 1 [MOD N]) (a0 : 0 < a) (af : a ∣ f) (d2 : 2 * n * n.totient * a ∣ f)
    (pw : 4 * n ^ 2 * (p ^ a - 1) ∣ p ^ f - 1) (p2 : p ≠ 2) (np : ¬ p ∣ n)
    {Cc : ℕ} (C' : ℕ) (pC : p ≤ C') (CC : Cc ≤ C') (nC : 2 * n + 1 ≤ C') :
    ∃ (L : Fld) (_ : NumberField L) (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ N) (c : Qb)
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld), FieldTower₃ L₀ L ∧ C' < l ∧
      DworkCurveStepHypSmallPrime N n u p f l (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) L c
        (red (TensorProductLifting.tw R ψp)) Y ∧
      PrimeSwitchInput N n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) Cc L c R ψp ψl D₀ e μ ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red R) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹))) ∧
      ∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Irr (Gal (K' ⊔ cyc N)) (red R) := by
  have cm := fL.1
  have fd₀ : FiniteDimensional ℚ L₀ := cm.fd
  have repL₀ := (hRU L₀ le_rfl fL).rep
  obtain ⟨l, fl, ιl, hl, c, c₁, ψp, ψl, D₀, Bc, lC, pre, atl⟩ := pre_ex (J := J) (Fm := Fm) (ιp := ιp) (φ₀ := φ₀)
    h0 hPsi hCh hpar nn hu hp hJ pn fL k0 repL₀ ht h1 C' pC
  have cechNerveFace : FiniteDimensional ℚ (cyc N) := AutomorphyLiftingStatement.fd_cyc nn.Npos
  have fS : FiniteDimensional ℚ (X₁ ⊔ L₀ ⊔ cyc N : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fX₁ fd₀) cechNerveFace
  obtain ⟨X', fX', leX', nX'⟩ := exists_normal (X₁ ⊔ L₀ ⊔ cyc N : Fld)
  have gX' : GalOver (kp L₀) X' := ⟨cm.le.trans ((le_sup_right.trans le_sup_left).trans leX'),
    fun g _ h hh => nX' g h hh⟩
  obtain ⟨L, nL, tw, dL, sw⟩ := exists_tower_primeSwitchInput hQU hFl pre hRU fX' gX' (lt_of_le_of_lt CC lC)
  have le : L₀ ≤ L := mh1.le_of_fieldTower₃ tw
  have fLL := sw.fd
  have fd : FiniteDimensional ℚ L := fLL.1.fd
  have FL : F ≤ L := FL₀.trans le
  have dFL : LinearlyDisjointFromGalois F L X₁ := disj_tr dF fun g hg => by
    obtain ⟨h, hh, m⟩ := dL g hg
    exact ⟨h, hh, Gal_anti (le_sup_left.trans (le_sup_left.trans leX')) m⟩
  have bigL := big_L dFL FL hom ker cX bigF
  have irrL : Irr (Gal L) (red R) := irr_mono inf_le_left bigL.1
  have fixL : ∀ g ∈ Gal L, C.Fix (p ^ a) (red R g).val := fun g hg => fix g (Gal_anti FL hg)
  have cL : c ∈ L := fLL.1.le sw.const_mem_plusField
  have rF : IsRep (Gal L) ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) := (Fm l (jOf ιl φ₀) N u hpar hl).rep L c 0 fd sw.k0 cL
    (zero_mem _) sw.c0 (by rw [zero_pow nn.Npos.ne']; exact sw.c0.symm)
  have rW : IsRep (Gal L) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF sw.ψrl
  obtain ⟨P₀, hP₀, -⟩ := id sw.two0
  have bigW := hBW N n u l e _ ιl _ (Fm l (jOf ιl φ₀) N u hpar hl) L c (fun g => (ψl g)⁻¹) D₀ sw.par sw.ep sw.eN sw.l1N (by omega) fLL
    sw.k0 sw.const_mem_plusField sw.c0 sw.dv0 ⟨P₀, hP₀⟩ sw.tyW (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => WeilDeligneTheory.A.isWeilCharacter_inv (TensorProductLifting.isRep_diagonalCharacters_iff.1 sw.ψrl 0)) sw.lsplit
  obtain ⟨XR, fR, gR, lR, hXR⟩ := hBigImageDisjointExtension p n L R fLL sw.rep bigL
  obtain ⟨XW, fW, gW, lW, hXW⟩ := hBigImageDisjointExtension l n L _ fLL rW bigW
  have fc' : FiniteDimensional ℚ (cyc p) := AutomorphyLiftingStatement.fd_cyc (Fact.out : p.Prime).pos
  have A1 : XR ≤ XR ⊔ XW ⊔ cyc p ⊔ (X₁ ⊔ cyc N) := (le_sup_left.trans le_sup_left).trans le_sup_left
  have A2 : XW ≤ XR ⊔ XW ⊔ cyc p ⊔ (X₁ ⊔ cyc N) := (le_sup_right.trans le_sup_left).trans le_sup_left
  have A4 : X₁ ⊔ cyc N ≤ XR ⊔ XW ⊔ cyc p ⊔ (X₁ ⊔ cyc N) := le_sup_right
  have B1 : X₁ ≤ X' := (le_sup_left.trans le_sup_left).trans leX'
  have B2 : cyc N ≤ X' := le_sup_right.trans leX'
  refine ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, XR ⊔ XW ⊔ cyc p ⊔ (X₁ ⊔ cyc N), tw, lC, ?_, sw,
    fun K' a b => ⟨hXR _ K' A1 a b, hXW _ K' A2 a b⟩, fun K' a b => ?_⟩
  · exact res_ofS hRho hPolM sw le FL pf a0 af d2 pw p2 np repF polF symF fix fixL irrL atl
      (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fR fW) fc') (AutomorphyLiftingStatement.fd_sup fX₁ cechNerveFace))
      (sup_gal (sup_gal (sup_gal gR gW) (gal_cyc p)) (sup_gal gX₁ (gal_cyc N))) (lR.trans A1)
  · refine fun V hV => bigF.1 V fun g hg v hv => ?_
    obtain ⟨h₁, hh₁, m₁⟩ := dC g hg.1
    obtain ⟨a₁, a₂⟩ := mem_Gal_sup.1 hh₁
    obtain ⟨h₂, hh₂, c₂, m₂⟩ := step_cyc dL B2 a₁ a₂
    obtain ⟨h₃, hh₃, c₃, m₃⟩ := step_cyc b (le_sup_right.trans A4) hh₂ c₂
    have w : h₃⁻¹ * g ∈ Gal X₁ := by
      have e : h₃⁻¹ * g = (h₃⁻¹ * h₂) * ((h₂⁻¹ * h₁) * (h₁⁻¹ * g)) := by group
      rw [e]
      exact mul_mem (Gal_anti (le_sup_left.trans A4) m₃) (mul_mem (Gal_anti B1 m₂) m₁)
    have hF : h₃ ∈ Gal F := Gal_anti (FL.trans a) hh₃
    have mF : h₃⁻¹ * g ∈ Gal F := mul_mem (inv_mem hF) hg.1
    have e : g = h₃ * (h₃⁻¹ * g) := by group
    have e2 : red R g = red R h₃ := by
      conv_lhs => rw [e]
      rw [hom _ hF _ mF, ker _ mF w, mul_one]
    rw [e2]
    exact hV h₃ (mem_Gal_sup.2 ⟨hh₃, c₃⟩) v hv

end DworkFamily.FontaineMazurCoprimeCase.AuxiliaryFieldSmallPrime
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData

theorem step0xS_of (h0 : Z.ExistsSplitPrime) (hCyc : SplitCyclotomicTower) (hPsi : TwistingCharacterExists) (hPolM : Z.MatrixPolarisationOfTraces) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hQU : T.GrothendieckQuasiUnipotence)
    (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : DworkBigImageWeight) (hche : DworkFamily.DeterminantClassAllRanks.ModulusChoiceAnyRank) (hRho : AuxiliaryRepresentationSmallPrime) : InitialReductionSmallPrime := by
  intro n p _ F _ _ ιp r μ J Fm C Cl φ₀ n3 p2 npl rep pol sym ae reg cr bigF
  have pp : p.Prime := Fact.out
  obtain ⟨M', fM, hM⟩ := th2.sm_red_of_isRep rep
  have fF : FiniteDimensional ℚ F := inferInstance
  have fc : FiniteDimensional ℚ (cyc p) := AutomorphyLiftingStatement.fd_cyc pp.pos
  have fS : FiniteDimensional ℚ (F ⊔ M' ⊔ cyc p : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fF fM) fc
  obtain ⟨X₁, fX₁, leX₁, nX₁⟩ := exists_normal (F ⊔ M' ⊔ cyc p : Fld)
  have gX₁ : GalOver ⊥ X₁ := ⟨bot_le, fun g _ h hh => nX₁ g h hh⟩
  have FX : F ≤ X₁ := (le_sup_left.trans le_sup_left).trans leX₁
  have MX : M' ≤ X₁ := (le_sup_right.trans le_sup_left).trans leX₁
  have cX : cyc p ≤ X₁ := le_sup_right.trans leX₁
  obtain ⟨n₀, hn₀⟩ := AutomorphyLiftingStatement.ram_bound fX₁
  obtain ⟨a, a0, trF⟩ := DworkFamily.Q.fina n p F r fF rep
  obtain ⟨N, u, ee, hN, hpr, -, hed, h0a, -, par, hp, sqN, copN, nneg, nmeet, d2, pw⟩ :=
    hche n p a (n₀ + PrimeOrderBound n + n + p + 3 + C) n3 pp p2 npl a0
  have hB : ∀ t : ℕ, t.Prime → t ∣ N → n₀ + PrimeOrderBound n + n + p + 3 + C < t := big_of hN hpr
  have hm : n ∈ n.divisors.erase 1 := Finset.mem_erase.2 ⟨by omega, Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩⟩
  have ep : (ee n).Prime := (hpr n (Finset.mem_insert_of_mem hm)).1
  have eNd : ee n ∣ N := by
    rw [hN]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hm) _
  have nn : IsPrimeDivisorOfSquarefree N (ee n) := ⟨ep, eNd, sqN⟩
  have hu : orderOf (u : ZMod (ee n)) = n := (hed n hm).1
  have eB := hB _ ep eNd
  have cop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd pp).2 hp
  have f0 : 0 < orderOf (p : ZMod N) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient cop)
    rw [Nat.cast_pow, Nat.cast_one] at h
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one h) (Nat.totient_pos.2 nn.Npos)
  have pf : p ^ orderOf (p : ZMod N) ≡ 1 [MOD N] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
    rw [Nat.cast_pow, pow_orderOf_eq_one, Nat.cast_one])
  have af : a ∣ orderOf (p : ZMod N) := (dvd_mul_left a (2 * n * n.totient)).trans d2
  have chx : DworkParameterChoices N n u p (orderOf (p : ZMod N)) a := ⟨par, hp, sqN, copN, fun t tp td => by
      have := hB t tp td
      omega, fun d hd h1 => by
      have hm' : d ∈ n.divisors.erase 1 := Finset.mem_erase.2 ⟨by omega, Nat.mem_divisors.2 ⟨hd, by omega⟩⟩
      refine ⟨ee d, (hpr d (Finset.mem_insert_of_mem hm')).1, ?_, hed d hm'⟩
      rw [hN]
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hm') _,
    ⟨ee 0, (hpr 0 (Finset.mem_insert_self _ _)).1, by rw [hN]; exact dvd_mul_right _ _, h0a⟩,
    f0, rfl, a0, af, d2, pw, nneg, nmeet⟩
  obtain ⟨X, fix⟩ := FZ.rat_q a0 (QuadraticStepLemmas.hom_red rep) (irr_mono inf_le_left bigF.1) trF
  have repR : IsRep (Gal F) (cj X r) := ConjugationInvariance.isRep_repConj X rep
  have homR := QuadraticStepLemmas.hom_red repR
  have bigR : Big F (red (cj X r)) := by
    rw [red_conjRep₂]
    exact ChoiceOfFields.big_conj_rep _ bigF
  have ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red (cj X r) g = 1 := fun g hg m => by
    rw [red_conjRep₂]
    simp [cj, hM g hg (Gal_anti MX m)]
  obtain ⟨Bae, hBae⟩ := id ae
  set T : Finset ℕ := insert p (N.primeFactors ∪ Bae) with hT
  have pT : p ∈ T := Finset.mem_insert_self _ _
  have NT : ∀ {t : ℕ}, t.Prime → t ∣ N → t ∈ T := fun tp td => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Nat.mem_primeFactors.2 ⟨tp, td, sqN.ne_zero⟩))
  obtain ⟨B₁, hB₁⟩ := exists_finset_places_over_primes (F := F) T
  obtain ⟨S, hS⟩ := ChoiceOfFields.frob_cosets hCh FX fX₁
  refine ⟨B₁ ∪ S, fun Q hQ => ?_⟩
  have he : ∀ (t : ℕ) (P : Ideal Zb) (hP : P.IsMaximal), t.Prime → t ∣ N → (t : Zb) ∈ P → (pt F P hP).v ∈ B₁ ∪ S :=
    fun t P hP tp td tP => Finset.mem_union_left _ (hB₁ P hP fun o => o t (NT tp td) tp tP)
  have hfro : ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ B₁ ∪ S ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X₁ := fun g hg => by
    obtain ⟨P, hP, φ, a, b, c⟩ := hS g hg
    exact ⟨P, hP, φ, Finset.mem_union_right _ a, b, c⟩
  obtain ⟨tw0, fL₀, dF, dC, t, ht, h1⟩ := l0_ex hFl hCyc Q hQ FX gX₁ par sqN
    (fun t tp td => hn₀ t tp (by have := hB t tp td; omega)) he hfro
  have h1e : ∀ z : Qb, z ^ ee n = 1 → t z = z ^ u := fun z hz => h1 z (by
    obtain ⟨m, hm'⟩ := eNd
    rw [hm', pow_mul, hz, one_pow])
  have FL₀ : F ≤ Q.k ⊔ K0 N n u := Q.le.trans le_sup_left
  obtain ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, Y, tw, lC, res, sw, bigs, irrs⟩ := AuxiliaryFieldSmallPrime.after_L0S (ιp := ιp) (φ₀ := φ₀) (J := J)
    (Fm := Fm) (f := orderOf (p : ZMod N)) (Cc := Cl N) h0 hPsi hCh hPolM hQU hFl hBigImageDisjointExtension hBW hRho par nn hu
    hp (by omega) (fun h => npl (dvd_of_eq h)) fL₀ le_sup_right
    (fun L le fL => DworkFamily.X.RegularWeightBaseExtension.regularDeRhamOverExtension_conj (FL₀.trans le) fL X rep pol ae reg cr) FL₀ dF dC fX₁ gX₁ homR ker cX fix repR
    (ConjugationInvariance.polarised_repConj X pol) (fun ev => symPol_conj X (sym ev)) bigR ht h1e pf a0 af d2 pw p2 npl
    (C + Cl N + p ^ (orderOf (p : ZMod N) * n ^ 2) + 2 * n + 1 + p) (by omega) (by omega) (by omega)
  refine ⟨L, nL, N, orderOf (p : ZMod N), a, u, l, ee n, fl, ιl, par, hp, hl, c, X, ψp, ψl, D₀, Y, tw0.trans tw, by omega,
    by omega, by omega, chx, fun t tp td => by have := hB t tp td; omega, res, sw, bigs, irrs, fun P hP => ?_⟩
  by_cases o : Off T P
  · exact Or.inr ⟨o p pT pp, BrauerDescentCMFields.unram_mono Q.le (hBae P hP fun t ht => o t
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht)))⟩
  · exact Or.inl (sq_spl hFl Q hQ hP (Finset.mem_union_left _ (hB₁ P hP o)))

theorem step0xS : InitialReductionSmallPrime :=
  step0xS_of DworkFamily.Z.existsSplitPrime_holds splitCyclotomicTower_holds (twistingCharacterExists_of_cmCharacterExistence DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM
    TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain bigl bigWeX (DworkFamily.DeterminantClassAllRanks.modulus_choice_any_rank (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) residualTwistRationalModel_smallPrime

end DworkFamily.FontaineMazurCoprimeCase

end
end
section
open Matrix
noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.TraceKernelSurjectivity
open DworkFamily.C.BrauerNesbittIrreducible₂
variable {K : Type} [Field K] {n : ℕ} {H : Type} [Group H]

lemma eq_zero_of_trace {A : Matrix (Fin n) (Fin n) K} (h : ∀ M, (A * M).trace = 0) : A = 0 := by
  ext i j
  have := h (Matrix.single j i 1)
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq] using this

lemma ker_sub {R : Type} [Ring R] [Algebra K R] (a b : R →ₐ[K] Matrix (Fin n) (Fin n) K)
    (hs : Function.Surjective b) (htr : ∀ x, (a x).trace = (b x).trace) {x : R} (hx : a x = 0) : b x = 0 :=
  eq_zero_of_trace fun M => by
    obtain ⟨y, rfl⟩ := hs M
    rw [← map_mul, ← htr, map_mul, hx, zero_mul, Matrix.trace_zero]

lemma surj_other {R : Type} [Ring R] [Algebra K R] (a b : R →ₐ[K] Matrix (Fin n) (Fin n) K)
    (hs : Function.Surjective a) (htr : ∀ x, (a x).trace = (b x).trace) : Function.Surjective b := by
  obtain ⟨s, hsec⟩ := a.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  have hsec' : ∀ M, a (s M) = M := fun M => LinearMap.congr_fun hsec M
  let T : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K := b.toLinearMap ∘ₗ s
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun M hM => ?_
    have := ker_sub b a hs (fun x => (htr x).symm) (x := s M) hM
    rwa [hsec'] at this
  have hsur := LinearMap.injective_iff_surjective.1 hinj
  intro M
  obtain ⟨N, hN⟩ := hsur M
  exact ⟨s N, hN⟩

lemma core0 {R : Type} [Ring R] [Algebra K R] (hn : 0 < n)
    (π₁ π₂ : R →ₐ[K] Matrix (Fin n) (Fin n) K) (hs : Function.Surjective π₁)
    (htr : ∀ x, (π₁ x).trace = (π₂ x).trace)
    (hirr : ∀ V : Submodule K (Fin n → K), (∀ x, ∀ v ∈ V, π₁ x *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    ∃ Y : GL (Fin n) K, ∀ x, Y.val * π₁ x = π₂ x * Y.val := by
  have hs₂ := surj_other π₁ π₂ hs htr
  obtain ⟨v, hv0⟩ : ∃ v : Fin n → K, v ≠ 0 :=
    ⟨Pi.single ⟨0, hn⟩ 1, fun h => one_ne_zero (α := K) (by simpa using congrFun h ⟨0, hn⟩)⟩
  have hv' : ∀ d, π₁ d = 0 → π₂ d *ᵥ v = 0 := fun d hd => by
    rw [ker_sub π₁ π₂ hs₂ htr hd, Matrix.zero_mulVec]
  choose e he using fun ij : Fin n × Fin n => hs (Matrix.single ij.1 ij.2 (1 : K))
  obtain ⟨i₀, hi₀⟩ : ∃ i, π₂ (e (i, i)) *ᵥ v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv0
    have h0 := hv' (∑ i, e (i, i) - 1) (by
      simp only [map_sub, map_sum, he, map_one]
      rw [sub_eq_zero]
      ext a b
      rw [Matrix.sum_apply, Finset.sum_eq_single a (fun c _ hc => by simp [Matrix.single_apply, hc]) (by simp)]
      simp [Matrix.single_apply, Matrix.one_apply])
    simpa [Matrix.sub_mulVec, Matrix.sum_mulVec, hall] using h0
  set y : Fin n → Fin n → K := fun j => π₂ (e (j, i₀)) *ᵥ v with hy
  set Y : Matrix (Fin n) (Fin n) K := Matrix.of fun a j => y j a with hY
  have col : ∀ w, Y *ᵥ w = ∑ k, w k • y k := fun w => by
    ext a
    simp [Matrix.mulVec, dotProduct, hY, Finset.sum_apply, mul_comm]
  have inter : ∀ x, Y * π₁ x = π₂ x * Y := fun x => by
    have h : ∀ j, ∑ k, π₁ x k j • y k = π₂ x *ᵥ y j := fun j => by
      have h0 := hv' (∑ k, π₁ x k j • e (k, i₀) - x * e (j, i₀)) (by
        simp only [map_sub, map_sum, map_smul, map_mul, he]
        rw [sub_eq_zero]
        ext a b
        by_cases hb : i₀ = b <;> simp [Matrix.sum_apply, Matrix.single_apply, Matrix.mul_apply, hb])
      simp only [map_sub, map_sum, map_smul, map_mul, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec] at h0
      exact sub_eq_zero.1 h0
    ext a j
    have := congrFun (h j) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply]
    have e2 : (π₂ x * Y) a j = (π₂ x *ᵥ y j) a := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hY]
    rw [e2, ← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hker := hirr (LinearMap.ker Y.mulVecLin) fun x w hw => by
    have hw' : Y *ᵥ w = 0 := hw
    show Y *ᵥ (π₁ x *ᵥ w) = 0
    rw [Matrix.mulVec_mulVec, inter, ← Matrix.mulVec_mulVec, hw', Matrix.mulVec_zero]
  have hy0 : y i₀ ≠ 0 := hi₀
  rcases hker with h0 | h1
  · have inj : Function.Injective Y.mulVec := by
      have := LinearMap.ker_eq_bot.1 h0
      exact this
    obtain ⟨U, hU⟩ := Matrix.mulVec_injective_iff_isUnit.1 inj
    exact ⟨U, fun x => by rw [hU]; exact inter x⟩
  · exfalso
    have : Pi.single i₀ (1 : K) ∈ LinearMap.ker Y.mulVecLin := h1 ▸ Submodule.mem_top
    have h2 : Y *ᵥ Pi.single i₀ (1 : K) = 0 := this
    rw [col] at h2
    apply hy0
    simpa [Pi.single_apply] using h2

end DworkFamily.FontaineMazurCoprimeCase.TraceKernelSurjectivity

namespace DworkFamily.FontaineMazurCoprimeCase
open DworkFamily.C.BrauerNesbittIrreducible₂ DworkFamily.FontaineMazurCoprimeCase.TraceKernelSurjectivity

theorem brauerNesbittIrreducibleAnyChar_holds : BrauerNesbittIrreducibleAnyChar := by
  intro K _ _ n H _ ρ₁ ρ₂ htr hirr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun h => ?_⟩
    ext i
    exact i.elim0
  let F : (H →* GL (Fin n) K) → (MonoidAlgebra K H →ₐ[K] Matrix (Fin n) (Fin n) K) := fun ρ =>
    MonoidAlgebra.lift K (Matrix (Fin n) (Fin n) K) H ((Units.coeHom _).comp ρ)
  have hF : ∀ ρ h, F ρ (MonoidAlgebra.single h 1) = (ρ h).val := fun ρ h => by
    simp [F, MonoidAlgebra.lift_single]
  have hsurj : Function.Surjective (F ρ₁) := by
    have hspan := burnside_span_eq_top₂ hn ρ₁ hirr
    have hle : Submodule.span K (Set.range fun g => (ρ₁ g).val) ≤ LinearMap.range (F ρ₁).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      exact ⟨MonoidAlgebra.single g 1, hF ρ₁ g⟩
    rw [hspan, top_le_iff] at hle
    exact LinearMap.range_eq_top.1 hle
  have htr' : ∀ x, (F ρ₁ x).trace = (F ρ₂ x).trace := fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, Matrix.trace_add, Matrix.trace_add, ha, hb]
    | single h c =>
      have e : MonoidAlgebra.single h c = c • MonoidAlgebra.single h (1 : K) := by simp
      rw [e, map_smul, map_smul, Matrix.trace_smul, Matrix.trace_smul, hF, hF, htr]
  obtain ⟨Y, hY⟩ := core0 hn (F ρ₁) (F ρ₂) hsurj htr' fun V hV => hirr V fun h v hv => by
    have := hV (MonoidAlgebra.single h 1) v hv
    rwa [hF] at this
  refine ⟨Y, fun h => ?_⟩
  have := hY (MonoidAlgebra.single h 1)
  rw [hF, hF] at this
  have e : Y * ρ₁ h = ρ₂ h * Y := Units.ext this
  rw [e, mul_inv_cancel_right]

end DworkFamily.FontaineMazurCoprimeCase
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.FamilySquareSmallPrime
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.M DworkFamily.Q DworkFamily.Q.FamilyRationalStructure DworkFamily.ResidualMatchingAllRanks.FamilyDetClassAnyRank

section fam
variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J)

lemma conj_monodromy_rational_of_not_dvd (P : IsDworkParameterAnyRank N n u) {f : ℕ} (hq : p ^ f ≡ 1 [MOD N]) (hnp : ¬ p ∣ n) (Y : GL (Fin n) (kl p))
    (h1 : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ, C.Fix (p ^ f) ((μ : kl p) • (Y⁻¹.val * (F.rhob g).val * Y.val)))
    (h2 : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f) A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (F.rhob g).val = C.inn (Y.val * A.val * Y⁻¹.val))
    (g : GK) (hg : ScalesParameterByRootOfUnity N n u g) : C.Fix (p ^ f) (Y⁻¹.val * (F.rhob g).val * Y.val) := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have hn0 : 0 < n := P.np.pos
  have hnK : (n : kl p) ≠ 0 := fun h => hnp ((CharP.cast_eq_zero_iff (kl p) p n).1 h)
  obtain ⟨μ, hμ⟩ := h1 g hg
  set M := Y⁻¹.val * (F.rhob g).val * Y.val with hM
  have hMu : M = (Y⁻¹ * F.rhob g * Y).val := rfl
  have hμ0 : (μ : kl p) ≠ 0 := μ.ne_zero
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hB0 : (μ : kl p) • M ≠ 0 := by
    intro h
    have hM0 : M = 0 := (smul_eq_zero.1 h).resolve_left hμ0
    rw [hMu] at hM0
    exact (Y⁻¹ * F.rhob g * Y).ne_zero hM0
  obtain ⟨A, hAf, hAd, hAt, hBA⟩ := exA p f hnK _ hB0
  let AG : GL (Fin n) (kl p) := Matrix.GeneralLinearGroup.mkOfDetNeZero A (by rw [hAd]; exact one_ne_zero)
  have hAG : AG.val = A := rfl
  obtain ⟨k, hk, hinn⟩ := h2 AG hAf hAd
  obtain ⟨c, hc⟩ := C.InnerOuterScalars.sc1 hn0 (F.rhob k) (Y * AG * Y⁻¹) hinn
  have hki := DworkFamily.DworkMonodromyAllRanks.GoursatStructureAnyRank.mem_groupZero_of_geometric P k hk
  have hgk : ScalesParameterByRootOfUnity N n u (g * k) := by
    obtain ⟨σ, a, z, ho, ha, hO, hz, ht⟩ := hg
    refine ⟨σ, a, z, fun x => ?_, ha, hO, hz, ?_⟩
    · show g (k (kc x)) = _
      rw [hk.1 x]; exact ho x
    · show g (k tt) = _
      rw [hk.2]; exact ht
  have t1 : (F.rhob k).val.trace = (c : kl p) * A.trace := by
    rw [hc, Matrix.trace_smul, smul_eq_mul]
    congr 1
    exact Matrix.trace_units_conj Y A
  have t2 : (F.rhob (g * k)).val.trace = (μ : kl p)⁻¹ * (c * ((μ : kl p) • M * A).trace) := by
    rw [F.mul g k hg hki, Units.val_mul, hc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have : ((F.rhob g).val * (Y * AG * Y⁻¹).val).trace = (M * A).trace := by
      rw [hM, ← hAG]
      show ((F.rhob g).val * (Y.val * AG.val * Y⁻¹.val)).trace = _
      rw [Matrix.mul_assoc (Y⁻¹.val * (F.rhob g).val), Matrix.mul_assoc Y⁻¹.val, Matrix.trace_mul_comm Y⁻¹.val]
      simp only [Matrix.mul_assoc]
    rw [this]
    field_simp
  have rk := F.ratG k hki f hq
  have rgk := F.ratG _ hgk f hq
  have tA := fix_tr p f hAf
  have tBA := fix_dot p f hμ hAf
  have hc1 : (c : kl p) ^ (p ^ f) = c := by
    rw [t1, mul_pow, tA] at rk
    exact mul_right_cancel₀ hAt rk
  have hμ1 : ((μ : kl p)⁻¹) ^ (p ^ f) = (μ : kl p)⁻¹ := by
    rw [t2, mul_pow, mul_pow, hc1, tBA] at rgk
    exact mul_right_cancel₀ (mul_ne_zero c.ne_zero hBA) rgk
  intro a b
  have e : M a b = (μ : kl p)⁻¹ * ((μ : kl p) • M) a b := by
    rw [Matrix.smul_apply, smul_eq_mul]; field_simp
  rw [e, mul_pow, hμ1, hμ a b]

end fam

theorem family_square_of_det_pow {N n u p f l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (P : IsDworkParameterAnyRank N n u)
    (hq : p ^ f ≡ 1 [MOD N]) (hnp : ¬ p ∣ n) (gr : BigMonodromyGoursatFq Fp Fl (p ^ f)) (k0 : K0 N n u ≤ L)
    (detc : ∀ g ∈ Gal L, ∃ x : kl p, x ^ (p ^ f) = x ∧ x ^ n = (red (Fp.R 1 0) g).val.det) :
    FamSq Fp (p ^ f) L := by
  obtain ⟨Y, h1, h2⟩ := gr.sl
  refine ⟨Y, h1, h2, ?_⟩
  intro g σ hov hσ hg
  obtain ⟨σ', a, z, ho', ha, hO, hz, ht⟩ := hg
  have e : σ' = σ := AlgEquiv.ext fun x => MoretBaillyTheory.SimpleRootsOfFibre.cH_injective _ _ ((ho' x).symm.trans (hov x))
  subst e
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 (0 : Qb)
  obtain ⟨X, hX⟩ := Fp.spec0 p0
  have hN0 : N ≠ 0 := by have := P.three; omega
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_pow hN0] at hz; exact zero_ne_one hz
  obtain ⟨s, hso, hst, hsd, -⟩ := MonodromyTraceIdentity.exists_decomposition_elt_scaling p0 σ' z hz0 (by simp)
  have hs : ScalesParameterByRootOfUnity N n u s := ⟨σ', a, z, hso, ha, hO, hz, hst⟩
  have hr := hX s σ' z hs hsd hst
  have hk : Geo (s⁻¹ * g) := MonodromyTraceIdentity.geo_of hso ho' hst ht
  have hki := DworkFamily.DworkMonodromyAllRanks.GoursatStructureAnyRank.mem_groupZero_of_geometric P _ hk
  have hmul : Fp.rhob g = Fp.rhob s * Fp.rhob (s⁻¹ * g) := by
    rw [← Fp.mul s _ hs hki, mul_inv_cancel_left]
  have hM : Y⁻¹ * Fp.rhob g * (Fp.rhob (s⁻¹ * g))⁻¹ * Y = Y⁻¹ * Fp.rhob s * Y := by
    rw [hmul]; group
  have hK : σ' ∈ Gal (K0 N n u) := Gal_anti k0 hσ
  set z' : Qb := σ'⁻¹ z with hz'
  have hz'N : z' ^ N = 1 := by
    rw [hz', ← map_pow, hz, map_one]
  have hσz : σ' z' = z := by
    rw [hz']; exact AlgEquiv.apply_symm_apply σ' z
  have hv := Fp.v0mul σ' 1 1 z' hK (one_mem _) (one_pow _) hz'N
  rw [mul_one, one_mul, hσz, Fp.v0R σ' hK] at hv
  obtain ⟨x, hx1, hx2⟩ := detc σ' hσ
  have hdet : (Fp.rhob s).val.det = x ^ n := by
    rw [hr, hv, hx2]
    have d1 := det_reduction_V0_eq_one Fp P hz'N
    have e1 : rd (Fp.R 1 0 σ' * Fp.V0 1 z') = red (Fp.R 1 0) σ' * rd (Fp.V0 1 z') := map_mul _ _ _
    rw [e1]
    simp only [Units.val_mul, Matrix.det_mul, d1, mul_one]
    rw [mul_comm (X.val.det), mul_assoc]
    have : X.val.det * (X⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [this, mul_one]
  refine ⟨s⁻¹ * g, hk, 1, ?_, x, hx1, ?_⟩
  · rw [hM, Units.val_one, one_smul]
    exact conj_monodromy_rational_of_not_dvd Fp P hq hnp Y h1 h2 s hs
  · rw [hM, Units.val_one, one_smul, ← hdet]
    simp only [Units.val_mul, Matrix.det_mul]
    have : Y.val.det * (Y⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [mul_comm, ← mul_assoc, this, one_mul]

end DworkFamily.FontaineMazurCoprimeCase.FamilySquareSmallPrime

namespace DworkFamily.FontaineMazurCoprimeCase.FamilySquareSmallPrime
open scoped commutatorElement
open DworkFamily DworkFamily.Q.FermatFibreDeterminant DworkFamily.DeterminantClassAllRanks.FermatDeterminantAnyRank

theorem fermat_fibre_det_rational_pow (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (N n u p f : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
    (L : Fld) (c : Qb) (par : IsDworkParameterAnyRank N n u) (hpN : ¬ p ∣ N) (hf : 0 < f) (hq : p ^ f ≡ 1 [MOD N])
    (ho : Odd n) (hev : Even n → 4 * n ^ 2 * (p - 1) ∣ p ^ f - 1) (fL : FiniteDimensional ℚ L) (hK : K0 N n u ≤ L)
    (hCM : PolarisedDeformation.CM (PolarisedDeformation.kp L) L) (hc : c ∈ PolarisedDeformation.kp L) (hc0 : c ≠ 0)
    (hs0 : ∀ s ∈ Gal (PolarisedDeformation.kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) :
    ∀ g ∈ Gal L, ∃ x : kl p, x ^ (p ^ f) = x ∧ x ^ n = (red (F.R c 0) g).val.det := by
  intro g hg
  have hC := DworkFamily.DeterminantClassAllRanks.cyclotomicDetIsNthPower_of_chebotarev cheb
  have hN1 : 1 < N := by have := par.three; omega
  have hN0 : 0 < N := by omega
  have h0N : (0 : Qb) ^ N ≠ 1 := by rw [zero_pow hN0.ne']; exact zero_ne_one
  set r := F.R 1 0 with hrd
  have fK := fd_K0 par
  have repK : IsRep (Gal (K0 N n u)) r := F.rep _ 1 0 fK le_rfl (one_mem _) (zero_mem _) one_ne_zero h0N
  have repL : IsRep (Gal L) r := F.rep L 1 0 fL hK (one_mem _) (zero_mem _) one_ne_zero h0N
  have hrK := DworkFamily.F.QuadraticStepLemmas.hom_red repK
  have hD : IsHom (Gal (K0 N n u)) (fun x => (red r x).val.det) := fun a ha b hb => by
    simp only [hrK a ha b hb, Units.val_mul, Matrix.det_mul]
  have D1 : (red r 1).val.det = 1 := by
    have h1 := hrK 1 (one_mem _) 1 (one_mem _)
    have : red r 1 = 1 := by simpa using h1
    rw [this]
    simp
  have gK : g ∈ Gal (K0 N n u) := Gal_anti hK hg
  have hdet : (red (F.R c 0) g).val.det = (red r g).val.det := by
    rw [red_det, det_c F par fL hK (hCM.le hc) hc0 hg, ← red_det]
  obtain ⟨s, hcs⟩ := DworkFamily.BrauerDescentCMFields.conj_ex
  have hs : s ∈ Gal (PolarisedDeformation.kp L) := DworkFamily.BrauerDescentCMFields.conj_mem hcs
  have hs' : s ∉ Gal L := hCM.cx s hcs
  have gF : g ∈ Gal (PolarisedDeformation.kp L) := Gal_anti hCM.le hg
  have hsg : s * g ∉ Gal L := fun h => hs' (by simpa using mul_mem h (inv_mem hg))
  have hconj : s * g * s⁻¹ ∈ Gal L :=
    hCM.two _ (mul_mem hs gF) _ (inv_mem hs) hsg (fun h => hs' (by simpa using inv_mem h))
  have cK : s * g * s⁻¹ ∈ Gal (K0 N n u) := Gal_anti hK hconj
  have polarization_condition := F.pol L 1 0 fL hK hCM (one_mem _) (zero_mem _) one_ne_zero h0N hs0
  have pd := pol_det polarization_condition repL.1 hs hs' hg hconj
  obtain ⟨eo, cn, he, hcn⟩ := exists_integral_eps_residue_eq_natCast (p := p) g
  have pO : eo ^ ((N - 2) * n) * (r (s * g * s⁻¹)).val.det * (r g).val.det = 1 := by
    apply Subtype.val_injective
    simpa [he] using pd
  have pk := congrArg (IsLocalRing.residue (Ol p)) pO
  rw [map_mul, map_mul, map_pow, map_one, hcn, ← red_det, ← red_det] at pk
  obtain ⟨a₁, ha₁⟩ := DworkFamily.F.CyclotomicInductionSwitch.ex_om' hN1 s
  obtain ⟨a₂, ha₂⟩ := DworkFamily.F.CyclotomicInductionSwitch.ex_om' hN1 g
  have hcomm : s * g * s⁻¹ * g⁻¹ ∈ Gal (cyc N) := by
    have := DworkFamily.F.Fr.comm_cyc ha₁ ha₂
    rwa [commutatorElement_def] at this
  have hpow : g ^ n ∈ Gal (cyc N) := pow_n par gK
  obtain ⟨y₁, -, q₁, n₁⟩ := hC N n u p f j J F _ par hpN hf hq hev hcomm
  obtain ⟨y₂, y₂0, q₂, n₂⟩ := hC N n u p f j J F _ par hpN hf hq hev hpow
  set d := (red r g).val.det with hd
  set a' := (red r (s * g * s⁻¹)).val.det with ha'
  have e1 : y₁ ^ n * d = a' := by
    have h1 := hD _ cK _ (inv_mem gK)
    have h2 := hD _ (inv_mem gK) _ gK
    simp only [inv_mul_cancel, D1] at h1 h2
    rw [n₁, h1, mul_assoc, ← h2, mul_one]
  have e2 : y₂ ^ n = d ^ n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := par.np.pos; omega⟩
    rw [n₂]
    exact DworkFamily.F.RootOfUnityExponent.hom_pow hD gK k
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ho.exists_bit1.imp fun _ h => h
  set v := (cn : kl p) ^ (N - 2) * y₁ with hv
  have e3 : v ^ n * d ^ 2 = 1 := by
    rw [hv, mul_pow, ← pow_mul, sq, ← mul_assoc, mul_assoc ((cn : kl p) ^ ((N - 2) * n)), e1]
    exact pk
  have qv : v ^ (p ^ f) = v := by
    rw [hv, mul_pow, q₁, pow_right_comm, nat_frob]
  refine ⟨y₂ * v ^ m, ?_, ?_⟩
  · rw [mul_pow, q₂, pow_right_comm, qv]
  · rw [hdet, mul_pow, e2, ← pow_mul, mul_comm m, pow_mul]
    calc d ^ n * (v ^ n) ^ m = d * ((v ^ n * d ^ 2) ^ m) := by
          rw [mul_pow, hm]
          ring
      _ = d := by rw [e3, one_pow, mul_one]

end DworkFamily.FontaineMazurCoprimeCase.FamilySquareSmallPrime

namespace DworkFamily.FontaineMazurCoprimeCase.FamilySquareSmallPrime
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.M DworkFamily.Q DworkFamily.Q.FamilyRationalStructure DworkFamily.ResidualMatchingAllRanks.FamilyDetClassAnyRank

theorem family_square_of_choices_odd (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) {N n u p f a l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p}
    {jl : Qb →+* Ql l} {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld)
    (od : Odd n) (ch : DworkFamily.FontaineMazurAllRanks.DworkParameterChoices N n u p f a) (hq : p ^ f ≡ 1 [MOD N]) (hnp : ¬ p ∣ n) (gr : BigMonodromyGoursatFq Fp Fl (p ^ f))
    (fd : FiniteDimensional ℚ L) (k0 : K0 N n u ≤ L) (cm : PolarisedDeformation.CM (PolarisedDeformation.kp L) L)
    (hom : ∀ s ∈ Gal (PolarisedDeformation.kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) : FamSq Fp (p ^ f) L :=
  family_square_of_det_pow Fp Fl L ch.par hq hnp gr k0
    (fermat_fibre_det_rational_pow cheb N n u p f jp Jp Fp L 1 ch.par ch.pN ch.f0 hq od (fun _ => dvd_pow_sub_one_of_dworkParameterChoices ch) fd k0 cm (one_mem _) one_ne_zero hom)

end DworkFamily.FontaineMazurCoprimeCase.FamilySquareSmallPrime
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.MonodromyPolarisationSmallPrime
open DworkFamily DworkFamily.F DworkFamily.F.Fr DworkFamily.ResidualMatchingAllRanks.DworkCurveMonodromyGroups DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation.P DworkFamily.ResidualMatchingAllRanks.FiniteFieldMonodromyPolarisation
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.R.P DworkFamily.M.MonodromyDecompositionGroup
open DworkFamily.M.DworkMonodromyPermutation (tt_ne root_const)

theorem monodromy_polarised_of_irreducible (brauerNesbittIrreducibleCase_holds : DworkFamily.FontaineMazurCoprimeCase.BrauerNesbittIrreducibleAnyChar) {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j}
    (hP : IsDworkParameterAnyRank N n u) (F : Fam N n u q j J) (hI : IrG F) : MatrixPolarisation F := by
  intro h σ a ho ha hO hN
  obtain ⟨lam, l1, l2, l3, l4⟩ := F.polG h σ a ho ha hO hN
  have hc : ∀ g, g ∈ DworkMonodromyDomain N n u hP → h * g * h⁻¹ ∈ DworkMonodromyDomain N n u hP := fun g hg => inG0_conj hP ho hN hg
  let R : ↥(DworkMonodromyDomain N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => F.rhob g.1)
    (fun a b => F.mul _ _ a.2 b.2)
  let ρ₂ : ↥(DworkMonodromyDomain N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => F.rhob (h * g.1 * h⁻¹))
    (fun a b => by
      have := F.mul _ _ (hc _ a.2) (hc _ b.2)
      rw [← this]
      congr 1
      show h * (a.1 * b.1) * h⁻¹ = _
      group)
  let ρ₁ : ↥(DworkMonodromyDomain N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => unitSmulGL (lam g.1) (invTransposeHom (R g)))
    (fun a b => by
      show unitSmulGL (lam (a.1 * b.1)) (invTransposeHom (R (a * b))) = _
      rw [l1 _ _ a.2 b.2, map_mul, map_mul, unitSmulGL_mul])
  have hAC : IsAlgClosed (kl q) := ValuationSubring.isAlgClosed_residueField _
  have h1v : ∀ x : ↥(DworkMonodromyDomain N n u hP), (ρ₁ x).val = ((lam x.1 : (kl q)ˣ) : kl q) • ((F.rhob x.1)⁻¹.val)ᵀ :=
    fun x => rfl
  obtain ⟨X, hX⟩ := brauerNesbittIrreducibleCase_holds (kl q) n _ ρ₁ ρ₂
    (fun x => by
      rw [h1v, Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]
      exact (l4 x.1 x.2).symm)
    (fun V hV => by
      refine eq_bot_or_eq_top_of_transpose_stable {A | ∃ g, Geo g ∧ A = (F.rhob g).val} ?_ V ?_
      · intro W hW
        exact hI W (fun g hg v hv => hW _ ⟨g, hg, rfl⟩ v hv)
      · rintro _ ⟨g, hg, rfl⟩ v hv
        let x : ↥(DworkMonodromyDomain N n u hP) := ⟨g, mem_dworkMonodromyDomain_of_geometric hP hg⟩
        have hR : (F.rhob (x⁻¹).1)⁻¹ = F.rhob g := by
          have := map_inv R x
          show (R x⁻¹)⁻¹ = R x
          rw [this, inv_inv]
        have e := hV x⁻¹ v hv
        rw [h1v, hR, Matrix.smul_mulVec] at e
        have := V.smul_mem (((lam (x⁻¹).1)⁻¹ : (kl q)ˣ) : kl q) e
        rwa [smul_smul, Units.inv_mul, one_smul] at this)
  refine ⟨lam, X, l1, l2, l3, fun g hg => ?_⟩
  have := congrArg Units.val (hX ⟨g, hg⟩)
  rw [Units.val_mul, Units.val_mul, h1v] at this
  show (ρ₂ ⟨g, hg⟩).val = _ 
  rw [this, Matrix.mul_smul, Matrix.smul_mul]

end DworkFamily.FontaineMazurCoprimeCase.MonodromyPolarisationSmallPrime

namespace DworkFamily.FontaineMazurCoprimeCase.MonodromyPolarisationSmallPrime
open DworkFamily DworkFamily.Q DworkFamily.Q.R DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs DworkFamily.ResidualMatchingAllRanks.FiniteFieldMonodromyPolarisation
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.R.P DworkFamily.M.MonodromyDecompositionGroup
open DworkFamily.M.DworkMonodromyPermutation (tt_ne root_const)

theorem dwork_goursat_class_smallPrime {N n u p l f : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
    (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) (hP : IsDworkParameterAnyRank N n u) (hf : 0 < f) (hdv : ¬ p ∣ n)
    (GR : BigMonodromyGoursatFq Fp Fl (p ^ f)) (Y : GL (Fin n) (kl p)) (hrat : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
      C.Fix (p ^ f) ((μ : kl p) • (Y⁻¹.val * (Fp.rhob g).val * Y.val)))
    (hsl : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f) A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (Fp.rhob g).val = C.inn (Y.val * A.val * Y⁻¹.val)) :
    ∀ (Ap : PolarisedRepWithAdjoint S L n (kl p)) (Al : PolarisedRepWithAdjoint S L n (kl l)),
      (∀ h, Ap.ρ h = Y⁻¹ * Fp.rhob (Θ.g h) * Y) → (∀ h, Al.ρ h = 1⁻¹ * Fl.rhob (Θ.g h) * 1) → GoursatRationalStructure (p ^ f) Ap Al := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have pp : p.Prime := Fact.out
  have n0 : 0 < n := hP.np.pos
  have n2 : 2 ≤ n := hP.np.one_lt
  have q1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ pp.pos
  intro Ap Al hAp hAl
  have rat : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (Ap.ρ h) := by
    intro h hh
    obtain ⟨μ, hμ⟩ := hrat _ (Θ.in0 h hh)
    refine ⟨μ, ?_⟩
    rw [hAp h]
    simpa [Units.val_mul, Matrix.coe_units_inv] using hμ
  have big : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f) A.val → A.val.det = 1 →
      ∃ k, S.σ k = 1 ∧ C.inn (Ap.ρ k).val = C.inn A.val := by
    intro A hA hd
    obtain ⟨g, hg, hi⟩ := hsl A hA hd
    obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
    refine ⟨k, hk, ?_⟩
    have h1 : C.inn (Fp.rhob (Θ.g k)).val = C.inn (Y * A * Y⁻¹).val := by
      simpa [Units.val_mul, Matrix.coe_units_inv] using hi
    have h2 := D.innerAut_conj_congr Y _ _ h1
    rw [hAp k, h2]
    congr 2
    group
  have one : (1 : G) ∈ Gal L := (Gal L).one_mem
  refine ⟨rat, ?_, ?_, ?_⟩
  · intro h hout
    have key := C.projective_normaliser_SL p (kl p) n f (Ap.J h) hf n2 hdv ?_
    · simpa [IsProjRational] using key
    intro A hA hd
    let B : GL (Fin n) (kl p) := ⟨(A⁻¹).valᵀ, A.valᵀ, by
      rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
    have hBf : C.Fix (p ^ f) B.val := fun i j => fix_inv A hA j i
    have hBd : B.val.det = 1 := by
      have h1 : (A⁻¹).val.det * A.val.det = 1 := by
        rw [← Matrix.det_mul]; simp
      show ((A⁻¹).valᵀ).det = 1
      rw [Matrix.det_transpose]
      rwa [hd, mul_one] at h1
    obtain ⟨k, hk, hi⟩ := big B hBf hBd
    obtain ⟨c', hc⟩ := ((C.scale₃ n (kl p) (Ap.ρ k) B 1 1 n0).1 hi)
    have hinv : ((Ap.ρ k)⁻¹).val = ((c'⁻¹ : (kl p)ˣ) : kl p) • A.valᵀ := by
      apply D.inv_val_of
      rw [hc, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have : B.val * A.valᵀ = 1 := B.val_inv ▸ rfl
      rw [this]; simp
    have hkin : S.σ k ∈ Gal L := hk ▸ one
    have hcin : S.σ (h * k * h⁻¹) ∈ Gal L := by
      simp [map_mul, map_inv, hk, one]
    obtain ⟨μ, hμ⟩ := rat _ hcin
    rw [Ap.pol h k hout hkin, hinv, Matrix.transpose_smul, Matrix.transpose_transpose] at hμ
    refine ⟨μ * Ap.lam k * c'⁻¹, ?_⟩
    convert hμ using 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.val_mul, mul_assoc]
  · rintro M ⟨μ, hμ, e, ep, en⟩
    have hdet0 : ((μ : kl p) • M.val).det ≠ 0 := by
      rw [Matrix.det_smul]
      have : M.val.det ≠ 0 := by
        have := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
        exact this.ne_zero
      exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) this
    have e0 : e ≠ 0 := fun h0 => hdet0 (by rw [← en, h0, zero_pow n0.ne'])
    let eu : (kl p)ˣ := Units.mk0 e e0
    obtain ⟨A, hAv⟩ := D.gl_smul (eu⁻¹ * μ) M
    have hAe : A.val = ((eu⁻¹ : (kl p)ˣ) : kl p) • ((μ : kl p) • M.val) := by
      rw [hAv, smul_smul]; simp
    have hAf : C.Fix (p ^ f) A.val := by
      rw [hAe]
      exact Fr.fix_smul hμ (by simp [eu, ep])
    have hAd : A.val.det = 1 := by
      rw [hAe, Matrix.det_smul, ← en, Fintype.card_fin]
      simp [eu, e0]
    obtain ⟨k, hk, hi⟩ := big A hAf hAd
    refine ⟨k, hk, ?_⟩
    rw [Ap.adi k (hk ▸ one), hi]
    exact D.innerAut_units_smul A M _ hAv
  · intro k₁ k₂ h₁ h₂
    obtain ⟨g, hg, e₁, e₂⟩ := GR.goursat_joint_surjective _ _ (Θ.geo k₁ h₁) (Θ.geo k₂ h₂)
    obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
    refine ⟨k, hk, ?_, ?_⟩
    · apply DFunLike.coe_injective
      rw [Ap.adi k (hk ▸ one), Ap.adi k₁ (h₁ ▸ one), hAp, hAp]
      exact D.innerAut_conj_congr Y _ _ e₁
    · apply DFunLike.coe_injective
      rw [Al.adi k (hk ▸ one), Al.adi k₂ (h₂ ▸ one), hAl, hAl]
      exact D.innerAut_conj_congr 1 _ _ e₂

end DworkFamily.FontaineMazurCoprimeCase.MonodromyPolarisationSmallPrime
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.CurveStepClassSmallPrime
open DworkFamily DworkFamily.Q DworkFamily.Q.R DworkFamily.ResidualMatchingAllRanks.DworkCurveGroupTransport DworkFamily.ResidualMatchingAllRanks.DworkCurveGroupTransport.F DworkFamily.ResidualMatchingAllRanks.DworkPolarisedFibre DworkFamily.ResidualMatchingAllRanks.DworkSpecialisation DworkFamily.ResidualMatchingAllRanks.DworkSpecialisation.G DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation.P DworkFamily.ResidualMatchingAllRanks.FiniteFieldMonodromyPolarisation DworkFamily.ResidualMatchingAllRanks.ReferencePointClass
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.F.RationalPolarisationFq

open DworkFamily.R.Z in
theorem res2cZ (hi1 : HilbertIrreducibilityGaloisForm₂) (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (brauerNesbittIrreducibleAnyChar_holds : DworkFamily.FontaineMazurCoprimeCase.BrauerNesbittIrreducibleAnyChar) (N n u p f f' l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p)
    (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld)
    (c : Qb) (ρb : Rep n (kl p)) (Y : Fld) (hJ : PolarisationRationalOverFq N n p (p ^ f') L ρb) (par : IsDworkParameterAnyRank N n u)
    (hl1 : l ≡ 1 [MOD N]) (hp2 : p ≠ 2) (fd' : f' ∣ f) (f0 : 0 < f')
    (auxiliary_condition : BigMonodromyGoursatFq Fp Fl (p ^ f')) (fam : FamSq Fp (p ^ f') L) (hdv : n ∣ p ^ f' - 1)
    (hps : ∀ g ∈ Gal L, PSq (p ^ f') (ρb g)) (fd : Fd L) (hK0 : K0 N n u ≤ L)
    (hout : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) (hc : c ∈ kp L) (hc0 : c ≠ 0)
    (rok : ResidualRepHypothesesFq N n p (p ^ f') L ρb) (hnp : ¬ p ∣ n) (hodd0 : Odd n)
    (hL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
      (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1)
    (fY : FiniteDimensional ℚ Y) (gY : GalOver ⊥ Y) (hLY : L ≤ Y) :
    ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
      ResOut N L ∅ p l c Fp.R Fl.R ρb Lp τ η η' ∧ LinearlyDisjointFromGalois L (Lp ⊔ L) Y := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have cm : CM (kp L) L := fd.1
  have hN : 0 < N := by have := par.three; omega
  have hn : 0 < n := par.np.pos
  have hq : 1 < p ^ f' := Nat.one_lt_pow f0.ne' (Fact.out : p.Prime).one_lt
  obtain ⟨S⟩ := sig (kp L)
  obtain ⟨Θ⟩ := dworkCurveGroupExists_holds img N n u L c S par hK0 hc hc0
  obtain ⟨op, hop⟩ := om p N
  obtain ⟨ol, hol⟩ := om l N
  obtain ⟨Y0, hrat0, hsl0, hcl0⟩ := fam
  obtain ⟨Ap0, tp0, hAp0⟩ := dworkPolarisedFibreAllRanks_holds polarisedRepConstruction_holds dworkSpecialisationCompat_holds N n u p jp Jp Fp L c S Θ Y0 op par cm hK0 hout hc hc0 hop
    (DworkFamily.FontaineMazurCoprimeCase.MonodromyPolarisationSmallPrime.monodromy_polarised_of_irreducible brauerNesbittIrreducibleAnyChar_holds par Fp auxiliary_condition.residual_irreducible_at_p) auxiliary_condition.irreducible_mod_p
  obtain ⟨Al, tl, hAl⟩ := dworkPolarisedFibreAllRanks_holds polarisedRepConstruction_holds dworkSpecialisationCompat_holds N n u l jl Jl Fl L c S Θ 1 ol par cm hK0 hout hc hc0 hol
    (dworkMonodromyPolarised_holds C.brauerNesbittIrreducibleCase_holds N n u l jl Jl Fl par hl1 auxiliary_condition.residual_irreducible_at_ell) auxiliary_condition.irreducible_mod_l
  have gr0 := DworkFamily.FontaineMazurCoprimeCase.MonodromyPolarisationSmallPrime.dwork_goursat_class_smallPrime Fp Fl L c S Θ par f0 hnp auxiliary_condition Y0 hrat0 hsl0 Ap0 Al hAp0 hAl
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨Bp, gp, rq, jq⟩ := exists_target_rep_rational_Fq polarisedRepConstruction_holds N n p (p ^ f') L S ρb op cm hop rok hJ
  obtain ⟨W, hWf, h₁, hWJ⟩ : ∃ W : GL (Fin n) (kl p), C.Fix (p ^ f') W.val ∧ ∃ h₁ : FunctionFieldGaloisGroup (kp L),
      ∀ h, S.σ h ∉ Gal L → S.σ h₁ ∉ Gal L ∧
        cv p f' (W * Ap0.J h₁ * (DworkFamily.R.B.InverseTransposeHom₅ n _ W)⁻¹) = cv p f' (Bp.J h₁) := by
    have hodd' := hodd0
    by_cases hex : ∃ h₁ : FunctionFieldGaloisGroup (kp L), S.σ h₁ ∉ Gal L
    · obtain ⟨h₁, hh₁⟩ := hex
      obtain ⟨μ₀, hμ₀⟩ := gr0.projFixedOutside h₁ hh₁
      obtain ⟨ν₀, hν₀⟩ := jq h₁ hh₁
      have hA0 : cv p f' (Ap0.J h₁) ≠ 0 := by rw [detClass_eq_det_pow hn hdv hμ₀]; exact pow_ne_zero _ (det_smul_ne μ₀)
      set t := cv p f' (Bp.J h₁) * (cv p f' (Ap0.J h₁))⁻¹ with ht_def
      have ht : t ^ n = 1 := by
        rw [ht_def, mul_pow, inv_pow, cv_pow_eq_one hn hdv hν₀, cv_pow_eq_one hn hdv hμ₀, inv_one, one_mul]
      obtain ⟨r, hr⟩ := hodd'
      obtain ⟨w, hw0, hwq, hwt⟩ := exists_fixed_pow_eq_of_pow_eq_one hn hdv hq (t := t ^ (r + 1))
        (by rw [← pow_mul, mul_comm, pow_mul, ht, one_pow])
      have hWf' := cornerDiagonal_frobenius_fixed hn (Units.mk0 w hw0) hwq
      refine ⟨dg hn (Units.mk0 w hw0), hWf', h₁, fun _ _ => ⟨hh₁, ?_⟩⟩
      have cW : cv p f' (dg hn (Units.mk0 w hw0)) = t ^ (r + 1) := by
        rw [cv_eq_det_pow_of_fix hn hdv hWf', det_cornerDiagonal]; exact hwt
      have fW1 : C.Fix (p ^ f') (((1 : (kl p)ˣ) : kl p) • (dg hn (Units.mk0 w hw0)).val) := by simpa using hWf'
      rw [detClass_mul hn hdv (fix_mul_smul fW1 hμ₀) (fix_inv_smul (fix_inv_smul_transposeInverse fW1)), detClass_mul hn hdv fW1 hμ₀,
        detClass_inv hn hdv (fix_inv_smul_transposeInverse fW1), cv_TH_eq_inv hn hdv fW1, inv_inv, cW]
      calc t ^ (r + 1) * cv p f' (Ap0.J h₁) * t ^ (r + 1) = t ^ (2 * (r + 1)) * cv p f' (Ap0.J h₁) := by ring
        _ = t ^ (n + 1) * cv p f' (Ap0.J h₁) := by rw [show 2 * (r + 1) = n + 1 by omega]
        _ = t * cv p f' (Ap0.J h₁) := by rw [pow_succ, ht, one_mul]
        _ = _ := by rw [ht_def, mul_assoc, inv_mul_cancel₀ hA0, mul_one]
    · exact ⟨1, by simpa using Fr.fix_one (p := p) (f := f') (n := n) (K := kl p), 1,
        fun h hh => (hex ⟨h, hh⟩).elim⟩
  have irr0 := transported_family_commutant_scalar Fp Fl L c S Θ auxiliary_condition Y0 Ap0 hAp0
  obtain ⟨Ap, hAρ, hAl', hAJ⟩ := exists_conj_polarisedRep polarisedRepConstruction_holds cm Ap0 W irr0
  have tp : IsTransportedFamily Ap N c Fp.R op := isTransportedFamily_conj W hAρ hAl' tp0
  have hAp : ∀ h, Ap.ρ h = (Y0 * W⁻¹)⁻¹ * Fp.rhob (Θ.g h) * (Y0 * W⁻¹) := fun h => by
    rw [hAρ, hAp0]; group
  have hWi : C.Fix (p ^ f') W⁻¹.val := fix_inv W hWf
  have hratW : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
      C.Fix (p ^ f') ((μ : kl p) • ((Y0 * W⁻¹)⁻¹.val * (Fp.rhob g).val * (Y0 * W⁻¹).val)) := by
    intro g hg
    obtain ⟨μ, hμ⟩ := hrat0 g hg
    refine ⟨μ, ?_⟩
    have e : (μ : kl p) • ((Y0 * W⁻¹)⁻¹.val * (Fp.rhob g).val * (Y0 * W⁻¹).val) =
        W.val * ((μ : kl p) • (Y0⁻¹.val * (Fp.rhob g).val * Y0.val)) * W⁻¹.val := by
      simp only [mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [e]; exact fix_mul (fix_mul hWf hμ) hWi
  have hslW : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f') A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (Fp.rhob g).val = C.inn ((Y0 * W⁻¹).val * A.val * (Y0 * W⁻¹)⁻¹.val) := by
    intro A hA hd
    obtain ⟨g, hg, e⟩ := hsl0 (W⁻¹ * A * W) (by simp only [Units.val_mul]; exact fix_mul (fix_mul hWi hA) hWf)
      (by
        simp only [Units.val_mul, Matrix.det_mul]
        rw [hd, mul_one, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])
    refine ⟨g, hg, ?_⟩
    rw [e]
    congr 1
    simp only [← Units.val_mul]
    congr 1
    group
  have gr := DworkFamily.FontaineMazurCoprimeCase.MonodromyPolarisationSmallPrime.dwork_goursat_class_smallPrime Fp Fl L c S Θ par f0 hnp auxiliary_condition (Y0 * W⁻¹) hratW hslW Ap Al hAp hAl
  obtain ⟨Bl, X, gl, hX, hBl⟩ := targetRepModL_holds N n l L S c Fl.R ol Al p0 hN hc0 cm tl
  have hb0 : ∀ h, S.σ h ∈ Gal L → cv p f' (Bp.ρ h) = 1 := fun h hh => by
    rw [gp.hρ h hh]; exact cv_eq_one_of_pSq hn hdv (hps _ hh)
  have cρ : ∀ h, S.σ h ∈ Gal L → ∃ k, S.σ k = 1 ∧ cv p f' (Ap.ρ h) = cv p f' (Ap.ρ k) * cv p f' (Bp.ρ h) := by
    intro h hh
    obtain ⟨k', hk', hps'⟩ := hcl0 (Θ.g h) (S.σ h) (Θ.ovr h) hh (Θ.in0 h hh)
    obtain ⟨k, hk, rfl⟩ := Θ.geo' k' hk'
    have hkL : S.σ k ∈ Gal L := by rw [hk]; exact (Gal L).one_mem
    obtain ⟨μ, hμ⟩ := gr.rat h hh
    obtain ⟨ν, hν⟩ := gr.rat k hkL
    have e : Ap.ρ h * (Ap.ρ k)⁻¹ = W * (Y0⁻¹ * Fp.rhob (Θ.g h) * (Fp.rhob (Θ.g k))⁻¹ * Y0) * W⁻¹ := by
      rw [hAp, hAp]; group
    have c1 : cv p f' (Ap.ρ h * (Ap.ρ k)⁻¹) = 1 := by
      rw [e]; exact cv_eq_one_of_pSq hn hdv (detClassTrivial_conj hWf hps')
    rw [detClass_mul hn hdv hμ (fix_inv_smul hν), detClass_inv hn hdv hν] at c1
    have hk0 : cv p f' (Ap.ρ k) ≠ 0 := by rw [detClass_eq_det_pow hn hdv hν]; exact pow_ne_zero _ (det_smul_ne ν)
    exact ⟨k, hk, by rw [hb0 h hh, mul_one]; exact (mul_inv_eq_one₀ hk0).1 c1⟩
  have cJ : ∀ h, S.σ h ∉ Gal L → ∃ k, S.σ k = 1 ∧ cv p f' (Ap.J h) = cv p f' (Ap.ρ k) * cv p f' (Bp.J h) := by
    intro h hh
    obtain ⟨hh₁, e₁⟩ := hWJ h hh
    have ht : S.σ (h₁⁻¹ * h) ∈ Gal L := by
      rw [map_mul, map_inv]
      exact cm.two _ ((Gal (kp L)).inv_mem (S.mem h₁)) _ (S.mem h)
        (fun e => hh₁ (by simpa using (Gal L).inv_mem e)) hh
    obtain ⟨k, hk, hck⟩ := cρ _ ht
    have hkL : S.σ k ∈ Gal L := by rw [hk]; exact (Gal L).one_mem
    obtain ⟨μA, hμA⟩ := gr.projFixedOutside h₁ hh₁
    obtain ⟨μB, hμB⟩ := jq h₁ hh₁
    obtain ⟨νA, hνA⟩ := gr.rat _ ht
    obtain ⟨νB, hνB⟩ := rq _ ht
    obtain ⟨νk, hνk⟩ := gr.rat k hkL
    have eA := cv_J_mul hn hdv Ap hh₁ ht hμA hνA
    have eB := cv_J_mul hn hdv Bp hh₁ ht hμB hνB
    rw [mul_inv_cancel_left] at eA eB
    have eJ : cv p f' (Ap.J h₁) = cv p f' (Bp.J h₁) := by rw [hAJ]; exact e₁
    refine ⟨k⁻¹, by rw [map_inv, hk, inv_one], ?_⟩
    rw [eA, eB, eJ, hck, rho_inv Ap hkL, detClass_inv hn hdv hνk]
    ring
  obtain ⟨k1, k2⟩ := exists_simultaneous_adjoint_conj hn hdv Ap Bp Al Bl p0 gr rq jq hBl cρ cJ
  obtain ⟨K, Kn, Ko, Ki, Kp⟩ := kx N n p l L S c Fp.R Fl.R op ol Ap Bp Al Bl ρb _ p0 hN hc0 cm tp tl gp gl
  have hD0 : IsSplitPlaceSetAwayFromEll p L ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  obtain ⟨Ss, s1, s2, s3⟩ := exists_place_representatives_division p l L ∅ Fact.out cm.tr.1 hD0
  have hSl : ∀ P ∈ Ss, (l : Zb) ∈ P := fun P h => (s1 P h).2.resolve_left (by simp)
  let Ad := Ap.Ad.prod Al.Ad
  let Bd := Bp.Ad.prod Bl.Ad
  have hKq : ∀ h ∈ K, Ad h = 1 ∧ Bd h = 1 := fun h hh => by
    obtain ⟨-, -, -, a1, a2, a3, a4⟩ := Kp h hh
    simp [Ad, Bd, Prod.ext_iff, a1, a2, a3, a4]
  have hBg : ∀ k, S.σ k = 1 → Bd k = 1 := fun k hk => by
    simp [Bd, Prod.ext_iff, adjoint_eq_one_of_isTargetRep gp k hk, adjoint_eq_one_of_isTargetRep gl k hk]
  have hkk : ∀ h, ∃ k, S.σ k = 1 ∧ Ad h = Ad k * Bd h := fun h => by
    obtain ⟨k, e1, e2, e3⟩ := k1 h
    exact ⟨k, e1, Prod.ext e2 e3⟩
  let d : (kp L)[X] := Polynomial.X ^ N - Polynomial.C ⟨c, hc⟩
  have hd0 : d ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hN _
  obtain ⟨t0, pa, hdt, hina, hsur⟩ := exists_reference_point_hilbert_irreducibility S Ad Bd hi1 fi cm K Kn Ko Y fY gY hKq hBg hkk d hd0
  have ht0 : ((t0 : Qb)) ∈ kp L := t0.2
  have hta : (algebraMap (kp L) Qb t0) ^ N ≠ c := fun e => hdt (by
    have e' : t0 ^ N = ⟨c, hc⟩ := Subtype.ext (by simpa using e)
    simp [d, e'])
  obtain ⟨-, sp, Xp, hXp⟩ := tp.spc _ pa L hta cm.fd le_rfl (cm.le ht0)
  obtain ⟨-, sl, Xl, hXl⟩ := tl.spc _ pa L hta cm.fd le_rfl (cm.le ht0)
  obtain ⟨N1, f1, e1⟩ := rok.sm
  obtain ⟨N2, f2, e2⟩ := gl.sm
  obtain ⟨N3, f3, e3⟩ := sp
  obtain ⟨N4, f4, e4⟩ := sl
  obtain ⟨W, fW, hYW, w1, w2, w3, w4⟩ := five Y N1 N2 N3 N4 fY f1 f2 f3 f4
  have hLW : L ≤ W := hLY.trans hYW
  have hW : ∀ h, MemPlaceDecompositionGroup pa h → S.σ h ∈ Gal W → Ad h = 1 ∧ Bd h = 1 := fun h hs hm => by
    have hgL : S.σ h ∈ Gal L := Gal_anti hLW hm
    have a1 : ρb (S.σ h) = 1 := e1 _ hgL (Gal_anti w1 hm)
    have a2 := e2 _ hgL (Gal_anti w2 hm)
    have a3 := e3 _ hgL (Gal_anti w3 hm)
    have a4 := e4 _ hgL (Gal_anti w4 hm)
    have b1 : Ap.Ad h = 1 := ad_one Ap h hgL (by rw [hXp h hs hgL, a3, mul_one, mul_inv_cancel])
    have b2 : Al.Ad h = 1 := ad_one Al h hgL (by rw [hXl h hs hgL, a4, mul_one, mul_inv_cancel])
    have b3 : Bp.Ad h = 1 := ad_one Bp h hgL (by rw [gp.hρ h hgL, a1])
    have b4 : Bl.Ad h = 1 := ad_one Bl h hgL (by rw [gl.hρ h hgL]; exact a2)
    exact ⟨Prod.ext b1 b2, Prod.ext b3 b4⟩
  obtain ⟨T, t1, t2⟩ := exists_auxiliary_places_all_cosets S Ad Bd cheb cm pa ht0 Y W fW fY cm.fd hLW hYW hLY hW hsur {l}
  obtain ⟨Sa, sub, sa2, s4⟩ := exists_place_representatives₂ (kp L) T
  have hoff : ∀ P ∈ Sa, (l : Zb) ∉ P := fun P h => (t1 P (sub h)).2.1 l (by simp) Fact.out
  have hmx : ∀ P ∈ Ss ∪ Sa, P.IsMaximal := fun P h => by
    rcases Finset.mem_union.1 h with h | h
    · exact (s1 P h).1
    · exact (t1 P (sub h)).1
  have hsm : ∀ P ∈ Ss ∪ Sa, ∀ P' ∈ Ss ∪ Sa, Same (kp L) P P' → P = P' := fun P h P' h' e => by
    rcases Finset.mem_union.1 h with a | a <;> rcases Finset.mem_union.1 h' with b | b
    · exact s2 P a P' b e
    · obtain ⟨g, -, e⟩ := e
      refine absurd (nat_smul_mem (s := g⁻¹) ?_) (hoff P' b)
      rw [e, inv_smul_smul]
      exact hSl P a
    · obtain ⟨g, -, e⟩ := e
      exact absurd (nat_smul_mem (s := g) (e ▸ hSl P' b)) (hoff P a)
    · exact sa2 P a P' b e
  have hdis : ∀ P ∈ Ss, P ∉ Sa := fun P h h' => hoff P h' (hSl P h)
  have spl : ∀ P ∈ Ss, loc (kp L) P ≤ Gal L := fun P hP => (hL P (s1 P hP).1 (hSl P hP)).2.1
  have ref : ∀ P : Ideal Zb, ∃ k, P ∈ Ss → S.σ k = 1 ∧ Al.Ad k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ loc (kp L) P →
      Ap.Ad g * Ap.Ad k = Ap.Ad k * Bp.Ad g ∧ Al.Ad g * Al.Ad k = Al.Ad k * Bl.Ad g := by
    intro P
    by_cases hP : P ∈ Ss
    · have : ConjugateByGeometricDetClass f' Ap Bp p0 (loc (kp L) P) := by
        have hsc := hL P (s1 P hP).1 (hSl P hP)
        refine ⟨1, by simpa using Fr.fix_one (p := p) (f := f') (n := n) (K := kl p),
          ⟨1, map_one _, by rw [rho_one, detClass_one hn hdv]⟩, fun g hst hσ => ?_⟩
        have hm : S.σ g ∈ Gal L := hsc.2.1 hσ
        obtain ⟨⟨a, ha⟩, b, hb⟩ := hsc.2.2 _ (⟨hσ.1, hm⟩ : S.σ g ∈ Dec P ⊓ Gal L)
        obtain ⟨-, X', hX'⟩ := DworkFamily.R.I.isHom_red_and_exists_conj tp hN hc0 cm p0
        have e1 : Ap.Ad g = 1 := by
          refine DworkFamily.R.I.ad_one Ap hm (a := b) ?_
          rw [hX' g hst hm]
          have : (X' * red (Fp.R c 0) (S.σ g) * X'⁻¹).val =
              X'.val * (red (Fp.R c 0) (S.σ g)).val * X'⁻¹.val := rfl
          rw [this, hb]
          simp
        have e2 : Bp.Ad g = 1 := by
          refine DworkFamily.R.I.ad_one Bp hm (a := a) ?_
          rw [gp.hρ g hm, ha]
        rw [e1, e2]
        rfl
      obtain ⟨k, hk⟩ := k2 _ this
      exact ⟨k, fun _ => hk⟩
    · exact ⟨1, fun h => absurd h hP⟩
  choose k₀ hk₀ using ref
  obtain ⟨M, a, pb, gal, tr, ha, hd, hfix, hS, hSa⟩ := moret_bailly_adjoint_action_general img fi (kp L) S _ Ad Bd K p0 Ss Sa d k₀ t0 pa cm.tr hmx hsm
    hdis
    (by
      rw [eval_sub, eval_pow, eval_X, eval_C, zero_pow hN.ne', zero_sub, neg_ne_zero]
      exact fun h => hc0 (congrArg Subtype.val h)) hdt Kn Ko Ki hina hKq hBg hkk
    (fun P hP => ⟨(hk₀ P hP).1, fun g h1 h2 => Prod.ext ((hk₀ P hP).2.2 g h1 h2).1 ((hk₀ P hP).2.2 g h1 h2).2⟩)
    (fun P hP g h1 h2 => (t1 P (sub hP)).2.2.2 g h1 h2.1)
    (fun s hs => by
      obtain ⟨k, e1, -, e3⟩ := k2 {s} (reference_point_class_of_rational Ap Bp p0 s hN hc0 f0 hodd0 hp2 cm tp gp gr.projFixedOutside jq hs hn hdv gr.rat cJ)
      exact ⟨k, e1, fun g h1 h2 => Prod.ext (e3 g h1 h2).1 (e3 g h1 h2).2⟩)
  have hac : a ^ N ≠ c := by
    intro h; apply hd
    simp only [d]
    rw [map_sub, map_pow, aeval_X, aeval_C, h]
    exact sub_self c
  obtain ⟨η, cdp, isop, hη⟩ := out N n p L M S c a Fp.R op Ap Bp ρb pb hn cm gal.1 tr ha hac tp gp
    (fun g h1 h2 => congrArg Prod.fst (hfix g h1 h2))
  obtain ⟨η', cdl, isol, hη'⟩ := out N n l L M S c a Fl.R ol Al Bl _ pb hn cm gal.1 tr ha hac tl gl
    (fun g h1 h2 => congrArg Prod.snd (hfix g h1 h2))
  have s5 : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ P ∈ Ss, ∃ s ∈ Gal (kp L), P' = s • P :=
    fun P' hP' h => s3 P' hP' (Or.inr h)
  have splM : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc (kp L) P ≤ Gal M := by
    intro P' hP' h
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h
    exact (hS P hP s hs).1
  have setup : ∀ P ∈ Ss, ∀ s ∈ Gal (kp L), ∀ τ ∈ Dec (s • P), τ ∈ Gal (M ⊔ L) → ∃ w g g₂, S.σ w = s ∧
      Al.Ad w = Bl.Ad w ∧ MemPlaceDecompositionGroup pb g ∧ S.σ g = τ ∧ MemPlaceDecompositionGroup p0 g₂ ∧ S.σ g₂ = s⁻¹ * τ * s ∧ S.σ g₂ ∈ loc L P ∧
      S.σ g = S.σ w * S.σ g₂ * (S.σ w)⁻¹ ∧ g⁻¹ * (w * g₂ * w⁻¹) ∈ K := by
    intro P hP s hs τ h1 h2
    obtain ⟨-, -, w, w1, w2, w3⟩ := hS P hP s hs
    have hτ : τ ∈ Gal (kp L) := gal_le cm.le (gal_sup h2).2
    obtain ⟨g, g1, g2⟩ := S.lift a pb τ hτ ((gal_sup h2).1 ⟨a, ha⟩)
    have hm : s⁻¹ * τ * s ∈ loc (kp L) P := ⟨dec_conj h1, (Gal (kp L)).mul_mem ((Gal (kp L)).mul_mem (inv_mem hs) hτ) hs⟩
    obtain ⟨g₂, e1, e2⟩ := S.lift 0 p0 _ hm.2 (map_zero _)
    have e3 : S.σ g = s * S.σ g₂ * s⁻¹ := by rw [g2, e2]; group
    refine ⟨w, g, g₂, w1, ?_, g1, g2, e1, e2, ?_, by rw [w1, e3], w3 g g₂ g1 e1 (e2 ▸ hm) e3⟩
    · have := congrArg Prod.snd w2
      simpa [Ad, Bd, (hk₀ P hP).2.1] using this
    · rw [e2]; exact ⟨hm.1, spl P hP hm⟩
  refine ⟨M, a, η, η', ⟨tr, gal, ha, by simp, fun P h h' => splM P h h', ?_, iso_tw _ _ _ X _ isol, isop, cdl, cdp,
    ?_, by simp⟩, ?_⟩
  · intro P' hP' h
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h
    exact good N P s a c hN (s1 P hP).1 (hS P hP s⁻¹ (inv_mem hs)).2.1 (hL _ hP' h).1
  · intro P' hP' h τ hτ
    have h' := h.resolve_left (by simp)
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h'
    obtain ⟨w, g, g₂, w1, w2, g1, g2, e1, -, e3, e4, e5⟩ := setup P hP s hs τ hτ.1 hτ.2
    obtain ⟨w0, v1, v2⟩ := S.lift 0 p0 s hs (map_zero _)
    have := hη' g g1 (g2 ▸ hτ.2)
    rw [← g2]
    exact trl_holds n l L S Al (fun τ => X * red (Fl.R c 0) τ * X⁻¹) p0 K w w0 g g₂ _ hn cm hX (fun h hh => ⟨(Kp h hh).1, (Kp h hh).2.2.1⟩) v1
      (v2.trans w1.symm) (w2.trans (hBl w w0 v1 (v2.trans w1.symm))) e1 e3.2 e4 e5 this
  · refine disjointOfFrobeniusCosets_holds L M Y fY gY hLY fun g hg => ?_
    obtain ⟨P, hP, φ, hF, hφ⟩ := t2 g hg
    obtain ⟨P', hP', s, hs, e⟩ := s4 P hP
    obtain ⟨m1, -, m3, -⟩ := t1 P hP
    exact ⟨P, φ, m1, inf_le_left.trans m3, e ▸ hSa P' hP' s hs, hF, hφ⟩

end DworkFamily.FontaineMazurCoprimeCase.CurveStepClassSmallPrime
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.TotientPowerDivisibility

theorem dvd_pow_sub_one_of_not_dvd_of_totient_dvd {n p f : ℕ} (hp : p.Prime) (hnp : ¬ p ∣ n) (ht : n.totient ∣ f) : n ∣ p ^ f - 1 := by
  have cop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hnp
  obtain ⟨k, rfl⟩ := ht
  have h1 : p ^ (n.totient * k) ≡ 1 [MOD n] := by
    rw [pow_mul]; simpa using (Nat.ModEq.pow_totient cop).pow k
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1 h1.symm

end DworkFamily.FontaineMazurCoprimeCase.TotientPowerDivisibility

namespace DworkFamily.FontaineMazurCoprimeCase
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.F.RationalPolarisationFq DworkFamily.Q DworkFamily.Q.R DworkFamily.ResidualMatchingAllRanks.DworkCurveStepUnipotent DworkFamily.FontaineMazurCoprimeCase.TotientPowerDivisibility

theorem dworkCurveStepOddSmallPrime_of_chebotarev (hi1 : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (brauerNesbittIrreducibleAnyChar_holds : DworkFamily.FontaineMazurCoprimeCase.BrauerNesbittIrreducibleAnyChar) : DworkFamily.FontaineMazurCoprimeCase.DworkCurveStepOddSmallPrime := by
  intro N n u p f a l _ _ jp jl Jp Jl Fp Fl L c ρb Y od ch h auxiliary_condition _ _
  have hp : p.Prime := Fact.out
  have par := h.par
  have hn3 := par.n3
  have hn : 0 < n := by omega
  have f0 := ch.f0
  have hdv : n ∣ p ^ f - 1 :=
    dvd_pow_sub_one_of_not_dvd_of_totient_dvd hp h.np (Dvd.dvd.trans ⟨2 * n * a, by ring⟩ ch.div2)
  obtain ⟨ρ₀, χ, a1, a2, a3, a4⟩ := h.rho.fix
  have hps : ∀ g ∈ Gal L, PSq (p ^ f) (ρb g) := fun g hg => by
    have e : (((χ g)⁻¹ : (kl p)ˣ) : kl p) • (ρb g).val = (ρ₀ g).val := by
      rw [a3 g hg, smul_smul, Units.inv_mul, one_smul]
    obtain ⟨b, hb, hb'⟩ := a4 g hg
    exact ⟨(χ g)⁻¹, by rw [e]; exact a2 g hg, b, hb, by rw [e]; exact hb'⟩
  have rok : ResidualRepHypothesesFq N n p (p ^ f) L ρb :=
    { hom := h.rho.hom, sm := h.rho.sm, fix := ⟨ρ₀, χ, a1, a2, a3⟩, irr := h.rho.irr, pol := h.rho.pol }
  have hJ := DworkFamily.ResidualMatchingAllRanks.FiniteFieldDeterminantClass.rational_polarisation_form_of_cm om N n p f L ρb hn f0 hdv h.fd.1 rok hps
  have fam : FamSq Fp (p ^ f) L :=
    DworkFamily.FontaineMazurCoprimeCase.FamilySquareSmallPrime.family_square_of_choices_odd cheb Fp Fl L od ch h.pf h.np auxiliary_condition h.fd.1.fd h.k0 h.fd.1 h.om
  exact DworkFamily.FontaineMazurCoprimeCase.CurveStepClassSmallPrime.res2cZ hi1 cheb brauerNesbittIrreducibleAnyChar_holds N n u p f f l jp jl Jp Jl Fp Fl L c ρb Y hJ par h.l1 h.p2 (dvd_refl f) f0 auxiliary_condition fam
    hdv hps h.fd h.k0 h.om h.const_mem_plusField h.c0 rok h.np od h.atl h.fY h.gY h.lY

end DworkFamily.FontaineMazurCoprimeCase

end
end
section

namespace DworkFamily.FontaineMazurCoprimeCase

theorem dworkMonodromyCaseOneSmallPrime_of_charSum (sb : DworkFamily.DworkMonodromyAllRanks.CharSumIdentityAnyRank) (sc : DworkFamily.DworkMonodromyAllRanks.DworkCharacterSumEvaluation) : DworkMonodromyCaseOneSmallPrime := by
  intro N n u p _ j J F p0 X0 hP hp hd1 hd2 h0 hd
  obtain ⟨θ, e, b, B, k1, k2⟩ := dworkTraceIdentitySmallPrime_of_kummer DworkFamily.M.kummer_covers_holds N n u p j J F p0 X0 hP hp h0 hd
  exact traceIdentityExclusionNonDvd_of_charSum sb sc DworkFamily.M.powerResidueJacobiSumChar_holds characterMultiplicityAgreementModP_holds N n u p j J θ e b B hP hp hd1 hd2 k1 k2

theorem case_one_exclusion_nonDvd : DworkMonodromyCaseOneSmallPrime := dworkMonodromyCaseOneSmallPrime_of_charSum DworkFamily.DworkMonodromyAllRanks.charSumIdentityAnyRank_holds DworkFamily.DworkMonodromyAllRanks.dworkCharacterSumEvaluation_holds

end DworkFamily.FontaineMazurCoprimeCase

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)

noncomputable section
namespace DworkFamily.CyclotomicDegreeBound
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.FontaineMazurAllRanks DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false

theorem primeSwitchWithHypSqDegree_of_lifting {X : ∀ (N n p : ℕ) [Fact p.Prime], Fld → Rep n (Ol p) → (G → (kl p)ˣ) → Prop}
    (twist : ∀ (N n p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (ι : Ql p ≃+* ℂ) (π : Cusp K (Fin n))
      (R V r : Rep n (Ol p)) (η : G → (kl p)ˣ), X N n p K r η → Iso (Gal K) (TensorProductLifting.tw (red r) η) (red V) → 0 < n → Fd K →
      GalOver (kp K) (K ⊔ cyc N) → FiniteDimensional ℚ (K ⊔ cyc N : Fld) →
      (∀ s ∈ Gal (kp K), ∀ g ∈ Gal K, s * g * s⁻¹ * g⁻¹ ∈ Gal (K ⊔ cyc N)) → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic →
      AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) R → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) → Pol (kp K) K (eps p) (gen R) → IsRep (Gal K) V →
      AutomorphyLifting.UnrAe K V → Irr (Gal K) (gen V) → Pol (kp K) K (eps p) (gen V) →
      (∀ g ∈ Gal (K ⊔ cyc N), (gen R g).val.charpoly = (gen V g).val.charpoly) →
      ∃ π' : Cusp K (Fin n), IsUnitaryConjSelfDual π' ∧ π'.IsRegularAlgebraic ∧ (∀ τ, π'.inf τ = π.inf τ) ∧ AutomorphyLifting.E.IsAttachedHalfExponent π' ι (AutomorphyLifting.E.hf n) V)
    (liftM : AutomorphyLifting.X.LiftM) (liftB : AutomorphyLifting.E.LiftB) (gal0 : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (seed : SeedX) (fw : DworkFamily.T.CrystallineLiftWeightsConstant)
    (hAt : AutomorphyLifting.E.At) (hCh : PolarisedDeformation.K.Ch) (hSim : PolarisedDeformation.K.Sim) (hLw : LocalLiftingRing.Laws PadicHodge.D)
    (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : PrimeSwitchWithHypSqDegree X := by
  intro n hn3
  obtain ⟨Cp, hM⟩ := liftM n
  refine ⟨Cp, fun N => ?_⟩
  obtain ⟨C₂, h₂⟩ := liftB n
  obtain ⟨C₁, h₁⟩ := fw n (N - 2)
  refine ⟨C₂ + C₁, ?_⟩
  intro u p l _ _ jp jl ιp ιl Jp Jl Fp Fl L _ c r ψp ψl Lp τ η η' D₀ e μ cp sw Rs Bo dg hX
  have lp : l.Prime := Fact.out
  have lC := sw.lC
  have par := sw.par
  have hN := one_lt par
  obtain ⟨m, c₁, τ₁, m0, ml, hc, hτ⟩ := scale_ex lp N (by omega) (c := c) (τ := τ)
    (fun P hP hl => (sw.cl P hP hl).2.1) (fun P hP hl => (Rs.good P hP hl).1)
  obtain ⟨B, b⟩ := b1_ex sw Rs Bo m0 ml hc hτ
  have fL := b.fL
  have nf : NumberField (Lp ⊔ L : Fld) := hu.nf fL
  refine ⟨nf, ?_⟩
  have one := par.np.one_lt
  have n0 := par.np.pos
  obtain ⟨π₀, w₀, a₀, s₀⟩ := b.seed seed hLw hSim
  have box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box n (n - 1) (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) :=
    fun P hP hl => b.box_twisted_family_fibre hLw hP hl hSim fun R R' μ => h₁ l (Lp ⊔ L) P R R' μ (by omega)
  have lf : AutomorphyLifting.IsPolarisedLift (Lp ⊔ L) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) :=
    ⟨b.rVl fL le_rfl, b.polarised_twist_at_l fL le_rfl, b.residual_iso_twisted_fibres, ⟨B, fun P hP o => b.uVl hP o⟩, b.big_residual_twisted_family_fibre⟩
  obtain ⟨π₁, w₁, a₁⟩ := h₂ l (Lp ⊔ L) ιl π₀ _ _ one fL ⟨by omega, fun P hP hl => b.decl hP hl⟩ w₀ s₀ a₀ lf box
  have ra : π₁.IsRegularAlgebraic := ⟨0, w₁.2⟩
  obtain ⟨⟨R, aR, sR⟩, cmpR⟩ := gal0 p n (Lp ⊔ L) ιp π₁ n0 fL w₁.1 ra
  have cmp := cmpR R aR sR
  have cpM := b.charpoly_eq_over_cyclotomic aR a₁
  have gal : GalOver (kp (Lp ⊔ L)) ((Lp ⊔ L) ⊔ cyc N) := ⟨inf_le_left.trans le_sup_left, fun g hg h hh =>
    mem_Gal_sup.2 ⟨mh1.conj_mem_gal_of_cm_kp fL.1 hg (Gal_sup_le_left hh), conj_mem_gal_cyclotomic g h (Gal_sup_le_right hh)⟩⟩
  have cm : ∀ s ∈ Gal (kp (Lp ⊔ L)), ∀ g ∈ Gal (Lp ⊔ L), s * g * s⁻¹ * g⁻¹ ∈ Gal ((Lp ⊔ L) ⊔ cyc N) := fun s hs g hg =>
    mem_Gal_sup.2 ⟨(Gal (Lp ⊔ L)).mul_mem (mh1.conj_mem_gal_of_cm_kp fL.1 hs hg) ((Gal (Lp ⊔ L)).inv_mem hg), comm_cyc' hN⟩
  have rVp := b.rVp fL le_rfl
  have iV : Iso (Gal (Lp ⊔ L)) (TensorProductLifting.tw (red r) η) (red (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹)) := b.reduction_twist_teichmuller ▸ b.iV
  obtain ⟨π₃, c₃, ra₃, i₃, aV⟩ := twist N n p (Lp ⊔ L) ιp π₁ R _ r η hX iV n0 fL gal b.fM.1.fd cm w₁.1 ra aR sR
    cmp.1 rVp ⟨B, fun P hP o => b.uVp hP o⟩ (TensorProductLifting.irr_gen (mm1.irr_mono inf_le_left b.big_image_twisted_fibre_mod_p.1)) (b.polarised_twist_at_p fL le_rfl) cpM
  have lf2 : AutomorphyLifting.IsPolarisedLift (Lp ⊔ L) (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) :=
    ⟨b.rT, b.polarised_teichmuller_twist₂, b.iV, b.aeT, b.bigr⟩
  have dg' : n * n < (Gal (cyc p)).relIndex (Gal (Lp ⊔ L : Fld)) := dg
  obtain ⟨π₂, c₂, ra₂, i₂, a₂⟩ := hM p (Lp ⊔ L) ιp π₃ _ _ μ cp one fL dg' c₃ ra₃ aV lf2
    fun P hP hp => have h := b.pcT hLw hSim (hL p) (hT p) hP hp; ⟨h.1, h.2, fun j _ => sw.reg j⟩
  have cdχ := CharacterTwistImage.isConjDualFiniteOrderChar_inv b.cdE
  obtain ⟨π, cπ, rπ, iπ, a⟩ := exists_twist_infinityType_eq_tower hAt hCh (hL p) (hT p) fL n0 c₂ ra₂ (hf.rep_of (CharacterTwistImage.isChar_of_isConjDualFiniteOrderChar cdχ)) cdχ.sm cdχ.cd a₂
  rw [CharacterTwistImage.tw_inv] at a
  refine ⟨π, ⟨cπ, rπ, fun j => ?_, a⟩⟩
  have ej : ιp.symm.toRingHom.comp (ιp.toRingHom.comp j) = j := RingHom.ext fun x => by simp
  rw [iπ, i₂, ej]

theorem primeSwitchIrreducibleSqDegree_of_clifford (clif : DworkFamily.ResidualMatchingAllRanks.CliffordCentralExtension) (liftM : AutomorphyLifting.X.LiftM) (liftB : AutomorphyLifting.E.LiftB) (gal0 : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (seed : SeedX)
    (fw : DworkFamily.T.CrystallineLiftWeightsConstant) (hAt : AutomorphyLifting.E.At) (hCh : PolarisedDeformation.K.Ch) (hSim : PolarisedDeformation.K.Sim) (hLw : LocalLiftingRing.Laws PadicHodge.D)
    (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : PrimeSwitchIrreducibleSqDegree :=
  primeSwitchWithHypSqDegree_of_lifting (fun N n p _ K _ ι π R V r η hX iV n0 fK gal fM cm c ra a s pR rV ae ir pV cp =>
    twistM_of clif hAt hCh hL hT p n K (K ⊔ cyc N) ι π R V n0 fK gal le_sup_left fM cm c ra a s pR rV ae
      (TensorProductLifting.irr_gen (irr_iso (iso_mono Gal_sup_le_left iV) hX)) pV cp)
    liftM liftB gal0 seed fw hAt hCh hSim hLw hL hT

end DworkFamily.CyclotomicDegreeBound

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.DworkTraceIdentitySmallPrimes
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks DworkFamily.FontaineMazurCoprimeCase DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.F.QuadraticStepLemmas DworkFamily.FontaineMazurAllRanks.DworkSwitchAutomorphyTransfer

theorem fontaineMazurOddSmallPrime_reduction : FontaineMazurOddStrongAssembly := by
  intro hyp160 hGRS hRES hSW hDesc hDescT hDescF hQuadraticStepRamification hTW hS0
  have hFAM := DworkFamily.FontaineMazurAllRanks.DworkFamilyOddPrimes.famOdd hyp160
  intro n n3 od
  have n1 : 1 < n := by omega
  obtain ⟨Cb, hCb⟩ := hGRS n n3 od
  have hCp := hSW n n3
  intro p _ F _ _ ι r μ h2n rep pol unr fin reg pcr big
  have sym : Even n → SymPol F r := fun e => absurd e (Nat.not_even_iff_odd.2 od)
  have p2 : p ≠ 2 := fun h => h2n (h ▸ Dvd.intro _ rfl)
  have npn : ¬ p ∣ n := fun h => h2n (Dvd.dvd.mul_left h 2)
  let J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j := fun l _ j => (hFAM l j).choose
  let Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j) :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).choose
  have FmPL : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ) (hp : IsDworkParameterAnyRank N n u) (hl : ¬ l ∣ N),
      l ≠ 2 → DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l (Fm l j N u hp hl).rhob :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).choose_spec
  obtain ⟨φ₀⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨B₀, hQ⟩ := hS0 n p F ι r μ J Fm Cb (fun N => (hCp N).choose) φ₀ n3 p2 npn rep pol sym unr reg
    pcr big
  have key : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsAutomorphicOfWeightAllRanks p n Q.k ι r μ π := by
    intro Q hs
    obtain ⟨L, _, N, f, a, u, l, e, _, ιl, hpar, hp, hl, c, X, ψp, ψl, D₀, Y, tw, -, hCl, hpl, ch, eC, rh, sw, bigc,
      irrc, -⟩ := hQ Q hs
    have fL : Fd L := rh.fd
    have l2 : l ≠ 2 := DworkFamily.FontaineMazurAllRanks.DworkFamilyOddPrimes.ne_two hpar.three rh.l1
    have auxiliary_condition := hCb N u p f a l _ _ _ _ (Fm p (jOf ι φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) ch rh.lN rh.l1
      h2n eC hpl (FmPL p _ N u hpar hp p2) (FmPL l _ N u hpar hl l2)
    obtain ⟨Lp, τ, η, η', ro, dj⟩ := hRES N n u p f a l _ _ _ _ _ _ L c _ Y od ch rh auxiliary_condition (FmPL p _ N u hpar hp p2)
      (FmPL l _ N u hpar hl l2)
    obtain ⟨L1, st, rs, gal1, tr1, sup1, hT, dj1⟩ := hQuadraticStepRamification L Lp Y
      (D₀ ∪ {P | P.IsMaximal ∧ ((p : Zb) ∈ P ∨ (l : Zb) ∈ P)}) fL ro.tr ro.gal
      (by
        rintro P (h | h)
        · exact sw.dv0.max P h
        · exact h.1)
      (by
        obtain ⟨B1, hB1⟩ := sw.dv0.fin
        refine ⟨B1 ∪ {p, l}, ?_⟩
        rintro P (h | ⟨-, h | h⟩) o
        · exact hB1 P h fun q hq => o q (by simp [hq])
        · exact o p (by simp) Fact.out h
        · exact o l (by simp) Fact.out h)
      rh.fY rh.gY rh.lY dj
    have fL1 : Fd L1 := st.2.1
    have le : L ≤ L1 := st.2.2.2.1
    have : NumberField L1 := { to_charZero := inferInstance, to_finiteDimensional := fL1.1.fd }
    have sD : ∀ P ∈ D₀, loc L P ≤ Gal L1 := fun P h => hT P (Or.inl h)
    have sP : ∀ P : Ideal Zb, P.IsMaximal → ((p : Zb) ∈ P ∨ (l : Zb) ∈ P) → loc L P ≤ Gal L1 :=
      fun P hm h => hT P (Or.inr ⟨hm, h⟩)
    have ro1 := Z.resUp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ro st fL (fun P h => h.elim)
      (fun P hm h => sP P hm (Or.inr h)) tr1 gal1 sup1
    have sw1 := primeSwitchInput_base_change sw st sD sP
    have lK : L1 ≤ (Lp ⊔ kp L1) ⊔ L1 := le_sup_right
    have bk : Big ((Lp ⊔ kp L1) ⊔ L1) (red (cj X r)) ∧
        Big ((Lp ⊔ kp L1) ⊔ L1) (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹)) := by
      rw [sup1]
      exact bigc _ (le.trans le_sup_right) dj1
    have ik : Irr (Gal (((Lp ⊔ kp L1) ⊔ L1 : Fld) ⊔ cyc N)) (TensorProductLifting.tw (red (cj X r)) η) := by
      rw [sup1]
      exact DworkFamily.CharacterTwistImage.irr_tw η (irrc _ (le.trans le_sup_right) dj1)
    have repW : IsRep (Gal L1) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) :=
      isRep_tw_inv ((Fm l (jOf ιl φ₀) N u hpar hl).rep L1 c 0 inferInstance sw1.k0 (inf_le_left (a := L1) sw1.const_mem_plusField) (zero_mem _)
        sw1.c0 fun h => sw1.c0 (by rw [← h, zero_pow hpar.odd.pos.ne'])) sw1.ψrl
    have bo : BigOut p l ((Lp ⊔ kp L1) ⊔ L1) (cj X r)
        (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) η η' :=
      ⟨hTW p n _ _ η (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) sw1.rep)) ro1.cdP.hom ro1.cdP.sm bk.1,
        hTW l n _ _ η' (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) repW)) ro1.cdL.hom ro1.cdL.sm bk.2⟩
    have twr0 : FieldTower₃ Q.k L1 := Relation.ReflTransGen.tail tw ⟨2, st⟩
    have finL : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L1 (cj X r) :=
      DworkFamily.FontaineMazurCoprimeCase.FiniteInertiaStability.finiteInertia_conj X (DworkFamily.FontaineMazurCoprimeCase.FiniteInertiaStability.finiteInertia_mono (Gal_anti (Q.le.trans (BrauerDescentCMFields.le_of_tower₁₃ twr0))) fin)
    obtain ⟨_, π', ao⟩ := (hCp N).choose_spec u p l _ _ ι ιl _ _ _ _ L1 c (cj X r) ψp ψl _ τ η η' D₀ e μ
      h2n finL sw1 ro1 bo ik
    have irrK : Irr (Gal ((Lp ⊔ kp L1) ⊔ L1)) (gen (cj X r)) := irreducible_of_residually_irreducible p n _ _ ao.att.1 bk.1
    have irrL : Irr (Gal L1) (gen (cj X r)) := BrauerDescentCMFields.irr_mono (Gal_anti lK) irrK
    obtain ⟨π1, a1'⟩ := hDesc p n L1 _ ι _ μ π' n1 fL1 ro1.tr ro1.gal rs sw1.rep sw1.pol irrK sw1.unrAe ao
    have twr1 : FieldTower₃ Q.k L1 := twr0
    have leK : Q.k ≤ L1 := BrauerDescentCMFields.le_of_tower₁₃ twr1
    have fk : Fd Q.k := chainField_start_of_tower twr1 fL1
    have lF : Gal Q.k ≤ Gal F := Gal_anti Q.le
    have unrk : AutomorphyLifting.UnrAe Q.k (cj X r) := by
      obtain ⟨B, hB⟩ := unr
      exact ⟨B, fun P hP o => unramified_repConj X (BrauerDescentCMFields.unram_mono Q.le (hB P hP o))⟩
    obtain ⟨π2, a2', -⟩ := hDescT p n Q.k L1 ι _ μ π1 n1 fk twr1
      (isRep_repConj X (BrauerDescentCMFields.isRep_mono lF rep)) (polarised_repConj X (pol_up Q.le fk pol)) irrL unrk a1'
    exact ⟨π2, irreducible_gen_of_repConj X (BrauerDescentCMFields.irr_mono (Gal_anti leK) irrL), automorphic_of_automorphic_conj X a2'⟩
  obtain ⟨π, h⟩ := hDescF p n F ι r μ B₀ n1 rep pol key
  exact ⟨π, h.conjSelfDual₂, h.ra, h.inf, h.att⟩

end DworkFamily.DworkTraceIdentitySmallPrimes

end
end
section

namespace DworkFamily.FontaineMazurCoprimeCase

theorem fontaineMazurOddNonDvd_of_doublePoint (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) : FontaineMazurOddNonDvd :=
  fontaineMazurOddNonDvd_pieces hq hqu fontaineMazurOddNonDvd_reduction case_one_exclusion_nonDvd bigImageNonDvd_of_case_one_alt specialLinearLargeFieldBound_holds bigImageGoursatNonDvd_of_bigImage brauerNesbittIrreducibleAnyChar_holds dworkCurveStepOddSmallPrime_of_chebotarev primeSwitchIrreducible_smallPrime step0xS

end DworkFamily.FontaineMazurCoprimeCase

end
section

namespace DworkFamily

theorem fontaineMazur_odd_rank : FontaineMazurOddRankAtLeastThree := fontaineMazur_odd_of_doublePoint DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds

theorem fontaineMazur_all_rank_of_disc (disc : DiscHyp) : FontaineMazurRankAtLeastThree := fontaineMazur_all_of_doublePoint_disc DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds disc

theorem fontaineMazurOddNonDvd_holds : FontaineMazurCoprimeCase.FontaineMazurOddNonDvd := FontaineMazurCoprimeCase.fontaineMazurOddNonDvd_of_doublePoint DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds

end DworkFamily

end
section

namespace DworkFamily.CyclotomicDegreeBound.FontaineMazurSqDegreeInputs
open DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks DworkFamily.CyclotomicDegreeBound

open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem stageSq : PrimeSwitchIrreducibleSqDegree ∧ DworkParameterChoiceSqDegree :=
  have h := LocalLanglandsCorrespondence.Top.coh
  have X : PolarisedDeformation.ChainHypotheses := AutomorphicTensorProduct.TensorProductFromCohomology.lifting_hypotheses_bundle_of h
  have seed : SeedX := DworkFamily.AutomorphicInductionAllRanks.seedX_of X.S.sp X.S.desc AutomorphyLifting.E.at' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have sw : PrimeSwitchIrreducibleSqDegree := primeSwitchIrreducibleSqDegree_of_clifford DworkFamily.ResidualMatchingAllRanks.cliffordCentralExtension_holds AutomorphyLifting.X.liftMMain (AutomorphyLifting.E.automorphy_lifting_split (AutomorphyLifting.E.inp AutomorphyLifting.spec)) AutomorphyLifting.E.gal0Main
    seed (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) AutomorphyLifting.E.at' PolarisedDeformation.K.ch PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : DworkParameterChoiceSqDegree := step0x2 DworkFamily.Z.existsSplitPrime_holds splitCyclotomicTower_holds (twistingCharacterExists_of_cmCharacterExistence DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM
    TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain bigl bigWeX (DworkFamily.DeterminantClassAllRanks.modulus_choice_any_rank (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) residualTwistRationalModel_holds
  ⟨sw, s0⟩

end DworkFamily.CyclotomicDegreeBound.FontaineMazurSqDegreeInputs

namespace DworkFamily
open DworkFamily.F

theorem fontaineMazur_odd_rank_sqDegree : FontaineMazurOddRankSqDegree :=
  have ⟨_, dC, dT, dF, q, tw, _⟩ := FontaineMazurAllRanksInputs.stageEIn
  have ⟨sw, s0⟩ := CyclotomicDegreeBound.FontaineMazurSqDegreeInputs.stageSq
  CyclotomicDegreeBound.fontaineMazur_odd_sqDegree_of_familyUnipotentOdd (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_odd_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT dF q tw s0

theorem fontaineMazur_all_rank_sqDegree_of_disc (disc : DiscHyp) : FontaineMazurAllRankSqDegree :=
  have ⟨_, dC, dT, dF, q, tw, _⟩ := FontaineMazurAllRanksInputs.stageEIn
  have ⟨sw, s0⟩ := CyclotomicDegreeBound.FontaineMazurSqDegreeInputs.stageSq
  CyclotomicDegreeBound.fontaineMazur_all_sqDegree_of_familyUnipotentOdd (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_of_chebotarev_disc (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank disc) sw dC dT dF q tw s0

end DworkFamily

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix

noncomputable section
namespace DworkFamily.FontaineMazurSqDegreeTransfer

theorem oddMain (h : DworkFamily.FontaineMazurOddRankSqDegree) : DworkFamily.St.FontaineMazurOddRankSqDegree := by
  intro n hn od
  obtain ⟨C, hC⟩ := h n hn od
  refine ⟨max C 2, ?_⟩
  intro p _ F _ _ ι μ r hp hz H
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have h2 : p ≠ 2 := by
    have := le_max_right C 2
    omega
  obtain ⟨π, c, -, hI, ha⟩ := hC p F ι r μ (lt_of_le_of_lt (le_max_left _ _) hp) hz hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2) H.unr H.reg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (AutomorphyLifting.AdequacyTraceCongruence.big_of hr H.adequate₂ fun h => absurd h h2)
  exact DworkFamily.FontaineMazurStatementComparison.form_half (by omega) c hI ha

theorem allMain (h : DworkFamily.FontaineMazurAllRankSqDegree) : DworkFamily.St.FontaineMazurAllRankSqDegree := by
  intro n hn
  obtain ⟨C, hC⟩ := h n hn
  refine ⟨max C 2, ?_⟩
  intro p _ F _ _ ι μ r hp hz H
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have h2 : p ≠ 2 := by
    have := le_max_right C 2
    omega
  have big : PolarisedDeformation.Big F (red r) := AutomorphyLifting.AdequacyTraceCongruence.big_of hr H.adequate₂ fun h => absurd h h2
  obtain ⟨π, c, -, hI, ha⟩ := hC p F ι r μ (lt_of_le_of_lt (le_max_left _ _) hp) hz hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2)
    (DworkFamily.FontaineMazurStatementComparison.sym_of_hyp (by omega) H (DworkFamily.F.irreducible_of_residually_irreducible p n F r hr big)) H.unr H.reg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    big
  exact DworkFamily.FontaineMazurStatementComparison.form_half (by omega) c hI ha
end DworkFamily.FontaineMazurSqDegreeTransfer

theorem DworkFamily.St.fontaineMazur_odd_rank_sqDegree_explicit : DworkFamily.St.FontaineMazurOddRankSqDegree := DworkFamily.FontaineMazurSqDegreeTransfer.oddMain DworkFamily.fontaineMazur_odd_rank_sqDegree

theorem DworkFamily.St.fontaineMazur_all_rank_sqDegree_explicit_of_disc (disc : DworkFamily.DiscHyp) : DworkFamily.St.FontaineMazurAllRankSqDegree := DworkFamily.FontaineMazurSqDegreeTransfer.allMain (DworkFamily.fontaineMazur_all_rank_sqDegree_of_disc disc)

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix

noncomputable section
namespace DworkFamily.FontaineMazurNonDvdTransfer

theorem fontaineMazurOddNonDvd_explicit_aux (h : DworkFamily.FontaineMazurCoprimeCase.FontaineMazurOddNonDvd) : DworkFamily.St.FontaineMazurOddSmallPrime := by
  intro n hn od p _ F _ _ ι μ r h2n hp1 H hin
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have h2 : p ≠ 2 := fun e => h2n (e ▸ Nat.dvd_mul_right 2 n)
  obtain ⟨π, c, -, hI, ha⟩ := h n hn od p F ι r μ h2n hp1 hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2) H.unr
    (fun P hP hlP => DworkFamily.SatakeParameterLemmas.fin_lift H.rep hX (by
      have := (hin P hP hlP).image (Matrix.GeneralLinearGroup.map (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing p).subtype)
      rwa [Set.image_image] at this))
    H.reg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (AutomorphyLifting.AdequacyTraceCongruence.big_of hr H.adequate₂ fun h => absurd h h2)
  exact DworkFamily.FontaineMazurStatementComparison.form_half (by omega) c hI ha
end DworkFamily.FontaineMazurNonDvdTransfer

theorem DworkFamily.St.fontaineMazurOddNonDvd_explicit_of (h : DworkFamily.FontaineMazurCoprimeCase.FontaineMazurOddNonDvd) : DworkFamily.St.FontaineMazurOddSmallPrime := DworkFamily.FontaineMazurNonDvdTransfer.fontaineMazurOddNonDvd_explicit_aux h

theorem DworkFamily.St.fontaineMazurOddNonDvd_explicit : DworkFamily.St.FontaineMazurOddSmallPrime := DworkFamily.St.fontaineMazurOddNonDvd_explicit_of DworkFamily.fontaineMazurOddNonDvd_holds

end
end
section

namespace DworkFamily
theorem St.fontaineMazur_odd_rank : St.FontaineMazurOddRankAtLeastThree := St.fontaineMazur_odd_rank_of DworkFamily.fontaineMazur_odd_rank
theorem St.fontaineMazur_all_rank_explicit_of_disc (disc : DiscHyp) : St.FontaineMazurRankGeThreeResIrred := St.fontaineMazur_all_ranks_resIrred_of (DworkFamily.fontaineMazur_all_rank_of_disc disc)
end DworkFamily

end
section

namespace DworkFamily.DworkTraceIdentitySmallPrimes
open DworkFamily.F DworkFamily.FontaineMazurCoprimeCase

theorem fontaineMazurOddAllPrimes_pieces (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) (top : FontaineMazurOddStrongAssembly) (ci : DworkMonodromyCaseOneTrivialInertia)
    (bq : DworkMonodromyCaseOneTrivialInertia → DworkBigImageSmallPrimeStrong) (specialLinearLargeFieldBound_holds : SpecialLinearLargeFieldBound) (auxiliary_condition : DworkBigImageSmallPrimeStrong → SpecialLinearLargeFieldBound → DworkBigImageGoursatSmallPrime) (brauerNesbittIrreducibleAnyChar_holds : BrauerNesbittIrreducibleAnyChar)
    (res : DworkFamily.F.HilbertIrreducibilityGaloisForm₂ → TotallyRealModularity.ChebotarevDegreeOne₂ → BrauerNesbittIrreducibleAnyChar → DworkCurveStepOddSmallPrime) (sw : PrimeSwitchSmallPrime) (s0 : InitialReductionSmallPrime) : DworkFamily.FontaineMazurCoprimeCase.FontaineMazurOddSmallPrime :=
  have ⟨_, dC, dT, dF, q, tw, _⟩ := FontaineMazurAllRanksInputs.stageEIn
  top (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero hq hqu) (auxiliary_condition (bq ci) specialLinearLargeFieldBound_holds) (res (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds brauerNesbittIrreducibleAnyChar_holds) sw dC dT dF q tw s0

theorem of_dworkMonodromyCaseOneTrivialInertia (ci : DworkMonodromyCaseOneTrivialInertia) : DworkFamily.FontaineMazurCoprimeCase.FontaineMazurOddSmallPrime :=
  fontaineMazurOddAllPrimes_pieces DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds fontaineMazurOddSmallPrime_reduction ci bigImageSmallPrime_of_case_one specialLinearLargeFieldBound_holds bigImageGoursatSmallPrime_of_bigImage brauerNesbittIrreducibleAnyChar_holds dworkCurveStepOddSmallPrime_of_chebotarev primeSwitchIrreducible_smallPrime step0xS

end DworkFamily.DworkTraceIdentitySmallPrimes

end
section

namespace DworkFamily.DworkTraceIdentitySmallPrimes

theorem case_one_exclusion_smallPrime : DworkMonodromyCaseOneTrivialInertia := dworkMonodromyCaseOneTrivialInertia_of dwork_trace_identity_zero killX0

theorem fontaineMazurOddSmallPrime_holds : DworkFamily.FontaineMazurCoprimeCase.FontaineMazurOddSmallPrime := of_dworkMonodromyCaseOneTrivialInertia case_one_exclusion_smallPrime

theorem fontaineMazurOddNonDvd_corollary : DworkFamily.FontaineMazurCoprimeCase.FontaineMazurOddNonDvd := DworkFamily.FontaineMazurCoprimeCase.fontaineMazurOddNonDvd_of_smallPrime fontaineMazurOddSmallPrime_holds

end DworkFamily.DworkTraceIdentitySmallPrimes

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix

noncomputable section
namespace DworkFamily.FontaineMazurSmallPrimeTransfer

theorem fontaineMazurOddSmallPrime_explicit_aux (h : DworkFamily.FontaineMazurCoprimeCase.FontaineMazurOddSmallPrime) : DworkFamily.St.FontaineMazurOddRankAdequate := by
  intro n hn od p _ F _ _ ι μ r h2n H hin
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have h2 : p ≠ 2 := fun e => h2n (e ▸ Nat.dvd_mul_right 2 n)
  obtain ⟨π, c, -, hI, ha⟩ := h n hn od p F ι r μ h2n hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2) H.unr
    (fun P hP hlP => DworkFamily.SatakeParameterLemmas.fin_lift H.rep hX (by
      have := (hin P hP hlP).image (Matrix.GeneralLinearGroup.map (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing p).subtype)
      rwa [Set.image_image] at this))
    H.reg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (AutomorphyLifting.AdequacyTraceCongruence.big_of hr H.adequate₂ fun h => absurd h h2)
  exact DworkFamily.FontaineMazurStatementComparison.form_half (by omega) c hI ha
end DworkFamily.FontaineMazurSmallPrimeTransfer

theorem DworkFamily.St.fontaineMazurOddSmallPrime_explicit_of (h : DworkFamily.FontaineMazurCoprimeCase.FontaineMazurOddSmallPrime) : DworkFamily.St.FontaineMazurOddRankAdequate := DworkFamily.FontaineMazurSmallPrimeTransfer.fontaineMazurOddSmallPrime_explicit_aux h

theorem DworkFamily.St.fontaineMazurOddSmallPrime_explicit : DworkFamily.St.FontaineMazurOddRankAdequate := DworkFamily.St.fontaineMazurOddSmallPrime_explicit_of DworkFamily.DworkTraceIdentitySmallPrimes.fontaineMazurOddSmallPrime_holds

end
end
