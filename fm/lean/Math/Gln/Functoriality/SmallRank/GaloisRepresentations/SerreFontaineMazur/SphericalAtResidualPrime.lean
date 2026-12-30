import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.DegreeOnePlaces
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ExactBaseChange
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp UC incl)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly Big)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction und)
open EllipticTateModule (SplC)
open BaseChangeAndInduction (ipI)
open GaloisComparison (qq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.Sl
open Pg TwoFieldGluing Bx

theorem lift_of (hR' : ResidualPotentialModularityTotallyReal) (hL' : UnramifiedLiftingStep) (uni : RankTwoModularityLifting.AutomaticUnipotence) (keep : UnramifiedExtensionKeepsSLTwo) (hB' : AdequacyOfBigResidualImage) : ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime]
    (F : Fld) (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)), TR F → C < l → UnramIn l F → CrystallineLiftDatum F R r → IsPotentiallyPeuRamifiee F r →
    ∃ (K E₀ : Fld) (_ : NumberField K) (U : Set (Ideal Zb)) (π : Cusp K (Fin 2)), GalOver F K ∧ IsAdmissibleBasePair K E₀ ∧ SplC l E₀ ∧
      UnramIn l (K ⊔ E₀) ∧ IsAuxiliaryLevelSet l K E₀ U ∧ Lev U π ∧ Irr (Gal (K ⊔ E₀)) (red R) ∧
      ∀ P hP, P ∉ U → (l : Zb) ∉ P → Dec P ≤ Gal E₀ → UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP) := by
  obtain ⟨C₁, hR⟩ := hR'
  obtain ⟨C₂, hL⟩ := hL'
  obtain ⟨C₃, hBig⟩ := hB'
  refine ⟨C₁ + C₂ + C₃ + 5, ?_⟩
  intro l _ F ι R r tF hC uF t pp
  have fF := tF.1
  have gF : GalOver F F := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨B, hB⟩ := t.fin
  obtain ⟨N, fN, near⟩ := near_of t.rep
  obtain ⟨K, E₀, _, U, π', hM, hU1, hU2, -⟩ := hR l F N F ι r (B.erase l) tF (by omega) uF t.res pp
    (by simp) fN fF gF
  have hFK := hM.gal.1
  have bs := hM.bs
  have imaginaryQuadratic₂ := imagQuadratic_of_base bs
  have fE := imaginaryQuadratic₂.fd
  have gL : GalOver F (K ⊔ E₀) := go_sup hM.gal fun g _ h hh => conj_mem_galois_imaginaryQuadratic imaginaryQuadratic₂ g hh
  have uL := unramIn_sup hM.unr (unramIn_of_SplC hM.spl)
  obtain ⟨rL, -, c, hc, e1, e2⟩ := keep l F (K ⊔ E₀) r (by omega) inferInstance gL uL t.res
  have dL := dual_mono t.dual (Gal_anti gL.1)
  obtain ⟨bg, ir⟩ := hBig l (K ⊔ E₀) R r (by omega) rL dL
  have tg : ModularityLiftingTarget K E₀ U R := tgK uni (by omega) hFK t hB hU1 near hU2 hM.lv hM.triv bg
    ⟨c, hc, eps_neg e1, red_tr dL hc e2⟩
  obtain ⟨π, lev, fr⟩ := hL l K E₀ ι U π' R bs (by omega) hM.unr hM.spl hM.lv tg hM.lev
    (hM.cg R (dual_mono t.dual (Gal_anti hFK)))
  exact ⟨K, E₀, inferInstance, U, π, hM.gal, bs, hM.spl, uL, hM.lv, lev, ir, fr⟩

theorem sph_down {F L : Fld} [NumberField F] [IsTotallyReal F] [NumberField L] [IsCMField L] (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems)
    (hA : CyclicBaseChange.Adj) (g : GalOver F L) {π : Cusp F (Fin 2)} {σ : Cusp L (Fin 2)} (uπ : π.Unitary) (uσ : σ.Unitary)
    (bc : WBC g.1 {cf π two_pos} {cf σ two_pos}) {P : Ideal Zb} (hP : P.IsMaximal) (hu : Ine P ⊓ Gal F ≤ Gal L)
    (hs : ∀ Q : Ideal Zb, Q.IsMaximal → Q.under (𝓞 F) = P.under (𝓞 F) → Sph σ Q) : Sph π P := by
  letI := (incl g.1).toAlgebra
  let uL : UC L := ⟨⟨2, σ⟩, two_pos, uσ⟩
  obtain ⟨S, uS, h1, -⟩ := RamanujanSelberg.b1 RamanujanSelberg.parU RamanujanSelberg.parS RamanujanSelberg.unramifiedParameterInduction_holds F L (fun _ => rfl) (.inr ‹_›) C uL
  have wa : IsWeakAutomorphicInduction g.1 {cf σ two_pos} (toI S) := weakInduction_of_satake_eq g.1 uL uS h1
  have us : ∀ {k : Fld} [NumberField k] (ρ : Cusp k (Fin 2)), ρ.Unitary → AutomorphicTensorProduct.Unit {cf ρ two_pos} := fun ρ u c hc => by
    rw [Multiset.mem_singleton.1 hc]; exact u
  have ip := hA F L g.1 {cf π two_pos} (toI S) {cf σ two_pos} {cf σ two_pos} (us π uπ) (unitary_toI₂ S) (us σ uσ) (us σ uσ) bc wa
  have one : ipI ({cf σ two_pos} : Isob L) {cf σ two_pos} = 1 := by simp [ipI]
  obtain ⟨a, ha, ca⟩ := PairingOfInductions.exists_count_eq_one_of_ipI_eq_one₂ (ip.trans one)
  have e : a = cf π two_pos := by
    by_contra ne
    rw [Multiset.count_singleton, if_neg ne] at ca
    omega
  obtain ⟨p, hp, ep⟩ := Multiset.mem_map.1 ha
  obtain ⟨v, hvP, hv⟩ : ∃ v : AutomorphicTensorProduct.Pl F, P.under (𝓞 F) = v.asIdeal ∧ v = (pt F P hP).v := ⟨_, rfl, rfl⟩
  have un : AutomorphicTensorProduct.UnrIn g.1 v := (CMBaseChange.unramifiedIn_iff_inertia_inf_le g g.1 P hP v hvP).2 hu
  have hw : ∀ w : RamanujanSelberg.Pl L, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ RamanujanSelberg.sph uL w := fun w hw => by
    refine ⟨(BaseChangeAndInduction.Q.ramification_inertia_unramified_place g.1 _).1 un w.asIdeal ⟨w.isPrime, RamanujanSelberg.CuspFormClausesFromReps.lo.1 hw⟩, ?_⟩
    have o : und g.1 w = v := (IsDedekindDomain.HeightOneSpectrum.ext ((AutomorphicTensorProduct.placeBelow_eq_iff₃ g.1 w _).1 rfl)).symm.trans hw
    have ov : (WeilDeligneTheory.ptV L w).P.under (𝓞 L) = w.asIdeal := (WeilDeligneTheory.ptV L w).ov
    have eF : (WeilDeligneTheory.ptV L w).P.under (𝓞 F) = v.asIdeal := (AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := g.1) ov).trans (by rw [o])
    obtain ⟨q, t⟩ := hs _ (WeilDeligneTheory.ptV L w).max (eF.trans hvP.symm)
    have : (pt L (WeilDeligneTheory.ptV L w).P q).v = w := IsDedekindDomain.HeightOneSpectrum.ext ov
    exact this ▸ t
  have sv := (h1 _ hw).1 p hp
  have e0 : (TotallyRealFunctoriality.ofUnitaryCusp p.1).1 = (⟨2, π⟩ : Σ n : ℕ, Cusp F (Fin n)) := congrArg Subtype.val (ep.trans e)
  have ep' : p.1 = ⟨⟨2, π⟩, two_pos, uπ⟩ := Subtype.ext e0
  rw [ep'] at sv
  subst hv
  exact ⟨hP, sv⟩

end TotallyRealModularity.Sl
namespace TotallyRealModularity
open Pg TwoFieldGluing Sl

theorem sphLOf : SphLOf := by
  intro pmr l1 uni keep big C M hA tq bcx cu
  obtain ⟨C₁, H⟩ := lift_of pmr l1 uni keep big
  refine ⟨C₁, ?_⟩
  intro l _ F _ ι R r π tF hC uF t pp w₂ ⟨B, hπ⟩ P hP hl
  have := tF.2
  obtain ⟨K, E₀, _, U, πK, gK, bs, sp, uL, lv, lev, ir, fr⟩ := H l F ι R r tF hC uF t pp
  have imaginaryQuadratic₂ := Pg.imagQuadratic_of_base bs
  have tK := bs.1
  have := tK.2
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fd_sup tK.1 imaginaryQuadratic₂.fd }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK imaginaryQuadratic₂).2
  have gL : GalOver F (K ⊔ E₀) := galOver_sup_imaginaryQuadratic gK imaginaryQuadratic₂
  have hFK := gK.1
  let s : Pl F → Multiset ℂ := fun v => AutomorphicTensorProduct.sat (π.loc v)
  have frF : ∀ P hP, Off B P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (qq F P) (s (pl F P hP))) := fun P hP o => (hπ P hP o).2
  obtain ⟨B₁, hB₁⟩ := lv.fin
  obtain ⟨σ, W, ex⟩ := PotentialModularityFields₂.exW bcx cu hFK (le_sup_left : K ≤ K ⊔ E₀) lev.1.1 ι t.rep ir frF (B := insert l (B ∪ B₁))
    fun P hP o d => by
      have oB : Off B P := PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
      have nU : P ∉ U := fun h => hB₁ P h (PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o)
      have nl : (l : Zb) ∉ P := o l (by simp) Fact.out
      exact sphericalWithParameterAt_of_frobH hFK hP (inf_le_left.trans (d.trans (Gal_anti le_sup_left))) (lev.2.1 P hP nU)
        (fr P hP nU nl (d.trans (Gal_anti le_sup_right))) (frF P hP oB)
  obtain ⟨A, uA, -, tA, wA, -, sA⟩ := bcx F (K ⊔ E₀) gL.1 π w₂.1
  have eA : ({cf σ two_pos} : Isob (K ⊔ E₀ : Fld)) = A := by
    refine tq _ _ _ (PairingOfInductions.unit_s W.1) uA W.2.1 tA ?_
    obtain ⟨B₂, hB₂⟩ := W.2.2.2
    refine ⟨B ∪ B₂, fun P hP o d => ?_⟩
    have e₁ := (hB₂ P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o) d).2
    have e₂ := (sA P hP (hπ P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o)).1 (inf_le_left.trans d)).2
    have e₃ : sI {cf σ two_pos} P hP = sI A P hP := (Bx.satI_singleton₂ σ two_pos _).trans (e₁.trans e₂.symm)
    exact congrArg Multiset.sum e₃
  subst eA
  refine sph_down C hA gL w₂.1.1 W.1 wA hP (fun g hg => uL P hP hl hg.1) fun Q hQ e => ?_
  have hlQ : (l : Zb) ∈ Q := (CharactersWithLocalConditions.nat_mem_under F Q l).1 (e ▸ (CharactersWithLocalConditions.nat_mem_under F P l).2 hl)
  refine (ex Q hQ (lev.2.1 Q hQ fun h => lv.ne Q h hlQ) fun g hg => ?_).1
  exact mem_Gal_sup.2 ⟨hg.2, sp Q hQ hlQ hg.1⟩

end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp UC incl)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly Big)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction und)
open EllipticTateModule (SplC)
open BaseChangeAndInduction (ipI)
open GaloisComparison (qq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.FlatPotentialModularity
open Pg TwoFieldGluing Sl

def PotentialModularityFlat : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F X : Fld) (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)),
  TR F → C < l → UnramIn l F → CrystallineLiftDatum F R r → IsPotentiallyFlat F r → FiniteDimensional ℚ X → GalOver F X →
  ∃ (K E₀ : Fld) (_ : NumberField K) (π : Cusp K (Fin 2)), GalOver F K ∧ TR K ∧ ImaginaryQuadratic E₀ ∧ UnramIn l (K ⊔ E₀) ∧ W2 π ∧
    AtS ι E₀ π R ∧ ∃ B : Fld, SolStep F B ∧ TR B ∧ B ≤ K ∧ B ≤ X ∧ LinearlyDisjointFromGalois B (K ⊔ E₀) X
def FontaineMazurRankTwoFlatShapes : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l))
  (r : Rep 2 (ZMod l)), TR F → C < l → UnramIn l F → CrystallineLiftDatum F R r → IsPotentiallyFlat F r → IsModularWeightTwo (F := F) ι R
def SphericalAtResidualPrimeFlat : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l))
  (r : Rep 2 (ZMod l)) (π : Cusp F (Fin 2)), TR F → C < l → UnramIn l F → CrystallineLiftDatum F R r → IsPotentiallyFlat F r → W2 π →
  (∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)) →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P

theorem exists_form_preserving_level (hR' : ResidualPotentialModularityFlat) (hL' : UnramifiedLiftingStep) (uni : RankTwoModularityLifting.AutomaticUnipotence) (keep : UnramifiedExtensionKeepsSLTwo) (hB' : AdequacyOfBigResidualImage) : ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime]
    (F : Fld) (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)), TR F → C < l → UnramIn l F → CrystallineLiftDatum F R r → IsPotentiallyFlat F r →
    ∃ (K E₀ : Fld) (_ : NumberField K) (U : Set (Ideal Zb)) (π : Cusp K (Fin 2)), GalOver F K ∧ IsAdmissibleBasePair K E₀ ∧ SplC l E₀ ∧
      UnramIn l (K ⊔ E₀) ∧ IsAuxiliaryLevelSet l K E₀ U ∧ Lev U π ∧ Irr (Gal (K ⊔ E₀)) (red R) ∧
      ∀ P hP, P ∉ U → (l : Zb) ∉ P → Dec P ≤ Gal E₀ → UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP) := by
  obtain ⟨C₁, hR⟩ := hR'
  obtain ⟨C₂, hL⟩ := hL'
  obtain ⟨C₃, hBig⟩ := hB'
  refine ⟨C₁ + C₂ + C₃ + 5, ?_⟩
  intro l _ F ι R r tF hC uF t pp
  have fF := tF.1
  have gF : GalOver F F := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨B, hB⟩ := t.fin
  obtain ⟨N, fN, near⟩ := near_of t.rep
  obtain ⟨K, E₀, _, U, π', hM, hU1, hU2, -⟩ := hR l F N F ι r (B.erase l) tF (by omega) uF t.res pp
    (by simp) fN fF gF
  have hFK := hM.gal.1
  have bs := hM.bs
  have imaginaryQuadratic₂ := imagQuadratic_of_base bs
  have fE := imaginaryQuadratic₂.fd
  have gL : GalOver F (K ⊔ E₀) := go_sup hM.gal fun g _ h hh => conj_mem_galois_imaginaryQuadratic imaginaryQuadratic₂ g hh
  have uL := unramIn_sup hM.unr (unramIn_of_SplC hM.spl)
  obtain ⟨rL, -, c, hc, e1, e2⟩ := keep l F (K ⊔ E₀) r (by omega) inferInstance gL uL t.res
  have dL := dual_mono t.dual (Gal_anti gL.1)
  obtain ⟨bg, ir⟩ := hBig l (K ⊔ E₀) R r (by omega) rL dL
  have tg : ModularityLiftingTarget K E₀ U R := tgK uni (by omega) hFK t hB hU1 near hU2 hM.lv hM.triv bg
    ⟨c, hc, eps_neg e1, red_tr dL hc e2⟩
  obtain ⟨π, lev, fr⟩ := hL l K E₀ ι U π' R bs (by omega) hM.unr hM.spl hM.lv tg hM.lev
    (hM.cg R (dual_mono t.dual (Gal_anti hFK)))
  exact ⟨K, E₀, inferInstance, U, π, hM.gal, bs, hM.spl, uL, hM.lv, lev, ir, fr⟩


theorem potentialModularityFlat_of_residual : ResidualPotentialModularityFlat → UnramifiedLiftingStep → RankTwoModularityLifting.AutomaticUnipotence → UnramifiedExtensionKeepsSLTwo → AdequacyOfBigResidualImage → PotentialModularityFlat := by
  rintro ⟨C₁, hR⟩ ⟨C₂, hL⟩ uni keep ⟨C₃, hBig⟩
  refine ⟨C₁ + C₂ + C₃ + 5, ?_⟩
  intro l _ F X ι R r tF hC uF t pp fX gX
  obtain ⟨B, hB⟩ := t.fin
  obtain ⟨N, fN, near⟩ := near_of t.rep
  obtain ⟨K, E₀, _, U, π', hM, hU1, hU2, B', b1, b2, b3, b4, b5⟩ := hR l F N X ι r (B.erase l) tF (by omega) uF t.res pp
    (by simp) fN fX gX
  have hFK := hM.gal.1
  have bs := hM.bs
  have imaginaryQuadratic₂ := imagQuadratic_of_base bs
  have fE := imaginaryQuadratic₂.fd
  have gL : GalOver F (K ⊔ E₀) := go_sup hM.gal fun g _ h hh => conj_mem_galois_imaginaryQuadratic imaginaryQuadratic₂ g hh
  have uL := unramIn_sup hM.unr (unramIn_of_SplC hM.spl)
  obtain ⟨rL, -, c, hc, e1, e2⟩ := keep l F (K ⊔ E₀) r (by omega) inferInstance gL uL t.res
  have dL := dual_mono t.dual (Gal_anti gL.1)
  obtain ⟨bg, -⟩ := hBig l (K ⊔ E₀) R r (by omega) rL dL
  have tg : ModularityLiftingTarget K E₀ U R := tgK uni (by omega) hFK t hB hU1 near hU2 hM.lv hM.triv bg
    ⟨c, hc, eps_neg e1, red_tr dL hc e2⟩
  obtain ⟨π, lev, fr⟩ := hL l K E₀ ι U π' R bs (by omega) hM.unr hM.spl hM.lv tg hM.lev
    (hM.cg R (dual_mono t.dual (Gal_anti hFK)))
  obtain ⟨B₁, hB₁⟩ := hM.lv.fin
  refine ⟨K, E₀, inferInstance, π, hM.gal, bs.1, imaginaryQuadratic₂, uL, lev.1, ⟨insert l B₁, fun P hP off hd => ?_⟩,
    B', b1, b2, b3, b4, b5⟩
  have nU : P ∉ U := fun h => hB₁ P h fun p hp => off p (Finset.mem_insert_of_mem hp)
  have nl : (l : Zb) ∉ P := off l (Finset.mem_insert_self _ _) Fact.out
  exact ⟨lev.2.1 P hP nU, fr P hP nU nl hd⟩

theorem fontaineMazurRankTwoFlatShapes_of_descent : PotentialModularityFlat → DisjointFieldsGaloisDescent → SolubleDescentTotallyReal → UnramifiedExtensionKeepsSLTwo → AdequacyOfBigResidualImage → FontaineMazurRankTwoFlatShapes := by
  rintro ⟨C₁, hG⟩ eg sd keep ⟨C₃, hBig⟩
  refine ⟨C₁ + C₃ + 5, ?_⟩
  intro l _ F _ ι R r tF hC uF t pp
  have fF := tF.1
  have gF : GalOver F F := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨K₁, E, _, π₁, g₁, tK₁, iE, u₁, w₁, a₁, -⟩ := hG l F F ι R r tF (by omega) uF t pp fF gF
  have fE := iE.fd
  have gX : GalOver F (K₁ ⊔ E) := go_sup g₁ fun g _ h hh => conj_mem_galois_imaginaryQuadratic iE g hh
  obtain ⟨K₂, E', _, π₂, g₂, tK₂, iE', u₂, w₂, a₂, B, sB, tB, bK₂, bX, dj⟩ :=
    hG l F (K₁ ⊔ E) ι R r tF (by omega) uF t pp inferInstance gX
  have fE' := iE'.fd
  have bK₁ : B ≤ K₁ := le_real tB tK₁ iE bX
  have gY : GalOver F (K₂ ⊔ E') := go_sup g₂ fun g _ h hh => conj_mem_galois_imaginaryQuadratic iE' g hh
  have gL : GalOver F (K₁ ⊔ E ⊔ (K₂ ⊔ E')) := go_sup gX gY.2
  obtain ⟨rL, -⟩ := keep l F (K₁ ⊔ E ⊔ (K₂ ⊔ E')) r (by omega) inferInstance gL (unramIn_sup u₁ u₂) t.res
  have irr := (hBig l _ R r (by omega) rL (dual_mono t.dual (Gal_anti gL.1))).2
  have fB := tB.1
  have : NumberField B := nf B
  have hFB := Gal_anti sB.1
  obtain ⟨S, hS⟩ := t.fin
  have m := eg l B K₁ K₂ E E' ι R π₁ π₂ tB tK₁ tK₂ iE iE'
    ⟨bK₁, fun g hg h hh => g₁.2 g (hFB hg) h hh⟩ ⟨bK₂, fun g hg h hh => g₂.2 g (hFB hg) h hh⟩ dj (t.rep.mono hFB)
    ⟨S, fun P hP off g hg => hS P hP off g ⟨hg.1, hFB hg.2⟩⟩ (fun g hg => t.det g (hFB hg)) irr w₁ w₂ a₁ a₂
  exact sd l F B ι R tF tB sB t.rep t.fin t.det
    (irr_mono irr (Gal_anti (bK₁.trans (le_sup_left.trans le_sup_left)))) m

theorem sphericalAtResidualPrimeFlat_of_lifting : ResidualPotentialModularityFlat → UnramifiedLiftingStep → RankTwoModularityLifting.AutomaticUnipotence → UnramifiedExtensionKeepsSLTwo → AdequacyOfBigResidualImage → TotallyRealAndCMFunctoriality.FunctorialityTheorems → CyclicBaseChange.Adj → TrEq → BcX → CuspCM → SphericalAtResidualPrimeFlat := by
  intro pmr l1 uni keep big C hA tq bcx cu
  obtain ⟨C₁, H⟩ := exists_form_preserving_level pmr l1 uni keep big
  refine ⟨C₁, ?_⟩
  intro l _ F _ ι R r π tF hC uF t pp w₂ ⟨B, hπ⟩ P hP hl
  have := tF.2
  obtain ⟨K, E₀, _, U, πK, gK, bs, sp, uL, lv, lev, ir, fr⟩ := H l F ι R r tF hC uF t pp
  have imaginaryQuadratic₂ := Pg.imagQuadratic_of_base bs
  have tK := bs.1
  have := tK.2
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fd_sup tK.1 imaginaryQuadratic₂.fd }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK imaginaryQuadratic₂).2
  have gL : GalOver F (K ⊔ E₀) := galOver_sup_imaginaryQuadratic gK imaginaryQuadratic₂
  have hFK := gK.1
  let s : Pl F → Multiset ℂ := fun v => AutomorphicTensorProduct.sat (π.loc v)
  have frF : ∀ P hP, Off B P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (qq F P) (s (pl F P hP))) := fun P hP o => (hπ P hP o).2
  obtain ⟨B₁, hB₁⟩ := lv.fin
  obtain ⟨σ, W, ex⟩ := PotentialModularityFields₂.exW bcx cu hFK (le_sup_left : K ≤ K ⊔ E₀) lev.1.1 ι t.rep ir frF (B := insert l (B ∪ B₁))
    fun P hP o d => by
      have oB : Off B P := PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
      have nU : P ∉ U := fun h => hB₁ P h (PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o)
      have nl : (l : Zb) ∉ P := o l (by simp) Fact.out
      exact sphericalWithParameterAt_of_frobH hFK hP (inf_le_left.trans (d.trans (Gal_anti le_sup_left))) (lev.2.1 P hP nU)
        (fr P hP nU nl (d.trans (Gal_anti le_sup_right))) (frF P hP oB)
  obtain ⟨A, uA, -, tA, wA, -, sA⟩ := bcx F (K ⊔ E₀) gL.1 π w₂.1
  have eA : ({cf σ two_pos} : Isob (K ⊔ E₀ : Fld)) = A := by
    refine tq _ _ _ (PairingOfInductions.unit_s W.1) uA W.2.1 tA ?_
    obtain ⟨B₂, hB₂⟩ := W.2.2.2
    refine ⟨B ∪ B₂, fun P hP o d => ?_⟩
    have e₁ := (hB₂ P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o) d).2
    have e₂ := (sA P hP (hπ P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o)).1 (inf_le_left.trans d)).2
    have e₃ : sI {cf σ two_pos} P hP = sI A P hP := (Bx.satI_singleton₂ σ two_pos _).trans (e₁.trans e₂.symm)
    exact congrArg Multiset.sum e₃
  subst eA
  refine sph_down C hA gL w₂.1.1 W.1 wA hP (fun g hg => uL P hP hl hg.1) fun Q hQ e => ?_
  have hlQ : (l : Zb) ∈ Q := (CharactersWithLocalConditions.nat_mem_under F Q l).1 (e ▸ (CharactersWithLocalConditions.nat_mem_under F P l).2 hl)
  refine (ex Q hQ (lev.2.1 Q hQ fun h => lv.ne Q h hlQ) fun g hg => ?_).1
  exact mem_Gal_sup.2 ⟨hg.2, sp Q hQ hlQ hg.1⟩

end TotallyRealModularity.FlatPotentialModularity
end
end
