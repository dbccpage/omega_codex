import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.OddRank
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.DworkHypersurface
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicDegreeStatement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.DworkFamilyOddPrimes
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X

theorem famOdd (h : DworkPicardLefschetz.FamilyUnipotentOdd) (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) : ∃ J : Jac l j,
    ∀ N n u : ℕ, IsDworkParameterAnyRank N n u → ¬ l ∣ N → ∃ F : Fam N n u l j J, l ≠ 2 → DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l F.rhob := by
  by_cases h2 : l = 2
  · obtain ⟨J, hJ⟩ := DworkFamily.DworkGeometryAllRanks.fam l j
    exact ⟨J, fun N n u hP hl => (hJ N n u hP hl).elim fun F => ⟨F, fun h' => absurd h2 h'⟩⟩
  · obtain ⟨J, hJ⟩ := h l h2 j
    exact ⟨J, fun N n u hP hl => (hJ N n u hP hl).elim fun F hF => ⟨F, fun _ => hF⟩⟩

theorem ne_two {l N : ℕ} (hN : 3 ≤ N) (h : l ≡ 1 [MOD N]) : l ≠ 2 := by
  rintro rfl
  have h' : 2 % N = 1 % N := h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  omega

end DworkFamily.FontaineMazurAllRanks.DworkFamilyOddPrimes

namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.F.QuadraticStepLemmas DworkFamily.FontaineMazurAllRanks.DworkSwitchAutomorphyTransfer

theorem fontaineMazur_odd_of_familyUnipotentOdd : (DworkPicardLefschetz.FamilyUnipotentOdd → DworkBigImageGoursat → DworkCurveStepOdd → PrimeSwitchIrreducible → AutomorphyDescentAllRanks → AutomorphicTowerDescent → AutomorphicCMFieldDescent → QuadraticStepKeepsDisjoint → BigImageTwistStable → DworkParameterChoice → FontaineMazurOddRankAtLeastThree) := by
  intro hyp160 hGRS hRES hSW hDesc hDescT hDescF hQuadraticStepRamification hTW hS0
  have hFAM := DworkFamilyOddPrimes.famOdd hyp160
  intro n n3 od
  have n1 : 1 < n := by omega
  obtain ⟨Cb, hCb⟩ := hGRS n n3
  obtain ⟨Cp, hCp⟩ := hSW n n3
  refine ⟨max (max (max Cb n) 2) Cp, ?_⟩
  intro p _ F _ _ ι r μ hC' deg4 rep pol unr reg pcr big
  have sym : Even n → SymPol F r := fun e => absurd e (Nat.not_even_iff_odd.2 od)
  have hC : max (max Cb n) 2 < p := lt_of_le_of_lt (le_max_left _ _) hC'
  have cpp : Cp < p := lt_of_le_of_lt (le_max_right _ _) hC'
  have cbp : Cb < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hC
  have npl : n < p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hC
  have p2 : 2 < p := lt_of_le_of_lt (le_max_right _ _) hC
  let J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j := fun l _ j => (hFAM l j).choose
  let Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j) :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).choose
  have FmPL : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ) (hp : IsDworkParameterAnyRank N n u) (hl : ¬ l ∣ N),
      l ≠ 2 → DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l (Fm l j N u hp hl).rhob :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).choose_spec
  obtain ⟨φ₀⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨B₀, hQ⟩ := hS0 n p F ι r μ J Fm Cb (fun N => (hCp N).choose) φ₀ n3 p2.ne' npl cbp rep pol sym unr reg
    pcr big deg4
  have key : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsAutomorphicOfWeightAllRanks p n Q.k ι r μ π := by
    intro Q hs
    obtain ⟨L, _, N, f, a, u, l, e, _, ιl, hpar, hp, hl, c, X, ψp, ψl, D₀, Y, tw, -, hCl, hpl, ch, eC, rh, sw, degc,
      bigc, irrc, -⟩ := hQ Q hs
    have fL : Fd L := rh.fd
    have l2 : l ≠ 2 := DworkFamilyOddPrimes.ne_two hpar.three rh.l1
    have auxiliary_condition := hCb N u p f a l _ _ _ _ (Fm p (jOf ι φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) ch rh.lN rh.l1
      cbp eC hpl (FmPL p _ N u hpar hp p2.ne') (FmPL l _ N u hpar hl l2)
    obtain ⟨Lp, τ, η, η', ro, dj⟩ := hRES N n u p f a l _ _ _ _ _ _ L c _ Y od ch rh auxiliary_condition (FmPL p _ N u hpar hp p2.ne')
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
    have dk : 4 * (n * n) < (Gal (cyc p)).relIndex (Gal ((Lp ⊔ kp L1) ⊔ L1 : Fld)) := by
      rw [sup1]
      exact degc _ (le.trans le_sup_right) dj1
    have repW : IsRep (Gal L1) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) :=
      isRep_tw_inv ((Fm l (jOf ιl φ₀) N u hpar hl).rep L1 c 0 inferInstance sw1.k0 (inf_le_left (a := L1) sw1.const_mem_plusField) (zero_mem _)
        sw1.c0 fun h => sw1.c0 (by rw [← h, zero_pow hpar.odd.pos.ne'])) sw1.ψrl
    have bo : BigOut p l ((Lp ⊔ kp L1) ⊔ L1) (cj X r)
        (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) η η' :=
      ⟨hTW p n _ _ η (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) sw1.rep)) ro1.cdP.hom ro1.cdP.sm bk.1,
        hTW l n _ _ η' (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) repW)) ro1.cdL.hom ro1.cdL.sm bk.2⟩
    obtain ⟨_, π', ao⟩ := (hCp N).choose_spec u p l _ _ ι ιl _ _ _ _ L1 c (cj X r) ψp ψl _ τ η η' D₀ e μ
      cpp sw1 ro1 bo dk ik
    have irrK : Irr (Gal ((Lp ⊔ kp L1) ⊔ L1)) (gen (cj X r)) := irreducible_of_residually_irreducible p n _ _ ao.att.1 bk.1
    have irrL : Irr (Gal L1) (gen (cj X r)) := BrauerDescentCMFields.irr_mono (Gal_anti lK) irrK
    obtain ⟨π1, a1'⟩ := hDesc p n L1 _ ι _ μ π' n1 fL1 ro1.tr ro1.gal rs sw1.rep sw1.pol irrK sw1.unrAe ao
    have twr1 : FieldTower₃ Q.k L1 := Relation.ReflTransGen.tail tw ⟨2, st⟩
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

theorem fontaineMazur_all_of_familyUnipotentOdd : (DworkPicardLefschetz.FamilyUnipotentOdd → DworkBigImageGoursat → DworkCurveStep → PrimeSwitchIrreducible → AutomorphyDescentAllRanks → AutomorphicTowerDescent → AutomorphicCMFieldDescent → QuadraticStepKeepsDisjoint → BigImageTwistStable → DworkParameterChoice → FontaineMazurRankAtLeastThree) := by
  intro hyp160 hGRS hRES hSW hDesc hDescT hDescF hQuadraticStepRamification hTW hS0
  have hFAM := DworkFamilyOddPrimes.famOdd hyp160
  intro n n3
  have n1 : 1 < n := by omega
  obtain ⟨Cb, hCb⟩ := hGRS n n3
  obtain ⟨Cp, hCp⟩ := hSW n n3
  refine ⟨max (max (max Cb n) 2) Cp, ?_⟩
  intro p _ F _ _ ι r μ hC' deg4 rep pol sym unr reg pcr big
  have hC : max (max Cb n) 2 < p := lt_of_le_of_lt (le_max_left _ _) hC'
  have cpp : Cp < p := lt_of_le_of_lt (le_max_right _ _) hC'
  have cbp : Cb < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hC
  have npl : n < p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hC
  have p2 : 2 < p := lt_of_le_of_lt (le_max_right _ _) hC
  let J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j := fun l _ j => (hFAM l j).choose
  let Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j) :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).choose
  have FmPL : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ) (hp : IsDworkParameterAnyRank N n u) (hl : ¬ l ∣ N),
      l ≠ 2 → DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l (Fm l j N u hp hl).rhob :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).choose_spec
  obtain ⟨φ₀⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨B₀, hQ⟩ := hS0 n p F ι r μ J Fm Cb (fun N => (hCp N).choose) φ₀ n3 p2.ne' npl cbp rep pol sym unr reg
    pcr big deg4
  have key : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsAutomorphicOfWeightAllRanks p n Q.k ι r μ π := by
    intro Q hs
    obtain ⟨L, _, N, f, a, u, l, e, _, ιl, hpar, hp, hl, c, X, ψp, ψl, D₀, Y, tw, -, hCl, hpl, ch, eC, rh, sw, degc,
      bigc, irrc, -⟩ := hQ Q hs
    have fL : Fd L := rh.fd
    have l2 : l ≠ 2 := DworkFamilyOddPrimes.ne_two hpar.three rh.l1
    have auxiliary_condition := hCb N u p f a l _ _ _ _ (Fm p (jOf ι φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) ch rh.lN rh.l1
      cbp eC hpl (FmPL p _ N u hpar hp p2.ne') (FmPL l _ N u hpar hl l2)
    obtain ⟨Lp, τ, η, η', ro, dj⟩ := hRES N n u p f a l _ _ _ _ _ _ L c _ Y ch rh auxiliary_condition (FmPL p _ N u hpar hp p2.ne')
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
    have dk : 4 * (n * n) < (Gal (cyc p)).relIndex (Gal ((Lp ⊔ kp L1) ⊔ L1 : Fld)) := by
      rw [sup1]
      exact degc _ (le.trans le_sup_right) dj1
    have repW : IsRep (Gal L1) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) :=
      isRep_tw_inv ((Fm l (jOf ιl φ₀) N u hpar hl).rep L1 c 0 inferInstance sw1.k0 (inf_le_left (a := L1) sw1.const_mem_plusField) (zero_mem _)
        sw1.c0 fun h => sw1.c0 (by rw [← h, zero_pow hpar.odd.pos.ne'])) sw1.ψrl
    have bo : BigOut p l ((Lp ⊔ kp L1) ⊔ L1) (cj X r)
        (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) η η' :=
      ⟨hTW p n _ _ η (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) sw1.rep)) ro1.cdP.hom ro1.cdP.sm bk.1,
        hTW l n _ _ η' (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) repW)) ro1.cdL.hom ro1.cdL.sm bk.2⟩
    obtain ⟨_, π', ao⟩ := (hCp N).choose_spec u p l _ _ ι ιl _ _ _ _ L1 c (cj X r) ψp ψl _ τ η η' D₀ e μ
      cpp sw1 ro1 bo dk ik
    have irrK : Irr (Gal ((Lp ⊔ kp L1) ⊔ L1)) (gen (cj X r)) := irreducible_of_residually_irreducible p n _ _ ao.att.1 bk.1
    have irrL : Irr (Gal L1) (gen (cj X r)) := BrauerDescentCMFields.irr_mono (Gal_anti lK) irrK
    obtain ⟨π1, a1'⟩ := hDesc p n L1 _ ι _ μ π' n1 fL1 ro1.tr ro1.gal rs sw1.rep sw1.pol irrK sw1.unrAe ao
    have twr1 : FieldTower₃ Q.k L1 := Relation.ReflTransGen.tail tw ⟨2, st⟩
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

end DworkFamily.FontaineMazurAllRanks

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.FiniteInertiaStability
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X DworkFamily.GaloisDataAscent

theorem finiteInertia_mono {l n : ℕ} [Fact l.Prime] {K K' : Fld} {r : Rep n (Ol l)} (h : Gal K' ≤ Gal K)
    (hf : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll K r) : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll K' r := fun P hP hl => by
  obtain ⟨N, fN, hN⟩ := hf P hP hl
  exact ⟨N, fN, fun g hg => hN g ⟨⟨hg.1.1, h hg.1.2⟩, hg.2⟩⟩

theorem finiteInertia_conj {l n : ℕ} [Fact l.Prime] {K : Fld} (X : GL (Fin n) (Ol l)) {r : Rep n (Ol l)}
    (hf : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll K r) : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll K (cj X r) := fun P hP hl => by
  obtain ⟨N, fN, hN⟩ := hf P hP hl
  exact ⟨N, fN, fun g hg => by simp [cj, hN g hg]⟩

end DworkFamily.FontaineMazurCoprimeCase.FiniteInertiaStability

namespace DworkFamily.FontaineMazurCoprimeCase
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.F.QuadraticStepLemmas DworkFamily.FontaineMazurAllRanks.DworkSwitchAutomorphyTransfer

theorem fontaineMazurOddNonDvd_reduction : FontaineMazurOddNonDvdAssembly := by
  intro hyp160 hGRS hRES hSW hDesc hDescT hDescF hQuadraticStepRamification hTW hS0
  have hFAM := DworkFamily.FontaineMazurAllRanks.DworkFamilyOddPrimes.famOdd hyp160
  intro n n3 od
  have n1 : 1 < n := by omega
  obtain ⟨Cb, hCb⟩ := hGRS n n3 od
  have hCp := hSW n n3
  intro p _ F _ _ ι r μ h2n hp1 rep pol unr fin reg pcr big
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
      h2n hp1 eC hpl (FmPL p _ N u hpar hp p2) (FmPL l _ N u hpar hl l2)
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
      FiniteInertiaStability.finiteInertia_conj X (FiniteInertiaStability.finiteInertia_mono (Gal_anti (Q.le.trans (BrauerDescentCMFields.le_of_tower₁₃ twr0))) fin)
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

end DworkFamily.FontaineMazurCoprimeCase

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.CyclotomicDegreeBound
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.F.QuadraticStepLemmas DworkFamily.FontaineMazurAllRanks DworkFamily.FontaineMazurAllRanks.DworkSwitchAutomorphyTransfer

theorem fontaineMazur_odd_sqDegree_of_familyUnipotentOdd : (DworkPicardLefschetz.FamilyUnipotentOdd → DworkBigImageGoursat → DworkCurveStepOdd → PrimeSwitchIrreducibleSqDegree → AutomorphyDescentAllRanks → AutomorphicTowerDescent → AutomorphicCMFieldDescent → QuadraticStepKeepsDisjoint → BigImageTwistStable → DworkParameterChoiceSqDegree → FontaineMazurOddRankSqDegree) := by
  intro hyp160 hGRS hRES hSW hDesc hDescT hDescF hQuadraticStepRamification hTW hS0
  have hFAM := DworkFamily.FontaineMazurAllRanks.DworkFamilyOddPrimes.famOdd hyp160
  intro n n3 od
  have n1 : 1 < n := by omega
  obtain ⟨Cb, hCb⟩ := hGRS n n3
  obtain ⟨Cp, hCp⟩ := hSW n n3
  refine ⟨max (max (max Cb n) 2) Cp, ?_⟩
  intro p _ F _ _ ι r μ hC' deg4 rep pol unr reg pcr big
  have sym : Even n → SymPol F r := fun e => absurd e (Nat.not_even_iff_odd.2 od)
  have hC : max (max Cb n) 2 < p := lt_of_le_of_lt (le_max_left _ _) hC'
  have cpp : Cp < p := lt_of_le_of_lt (le_max_right _ _) hC'
  have cbp : Cb < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hC
  have npl : n < p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hC
  have p2 : 2 < p := lt_of_le_of_lt (le_max_right _ _) hC
  let J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j := fun l _ j => (hFAM l j).choose
  let Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j) :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).choose
  have FmPL : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ) (hp : IsDworkParameterAnyRank N n u) (hl : ¬ l ∣ N),
      l ≠ 2 → DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l (Fm l j N u hp hl).rhob :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).choose_spec
  obtain ⟨φ₀⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨B₀, hQ⟩ := hS0 n p F ι r μ J Fm Cb (fun N => (hCp N).choose) φ₀ n3 p2.ne' npl cbp rep pol sym unr reg
    pcr big deg4
  have key : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsAutomorphicOfWeightAllRanks p n Q.k ι r μ π := by
    intro Q hs
    obtain ⟨L, _, N, f, a, u, l, e, _, ιl, hpar, hp, hl, c, X, ψp, ψl, D₀, Y, tw, -, hCl, hpl, ch, eC, rh, sw, degc,
      bigc, irrc, -⟩ := hQ Q hs
    have fL : Fd L := rh.fd
    have l2 : l ≠ 2 := DworkFamily.FontaineMazurAllRanks.DworkFamilyOddPrimes.ne_two hpar.three rh.l1
    have auxiliary_condition := hCb N u p f a l _ _ _ _ (Fm p (jOf ι φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) ch rh.lN rh.l1
      cbp eC hpl (FmPL p _ N u hpar hp p2.ne') (FmPL l _ N u hpar hl l2)
    obtain ⟨Lp, τ, η, η', ro, dj⟩ := hRES N n u p f a l _ _ _ _ _ _ L c _ Y od ch rh auxiliary_condition (FmPL p _ N u hpar hp p2.ne')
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
    have dk : n * n < (Gal (cyc p)).relIndex (Gal ((Lp ⊔ kp L1) ⊔ L1 : Fld)) := by
      rw [sup1]
      exact degc _ (le.trans le_sup_right) dj1
    have repW : IsRep (Gal L1) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) :=
      isRep_tw_inv ((Fm l (jOf ιl φ₀) N u hpar hl).rep L1 c 0 inferInstance sw1.k0 (inf_le_left (a := L1) sw1.const_mem_plusField) (zero_mem _)
        sw1.c0 fun h => sw1.c0 (by rw [← h, zero_pow hpar.odd.pos.ne'])) sw1.ψrl
    have bo : BigOut p l ((Lp ⊔ kp L1) ⊔ L1) (cj X r)
        (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) η η' :=
      ⟨hTW p n _ _ η (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) sw1.rep)) ro1.cdP.hom ro1.cdP.sm bk.1,
        hTW l n _ _ η' (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) repW)) ro1.cdL.hom ro1.cdL.sm bk.2⟩
    obtain ⟨_, π', ao⟩ := (hCp N).choose_spec u p l _ _ ι ιl _ _ _ _ L1 c (cj X r) ψp ψl _ τ η η' D₀ e μ
      cpp sw1 ro1 bo dk ik
    have irrK : Irr (Gal ((Lp ⊔ kp L1) ⊔ L1)) (gen (cj X r)) := irreducible_of_residually_irreducible p n _ _ ao.att.1 bk.1
    have irrL : Irr (Gal L1) (gen (cj X r)) := BrauerDescentCMFields.irr_mono (Gal_anti lK) irrK
    obtain ⟨π1, a1'⟩ := hDesc p n L1 _ ι _ μ π' n1 fL1 ro1.tr ro1.gal rs sw1.rep sw1.pol irrK sw1.unrAe ao
    have twr1 : FieldTower₃ Q.k L1 := Relation.ReflTransGen.tail tw ⟨2, st⟩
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

theorem fontaineMazur_all_sqDegree_of_familyUnipotentOdd : (DworkPicardLefschetz.FamilyUnipotentOdd → DworkBigImageGoursat → DworkCurveStep → PrimeSwitchIrreducibleSqDegree → AutomorphyDescentAllRanks → AutomorphicTowerDescent → AutomorphicCMFieldDescent → QuadraticStepKeepsDisjoint → BigImageTwistStable → DworkParameterChoiceSqDegree → FontaineMazurAllRankSqDegree) := by
  intro hyp160 hGRS hRES hSW hDesc hDescT hDescF hQuadraticStepRamification hTW hS0
  have hFAM := DworkFamily.FontaineMazurAllRanks.DworkFamilyOddPrimes.famOdd hyp160
  intro n n3
  have n1 : 1 < n := by omega
  obtain ⟨Cb, hCb⟩ := hGRS n n3
  obtain ⟨Cp, hCp⟩ := hSW n n3
  refine ⟨max (max (max Cb n) 2) Cp, ?_⟩
  intro p _ F _ _ ι r μ hC' deg4 rep pol sym unr reg pcr big
  have hC : max (max Cb n) 2 < p := lt_of_le_of_lt (le_max_left _ _) hC'
  have cpp : Cp < p := lt_of_le_of_lt (le_max_right _ _) hC'
  have cbp : Cb < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hC
  have npl : n < p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hC
  have p2 : 2 < p := lt_of_le_of_lt (le_max_right _ _) hC
  let J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j := fun l _ j => (hFAM l j).choose
  let Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j) :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).choose
  have FmPL : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ) (hp : IsDworkParameterAnyRank N n u) (hl : ¬ l ∣ N),
      l ≠ 2 → DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l (Fm l j N u hp hl).rhob :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).choose_spec
  obtain ⟨φ₀⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨B₀, hQ⟩ := hS0 n p F ι r μ J Fm Cb (fun N => (hCp N).choose) φ₀ n3 p2.ne' npl cbp rep pol sym unr reg
    pcr big deg4
  have key : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsAutomorphicOfWeightAllRanks p n Q.k ι r μ π := by
    intro Q hs
    obtain ⟨L, _, N, f, a, u, l, e, _, ιl, hpar, hp, hl, c, X, ψp, ψl, D₀, Y, tw, -, hCl, hpl, ch, eC, rh, sw, degc,
      bigc, irrc, -⟩ := hQ Q hs
    have fL : Fd L := rh.fd
    have l2 : l ≠ 2 := DworkFamily.FontaineMazurAllRanks.DworkFamilyOddPrimes.ne_two hpar.three rh.l1
    have auxiliary_condition := hCb N u p f a l _ _ _ _ (Fm p (jOf ι φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) ch rh.lN rh.l1
      cbp eC hpl (FmPL p _ N u hpar hp p2.ne') (FmPL l _ N u hpar hl l2)
    obtain ⟨Lp, τ, η, η', ro, dj⟩ := hRES N n u p f a l _ _ _ _ _ _ L c _ Y ch rh auxiliary_condition (FmPL p _ N u hpar hp p2.ne')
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
    have dk : n * n < (Gal (cyc p)).relIndex (Gal ((Lp ⊔ kp L1) ⊔ L1 : Fld)) := by
      rw [sup1]
      exact degc _ (le.trans le_sup_right) dj1
    have repW : IsRep (Gal L1) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) :=
      isRep_tw_inv ((Fm l (jOf ιl φ₀) N u hpar hl).rep L1 c 0 inferInstance sw1.k0 (inf_le_left (a := L1) sw1.const_mem_plusField) (zero_mem _)
        sw1.c0 fun h => sw1.c0 (by rw [← h, zero_pow hpar.odd.pos.ne'])) sw1.ψrl
    have bo : BigOut p l ((Lp ⊔ kp L1) ⊔ L1) (cj X r)
        (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) η η' :=
      ⟨hTW p n _ _ η (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) sw1.rep)) ro1.cdP.hom ro1.cdP.sm bk.1,
        hTW l n _ _ η' (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) repW)) ro1.cdL.hom ro1.cdL.sm bk.2⟩
    obtain ⟨_, π', ao⟩ := (hCp N).choose_spec u p l _ _ ι ιl _ _ _ _ L1 c (cj X r) ψp ψl _ τ η η' D₀ e μ
      cpp sw1 ro1 bo dk ik
    have irrK : Irr (Gal ((Lp ⊔ kp L1) ⊔ L1)) (gen (cj X r)) := irreducible_of_residually_irreducible p n _ _ ao.att.1 bk.1
    have irrL : Irr (Gal L1) (gen (cj X r)) := BrauerDescentCMFields.irr_mono (Gal_anti lK) irrK
    obtain ⟨π1, a1'⟩ := hDesc p n L1 _ ι _ μ π' n1 fL1 ro1.tr ro1.gal rs sw1.rep sw1.pol irrK sw1.unrAe ao
    have twr1 : FieldTower₃ Q.k L1 := Relation.ReflTransGen.tail tw ⟨2, st⟩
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

end DworkFamily.CyclotomicDegreeBound

end
end
