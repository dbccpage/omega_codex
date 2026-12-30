import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.QuadraticStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Hypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.ImageOfTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Defs
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.DworkSwitchAutomorphyTransfer
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.F.QuadraticStepLemmas

theorem primeSwitchInput_base_change {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl} {Fp : Fam N n u p jp Jp}
    {Fl : Fam N n u l jl Jl} {C : ℕ} {L L1 : Fld} [NumberField L] [NumberField L1] {c : Qb}
    {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)} {e : ℕ} {μ : HodgeTateWeightFamily p}
    (h : PrimeSwitchInput N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e μ) (st : Step 2 L L1)
    (sD : ∀ P ∈ D₀, loc L P ≤ Gal L1)
    (sP : ∀ P : Ideal Zb, P.IsMaximal → ((p : Zb) ∈ P ∨ (l : Zb) ∈ P) → loc L P ≤ Gal L1) :
    PrimeSwitchInput N n u p l jp jl ιp ιl Jp Jl Fp Fl C L1 c r ψp ψl D₀ e μ := by
  have fL : Fd L := h.fd
  have fL1 : Fd L1 := st.2.1
  have le : L ≤ L1 := st.2.2.2.1
  have lk : kp L ≤ kp L1 := BrauerDescentCMFields.maximalRealSubfield_mono₂ le
  have fd1 : FiniteDimensional ℚ L1 := inferInstance
  have eP : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc L1 P = loc L P :=
    fun P hm hp => loc_eq le (sP P hm (Or.inl hp))
  have eL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L1 P = loc L P :=
    fun P hm hl => loc_eq le (sP P hm (Or.inr hl))
  exact
    { par := h.par
      comp := h.comp
      fd := fL1
      k0 := h.k0.trans le
      c0 := h.c0
      const_mem_plusField := lk h.const_mem_plusField
      rep := BrauerDescentCMFields.isRep_mono (Gal_anti le) h.rep
      pol := BrauerDescentCMFields.pol_mono fL fL1 le h.pol
      pcr := fun P hm hp => ⟨pcr_of_local_le_gal fd1 (sP P hm (Or.inl hp)) (h.pcr P hm hp).1,
        deRham_of_loc_eq fd1 (eP P hm hp) (h.pcr P hm hp).2⟩
      reg := h.reg
      unrAe := unrAe_up le h.unrAe
      ψrp := BrauerDescentCMFields.isRep_mono (Gal_anti le) h.ψrp
      ψrl := BrauerDescentCMFields.isRep_mono (Gal_anti le) h.ψrl
      ψcd := fun s hs sn g hg => h.ψcd s (Gal_anti lk hs) (fun m => sn (BrauerDescentCMFields.cm_key fL fL1 le ⟨hs, m⟩)) g
        (Gal_anti le hg)
      psiConjugateDual := fun s hs sn g hg => h.psiConjugateDual s (Gal_anti lk hs) (fun m => sn (BrauerDescentCMFields.cm_key fL fL1 le ⟨hs, m⟩)) g
        (Gal_anti le hg)
      ψcmp := by
        obtain ⟨B, hB⟩ := h.ψcmp
        refine ⟨B, fun P hm o hp hl => ?_⟩
        obtain ⟨a, b, e⟩ := hB P hm o hp hl
        refine ⟨BrauerDescentCMFields.unram_mono le a, BrauerDescentCMFields.unram_mono le b, fun φ hφ => ?_⟩
        have := hm
        obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ le P
        obtain ⟨φ₀, h₀⟩ := exists_frob L P
        rw [chr_frob le hm hφ h₀ hf h.ψrp a, chr_frob le hm hφ h₀ hf h.ψrl b]
        have := e φ₀ h₀
        push_cast
        rw [map_pow, map_pow, this]
      ψl1 := fun P hm hl => cris_up fd1 (eL P hm hl) (h.ψl1 P hm hl)
      wtW := fun P hm hl => deRham_of_loc_eq fd1 (eL P hm hl) (h.wtW P hm hl)
      lC := h.lC
      pl := h.pl
      pn := h.pn
      lN := h.lN
      l1N := h.l1N
      pN := h.pN
      lsplit := fun P hm hl g hg => sP P hm (Or.inr hl) ⟨hg, h.lsplit P hm hl hg⟩
      cl := h.cl
      ep := h.ep
      eN := h.eN
      dv0 := divisionPlaces_of_extension fL fL1 le h.dv0
      two0 := h.two0
      tyW := fun P hP => galoisType_mono_of_split le (sD P hP) (h.tyW P hP)
      unrW := fun P hm hD hl => BrauerDescentCMFields.unram_mono le (h.unrW P hm hD hl) }

lemma automorphic_of_automorphic_conj {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l}
    (X : GL (Fin n) (Ol l)) {π : Cusp K (Fin n)} (h : IsAutomorphicOfWeightAllRanks l n K ι (cj X r) μ π) : IsAutomorphicOfWeightAllRanks l n K ι r μ π := by
  obtain ⟨conjSelfDual₂, ra, w0, hr, B, hB⟩ := h
  refine ⟨conjSelfDual₂, ra, w0, ?_, B, fun P hP o => ⟨(hB P hP o).1, frobCharpoly_of_repConj X (hB P hP o).2⟩⟩
  have := isRep_repConj X⁻¹ hr
  rwa [GaloisDataAscent.repConj_inv_repConj] at this

end DworkFamily.FontaineMazurAllRanks.DworkSwitchAutomorphyTransfer

namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.F.QuadraticStepLemmas DworkFamily.FontaineMazurAllRanks.DworkSwitchAutomorphyTransfer

theorem fontaineMazurAllReduction_holds : FontaineMazurAllReduction := by
  intro hFAM hGRS hRES hSW hDesc hDescT hDescF hQuadraticStepRamification hTW hS0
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
      DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l (Fm l j N u hp hl).rhob :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).choose_spec
  obtain ⟨φ₀⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨B₀, hQ⟩ := hS0 n p F ι r μ J Fm Cb (fun N => (hCp N).choose) φ₀ n3 p2.ne' npl cbp rep pol sym unr reg
    pcr big deg4
  have key : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsAutomorphicOfWeightAllRanks p n Q.k ι r μ π := by
    intro Q hs
    obtain ⟨L, _, N, f, a, u, l, e, _, ιl, hpar, hp, hl, c, X, ψp, ψl, D₀, Y, tw, -, hCl, hpl, ch, eC, rh, sw, degc,
      bigc, irrc, -⟩ := hQ Q hs
    have fL : Fd L := rh.fd
    have auxiliary_condition := hCb N u p f a l _ _ _ _ (Fm p (jOf ι φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) ch rh.lN rh.l1
      cbp eC hpl (FmPL p _ N u hpar hp) (FmPL l _ N u hpar hl)
    obtain ⟨Lp, τ, η, η', ro, dj⟩ := hRES N n u p f a l _ _ _ _ _ _ L c _ Y ch rh auxiliary_condition (FmPL p _ N u hpar hp)
      (FmPL l _ N u hpar hl)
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
namespace DworkFamily

def FontaineMazurOddRankAtLeastThree : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), C < p →
  4 * (n * n) < (Gal (cyc p)).relIndex (Gal F) → IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) → IsRegularHodgeTate n μ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfMu ι μ π ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r

end DworkFamily

namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X

def DworkCurveStepOdd : Prop := ∀ (N n u p f a l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
  (ρb : Rep n (kl p)) (Y : Fld),
  Odd n → DworkParameterChoices N n u p f a → DworkCurveStepHyp N n u p f l Fp Fl L c ρb Y → BigMonodromyGoursatFq Fp Fl (p ^ f) →
  DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n p Fp.rhob → DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l Fl.rhob →
  ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
    ResOut N L ∅ p l c Fp.R Fl.R ρb Lp τ η η' ∧ LinearlyDisjointFromGalois L (Lp ⊔ L) Y


def FontaineMazurOddReduction : Prop := DworkPicardLefschetz.DworkFamilyPicardLefschetzUnipotent → DworkBigImageGoursat → DworkCurveStepOdd → PrimeSwitchIrreducible → AutomorphyDescentAllRanks → AutomorphicTowerDescent → AutomorphicCMFieldDescent → QuadraticStepKeepsDisjoint → BigImageTwistStable → DworkParameterChoice → FontaineMazurOddRankAtLeastThree

end DworkFamily.FontaineMazurAllRanks

namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.F.QuadraticStepLemmas DworkFamily.FontaineMazurAllRanks.DworkSwitchAutomorphyTransfer

theorem fontaineMazur_odd_rank_of : FontaineMazurOddReduction := by
  intro hFAM hGRS hRES hSW hDesc hDescT hDescF hQuadraticStepRamification hTW hS0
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
      DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l (Fm l j N u hp hl).rhob :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).choose_spec
  obtain ⟨φ₀⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨B₀, hQ⟩ := hS0 n p F ι r μ J Fm Cb (fun N => (hCp N).choose) φ₀ n3 p2.ne' npl cbp rep pol sym unr reg
    pcr big deg4
  have key : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsAutomorphicOfWeightAllRanks p n Q.k ι r μ π := by
    intro Q hs
    obtain ⟨L, _, N, f, a, u, l, e, _, ιl, hpar, hp, hl, c, X, ψp, ψl, D₀, Y, tw, -, hCl, hpl, ch, eC, rh, sw, degc,
      bigc, irrc, -⟩ := hQ Q hs
    have fL : Fd L := rh.fd
    have auxiliary_condition := hCb N u p f a l _ _ _ _ (Fm p (jOf ι φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) ch rh.lN rh.l1
      cbp eC hpl (FmPL p _ N u hpar hp) (FmPL l _ N u hpar hl)
    obtain ⟨Lp, τ, η, η', ro, dj⟩ := hRES N n u p f a l _ _ _ _ _ _ L c _ Y od ch rh auxiliary_condition (FmPL p _ N u hpar hp)
      (FmPL l _ N u hpar hl)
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
namespace DworkFamily.FontaineMazurCoprimeCase

def FontaineMazurOddSmallPrime : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), ¬ p ∣ 2 * n →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) → AutomorphyLifting.HasFiniteInertiaImageAwayFromEll F r → IsRegularHodgeTate n μ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfMu ι μ π ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r

def FontaineMazurOddNonDvd : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), ¬ p ∣ 2 * n → ¬ (p - 1) ∣ (n - 1) →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) → AutomorphyLifting.HasFiniteInertiaImageAwayFromEll F r → IsRegularHodgeTate n μ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfMu ι μ π ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r

theorem not_sub_one_dvd_sub_one_of_lt {n p : ℕ} (hn : 3 ≤ n) (hp : n < p) : ¬ (p - 1) ∣ (n - 1) := fun h =>
  absurd (Nat.le_of_dvd (by omega) h) (by omega)

theorem fontaineMazurOddNonDvd_of_smallPrime (h : FontaineMazurOddSmallPrime) : FontaineMazurOddNonDvd :=
  fun n h3 od p _ F _ _ ι r μ h2 _ rep pol ae fi reg pcr big => h n h3 od p F ι r μ h2 rep pol ae fi reg pcr big

end DworkFamily.FontaineMazurCoprimeCase
end
end
