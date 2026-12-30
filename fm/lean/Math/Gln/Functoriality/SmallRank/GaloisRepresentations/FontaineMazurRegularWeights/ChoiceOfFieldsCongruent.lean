import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.ChoiceOfFieldsNoncongruent
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ChoiceOfFieldsCongruent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.GeneralResidualField
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.X.InitialReductionCaseTwoLemmas
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields DworkFamily.Q DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.X.RegularWeightBaseExtension DworkFamily.X.RegularWeightInitialReduction
set_option backward.isDefEq.respectTransparency false

variable {N e e3 n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {L₀ L : Fld} {c : Qb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)}

theorem res_ofQ (hOm : DworkFamily.Q.ConjActsByNegSquarefree) (hPolM : Z.MatrixPolarisationOfTraces) {Cc f a : ℕ} [NumberField L] {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p}
    (sq : Squarefree N) (sw : PrimeSwitchDataRegular N n u p l jp jl ιp ιl Jp Jl Fp Fl Cc L c R ψp ψl D₀ e μ) (le : L₀ ≤ L)
    (pf : p ^ f ≡ 1 [MOD N]) (a0 : 0 < a) (af : a ∣ f) (rank_dvd_div : n ∣ f / a) (p2 : p ≠ 2) (np : n < p) (ne1 : n + 1 ≤ N)
    (fix : ∀ g ∈ Gal L, C.Fix (p ^ a) (red R g).val)
    (irr : Irr (Gal L) (red R))
    (atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Dec P ⊓ Gal L₀,
      red (TensorProductLifting.tw R ψp) g = 1 ∧ red (Fp.R c 0) g = 1)
    {Y : Fld} (fY : FiniteDimensional ℚ Y) (gY : GalOver ⊥ Y) (lY : L ≤ Y) :
    ResHc N n u p f a l Fp Fl L c (red (TensorProductLifting.tw R ψp)) Y := by
  have fL := sw.fd
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have ψhom := hf.c1_hom sw.ψrp
  have hom : IsHom (Gal L) (red (TensorProductLifting.tw R ψp)) := hom_tw sw.rep.1 ψhom
  have irrρ : Irr (Gal L) (red (TensorProductLifting.tw R ψp)) := irr_tw _ irr
  have n1 : 1 ≤ n := sw.par.np.pos
  have rho : ResidualRepHypothesesFq N n p (p ^ a) L (red (TensorProductLifting.tw R ψp)) := ⟨hom, smooth_red_twist fd sw.rep sw.ψrp,
    ⟨red R, fun g => M.TwistedCountIntegrality.rU p (ψp g), QuadraticStepLemmas.hom_red sw.rep, fix, fun g hg => by
      rw [red_tw_val]
      rfl⟩, irrρ,
    hPolM p n N L _ fL hom irrρ (pol_tr ne1 n1 ψhom sw.pol sw.psiConjugateDual)⟩
  exact { par := sw.par, pl := sw.pl, pN := sw.pN, lN := sw.lN, pf := pf, l1 := sw.l1N, p2 := p2
          np := np, a0 := a0, af := af, rank_dvd_div := rank_dvd_div, fd := fL, k0 := sw.k0, om := hOm L N n u fL sw.par sq sw.k0
          const_mem_plusField := sw.const_mem_plusField, c0 := sw.c0, rho := rho
          atl := fun P hP lP => ⟨sw.cl P hP lP, fun x hx => sw.lsplit P hP lP hx.1, fun g hg => by
            have m : g ∈ Dec P ⊓ Gal L₀ := ⟨hg.1, Gal_anti le hg.2⟩
            exact ⟨⟨1, by rw [(atl P hP lP g m).1]; simp⟩, ⟨1, by rw [(atl P hP lP g m).2]; simp⟩⟩⟩
          fY := fY, gY := gY, lY := lY }

theorem after_L0Q (h0 : Z.ExistsSplitPrime) (hPsi : DworkFamily.Q.PsiExS) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hOm : DworkFamily.Q.ConjActsByNegSquarefree) (hPolM : Z.MatrixPolarisationOfTraces) (hQU : T.GrothendieckQuasiUnipotence)
    (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : DworkFamily.Q.BigImageInducedPrimeDivisor) {f a : ℕ} {F X₁ : Fld}
    {φ₀ : Qb →+* ℂ} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} (hpar : Par N n u) (nn : NN N e e3) (par' : Par e n u) (nd : n ∣ N - 1)
    (hp : ¬ p ∣ N) (hJ : PrimeOrderBound n < e) (ne1 : n + 1 ≤ N)
    (pn : p ≠ n) (fL : Fd L₀) (k0 : K0 N n u ≤ L₀)
    (hRU : ∀ L, L₀ ≤ L → Fd L → RegularDeRhamOverExtension p L R μ)
    (FL₀ : F ≤ L₀) (dF : LinearlyDisjointFromGalois F L₀ X₁) (fX₁ : FiniteDimensional ℚ X₁)
    (hom : IsHom (Gal F) (red R)) (ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red R g = 1) (cX : cyc p ≤ X₁)
    (fix : ∀ g ∈ Gal F, C.Fix (p ^ a) (red R g).val)
    (bigF : Big F (red R))
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u)
    (pf : p ^ f ≡ 1 [MOD N]) (a0 : 0 < a) (af : a ∣ f) (rank_dvd_div : n ∣ f / a) (p2 : p ≠ 2) (np : n < p)
    {Cc : ℕ} (C' : ℕ) (pC : p ≤ C') (CC : Cc ≤ C') (nC : 2 * n + 1 ≤ C')
    (rel : n * n < (Gal (cyc p)).relIndex (Gal F)) :
    ∃ (L : Fld) (_ : NumberField L) (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ N) (c : Qb)
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld), FieldTower₃ L₀ L ∧ C' < l ∧
      ResHc N n u p f a l (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) L c
        (red (TensorProductLifting.tw R ψp)) Y ∧
      PrimeSwitchDataRegular N n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) Cc L c R ψp ψl D₀ e μ ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → n * n < (Gal (cyc p)).relIndex (Gal K')) ∧
      ∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red R) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹)) := by
  have cm := fL.1
  have fd₀ : FiniteDimensional ℚ L₀ := cm.fd
  have repL₀ := (hRU L₀ le_rfl fL).rep
  obtain ⟨l, fl, ιl, hl, c, c₁, ψp, ψl, D₀, Bc, lC, pre, atl⟩ := DworkFamily.Q.InitialDataTwoPrimeModulus.pre_ex (J := J) (Fm := Fm) (ιp := ιp) (φ₀ := φ₀)
    h0 hPsi hCh hpar nn par' nd hp hJ pn fL k0 repL₀ ht h1 C' pC
  have fS : FiniteDimensional ℚ (X₁ ⊔ L₀ ⊔ (⊥ : Fld) : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fX₁ fd₀) inferInstance
  obtain ⟨X', fX', leX', nX'⟩ := exists_normal (X₁ ⊔ L₀ ⊔ (⊥ : Fld) : Fld)
  have gX' : GalOver (kp L₀) X' := ⟨cm.le.trans ((le_sup_right.trans le_sup_left).trans leX'),
    fun g _ h hh => nX' g h hh⟩
  obtain ⟨L, nL, tw, dL, sw⟩ := DworkFamily.X.InitialReductionCaseOneLemmas.exists_tower_primeSwitchData_caseOne hQU hFl pre hRU fX' gX' (lt_of_le_of_lt CC lC)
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
    (zero_mem _) sw.c0 (by rw [zero_pow nn.pos.ne']; exact sw.c0.symm)
  have rW : IsRep (Gal L) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF sw.ψrl
  obtain ⟨P₀, hP₀, -⟩ := id sw.two0
  have bigW := hBW N n u l e _ ιl _ (Fm l (jOf ιl φ₀) N u hpar hl) L c (fun g => (ψl g)⁻¹) D₀ sw.par sw.ep sw.eN sw.l1N (by omega) fLL
    sw.k0 sw.const_mem_plusField sw.c0 sw.dv0 ⟨P₀, hP₀⟩ sw.tyW (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => WeilDeligneTheory.A.isWeilCharacter_inv (TensorProductLifting.isRep_diagonalCharacters_iff.1 sw.ψrl 0)) sw.lsplit
  obtain ⟨XR, fR, gR, lR, hXR⟩ := hBigImageDisjointExtension p n L R fLL sw.rep bigL
  obtain ⟨XW, fW, gW, lW, hXW⟩ := hBigImageDisjointExtension l n L _ fLL rW bigW
  have fc' : FiniteDimensional ℚ (cyc p) := AutomorphyLiftingStatement.fd_cyc (Fact.out : p.Prime).pos
  refine ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, XR ⊔ XW ⊔ cyc p, tw, lC, ?_, sw, fun K' a b => ?_, fun K' a b =>
    ⟨hXR _ K' (le_sup_left.trans le_sup_left) a b, hXW _ K' (le_sup_right.trans le_sup_left) a b⟩⟩
  · exact res_ofQ hOm hPolM nn.sq sw le pf a0 af rank_dvd_div p2 np ne1 fixL irrL atl (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fR fW) fc')
      (sup_gal (sup_gal gR gW) (gal_cyc p)) ((lR.trans le_sup_left).trans le_sup_left)
  · rw [← rel_up FL dFL cX le_sup_right a b]
    exact rel

end DworkFamily.X.InitialReductionCaseTwoLemmas
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.X
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.InitialDataFieldChoice DworkFamily.Q DworkFamily.Q.InitialDataTwoPrimeModulus

theorem initialReductionRegularCaseTwo_of_inputs (h0 : Z.ExistsSplitPrime) (hOm : DworkFamily.Q.ConjActsByNegSquarefree) (hCyc : DworkFamily.Q.CyclotomicTowerSquarefree) (hPsi : DworkFamily.Q.PsiExS) (hPolM : Z.MatrixPolarisationOfTraces)
    (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : DworkFamily.Q.BigImageInducedPrimeDivisor) (_hIn : DworkFamily.Q.NormMemPowersSquarefree)
    (hche : DworkFamily.Q.ModulusChoiceCongruent) : InitialReductionRegularCaseTwo := by
  intro n p _ F _ _ ιp r μ a J Fm C Cl φ₀ np n2 p2 pnn npl Cp a0 pa trF rep pol ae reg cr bigF hrel
  have pp : p.Prime := Fact.out
  have n0 := np.pos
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
  obtain ⟨e, e3, u, ep, e3p, eB, e3B, ee3, ne', ne3', par, hu, nd, nneg, nmeet, nmeetN, adv⟩ :=
    hche n p a (n₀ + PrimeOrderBound n + n + p + 3) np n2 pp pnn p2 a0 pa
  have nn : NN (e * e3) e e3 := ⟨ep, e3p, ee3, rfl⟩
  have par' : Par e n u := par_of ep (by omega) np n2 hu
  have ndv : n ∣ e * e3 - 1 := dvd_N nn (dvd_sub_one ep hu np.one_lt)
    (dvd_sub_one e3p (ord_of_dvd par e3p nn.dvd3) np.one_lt)
  have leN : e ≤ e * e3 := Nat.le_of_dvd nn.pos nn.dvd
  have hp : ¬ p ∣ e * e3 := fun d => (pp.dvd_mul.1 d).elim
    (fun d => ne' ((Nat.prime_dvd_prime_iff_eq pp ep).1 d).symm)
    (fun d => ne3' ((Nat.prime_dvd_prime_iff_eq pp e3p).1 d).symm)
  have cop : Nat.Coprime p (e * e3) := (Nat.Prime.coprime_iff_not_dvd pp).2 hp
  have f0 : 0 < orderOf (p : ZMod (e * e3)) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient cop)
    rw [Nat.cast_pow, Nat.cast_one] at h
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one h) (Nat.totient_pos.2 nn.pos)
  have pf : p ^ orderOf (p : ZMod (e * e3)) ≡ 1 [MOD e * e3] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
    rw [Nat.cast_pow, pow_orderOf_eq_one, Nat.cast_one])
  have af : a ∣ orderOf (p : ZMod (e * e3)) := (Dvd.intro_left n rfl).trans adv
  have rank_dvd_div : n ∣ orderOf (p : ZMod (e * e3)) / a := Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])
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
  set T : Finset ℕ := insert p (insert e (insert e3 Bae)) with hT
  have pT : p ∈ T := Finset.mem_insert_self _ _
  have eT : e ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have e3T : e3 ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨B₁, hB₁⟩ := exists_finset_places_over_primes (F := F) T
  obtain ⟨S, hS⟩ := ChoiceOfFields.frob_cosets hCh FX fX₁
  refine ⟨B₁ ∪ S, fun Q hQ => ?_⟩
  have he : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (e : Zb) ∈ P → (pt F P hP).v ∈ B₁ ∪ S := fun P hP eP =>
    Finset.mem_union_left _ (hB₁ P hP fun o => o e eT ep eP)
  have he3 : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (e3 : Zb) ∈ P → (pt F P hP).v ∈ B₁ ∪ S := fun P hP eP =>
    Finset.mem_union_left _ (hB₁ P hP fun o => o e3 e3T e3p eP)
  have hfro : ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ B₁ ∪ S ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X₁ := fun g hg => by
    obtain ⟨P, hP, φ, a, b, c⟩ := hS g hg
    exact ⟨P, hP, φ, Finset.mem_union_right _ a, b, c⟩
  obtain ⟨tw0, fL₀, dF, t, ht, h1⟩ := DworkFamily.Q.InitialDataTwoPrimeModulus.l0_ex hFl hCyc Q hQ FX gX₁ par nn (hn₀ e ep (by omega))
    (hn₀ e3 e3p (by omega)) he he3 hfro
  have h1e : ∀ z : Qb, z ^ e = 1 → t z = z ^ u := fun z hz => h1 z (by rw [pow_mul, hz, one_pow])
  have FL₀ : F ≤ Q.k ⊔ K0 (e * e3) n u := Q.le.trans le_sup_left
  obtain ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, Y, tw, lC, res, sw, rels, bigs⟩ := InitialReductionCaseTwoLemmas.after_L0Q (ιp := ιp) (φ₀ := φ₀) (J := J)
    (Fm := Fm) (f := orderOf (p : ZMod (e * e3))) (Cc := Cl (e * e3)) h0 hPsi hCh hOm hPolM hQU hFl hBigImageDisjointExtension hBW par nn par'
    ndv hp (by omega) (by omega) pnn fL₀ le_sup_right
    (fun L le fL => RegularWeightBaseExtension.regularDeRhamOverExtension_conj (FL₀.trans le) fL X rep pol ae reg cr) FL₀ dF fX₁ homR ker cX fix bigR ht h1e pf a0 af rank_dvd_div p2 npl
    (C + Cl (e * e3) + p ^ (orderOf (p : ZMod (e * e3)) * n ^ 2) + 2 * n + 1 + p) (by omega) (by omega) (by omega) (by omega)
  refine ⟨L, nL, e, e3, orderOf (p : ZMod (e * e3)), u, l, fl, ιl, par, hp, hl, c, X, ψp, ψl, D₀, Y, tw0.trans tw, by omega,
    by omega, by omega, f0, rfl, ep, e3p, by omega, hu, nd, nneg, nmeet, nmeetN, sw.fd.1, res, sw, rels, bigs, fun P hP => ?_⟩
  by_cases o : Off T P
  · exact Or.inr ⟨o p pT pp, BrauerDescentCMFields.unram_mono Q.le (hBae P hP fun t ht => o t
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))))⟩
  · exact Or.inl (sq_spl hFl Q hQ hP (Finset.mem_union_left _ (hB₁ P hP o)))

end DworkFamily.X

end
end
