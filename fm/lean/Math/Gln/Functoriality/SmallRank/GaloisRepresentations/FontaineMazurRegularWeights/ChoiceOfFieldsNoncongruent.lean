import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.ChoiceOfFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.CompatibleSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ChoiceOfFieldsNoncongruent
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.X.InitialReductionCaseOneLemmas
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.X.RegularWeightBaseExtension DworkFamily.X.RegularWeightInitialReduction
set_option backward.isDefEq.respectTransparency false

variable {N e e3 n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {L₀ : Fld} {c : Qb} {c₁ : Zb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)} {Bc : Finset ℕ}

theorem exists_tower_primeSwitchData_caseOne (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) (pre : DworkFamily.Q.InitialDataTwoPrimeModulus.Pre N e e3 n u p l jp jl ιp ιl Jp Jl Fp Fl L₀ c c₁ ψp ψl D₀ Bc)
    {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} (hRU : ∀ L, L₀ ≤ L → Fd L → RegularDeRhamOverExtension p L R μ) {X' : Fld} (fX : FiniteDimensional ℚ X')
    (gX : GalOver (kp L₀) X') {Cc : ℕ} (hC : Cc < l) :
    ∃ (L : Fld) (_ : NumberField L), FieldTower₃ L₀ L ∧ LinearlyDisjointFromGalois L₀ L X' ∧
      PrimeSwitchDataRegular N n u p l jp jl ιp ιl Jp Jl Fp Fl Cc L c R ψp ψl D₀ e μ := by
  have fL₀ := pre.fd
  have fd₀ : FiniteDimensional ℚ L₀ := fL₀.1.fd
  have nL₀ : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fd₀ }
  have nn := pre.nn
  have ep := nn.ep
  have e3p := nn.e3p
  have lp : l.Prime := Fact.out
  have pp : p.Prime := Fact.out
  have cL₀ : c ∈ L₀ := fL₀.1.le pre.const_mem_plusField
  have rF₀ : IsRep (Gal L₀) (Fl.R c 0) := Fl.rep L₀ c 0 fd₀ pre.k0 cL₀ (zero_mem _) pre.c0
    (by rw [zero_pow nn.pos.ne']; exact pre.c0.symm)
  have rW₀ : IsRep (Gal L₀) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF₀ pre.ψrl
  obtain ⟨B₁, hB₁⟩ := pre.ψcmp
  obtain ⟨BD, hBD⟩ := pre.dv0.fin
  set B : Finset ℕ := insert l (insert e (insert p (insert e3 (Bc ∪ B₁ ∪ BD)))) with hB
  have lB : l ∈ B := Finset.mem_insert_self _ _
  have eB : e ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have pB : p ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have e3B : e3 ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have cB : ∀ {x : ℕ}, x ∈ Bc ∪ B₁ ∪ BD → x ∈ B := fun h => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  obtain ⟨L, tw, fL, dL, kD, kl, kU⟩ := top_d (l := l) hQU hFl (D := D₀) (B := B) fL₀ fX gX rW₀ rW₀ lB
    (fun P hP => ⟨pre.dv0.max P hP, fun o => hBD P hP fun t ht => o t (cB (Finset.mem_union_right _ ht)),
      pre.dv0.ne P hP⟩) pre.dv0.inv (q := N) nn.pos
  have le : L₀ ≤ L := mh1.le_of_fieldTower₃ tw
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have nL : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fd }
  have lk : kp L₀ ≤ kp L := BrauerDescentCMFields.maximalRealSubfield_mono₂ le
  have k0L : K0 N n u ≤ L := pre.k0.trans le
  have cL : c ∈ L := le cL₀
  have decL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L := fun P hm hl g hg => by
    have : g ∈ loc L₀ P := ⟨hg, pre.lsplit P hm hl hg⟩
    rw [← (kl P hm hl).2] at this
    exact this.2
  have eL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P = loc L₀ P := fun P hm hl => (kl P hm hl).2
  have sD : ∀ P ∈ D₀, loc L₀ P ≤ Gal L := fun P hP g hg => by
    rw [← (kD P hP).2] at hg
    exact hg.2
  have ψI : ∀ P ∈ D₀, ∀ g ∈ Ine P ⊓ Gal L, (ψl g)⁻¹ = 1 := fun P hP g hg =>
    one_chr (pre.ψD P hP g ⟨hg.1, Gal_anti le hg.2⟩)
  obtain ⟨P₀, h0, -⟩ := id pre.two0
  have hP₀ := pre.dv0.max P₀ h0
  have := hP₀
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob L P₀
  have od : orderOf (GaloisComparison.qq L P₀ : ZMod e) = n := by
    rw [mh1.residueCard_eq_of_split₂ le hP₀ (sD P₀ h0)]
    exact pre.od P₀ h0
  obtain ⟨W', iW, dW⟩ := fermatFibre_conj_diagonal_cyclotomic Fl pre.par ep nn.dvd fd k0L cL pre.c0 (nn.e_of (pre.eD P₀ h0)) hφ od
  have unrW : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D₀ → (l : Zb) ∉ P →
      Unram L P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := fun P hP nD nl x hx => by
    by_cases o : Off B P
    · have oc : Off Bc P := fun t ht => o t (cB (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
      have o1 : Off B₁ P := fun t ht => o t (cB (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
      have nP : (p : Zb) ∉ P := o p pB pp
      have nE : (N : Zb) ∉ P := nn.not_mem hP (o e eB ep) (o e3 e3B e3p)
      have u1 : c₁ ∉ P := ClearedFamilyPolarisation.not_mem_of_unit (pre.cz ▸ pre.cu P hP oc)
      have e1 : (ψl x)⁻¹ = 1 := one_chr ((hB₁ P hP o1 nP nl).2.1 x ⟨hx.1, Gal_anti le hx.2⟩)
      rw [CharacterTwistImage.tw_one e1]
      exact unr_sc Fl (m := 1) (τ := 0) (τ₁ := 0) (c₁ := c₁) fd k0L cL (zero_mem _) one_pos (by simp [pre.cz]) (by simp) hP
        nl nE u1 (by
          rw [zero_pow nn.pos.ne', zero_sub]
          exact fun z => u1 (by simpa using z)) x hx
    · have hU : P ∈ RemainingBadPlaces l D₀ B := ⟨hP, o, nD, nl⟩
      have xl : x ∈ loc L P := ⟨Ine_le_Dec P hx.1, hx.2⟩
      refine one_of_diag (CharacterTwistImage.iso_tw (fun g => (ψl g)⁻¹) iW) hx.2 (fun a b h => ?_) ((kU P hU).2.2.2 x hx).2
      rw [CharacterTwistImage.tw_val, Matrix.smul_apply, dW x ⟨hx.2, (kU P hU).2.1 xl⟩ a b h, smul_zero]
  have hR := hRU L le fL
  refine ⟨L, nL, tw, dL, ?_⟩
  exact
    { par := pre.par
      comp := pre.comp
      fd := fL
      k0 := k0L
      c0 := pre.c0
      const_mem_plusField := lk pre.const_mem_plusField
      rep := hR.rep
      pol := hR.pol
      pcr := hR.pcr
      reg := hR.reg
      unrAe := hR.unrAe
      ψrp := BrauerDescentCMFields.isRep_mono (Gal_anti le) pre.ψrp
      ψrl := BrauerDescentCMFields.isRep_mono (Gal_anti le) pre.ψrl
      ψcd := fun s hs sn g hg => pre.ψcd s (Gal_anti lk hs) (fun m => sn (BrauerDescentCMFields.cm_key fL₀ fL le ⟨hs, m⟩)) g
        (Gal_anti le hg)
      psiConjugateDual := fun s hs sn g hg => pre.psiConjugateDual s (Gal_anti lk hs) (fun m => sn (BrauerDescentCMFields.cm_key fL₀ fL le ⟨hs, m⟩)) g
        (Gal_anti le hg)
      ψcmp := by
        refine ⟨B₁, fun P hm o hp hl => ?_⟩
        obtain ⟨a, b, e'⟩ := hB₁ P hm o hp hl
        refine ⟨BrauerDescentCMFields.unram_mono le a, BrauerDescentCMFields.unram_mono le b, fun φ hφ => ?_⟩
        have := hm
        obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ le P
        obtain ⟨φ₀, h₀⟩ := exists_frob L₀ P
        rw [chr_frob le hm hφ h₀ hf pre.ψrp a, chr_frob le hm hφ h₀ hf pre.ψrl b]
        have := e' φ₀ h₀
        push_cast
        rw [map_pow, map_pow, this]
      ψl1 := fun P hm hl => cris_up fd (eL P hm hl) (pre.ψl1 P hm hl)
      wtW := fun P hm hl => deRham_of_loc_eq fd (eL P hm hl) (pre.wtW P hm hl)
      lC := hC
      pl := pre.pl
      pn := pre.pn
      lN := pre.lN
      l1N := pre.l1N
      pN := pre.pN
      lsplit := decL
      cl := pre.cl
      ep := ep
      eN := nn.dvd
      dv0 := divisionPlaces_of_extension fL₀ fL le pre.dv0
      two0 := pre.two0
      tyW := fun P hP => CharacterTwistImage.galoisType_twist_of_split_extension le (sD P hP) (ψI P hP) (pre.tyW P hP)
      unrW := unrW }

end DworkFamily.X.InitialReductionCaseOneLemmas
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.X.InitialReductionCaseOneLemmas
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.X.RegularWeightBaseExtension DworkFamily.X.RegularWeightInitialReduction
set_option backward.isDefEq.respectTransparency false

variable {N e e3 n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {L₀ L : Fld} {c : Qb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)}

theorem resHg_twist_noncongruent (hOm : DworkFamily.Q.ConjActsByNegSquarefree) (hPolM : Z.MatrixPolarisationOfTraces) {Cc f : ℕ} [NumberField L] {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p}
    (sq : Squarefree N) (sw : PrimeSwitchDataRegular N n u p l jp jl ιp ιl Jp Jl Fp Fl Cc L c R ψp ψl D₀ e μ) (le : L₀ ≤ L)
    (pf : p ^ f ≡ 1 [MOD N]) (pfn : ¬ p ^ f ≡ 1 [MOD n]) (p2 : p ≠ 2) (np : n < p) (ne1 : n + 1 ≤ N)
    (fix : ∀ g ∈ Gal L, C.Fix (p ^ f) (red R g).val)
    (irr : Irr (Gal L) (red R))
    (atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Dec P ⊓ Gal L₀,
      red (TensorProductLifting.tw R ψp) g = 1 ∧ red (Fp.R c 0) g = 1)
    {Y : Fld} (fY : FiniteDimensional ℚ Y) (gY : GalOver ⊥ Y) (lY : L ≤ Y) :
    ResHg N n u p f l Fp Fl L c (red (TensorProductLifting.tw R ψp)) Y := by
  have fL := sw.fd
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have ψhom := hf.c1_hom sw.ψrp
  have hom : IsHom (Gal L) (red (TensorProductLifting.tw R ψp)) := hom_tw sw.rep.1 ψhom
  have irrρ : Irr (Gal L) (red (TensorProductLifting.tw R ψp)) := irr_tw _ irr
  have n1 : 1 ≤ n := sw.par.np.pos
  have rho : ResidualRepHypothesesFq N n p (p ^ f) L (red (TensorProductLifting.tw R ψp)) := ⟨hom, smooth_red_twist fd sw.rep sw.ψrp,
    ⟨red R, fun g => M.TwistedCountIntegrality.rU p (ψp g), QuadraticStepLemmas.hom_red sw.rep, fix, fun g hg => by
      rw [red_tw_val]
      rfl⟩, irrρ,
    hPolM p n N L _ fL hom irrρ (pol_tr ne1 n1 ψhom sw.pol sw.psiConjugateDual)⟩
  exact { par := sw.par, pl := sw.pl, pN := sw.pN, lN := sw.lN, pf := pf, l1 := sw.l1N, pfn := pfn, p2 := p2
          np := np, fd := fL, k0 := sw.k0, om := hOm L N n u fL sw.par sq sw.k0, const_mem_plusField := sw.const_mem_plusField, c0 := sw.c0
          rho := rho
          atl := fun P hP lP => ⟨sw.cl P hP lP, fun x hx => sw.lsplit P hP lP hx.1, fun g hg => by
            have m : g ∈ Dec P ⊓ Gal L₀ := ⟨hg.1, Gal_anti le hg.2⟩
            exact ⟨⟨1, by rw [(atl P hP lP g m).1]; simp⟩, ⟨1, by rw [(atl P hP lP g m).2]; simp⟩⟩⟩
          fY := fY, gY := gY, lY := lY }

theorem after_L0V (h0 : Z.ExistsSplitPrime) (hPsi : DworkFamily.Q.PsiExS) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hOm : DworkFamily.Q.ConjActsByNegSquarefree) (hPolM : Z.MatrixPolarisationOfTraces) (hQU : T.GrothendieckQuasiUnipotence)
    (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : DworkFamily.Q.BigImageInducedPrimeDivisor) {f : ℕ} {F X₁ : Fld}
    {φ₀ : Qb →+* ℂ} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} (hpar : Par N n u) (nn : NN N e e3) (par' : Par e n u) (nd : n ∣ N - 1)
    (hp : ¬ p ∣ N) (hJ : PrimeOrderBound n < e) (ne1 : n + 1 ≤ N)
    (pn : p ≠ n) (fL : Fd L₀) (k0 : K0 N n u ≤ L₀)
    (hRU : ∀ L, L₀ ≤ L → Fd L → RegularDeRhamOverExtension p L R μ)
    (FL₀ : F ≤ L₀) (dF : LinearlyDisjointFromGalois F L₀ X₁) (fX₁ : FiniteDimensional ℚ X₁)
    (hom : IsHom (Gal F) (red R)) (ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red R g = 1) (cX : cyc p ≤ X₁)
    (fix : ∀ g ∈ Gal F, C.Fix (p ^ f) (red R g).val)
    (bigF : Big F (red R))
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u)
    (pf : p ^ f ≡ 1 [MOD N]) (pfn : ¬ p ^ f ≡ 1 [MOD n]) (p2 : p ≠ 2) (np : n < p)
    {Cc : ℕ} (C' : ℕ) (pC : p ≤ C') (CC : Cc ≤ C') (nC : 2 * n + 1 ≤ C')
    (rel : n * n < (Gal (cyc p)).relIndex (Gal F)) :
    ∃ (L : Fld) (_ : NumberField L) (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ N) (c : Qb)
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld), FieldTower₃ L₀ L ∧ C' < l ∧
      ResHg N n u p f l (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) L c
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
  obtain ⟨L, nL, tw, dL, sw⟩ := exists_tower_primeSwitchData_caseOne hQU hFl pre hRU fX' gX' (lt_of_le_of_lt CC lC)
  have le : L₀ ≤ L := mh1.le_of_fieldTower₃ tw
  have fLL := sw.fd
  have fd : FiniteDimensional ℚ L := fLL.1.fd
  have FL : F ≤ L := FL₀.trans le
  have dFL : LinearlyDisjointFromGalois F L X₁ := disj_tr dF fun g hg => by
    obtain ⟨h, hh, m⟩ := dL g hg
    exact ⟨h, hh, Gal_anti (le_sup_left.trans (le_sup_left.trans leX')) m⟩
  have bigL := big_L dFL FL hom ker cX bigF
  have irrL : Irr (Gal L) (red R) := irr_mono inf_le_left bigL.1
  have fixL : ∀ g ∈ Gal L, C.Fix (p ^ f) (red R g).val := fun g hg => fix g (Gal_anti FL hg)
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
  · exact resHg_twist_noncongruent hOm hPolM nn.sq sw le pf pfn p2 np ne1 fixL irrL atl (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fR fW) fc')
      (sup_gal (sup_gal gR gW) (gal_cyc p)) ((lR.trans le_sup_left).trans le_sup_left)
  · rw [← rel_up FL dFL cX le_sup_right a b]
    exact rel

end DworkFamily.X.InitialReductionCaseOneLemmas
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.X
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.InitialDataFieldChoice DworkFamily.Q DworkFamily.Q.InitialDataTwoPrimeModulus

theorem initialReductionRegularCaseOne_of_inputs (h0 : Z.ExistsSplitPrime) (hOm : DworkFamily.Q.ConjActsByNegSquarefree) (hCyc : DworkFamily.Q.CyclotomicTowerSquarefree) (hPsi : DworkFamily.Q.PsiExS) (hPolM : Z.MatrixPolarisationOfTraces)
    (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : DworkFamily.Q.BigImageInducedPrimeDivisor) (_hIn : DworkFamily.Q.NormMemPowersSquarefree)
    (hche : DworkFamily.Q.ModulusChoiceIncongruent) : InitialReductionRegularCaseOne := by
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
  obtain ⟨e, e3, u, ep, e3p, eB, e3B, ee3, ne', ne3', par, hu, nd, nneg, nmeet, nmeetN, adv, pfn⟩ :=
    hche n p a (n₀ + PrimeOrderBound n + n + p + 3) np n2 pp pnn p2 a0 pa
  have nn : NN (e * e3) e e3 := ⟨ep, e3p, ee3, rfl⟩
  have par' : Par e n u := par_of ep (by omega) np n2 hu
  have ndv : n ∣ e * e3 - 1 := dvd_N nn (dvd_sub_one ep hu np.one_lt)
    (dvd_sub_one e3p (ord_of_dvd par e3p nn.dvd3) np.one_lt)
  have leN : e ≤ e * e3 := Nat.le_of_dvd nn.pos nn.dvd
  have hp : ¬ p ∣ e * e3 := fun d => (pp.dvd_mul.1 d).elim
    (fun d => ne' ((Nat.prime_dvd_prime_iff_eq pp ep).1 d).symm)
    (fun d => ne3' ((Nat.prime_dvd_prime_iff_eq pp e3p).1 d).symm)
  have f0 : 0 < orderOf (p : ZMod (e * e3)) := Nat.pos_of_ne_zero fun z => pfn (by simp [z, Nat.ModEq])
  have pf : p ^ orderOf (p : ZMod (e * e3)) ≡ 1 [MOD e * e3] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
    rw [Nat.cast_pow, pow_orderOf_eq_one, Nat.cast_one])
  obtain ⟨X, fix⟩ := FZ.rat_q f0 (QuadraticStepLemmas.hom_red rep) (irr_mono inf_le_left bigF.1)
    fun g hg => DworkFamily.Q.InitialDataTwoPrimeModulus.pow_fix adv (trF g hg)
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
  obtain ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, Y, tw, lC, res, sw, rels, bigs⟩ := InitialReductionCaseOneLemmas.after_L0V (ιp := ιp) (φ₀ := φ₀) (J := J)
    (Fm := Fm) (f := orderOf (p : ZMod (e * e3))) (Cc := Cl (e * e3)) h0 hPsi hCh hOm hPolM hQU hFl hBigImageDisjointExtension hBW par nn par'
    ndv hp (by omega) (by omega) pnn fL₀ le_sup_right
    (fun L le fL => RegularWeightBaseExtension.regularDeRhamOverExtension_conj (FL₀.trans le) fL X rep pol ae reg cr) FL₀ dF fX₁ homR ker cX fix bigR ht h1e pf pfn p2 npl
    (C + Cl (e * e3) + p ^ (orderOf (p : ZMod (e * e3)) * n ^ 2) + 2 * n + 1 + p) (by omega) (by omega) (by omega) (by omega)
  refine ⟨L, nL, e, e3, orderOf (p : ZMod (e * e3)), u, l, fl, ιl, par, hp, hl, c, X, ψp, ψl, D₀, Y, tw0.trans tw, by omega,
    by omega, by omega, f0, rfl, ep, e3p, by omega, hu, nd, nneg, nmeet, nmeetN, res, sw, rels, bigs, fun P hP => ?_⟩
  by_cases o : Off T P
  · exact Or.inr ⟨o p pT pp, BrauerDescentCMFields.unram_mono Q.le (hBae P hP fun t ht => o t
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))))⟩
  · exact Or.inl (sq_spl hFl Q hQ hP (Finset.mem_union_left _ (hB₁ P hP o)))

end DworkFamily.X

end
end
