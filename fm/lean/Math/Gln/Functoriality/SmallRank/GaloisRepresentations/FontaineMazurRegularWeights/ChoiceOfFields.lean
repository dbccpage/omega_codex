import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.ChoiceOfFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicSubgroups
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.X.RegularWeightBaseExtension
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F DworkFamily.F.ChoiceOfFields DworkFamily.F.FZ
set_option backward.isDefEq.respectTransparency false

structure RegularDeRhamOverExtension (p : ℕ) [Fact p.Prime] {n : ℕ} (L : Fld) (R : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) : Prop where
  rep : IsRep (Gal L) R
  pol : Pol (kp L) L (eps p) (gen R)
  pcr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ L P R ∧ PadicHodge.D.dR n p L P R μ
  reg : IsRegularHodgeTate n μ
  unrAe : AutomorphyLifting.UnrAe L R

theorem regularDeRhamOverExtension_conj {p n : ℕ} [Fact p.Prime] {F L : Fld} [NumberField F] [IsCMField F] (FL : F ≤ L) (fL : Fd L)
    (X : GL (Fin n) (Ol p)) {r : Rep n (Ol p)} (rep : IsRep (Gal F) r) (pol : PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r))
    (ae : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r)
    {μ : HodgeTateWeightFamily p} (reg : IsRegularHodgeTate n μ)
    (cr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) :
    RegularDeRhamOverExtension p L (cj X r) μ := by
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have fF : FiniteDimensional ℚ F := inferInstance
  refine ⟨isRep_repConj X (rep_mono (Gal_anti FL) rep), polarised_repConj X (pol_up FL fL pol), fun P hP pP => ?_, reg, ?_⟩
  · obtain ⟨k, Fk, fk, ck⟩ := (cr P hP pP).1
    have := fk
    have fs : FiniteDimensional ℚ (k ⊔ L : Fld) := AutomorphyLiftingStatement.fd_sup fk fd
    have le1 : Gal (k ⊔ L : Fld) ≤ Gal F := Gal_anti (Fk.trans le_sup_left)
    refine ⟨⟨k ⊔ L, le_sup_right, fs, ?_⟩, ?_⟩
    · exact (FamilyDeRhamWeights.laws.res n p k (k ⊔ L) P r (cj X r) ⟨fk, hP, pP⟩ ⟨fs, hP, pP⟩
        (fun g hg => ⟨hg.1, Gal_anti le_sup_left hg.2⟩) (rep_mono (show loc k P ≤ Gal F from fun g hg => Gal_anti Fk hg.2) rep)
        (rep_mono (show loc (k ⊔ L) P ≤ Gal F from fun g hg => le1 hg.2) (isRep_repConj X rep)) (FamilyDeRhamWeights.iso_gen X _ _)).1 ck
    · exact (FamilyDeRhamWeights.laws.res n p F L P r (cj X r) ⟨fF, hP, pP⟩ ⟨fd, hP, pP⟩
        (fun g hg => ⟨hg.1, Gal_anti FL hg.2⟩) (rep_mono inf_le_right rep)
        (rep_mono (show loc L P ≤ Gal F from fun g hg => Gal_anti FL hg.2) (isRep_repConj X rep)) (FamilyDeRhamWeights.iso_gen X _ _)).2 _ (cr P hP pP).2
  · obtain ⟨B, hB⟩ := ae
    exact ⟨B, fun P hP o => GaloisDataAscent.unramified_repConj X fun g hg => hB P hP o g ⟨hg.1, Gal_anti FL hg.2⟩⟩

variable {e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam e n u p jp Jp} {Fl : Fam e n u l jl Jl} {L₀ : Fld} {c : Qb} {c₁ : Zb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)} {Bc : Finset ℕ}

theorem exists_tower_primeSwitchData_regular (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) (pre : Pre e n u p l jp jl ιp ιl Jp Jl Fp Fl L₀ c c₁ ψp ψl D₀ Bc)
    {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} (hRU : ∀ L, L₀ ≤ L → Fd L → RegularDeRhamOverExtension p L R μ) {X' : Fld} (fX : FiniteDimensional ℚ X')
    (gX : GalOver (kp L₀) X') {Cc : ℕ} (hC : Cc < l) :
    ∃ (L : Fld) (_ : NumberField L), FieldTower₃ L₀ L ∧ LinearlyDisjointFromGalois L₀ L X' ∧
      PrimeSwitchDataRegular e n u p l jp jl ιp ιl Jp Jl Fp Fl Cc L c R ψp ψl D₀ e μ := by
  have fL₀ := pre.fd
  have fd₀ : FiniteDimensional ℚ L₀ := fL₀.1.fd
  have nL₀ : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fd₀ }
  have ep := pre.ep
  have lp : l.Prime := Fact.out
  have pp : p.Prime := Fact.out
  have cL₀ : c ∈ L₀ := fL₀.1.le pre.const_mem_plusField
  have rF₀ : IsRep (Gal L₀) (Fl.R c 0) := Fl.rep L₀ c 0 fd₀ pre.k0 cL₀ (zero_mem _) pre.c0
    (by rw [zero_pow ep.ne_zero]; exact pre.c0.symm)
  have rW₀ : IsRep (Gal L₀) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF₀ pre.ψrl
  obtain ⟨B₁, hB₁⟩ := pre.ψcmp
  obtain ⟨BD, hBD⟩ := pre.dv0.fin
  set B : Finset ℕ := insert l (insert e (insert p (Bc ∪ B₁ ∪ BD))) with hB
  have lB : l ∈ B := Finset.mem_insert_self _ _
  have eB : e ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have pB : p ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have cB : ∀ {x : ℕ}, x ∈ Bc ∪ B₁ ∪ BD → x ∈ B := fun h => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  obtain ⟨L, tw, fL, dL, kD, kl, kU⟩ := top_d (l := l) hQU hFl (D := D₀) (B := B) fL₀ fX gX rW₀ rW₀ lB
    (fun P hP => ⟨pre.dv0.max P hP, fun o => hBD P hP fun t ht => o t (cB (Finset.mem_union_right _ ht)),
      pre.dv0.ne P hP⟩) pre.dv0.inv (q := e) ep.pos
  have le : L₀ ≤ L := mh1.le_of_fieldTower₃ tw
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have nL : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fd }
  have lk : kp L₀ ≤ kp L := BrauerDescentCMFields.maximalRealSubfield_mono₂ le
  have k0L : K0 e n u ≤ L := pre.k0.trans le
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
  obtain ⟨W', iW, dW⟩ := fermatFibre_conj_diagonal_on_cyclotomic Fl pre.par ep fd k0L cL pre.c0 (pre.eD P₀ h0) hφ od
  have unrW : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D₀ → (l : Zb) ∉ P →
      Unram L P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := fun P hP nD nl x hx => by
    by_cases o : Off B P
    · have oc : Off Bc P := fun t ht => o t (cB (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
      have o1 : Off B₁ P := fun t ht => o t (cB (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
      have nP : (p : Zb) ∉ P := o p pB pp
      have nE : (e : Zb) ∉ P := o e eB ep
      have u1 : c₁ ∉ P := ClearedFamilyPolarisation.not_mem_of_unit (pre.cz ▸ pre.cu P hP oc)
      have e1 : (ψl x)⁻¹ = 1 := one_chr ((hB₁ P hP o1 nP nl).2.1 x ⟨hx.1, Gal_anti le hx.2⟩)
      rw [CharacterTwistImage.tw_one e1]
      exact unr_sc Fl (m := 1) (τ := 0) (τ₁ := 0) (c₁ := c₁) fd k0L cL (zero_mem _) one_pos (by simp [pre.cz]) (by simp) hP
        nl nE u1 (by
          rw [zero_pow ep.ne_zero, zero_sub]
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
      eN := dvd_rfl
      dv0 := divisionPlaces_of_extension fL₀ fL le pre.dv0
      two0 := pre.two0
      tyW := fun P hP => CharacterTwistImage.galoisType_twist_of_split_extension le (sD P hP) (ψI P hP) (pre.tyW P hP)
      unrW := unrW }

end DworkFamily.X.RegularWeightBaseExtension
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.X.RegularWeightInitialReduction
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F DworkFamily.F.ChoiceOfFields DworkFamily.F.FZ DworkFamily.X.RegularWeightBaseExtension
set_option backward.isDefEq.respectTransparency false

variable {e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam e n u p jp Jp} {Fl : Fam e n u l jl Jl} {L₀ L : Fld} {c : Qb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)}

lemma rel_eq {H : Type*} [Group H] {N A B : Subgroup H} [N.Normal] (AB : A ≤ B)
    (h : ∀ g ∈ B, ∃ a ∈ A, a⁻¹ * g ∈ N) : N.relIndex A = N.relIndex B := by
  have e : A ⊔ N = B ⊔ N := le_antisymm (sup_le_sup_right AB _) (sup_le (fun g hg => by
    obtain ⟨a, ha, m⟩ := h g hg
    have q : g = a * (a⁻¹ * g) := by group
    rw [q]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right m)) le_sup_right)
  exact (Subgroup.relIndex_sup_right A N).symm.trans (by rw [e]; exact Subgroup.relIndex_sup_right B N)

lemma cyc_nrm (N : ℕ) : (Gal (cyc N)).Normal := ⟨fun h hh g => Fr.gal_cyc_of fun z hz => by
  have w : (g⁻¹ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  have q := Fr.gal_cyc_root hh w
  show g (h (g⁻¹ z)) = z
  rw [q]
  exact g.apply_symm_apply z⟩

lemma gal_cyc (N : ℕ) : GalOver ⊥ (cyc N) := ⟨bot_le, fun g _ h hh => (cyc_nrm N).conj_mem h hh g⟩

theorem rel_up {F L K' X Y : Fld} {N : ℕ} (FL : F ≤ L) (dF : LinearlyDisjointFromGalois F L X) (cX : cyc N ≤ X) (cY : cyc N ≤ Y)
    (LK : L ≤ K') (dK : LinearlyDisjointFromGalois L K' Y) : (Gal (cyc N)).relIndex (Gal F) = (Gal (cyc N)).relIndex (Gal K') := by
  have := cyc_nrm N
  refine (rel_eq (Gal_anti (FL.trans LK)) fun g hg => ?_).symm
  obtain ⟨h, hh, m⟩ := dF g hg
  obtain ⟨h', hh', m'⟩ := dK h hh
  refine ⟨h', hh', ?_⟩
  have q : h'⁻¹ * g = (h'⁻¹ * h) * (h⁻¹ * g) := by group
  rw [q]
  exact mul_mem (Gal_anti cY m') (Gal_anti cX m)

theorem resHg_twist_regular (hOm : Z.ConjActsByNeg) (hPolM : Z.MatrixPolarisationOfTraces) {Cc f : ℕ} [NumberField L] {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p}
    (sw : PrimeSwitchDataRegular e n u p l jp jl ιp ιl Jp Jl Fp Fl Cc L c R ψp ψl D₀ e μ) (le : L₀ ≤ L)
    (pf : p ^ f ≡ 1 [MOD e]) (pfn : ¬ p ^ f ≡ 1 [MOD n]) (p2 : p ≠ 2) (np : n < p) (ne1 : n + 1 ≤ e)
    (fix : ∀ g ∈ Gal L, C.Fix (p ^ f) (red R g).val)
    (irr : Irr (Gal L) (red R))
    (atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Dec P ⊓ Gal L₀,
      red (TensorProductLifting.tw R ψp) g = 1 ∧ red (Fp.R c 0) g = 1)
    {Y : Fld} (fY : FiniteDimensional ℚ Y) (gY : GalOver ⊥ Y) (lY : L ≤ Y) :
    ResHg e n u p f l Fp Fl L c (red (TensorProductLifting.tw R ψp)) Y := by
  have fL := sw.fd
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have ψhom := hf.c1_hom sw.ψrp
  have hom : IsHom (Gal L) (red (TensorProductLifting.tw R ψp)) := hom_tw sw.rep.1 ψhom
  have irrρ : Irr (Gal L) (red (TensorProductLifting.tw R ψp)) := irr_tw _ irr
  have n1 : 1 ≤ n := sw.par.np.pos
  have rho : ResidualRepHypothesesFq e n p (p ^ f) L (red (TensorProductLifting.tw R ψp)) := ⟨hom, smooth_red_twist fd sw.rep sw.ψrp,
    ⟨red R, fun g => M.TwistedCountIntegrality.rU p (ψp g), QuadraticStepLemmas.hom_red sw.rep, fix, fun g hg => by
      rw [red_tw_val]
      rfl⟩, irrρ,
    hPolM p n e L _ fL hom irrρ (pol_tr ne1 n1 ψhom sw.pol sw.psiConjugateDual)⟩
  exact { par := sw.par, pl := sw.pl, pN := sw.pN, lN := sw.lN, pf := pf, l1 := sw.l1N, pfn := pfn, p2 := p2
          np := np, fd := fL, k0 := sw.k0, om := hOm L e n u fL sw.par sw.ep sw.k0, const_mem_plusField := sw.const_mem_plusField, c0 := sw.c0
          rho := rho
          atl := fun P hP lP => ⟨sw.cl P hP lP, fun x hx => sw.lsplit P hP lP hx.1, fun g hg => by
            have m : g ∈ Dec P ⊓ Gal L₀ := ⟨hg.1, Gal_anti le hg.2⟩
            exact ⟨⟨1, by rw [(atl P hP lP g m).1]; simp⟩, ⟨1, by rw [(atl P hP lP g m).2]; simp⟩⟩⟩
          fY := fY, gY := gY, lY := lY }

theorem after_baseField (h0 : Z.ExistsSplitPrime) (hPsi : Z.PsiEx) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hOm : Z.ConjActsByNeg) (hPolM : Z.MatrixPolarisationOfTraces) (hQU : T.GrothendieckQuasiUnipotence)
    (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : T.InducedRepIrreducibleAdequate) {f : ℕ} {F X₁ : Fld}
    {φ₀ : Qb →+* ℂ} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} (hpar : Par e n u) (hp : ¬ p ∣ e) (ep : e.Prime) (hJ : PrimeOrderBound n < e) (ne1 : n + 1 ≤ e)
    (pn : p ≠ n) (fL : Fd L₀) (k0 : K0 e n u ≤ L₀)
    (hRU : ∀ L, L₀ ≤ L → Fd L → RegularDeRhamOverExtension p L R μ)
    (FL₀ : F ≤ L₀) (dF : LinearlyDisjointFromGalois F L₀ X₁) (fX₁ : FiniteDimensional ℚ X₁)
    (hom : IsHom (Gal F) (red R)) (ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red R g = 1) (cX : cyc p ≤ X₁)
    (fix : ∀ g ∈ Gal F, C.Fix (p ^ f) (red R g).val)
    (bigF : Big F (red R))
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u)
    (pf : p ^ f ≡ 1 [MOD e]) (pfn : ¬ p ^ f ≡ 1 [MOD n]) (p2 : p ≠ 2) (np : n < p)
    {Cc : ℕ} (C' : ℕ) (pC : p ≤ C') (CC : Cc ≤ C') (nC : 2 * n + 1 ≤ C')
    (rel : n * n < (Gal (cyc p)).relIndex (Gal F)) :
    ∃ (L : Fld) (_ : NumberField L) (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ e) (c : Qb)
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld), FieldTower₃ L₀ L ∧ C' < l ∧
      ResHg e n u p f l (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) L c
        (red (TensorProductLifting.tw R ψp)) Y ∧
      PrimeSwitchDataRegular e n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) Cc L c R ψp ψl D₀ e μ ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → n * n < (Gal (cyc p)).relIndex (Gal K')) ∧
      ∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red R) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) fun g => (ψl g)⁻¹)) := by
  have cm := fL.1
  have fd₀ : FiniteDimensional ℚ L₀ := cm.fd
  have repL₀ := (hRU L₀ le_rfl fL).rep
  obtain ⟨l, fl, ιl, hl, c, c₁, ψp, ψl, D₀, Bc, lC, pre, atl⟩ := pre_ex (J := J) (Fm := Fm) (ιp := ιp) (φ₀ := φ₀)
    h0 hPsi hCh hpar hp ep hJ pn fL k0 repL₀ ht h1 C' pC
  have fc : FiniteDimensional ℚ (cyc e) := AutomorphyLiftingStatement.fd_cyc ep.pos
  have fS : FiniteDimensional ℚ (X₁ ⊔ L₀ ⊔ cyc e : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fX₁ fd₀) fc
  obtain ⟨X', fX', leX', nX'⟩ := exists_normal (X₁ ⊔ L₀ ⊔ cyc e : Fld)
  have gX' : GalOver (kp L₀) X' := ⟨cm.le.trans ((le_sup_right.trans le_sup_left).trans leX'),
    fun g _ h hh => nX' g h hh⟩
  obtain ⟨L, nL, tw, dL, sw⟩ := exists_tower_primeSwitchData_regular hQU hFl pre hRU fX' gX' (lt_of_le_of_lt CC lC)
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
  have ep' := ep
  have rF : IsRep (Gal L) ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) := (Fm l (jOf ιl φ₀) e u hpar hl).rep L c 0 fd sw.k0 cL
    (zero_mem _) sw.c0 (by rw [zero_pow ep.ne_zero]; exact sw.c0.symm)
  have rW : IsRep (Gal L) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF sw.ψrl
  obtain ⟨P₀, hP₀, -⟩ := id sw.two0
  have bigW := hBW e n u l _ ιl _ (Fm l (jOf ιl φ₀) e u hpar hl) L c (fun g => (ψl g)⁻¹) D₀ sw.par sw.ep sw.l1N (by omega) fLL
    sw.k0 sw.const_mem_plusField sw.c0 sw.dv0 ⟨P₀, hP₀⟩ sw.tyW (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => WeilDeligneTheory.A.isWeilCharacter_inv (TensorProductLifting.isRep_diagonalCharacters_iff.1 sw.ψrl 0)) sw.lsplit
  obtain ⟨XR, fR, gR, lR, hXR⟩ := hBigImageDisjointExtension p n L R fLL sw.rep bigL
  obtain ⟨XW, fW, gW, lW, hXW⟩ := hBigImageDisjointExtension l n L _ fLL rW bigW
  have fc' : FiniteDimensional ℚ (cyc p) := AutomorphyLiftingStatement.fd_cyc (Fact.out : p.Prime).pos
  refine ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, XR ⊔ XW ⊔ cyc p, tw, lC, ?_, sw, fun K' a b => ?_, fun K' a b =>
    ⟨hXR _ K' (le_sup_left.trans le_sup_left) a b, hXW _ K' (le_sup_right.trans le_sup_left) a b⟩⟩
  · exact resHg_twist_regular hOm hPolM sw le pf pfn p2 np ne1 fixL irrL atl (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fR fW) fc')
      (sup_gal (sup_gal gR gW) (gal_cyc p)) ((lR.trans le_sup_left).trans le_sup_left)
  · rw [← rel_up FL dFL cX le_sup_right a b]
    exact rel

end DworkFamily.X.RegularWeightInitialReduction

namespace DworkFamily.X
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.F

theorem step0w2 (h0 : Z.ExistsSplitPrime) (hOm : Z.ConjActsByNeg) (hCyc : Z.CyclotomicTower) (hPsi : Z.PsiEx) (hPolM : Z.MatrixPolarisationOfTraces)
    (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) (hCHE : PrimesWithOrderDivisible) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : T.InducedRepIrreducibleAdequate) : InitialReductionRegular := by
  intro n p _ F _ _ ιp r μ a J Fm C Cl φ₀ np n2 p2 pnn npl Cp ao ac pa trF rep pol ae reg cr bigF hrel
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
  obtain ⟨e, ep, eB, e1, ne', adv, fodd, fcop, pfn⟩ := hCHE n p a (n₀ + PrimeOrderBound n + n + p + 3) np n2 pp pnn ao ac pa
  have : Fact e.Prime := ⟨ep⟩
  obtain ⟨u, hu⟩ := ChoiceOfFields.ex_u ep np e1
  have par : Par e n u := par_of ep (by omega) np n2 hu
  have hp : ¬ p ∣ e := fun d => ne' ((Nat.prime_dvd_prime_iff_eq pp ep).1 d).symm
  have p0 : (p : ZMod e) ≠ 0 := fun z => ne' ((Nat.prime_dvd_prime_iff_eq ep pp).1 ((ZMod.natCast_eq_zero_iff _ _).1 z))
  have f0 : 0 < orderOf (p : ZMod e) :=
    Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one p0)) (Nat.sub_pos_of_lt ep.one_lt)
  have pf : p ^ orderOf (p : ZMod e) ≡ 1 [MOD e] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
    rw [Nat.cast_pow, pow_orderOf_eq_one, Nat.cast_one])
  obtain ⟨X, fix⟩ := FZ.rat_q f0 (QuadraticStepLemmas.hom_red rep) (irr_mono inf_le_left bigF.1)
    fun g hg => FZ.pow_fix adv (trF g hg)
  have repR : IsRep (Gal F) (cj X r) := ConjugationInvariance.isRep_repConj X rep
  have homR := QuadraticStepLemmas.hom_red repR
  have bigR : Big F (red (cj X r)) := by
    rw [red_conjRep₂]
    exact ChoiceOfFields.big_conj_rep _ bigF
  have ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red (cj X r) g = 1 := fun g hg m => by
    rw [red_conjRep₂]
    simp [cj, hM g hg (Gal_anti MX m)]
  obtain ⟨Bae, hBae⟩ := id ae
  set T : Finset ℕ := insert p (insert e Bae) with hT
  have pT : p ∈ T := Finset.mem_insert_self _ _
  have eT : e ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨B₁, hB₁⟩ := exists_finset_places_over_primes (F := F) T
  obtain ⟨S, hS⟩ := ChoiceOfFields.frob_cosets hCh FX fX₁
  refine ⟨B₁ ∪ S, fun Q hQ => ?_⟩
  have he : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (e : Zb) ∈ P → (pt F P hP).v ∈ B₁ ∪ S := fun P hP eP =>
    Finset.mem_union_left _ (hB₁ P hP fun o => o e eT ep eP)
  have hfro : ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ B₁ ∪ S ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X₁ := fun g hg => by
    obtain ⟨P, hP, φ, a, b, c⟩ := hS g hg
    exact ⟨P, hP, φ, Finset.mem_union_right _ a, b, c⟩
  obtain ⟨tw0, fL₀, dF, t, ht, h1⟩ := ChoiceOfFields.l0_ex hFl hCyc Q hQ FX gX₁ par ep (hn₀ e ep (by omega))
    (ChoiceOfFields.cop_of_ord n0 hu) he hfro
  have FL₀ : F ≤ Q.k ⊔ K0 e n u := Q.le.trans le_sup_left
  obtain ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, Y, tw, lC, res, sw, rels, bigs⟩ := RegularWeightInitialReduction.after_baseField (ιp := ιp) (φ₀ := φ₀) (J := J)
    (Fm := Fm) (f := orderOf (p : ZMod e)) (Cc := Cl e) h0 hPsi hCh hOm hPolM hQU hFl hBigImageDisjointExtension hBW par hp ep (by omega)
    (by omega) pnn fL₀ le_sup_right
    (fun L le fL => RegularWeightBaseExtension.regularDeRhamOverExtension_conj (FL₀.trans le) fL X rep pol ae reg cr) FL₀ dF fX₁ homR ker cX fix bigR ht h1 pf pfn p2 npl
    (C + Cl e + p ^ (orderOf (p : ZMod e) * n ^ 2) + 2 * n + 1 + p) (by omega) (by omega) (by omega) (by omega)
  refine ⟨L, nL, e, orderOf (p : ZMod e), u, l, fl, ιl, par, hp, hl, c, X, ψp, ψl, D₀, Y, tw0.trans tw, by omega, by omega,
    by omega, f0, rfl, ep, by omega, hu, fun d => ?_, FZ.no_neg (by omega) fodd (np.odd_of_ne_two n2) hu, FZ.no_meet fcop hu,
    res, sw, rels, bigs, fun P hP => ?_⟩
  · have := Nat.le_of_dvd ep.pos d
    rcases (Nat.dvd_prime ep).1 d with a | a
    · exact np.one_lt.ne' a
    · omega
  · by_cases o : Off T P
    · exact Or.inr ⟨o p pT pp, BrauerDescentCMFields.unram_mono Q.le (hBae P hP fun t ht => o t
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)))⟩
    · exact Or.inl (sq_spl hFl Q hQ hP (Finset.mem_union_left _ (hB₁ P hP o)))

end DworkFamily.X

end
end
