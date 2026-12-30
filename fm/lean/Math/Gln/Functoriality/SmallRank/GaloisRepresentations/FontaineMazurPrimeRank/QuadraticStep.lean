import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.SolubleTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.NoncongruentCaseStatement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F.QuadraticStepLemmas
open PolarisedDeformation DworkFamily DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance

lemma pcr_of_local_le_gal {l n : ℕ} [Fact l.Prime] {L L1 : Fld} {P : Ideal Zb} {r : Rep n (Ol l)}
    (fd : FiniteDimensional ℚ L1) (s : loc L P ≤ Gal L1) (h : PadicHodge.D.IsPotentiallyCrystalline₂ L P r) : PadicHodge.D.IsPotentiallyCrystalline₂ L1 P r := by
  obtain ⟨k, le, fk, c⟩ := h
  haveI := fk
  have e : loc (k ⊔ L1) P = loc k P := loc_eq le_sup_left fun g hg =>
    FieldExtensionAscent.sup_mem hg.2 (s (BrauerDescentCMFields.loc_anti le P hg))
  exact ⟨k ⊔ L1, le_sup_right, inferInstance, cris_up inferInstance e c⟩

lemma finI_of_le {l n : ℕ} [Fact l.Prime] {L L1 : Fld} {r : Rep n (Ol l)} (le : L ≤ L1) (h : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L r) :
    AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L1 r := fun P hm hl => by
  obtain ⟨N, fN, hN⟩ := h P hm hl
  exact ⟨N, fN, fun g hg => hN g ⟨⟨hg.1.1, Gal_anti le hg.1.2⟩, hg.2⟩⟩

lemma unrAe_up {l n : ℕ} [Fact l.Prime] {L L1 : Fld} {r : Rep n (Ol l)} (le : L ≤ L1) (h : AutomorphyLifting.UnrAe L r) :
    AutomorphyLifting.UnrAe L1 r := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun P hm o => BrauerDescentCMFields.unram_mono le (hB P hm o)⟩

theorem prime_switch_hypotheses_quadratic_step {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl} {Fp : Fam N n u p jp Jp}
    {Fl : Fam N n u l jl Jl} {C : ℕ} {L L1 : Fld} [NumberField L] [NumberField L1] {c : Qb}
    {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)} {e : ℕ}
    (h : PrimeSwitchHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e) (st : Step 2 L L1)
    (sD : ∀ P ∈ D₀, loc L P ≤ Gal L1)
    (sP : ∀ P : Ideal Zb, P.IsMaximal → ((p : Zb) ∈ P ∨ (l : Zb) ∈ P) → loc L P ≤ Gal L1) :
    PrimeSwitchHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl C L1 c r ψp ψl D₀ e := by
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
      finI := finI_of_le le h.finI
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

lemma autCj {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}
    (X : GL (Fin n) (Ol l)) {π : Cusp K (Fin n)} (h : IsAutomorphicWithoutDivisionPlaces l n K ι (cj X r) π) : IsAutomorphicWithoutDivisionPlaces l n K ι r π := by
  obtain ⟨conjSelfDual₂, ra, w0, hr, B, hB⟩ := h
  refine ⟨conjSelfDual₂, ra, w0, ?_, B, fun P hP o => ⟨(hB P hP o).1, frobCharpoly_of_repConj X (hB P hP o).2⟩⟩
  have := isRep_repConj X⁻¹ hr
  rwa [GaloisDataAscent.repConj_inv_repConj] at this

lemma hom_red {l n : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) :
    IsHom H (red R) := fun a ha b hb => by
  simp only [red, h.1 a ha b hb, map_mul]

lemma isRep_tw_inv {l n : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep n (Ol l)} {ψ : G → (Ol l)ˣ}
    (h : IsRep H R) (c : IsRep H (c1 ψ)) : IsRep H (TensorProductLifting.tw R fun g => (ψ g)⁻¹) :=
  AutomorphicRepresentationsGL.rep_tw h (WeilDeligneTheory.A.isWeilCharacter_inv (TensorProductLifting.isRep_diagonalCharacters_iff.1 c 0))

end DworkFamily.F.QuadraticStepLemmas

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F
open PolarisedDeformation DworkFamily DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.F.QuadraticStepLemmas

theorem fontaine_mazur_adequate_assembly : FontaineMazurAdequateAssembly := by
  intro hFAM hB2 hGB hRES hSW hDesc hDescT hDescF hQuadraticStepRamification hTW hS0
  intro n np n2
  obtain ⟨Cb, hCb⟩ := hB2 n np n2
  refine ⟨max (max Cb n) 2, ?_⟩
  intro p _ F _ _ ι r a hC oa ca pa tr rep pol unr fin pcr big
  have cbp : Cb < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hC
  have npl : n < p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hC
  have p2 : 2 < p := lt_of_le_of_lt (le_max_right _ _) hC
  let J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j := fun l _ j => (hFAM l j).choose
  have Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j) :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).some
  obtain ⟨φ₀⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨B₀, hQ⟩ := hS0 n p F ι r a J Fm Cb (fun e => (hSW e n).choose) φ₀ np n2 p2.ne' npl.ne' npl cbp oa ca pa tr
    rep pol unr fin pcr big
  have odd : Odd n := np.odd_of_ne_two n2
  have key : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsAutomorphicWithoutDivisionPlaces p n Q.k ι r π := by
    intro Q hs
    obtain ⟨L, _, e, f, u, l, _, ιl, hpar, hp, hl, c, X, ψp, ψl, D₀, Y, tw, -, hCl, hpl, f0, fo, ep, je, ord, nde,
      m1, m2, rh, sw, bigc, -⟩ := hQ Q hs
    have fL : Fd L := rh.fd
    obtain ⟨Xp, Xl, f', f'0, f'd, pe, a1, a2, a3, a4⟩ := hCb e u e p f l _ _ _ _ (Fm p (jOf ι φ₀) e u hpar hp)
      (Fm l (jOf ιl φ₀) e u hpar hl) hpar ep dvd_rfl ord je nde f0 rh.pf rh.l1 cbp hpl m1 m2
    have ff : f' = f := by
      refine Nat.dvd_antisymm f'd ?_
      rw [fo]
      refine orderOf_dvd_of_pow_eq_one ?_
      have := (ZMod.natCast_eq_natCast_iff _ _ e).2 pe
      simpa using this
    subst ff
    have auxiliary_condition := hGB e n u p f' l _ _ _ _ (Fm p (jOf ι φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) hpar f'0 rh.pfn
      ⟨Xp, Xl, a1, a2, a3, a4⟩
    obtain ⟨Lp, τ, η, η', ro, dj⟩ := hRES e n u p f' l _ _ _ _ _ _ L c _ Y rh.par rh.pN rh.lN rh.l1 rh.pfn rh.p2 rh.np
      ⟨f', dvd_rfl, f'0, auxiliary_condition, rh.rho⟩ rh.fd rh.k0 rh.om rh.const_mem_plusField rh.c0 rh.atl rh.fY rh.gY rh.lY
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
    have sw1 := prime_switch_hypotheses_quadratic_step sw st sD sP
    have lK : L1 ≤ (Lp ⊔ kp L1) ⊔ L1 := le_sup_right
    have bk : Big ((Lp ⊔ kp L1) ⊔ L1) (red (cj X r)) ∧
        Big ((Lp ⊔ kp L1) ⊔ L1) (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) fun g => (ψl g)⁻¹)) := by
      rw [sup1]
      exact bigc _ (le.trans le_sup_right) dj1
    have repW : IsRep (Gal L1) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) fun g => (ψl g)⁻¹) :=
      isRep_tw_inv ((Fm l (jOf ιl φ₀) e u hpar hl).rep L1 c 0 inferInstance sw1.k0 (inf_le_left (a := L1) sw1.const_mem_plusField) (zero_mem _)
        sw1.c0 fun h => sw1.c0 (by rw [← h, zero_pow ep.ne_zero])) sw1.ψrl
    have bo : BigOut p l ((Lp ⊔ kp L1) ⊔ L1) (cj X r)
        (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) fun g => (ψl g)⁻¹) η η' :=
      ⟨hTW p n _ _ η (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) sw1.rep)) ro1.cdP.hom ro1.cdP.sm bk.1,
        hTW l n _ _ η' (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) repW)) ro1.cdL.hom ro1.cdL.sm bk.2⟩
    obtain ⟨_, π', w0, att⟩ := (hSW e n).choose_spec u p l _ _ ι ιl _ _ _ _ L1 c (cj X r) ψp ψl _ τ η η' D₀ e
      sw1 ro1 bo
    have ao : IsAutomorphicWithoutDivisionPlaces p n ((Lp ⊔ kp L1) ⊔ L1) ι (cj X r) π' := ⟨w0.1, ⟨0, w0.2⟩, w0, att⟩
    have irrK : Irr (Gal ((Lp ⊔ kp L1) ⊔ L1)) (gen (cj X r)) := irreducible_of_residually_irreducible p n _ _ att.1 bk.1
    have irrL : Irr (Gal L1) (gen (cj X r)) := BrauerDescentCMFields.irr_mono (Gal_anti lK) irrK
    obtain ⟨π1, a1'⟩ := hDesc p n L1 _ ι _ π' odd np.one_lt fL1 ro1.tr ro1.gal rs sw1.rep sw1.pol irrK sw1.unrAe ao
    have twr1 : FieldTower₃ Q.k L1 := Relation.ReflTransGen.tail tw ⟨2, st⟩
    have leK : Q.k ≤ L1 := BrauerDescentCMFields.le_of_tower₁₃ twr1
    have fk : Fd Q.k := chainField_start_of_tower twr1 fL1
    have lF : Gal Q.k ≤ Gal F := Gal_anti Q.le
    have unrk : AutomorphyLifting.UnrAe Q.k (cj X r) := by
      obtain ⟨B, hB⟩ := unr
      exact ⟨B, fun P hP o => unramified_repConj X (BrauerDescentCMFields.unram_mono Q.le (hB P hP o))⟩
    obtain ⟨π2, a2', -⟩ := hDescT p n Q.k L1 ι _ π1 odd np.one_lt fk twr1
      (isRep_repConj X (BrauerDescentCMFields.isRep_mono lF rep)) (polarised_repConj X (pol_up Q.le fk pol)) irrL unrk a1'
    exact ⟨π2, irreducible_gen_of_repConj X (BrauerDescentCMFields.irr_mono (Gal_anti leK) irrL), autCj X a2'⟩
  exact hDescF p n F ι r B₀ odd np.one_lt rep pol key

end DworkFamily.F

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.F.QuadraticStepLemmas

theorem fontaine_mazur_reduction_assembly : FontaineMazurIncongruentReduction := by
  intro hFAM hB2 hGB hRES hSW hDesc hDescT hDescF hQuadraticStepRamification hTW hFQ hS0
  intro n np n2
  obtain ⟨Cb, hCb⟩ := hB2 n np n2
  refine ⟨max (max Cb n) 2, ?_⟩
  intro p _ F _ _ ι r a hC a0 pa tr rep pol unr fin pcr big
  have cbp : Cb < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hC
  have npl : n < p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hC
  have p2 : 2 < p := lt_of_le_of_lt (le_max_right _ _) hC
  let J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j := fun l _ j => (hFAM l j).choose
  have Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j) :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).some
  obtain ⟨φ₀⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨B₀, hQ⟩ := hS0 n p F ι r a J Fm Cb (fun e => (hSW e n).choose) φ₀ np n2 p2.ne' npl.ne' npl cbp a0 pa tr
    rep pol unr fin pcr big
  have odd : Odd n := np.odd_of_ne_two n2
  have key : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsAutomorphicWithoutDivisionPlaces p n Q.k ι r π := by
    intro Q hs
    obtain ⟨L, _, e, e3, f, u, l, _, ιl, hpar, hp, hl, c, X, ψp, ψl, D₀, Y, tw, -, hCl, hpl, f0, fo, ep, e3p, je, ord, nde,
      m1, m2, m3, rh, sw, bigc, -⟩ := hQ Q hs
    have fL : Fd L := rh.fd
    obtain ⟨Xp, Xl, f', f'0, f'd, pe, a1, a2, a3, a4⟩ := hCb (e * e3) u e p f l _ _ _ _ (Fm p (jOf ι φ₀) (e * e3) u hpar hp)
      (Fm l (jOf ιl φ₀) (e * e3) u hpar hl) hpar ep (dvd_mul_right e e3) ord je nde f0 rh.pf rh.l1 cbp hpl m1 m2
    have pN : p ^ f' ≡ 1 [MOD e * e3] :=
      hFQ (e * e3) n u p f' (jOf ι φ₀) _ (Fm p (jOf ι φ₀) (e * e3) u hpar hp) Xp hpar hp nde f'0 m3 a1
    have ff : f' = f := by
      refine Nat.dvd_antisymm f'd ?_
      rw [fo]
      refine orderOf_dvd_of_pow_eq_one ?_
      have := (ZMod.natCast_eq_natCast_iff _ _ (e * e3)).2 pN
      simpa using this
    subst ff
    have auxiliary_condition := hGB (e * e3) n u p f' l _ _ _ _ (Fm p (jOf ι φ₀) (e * e3) u hpar hp) (Fm l (jOf ιl φ₀) (e * e3) u hpar hl) hpar f'0 rh.pfn
      ⟨Xp, Xl, a1, a2, a3, a4⟩
    obtain ⟨Lp, τ, η, η', ro, dj⟩ := hRES (e * e3) n u p f' l _ _ _ _ _ _ L c _ Y rh.par rh.pN rh.lN rh.l1 rh.pfn rh.p2 rh.np
      ⟨f', dvd_rfl, f'0, auxiliary_condition, rh.rho⟩ rh.fd rh.k0 rh.om rh.const_mem_plusField rh.c0 rh.atl rh.fY rh.gY rh.lY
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
    have sw1 := prime_switch_hypotheses_quadratic_step sw st sD sP
    have lK : L1 ≤ (Lp ⊔ kp L1) ⊔ L1 := le_sup_right
    have bk : Big ((Lp ⊔ kp L1) ⊔ L1) (red (cj X r)) ∧
        Big ((Lp ⊔ kp L1) ⊔ L1) (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) (e * e3) u hpar hl).R c 0) fun g => (ψl g)⁻¹)) := by
      rw [sup1]
      exact bigc _ (le.trans le_sup_right) dj1
    have repW : IsRep (Gal L1) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) (e * e3) u hpar hl).R c 0) fun g => (ψl g)⁻¹) :=
      isRep_tw_inv ((Fm l (jOf ιl φ₀) (e * e3) u hpar hl).rep L1 c 0 inferInstance sw1.k0 (inf_le_left (a := L1) sw1.const_mem_plusField) (zero_mem _)
        sw1.c0 fun h => sw1.c0 (by rw [← h, zero_pow (mul_ne_zero ep.ne_zero e3p.ne_zero)])) sw1.ψrl
    have bo : BigOut p l ((Lp ⊔ kp L1) ⊔ L1) (cj X r)
        (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) (e * e3) u hpar hl).R c 0) fun g => (ψl g)⁻¹) η η' :=
      ⟨hTW p n _ _ η (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) sw1.rep)) ro1.cdP.hom ro1.cdP.sm bk.1,
        hTW l n _ _ η' (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) repW)) ro1.cdL.hom ro1.cdL.sm bk.2⟩
    obtain ⟨_, π', w0, att⟩ := (hSW (e * e3) n).choose_spec u p l _ _ ι ιl _ _ _ _ L1 c (cj X r) ψp ψl _ τ η η' D₀ e
      sw1 ro1 bo
    have ao : IsAutomorphicWithoutDivisionPlaces p n ((Lp ⊔ kp L1) ⊔ L1) ι (cj X r) π' := ⟨w0.1, ⟨0, w0.2⟩, w0, att⟩
    have irrK : Irr (Gal ((Lp ⊔ kp L1) ⊔ L1)) (gen (cj X r)) := irreducible_of_residually_irreducible p n _ _ att.1 bk.1
    have irrL : Irr (Gal L1) (gen (cj X r)) := BrauerDescentCMFields.irr_mono (Gal_anti lK) irrK
    obtain ⟨π1, a1'⟩ := hDesc p n L1 _ ι _ π' odd np.one_lt fL1 ro1.tr ro1.gal rs sw1.rep sw1.pol irrK sw1.unrAe ao
    have twr1 : FieldTower₃ Q.k L1 := Relation.ReflTransGen.tail tw ⟨2, st⟩
    have leK : Q.k ≤ L1 := BrauerDescentCMFields.le_of_tower₁₃ twr1
    have fk : Fd Q.k := chainField_start_of_tower twr1 fL1
    have lF : Gal Q.k ≤ Gal F := Gal_anti Q.le
    have unrk : AutomorphyLifting.UnrAe Q.k (cj X r) := by
      obtain ⟨B, hB⟩ := unr
      exact ⟨B, fun P hP o => unramified_repConj X (BrauerDescentCMFields.unram_mono Q.le (hB P hP o))⟩
    obtain ⟨π2, a2', -⟩ := hDescT p n Q.k L1 ι _ π1 odd np.one_lt fk twr1
      (isRep_repConj X (BrauerDescentCMFields.isRep_mono lF rep)) (polarised_repConj X (pol_up Q.le fk pol)) irrL unrk a1'
    exact ⟨π2, irreducible_gen_of_repConj X (BrauerDescentCMFields.irr_mono (Gal_anti leK) irrL), autCj X a2'⟩
  exact hDescF p n F ι r B₀ odd np.one_lt rep pol key

end DworkFamily.Q

end
end
