import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.QuadraticStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CongruentCaseStatement

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.F.QuadraticStepLemmas

namespace FiniteFieldRationalityAscent

lemma fix_up {n : ℕ} {K : Type} [Field K] {q : ℕ} {M : Matrix (Fin n) (Fin n) K} (h : C.Fix q M) (k : ℕ) :
    C.Fix (q ^ k) M := fun i j => by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, h i j]

lemma rho_up {N n p a f : ℕ} [Fact p.Prime] {L : Fld} {ρb : Rep n (kl p)} (h : ResidualRepHypothesesFq N n p (p ^ a) L ρb)
    (af : a ∣ f) : ResidualRepHypothesesFq N n p (p ^ f) L ρb := by
  obtain ⟨k, rfl⟩ := af
  obtain ⟨ρ₀, χ, h1, h2, h3⟩ := h.fix
  refine ⟨h.hom, h.sm, ⟨ρ₀, χ, h1, fun g hg => ?_, h3⟩, h.irr, h.pol⟩
  rw [pow_mul]
  exact fix_up (h2 g hg) k

end FiniteFieldRationalityAscent

theorem fontaineMazur_congruent_reduction : FontaineMazurCongruentReduction := by
  intro hFAM hB2 hGB hGC hRES hSW hDesc hDescT hDescF hQuadraticStepRamification hTW hFQ hPS hFS hS0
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
      m1, m2, m3, cmL, rh, sw, bigc, -⟩ := hQ Q hs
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
    have geo := hGC (e * e3) n u p f' (jOf ι φ₀) _ (Fm p (jOf ι φ₀) (e * e3) u hpar hp) Xp hpar hp nde npl f'0 pN a1
    have auxiliary_condition := hGB (e * e3) n u p f' l _ _ _ _ (Fm p (jOf ι φ₀) (e * e3) u hpar hp) (Fm l (jOf ιl φ₀) (e * e3) u hpar hl) hpar f'0
      ⟨Xp, Xl, a1, a2, a3, a4, geo⟩
    have psq := hPS (e * e3) n p a f' L _ np rh.a0 rh.af rh.rank_dvd_div rh.rho
    have fsq := hFS (e * e3) n u p f' l _ _ _ _ (Fm p (jOf ι φ₀) (e * e3) u hpar hp) (Fm l (jOf ιl φ₀) (e * e3) u hpar hl) L
      hpar hp nde f'0 pN npl auxiliary_condition fL.1.fd rh.k0 cmL rh.om
    obtain ⟨Lp, τ, η, η', ro, dj⟩ := hRES (e * e3) n u p f' l _ _ _ _ _ _ L c _ Y rh.par rh.pN rh.lN rh.l1 rh.p2 rh.np
      ⟨f', dvd_rfl, f'0, auxiliary_condition, FiniteFieldRationalityAscent.rho_up rh.rho rh.af, psq, fsq⟩ rh.fd rh.k0 rh.om rh.const_mem_plusField rh.c0 rh.atl rh.fY rh.gY rh.lY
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
