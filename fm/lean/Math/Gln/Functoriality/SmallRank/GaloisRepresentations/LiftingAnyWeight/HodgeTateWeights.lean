import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.RegularComponent
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Polarisation

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1
open AutomorphyLifting.E.CMTypeWeightTiling
namespace HodgeTatePolarisationCM
variable {l n : ℕ} [Fact l.Prime]

theorem reg_down (hL : CrystallineDistinctWeightsAnyLevel) (hB : AutomorphyLifting.T.BfF) (hT : AutomorphyLifting.T.Tow) (hAt : E.At) (hUp : PolarisedDeformation.K.Up) (hIm : PolarisedDeformation.H.ImUp)
    {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {r : Rep n (Ol l)} (l2 : l ≠ 2) (n1 : 1 < n) (fdK : Fd K)
    (c : IsUnitaryConjSelfDual π) (ra : π.IsRegularAlgebraic) (att : IsAttachedHalfExponent π ι (hf n) r) (big : Big K (red r))
    (sph : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P) :
    ∃ K₁ : Fld, K ≤ K₁ ∧ FiniteDimensional ℚ K₁ ∧ (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal K₁) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
        PadicHodge.D.cris n l K₁ P r ∧ ∃ h, PadicHodge.D.dR n l K₁ P r h ∧ Regular n P h := by
  have lp : l.Prime := Fact.out
  have n0 : 0 < n := by omega
  have hU : π.Unitary := c.1
  obtain ⟨B₀, hB₀⟩ := att.2
  obtain ⟨p, hpl, pp⟩ := Nat.exists_infinite_primes (l + 1)
  have pl : p ≠ l := by omega
  obtain ⟨Bs, hBs⟩ : ∃ Bs : Finset ℕ, Bs = insert p (B₀.erase l) := ⟨_, rfl⟩
  have lB : l ∉ Bs := by simp [hBs, pl.symm]
  have pB : p ∈ Bs := by simp [hBs]
  obtain ⟨Z, hZ⟩ : ∃ Z : Set (Ideal Zb), Z = {Q | Q.IsMaximal ∧ ¬ Off Bs Q} := ⟨_, rfl⟩
  have mZ : ∀ {Q}, Q ∈ Z ↔ Q.IsMaximal ∧ ¬ Off Bs Q := fun {Q} => by rw [hZ]; rfl
  obtain ⟨X₀, fX₀, gX, KX, rX₀, -, up⟩ := hIm l n K r fdK att.1
  have gX' : GalOver (kp K) X₀ := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  obtain ⟨K₂, t2, -, dj2, bf2, lc2⟩ := (hB l n K lp).2.2 X₀ fdK fX₀ gX'
  have le2 : K ≤ K₂ := le_of_fieldTower₃ t2
  have : FiniteDimensional ℚ K₂ := bf2.fd.1.fd
  have : NumberField K₂ := nf K₂
  obtain ⟨imE, -, irL⟩ := up X₀ K₂ le_rfl le2 dj2
  have big2 : Big K₂ (red r) := ⟨irL big.1, imE ▸ big.2.1, fun h z hz => le2 (big.2.2 h z hz)⟩
  obtain ⟨K₁, t1, f1, tz, tl, bg1, -⟩ := hT l n K₂ X₀ r Bs {l} bf2.fd (att.1.mono (Gal_anti le2)) fX₀
    (Finset.disjoint_singleton_right.2 lB)
  replace bg1 := bg1 big2
  have : FiniteDimensional ℚ K₁ := f1.1.fd
  have : NumberField K₁ := nf K₁
  have zl : ∀ Q ∈ Z, (l : Zb) ∉ Q := fun Q h hl => by
    obtain ⟨hQ, ho⟩ := mZ.1 h
    apply ho
    intro q hq qp m
    exact OddStepExactWeights.two_primes hQ qp lp (fun e => lB (e ▸ hq)) m hl
  have dvZ : IsSplitPlaceSetAwayFromEll l K₁ Z := ⟨fun Q h => (mZ.1 h).1, fun Q h => (tz Q (mZ.1 h).1 (mZ.1 h).2).1, zl,
    ⟨Bs, fun Q h => (mZ.1 h).2⟩, fun Q h g _ => mZ.2 ⟨WeilDeligneTheory.max_smul _ (mZ.1 h).1, fun o => (mZ.1 h).2
      fun q hq qp m => o q hq qp (nat_mem_smul.2 m)⟩⟩
  have zne : Z.Nonempty := by
    obtain ⟨Q₀, h0, h1⟩ := exists_over pp
    exact ⟨Q₀, mZ.2 ⟨h0, fun o => o p pB pp h1⟩⟩
  have sphZ : ∀ Q : Ideal Zb, Q.IsMaximal → Q ∉ Z → Sph π Q := fun Q hQ hz => by
    by_cases hl : (l : Zb) ∈ Q
    · exact sph Q hQ hl
    · have o : Off Bs Q := by
        by_contra z
        exact hz (mZ.2 ⟨hQ, z⟩)
      exact (hB₀ Q hQ fun q hq qp m => o q (by
        rw [hBs]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun e => hl (e ▸ m), hq⟩)) qp m).1
  have trivZ : ∀ Q ∈ Z, ∀ g ∈ loc K₁ Q, red r g = 1 := fun Q h g hg =>
    rX₀ g ((tz Q (mZ.1 h).1 (mZ.1 h).2).2 hg)
  have tK : FieldTower₃ K K₁ := t2.trans t1
  have leK : K ≤ K₁ := le_of_fieldTower₃ tK
  have atK := (hAt l n K ι π (hf n) r).2 n0 hU att
  have gL : Irr (Gal K₁) (gen r) := TensorProductLifting.irr_gen (bg1.1.mono inf_le_left)
  obtain ⟨πL, uL, bc⟩ := atK.2.2.2.2.2.2 K₁ tK gL
  obtain ⟨-, uC, -, -, -, -, uP⟩ := hUp n K K₁ π πL fdK tK hU uL bc
  have aL : IsAttachedHalfExponent πL ι (hf n) r := (atK.1 K₁ πL leK).1 bc
  have raL : πL.IsRegularAlgebraic := AutomorphyLifting.LiftingFieldLattice.regularAlgebraic_baseChange_of_tower hUp fdK tK hU uL bc ra
  have sphL : ∀ Q : Ideal Zb, Q.IsMaximal → Q ∉ Z → Sph πL Q := fun Q hQ h => (uP Q).2.1 (sphZ Q hQ h)
  have rgL : Rg πL := ⟨n1, f1, uC c, raL, fun Q hQ => by
    by_cases h : Q ∈ Z
    · exact Or.inl (dvZ.spl Q h)
    · exact Or.inr (sphL Q hQ h)⟩
  have bf1 : IsDefiniteUnitaryBaseField l n K₁ := (hB l n K₂ lp).1 K₁ bf2 t1
  refine ⟨K₁, leK, inferInstance, fun P m z x hx => ?_, fun P m z =>
    hL l n K₁ ι πL r Z l2 rgL bf1 aL bg1 dvZ zne trivZ sphL P m z⟩
  exact (tl P m fun o => o l (by simp) lp z).2 ⟨hx.1, lc2 P m z hx⟩

end HodgeTatePolarisationCM
open HodgeTatePolarisationCM

theorem htW (hL : CrystallineDistinctWeightsAnyLevel) (hW : LiftWF) (hM : LiftMF) (hU : E.T.UpF) (hB : AutomorphyLifting.T.BfF) (hT : AutomorphyLifting.T.Tow) (hAt : E.At)
    (hG : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) (hUp : PolarisedDeformation.K.Up) (hIm : PolarisedDeformation.H.ImUp) (hV : TotallyRealFunctoriality.V4) : HtW := by
  intro n
  obtain ⟨C, hC⟩ := hM n
  refine ⟨C, fun l _ K _ _ ι π r wt n1 nd c w att big fi sph P₀ m₀ l₀ => ?_⟩
  have n0 : 0 < n := by omega
  have l2 : l ≠ 2 := fun e => nd (e ▸ dvd_mul_right 2 n)
  have ra : π.IsRegularAlgebraic := ⟨wt, w⟩
  have L : IsPolarisedLift K r r := liftingHypotheses_self hG n0 c ra att big
  obtain ⟨B, hBq⟩ := hU l n K ι π r r n1 c ra att L
  obtain ⟨Q, hQ, -⟩ := hV K B (.inr inferInstance)
  obtain ⟨fd, le, L', sp, π', c', ra', a', -, sp'⟩ := hBq Q hQ
  obtain ⟨K₁, le1, f1, lc, key⟩ := reg_down hL hB hT hAt hUp hIm l2 n1 fd c' ra' a' L'.big
    fun P m z => sp' P m z (sph P m z)
  have leK : K ≤ K₁ := le.trans le1
  have : NumberField K₁ := nf K₁
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  have fK : FiniteDimensional ℚ K := inferInstance
  have lKL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ loc K₁ P := fun P m z x hx =>
    ⟨hx.1, lc P m z ⟨hx.1, sp P m z hx⟩⟩
  have down : ∀ P : Ideal Zb, ∃ h : HodgeTateWeightFamily l, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.D.cris n l K P r ∧ PadicHodge.D.dR n l K P r h ∧ Regular n P h ∧ PadicHodge.D.cris n l K₁ P r := fun P => by
    by_cases hP : P.IsMaximal ∧ (l : Zb) ∈ P
    · obtain ⟨m, z⟩ := hP
      obtain ⟨cr, h, d, rg⟩ := key P m z
      have res := Lw.res n l K₁ K P r r ⟨f1, m, z⟩ ⟨fK, m, z⟩ (lKL P m z)
        (att.1.mono (loc_le.trans (Gal_anti leK))) (att.1.mono loc_le) (.refl _ _)
      exact ⟨h, fun _ _ => ⟨res.1 cr, res.2 h d, rg, cr⟩⟩
    · exact ⟨0, fun m z => (hP ⟨m, z⟩).elim⟩
  choose H hH using down
  obtain ⟨pj, hpj⟩ : ∃ pj : (Qb →+* Ql l) → Ideal Zb, pj = fun j => Classical.epsilon fun P => Induces j P := ⟨_, rfl⟩
  have pj_eq : ∀ {j : Qb →+* Ql l} {P : Ideal Zb}, Induces j P → pj j = P := fun {j P} hj => by
    have s : Induces j (pj j) := by
      rw [hpj]
      exact Classical.epsilon_spec (p := fun P => Induces j P) ⟨P, hj⟩
    ext x
    rw [s x, hj x]
  obtain ⟨h, hh⟩ : ∃ h : HodgeTateWeightFamily l, h = fun j => H (pj j) j := ⟨_, rfl⟩
  have h_eq : ∀ {j : Qb →+* Ql l} {P : Ideal Zb}, Induces j P → h j = H P j := fun {j P} hj => by
    rw [hh]
    exact congrArg (fun X => H X j) (pj_eq hj)
  have all : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.D.IsPotentiallyCrystalline₂ K P r ∧ PadicHodge.D.dR n l K P r h ∧ Regular n P h := fun P m z => by
    obtain ⟨-, d, rg, cr⟩ := hH P m z
    refine ⟨⟨K₁, leK, f1, cr⟩, (Lw.uniq n l K P r (H P) h ⟨fK, m, z⟩ (att.1.mono loc_le) d).2
      fun j hj => (h_eq hj).symm, fun j hj => ?_⟩
    rw [h_eq hj]
    exact rg j hj
  obtain ⟨π₁, c₁, -, iH, a₁⟩ : ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π₁ h ∧ IsAttachedHalfExponent π₁ ι (hf n) r := by
    rcases fi with fi | ⟨lC, ix⟩
    · exact hW l n K ι π r r h n1 nd c ra att L fi all
    · exact hC l K ι π r r h lC n1 ix c ra att L all
  obtain rfl : π₁ = π := ((hAt l n K ι π (hf n) r).2 n0 c.1 att).2.2.2.2.2.1 π₁ c₁.1 a₁
  have e : h = fun j => Finset.univ.val.map fun i : Fin n =>
      wt (ι.toRingHom.comp (j.comp (algebraMap K Qb))) i + (n - 1 - i.val : ℕ) := funext fun j => ht_eq w iH j
  obtain ⟨cr, -, -, -⟩ := hH P₀ m₀ l₀
  exact ⟨cr, e ▸ (all P₀ m₀ l₀).2.1⟩

end AutomorphyLifting.X
