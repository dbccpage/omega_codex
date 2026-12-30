import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.DihedralCosetSpan
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.HarrisTrick
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalDescent

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.Y
open AutomorphyLifting.E AutomorphyLifting.X
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open AutomorphyLifting.X.HarrisStepWeightArithmetic PolarisedDeformation.mh1

theorem TensorTrivialOnNormalPart.hsD' (hL : L1W) (hH : ExactWeightsOddStep) (hB : DihedralFillerPair) (hI : AbelianAutomorphicInductionAnyWeight) (hU : UninductionAnyWeight) (hW : WtEx) (hC : CrystallineWeightBounds)
    (hBf : AutomorphyLifting.T.BfF) (hG : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hAt : AutomorphyLifting.E.At) (hD : AutomorphyLifting.E.TowerDescentEveryRank) (hUp : PolarisedDeformation.K.Up) (_hLo : PolarisedDeformation.K.Lo)
    (hFl : PolarisedDeformation.K.Fl) (hSp : PolarisedDeformation.da.Sp) : HsD := by
  intro l n s _ K _ ι h π r R S
  have lp : l.Prime := Fact.out
  have n1 : 1 < n := S.rg.one
  have n0 : 0 < n := by omega
  have s0 : 0 < s := S.odd.pos
  have fdK : Fd K := S.rg.fd
  have cs : IsUnitaryConjSelfDual π := S.rg.conjSelfDual₂
  have hUa : π.Unitary := cs.1
  have tg := S.tgt
  have l2 : l ≠ 2 := S.two
  obtain ⟨n', nn, ln'⟩ := S.nd
  have bigr : Big K (red r) := CrystallineTwistWeights.big_iso tg.iso S.big
  have irK : Irr (Gal K) (gen r) := TensorProductLifting.irr_gen (bigr.1.mono inf_le_left)
  have irR : Irr (Gal K) (gen R) := TensorProductLifting.irr_gen (S.big.1.mono inf_le_left)
  have cm : AutomorphyLifting.E.LocalGlobalCompatibleEveryRank π ι r := (hG l n K ι π n0 fdK cs S.rg.ra).2 r S.attachedHarrisRep (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ irK)
  obtain ⟨a, ha⟩ : ∃ a : ℤ, 2 * a = (n - 1) * (1 - s) := by
    obtain ⟨k, hk⟩ := S.odd
    exact ⟨-((n : ℤ) - 1) * k, by rw [hk]; push_cast; ring⟩
  have cr := hH l n s a K ι π r l2 S.odd S.ns ha S.bs S.rg S.ap (fun P m _ => S.sph P m) S.attachedHarrisRep bigr
  obtain ⟨Φ, hΦ⟩ := CMTypeTargetWeight.exists_isPlaceCMType_of_split (l := l) hFl fdK fun P m hl => (S.bf.ell P m hl).1
  obtain ⟨e', he'⟩ := CMTypeWeightTiling.ex_e (n := n) (s := n) n0 (Nat.even_mul_succ_self n)
  obtain ⟨L, M, Mt, L₂, _, _, σ, θ, W, χt, T₁, tL, har, st, har2, ine, hred, hb, r₁, t₁, c₁, ell, sim⟩ :=
    hB l n n' e' (fun b => cond b (fun _ => (Multiset.range n).map fun j : ℕ => a + s * j) h) Φ K ι
      (fun b => cond b r R) l2 nn hΦ ln'
      (fun b => by
        cases b
        · exact hW l n K R h n0 fdK.1 tg.rep irR tg.pol fun P m hl => (S.ht P m hl).2.1
        · exact hW l n K r _ n0 fdK.1 S.attachedHarrisRep.1 irK cm.1 fun P m hl => (cr P m hl).2)
      fdK (fun b => by cases b; exacts [tg.rep, S.attachedHarrisRep.1])
      (fun b P hP hl => by
        cases b
        · exact ⟨(S.ht P hP hl).1, (S.ht P hP hl).2.1⟩
        · exact cr P hP hl)
      (fun b => by cases b; exacts [S.big, bigr])
  have fL := har.fdL
  have fL₂ := har2.fdL
  have fLd : FiniteDimensional ℚ L := fL.1.fd
  have fLd₂ : FiniteDimensional ℚ L₂ := fL₂.1.fd
  have : NumberField L := nf L
  have : NumberField L₂ := nf L₂
  have leL := le_of_fieldTower₃ tL
  have t12 : FieldTower₃ L L₂ := Relation.ReflTransGen.single ⟨2, st⟩
  have leL2 : L ≤ L₂ := le_of_fieldTower₃ t12
  have tL₂ : FieldTower₃ K L₂ := tL.trans t12
  have leK₂ := leL.trans leL2
  have leMt : Gal Mt ≤ Gal L₂ := har.cap ▸ inf_le_right
  let y : (Qb →+* Ql l) → ℤ := fun τ => sw Φ τ 0 (2 * e' - (n - 1 : ℕ))
  have filF : AuxiliaryInducedCharacterData L₂ Mt Mt L₂ σ ι e' (fun τ => (h τ).map (· + y τ)) ∅ (θ false) (W false) (χt false) := (hb false).1
  have filT : AuxiliaryInducedCharacterData L₂ Mt Mt L₂ σ ι e' (fun τ => ((fun _ => (Multiset.range n).map fun j : ℕ => a + s * j : HodgeTateWeightFamily l) τ).map
      (· + y τ)) ∅ (θ true) (W true) (χt true) := (hb true).1
  have irM : Irr (Gal Mt) (gen r) := TensorProductLifting.irr_gen (hb true).2.1
  have irRM : Irr (Gal Mt) (gen R) := TensorProductLifting.irr_gen (hb false).2.1
  have atK := (hAt l n K ι π (hf n) r).2 n0 hUa S.attachedHarrisRep
  obtain ⟨π₂, u2, bc⟩ := atK.2.2.2.2.2.2 L₂ tL₂ (irM.mono leMt)
  obtain ⟨-, csL, uI, -, -, -, uP⟩ := hUp n K L₂ π π₂ fdK tL₂ hUa u2 bc
  have aL : IsAttachedHalfExponent π₂ ι (hf n) r := (atK.1 L₂ π₂ leK₂).1 bc
  have raL : π₂.IsRegularAlgebraic := LiftingFieldLattice.regularAlgebraic_baseChange_of_tower hUp fdK tL₂ hUa u2 bc S.rg.ra
  have nd : ∀ φ, (multisetSumset (π₂.inf (rsC L₂ φ)) (wD ι e' (fun τ => (h τ).map (· + y τ)) φ)).Nodup := fun φ => by
    obtain ⟨P, m, hl, ind⟩ := exI (ι.symm.toRingHom.comp φ)
    rw [uI φ, S.ap, dualWeights_shift]
    exact nodup_sum s0 _ _ ((S.ht P m hl).2.2 _ ind).1 (S.harrisWeightSubLt _)
  obtain ⟨Bk, csB, raB, infB, aB, sB⟩ := hI l n n e' L₂ Mt σ ι _ (θ false) (W false) (χt false) π₂ r har2 filF n0
    (csL cs) raL aL he' nd irM
  have sphB : ∀ P : Ideal Zb, P.IsMaximal → Sph Bk P := fun P m => (sB P m).1 ((uP P).2.1 (S.sph P m))
  have N1 : 1 < n * n := Nat.lt_of_lt_of_le n1 (Nat.le_mul_of_pos_right _ n0)
  have N0 : 0 < n * n := by omega
  have bT : Big L (red (tn r (W false))) := ((hb true).2.2.2.2.2 false).1
  have h3 : n - 1 + 2 * e' = n * n - 1 := by omega
  have polarisedCondition : IsPolarisedOnTraces₂ (n - 1) (kp L) L (eps l) (gen r) := mt1.polarisation_of_le fdK.1 fL.1 leL cm.1
  have polR : IsPolarisedOnTraces₂ (n - 1) (kp L) L (eps l) (gen R) := mt1.polarisation_of_le fdK.1 fL.1 leL tg.pol
  have pF : Pol (kp L) L (eps l) (gen (tn r (W false))) := by
    have := mt1.polarisation_tensor₂ polarisedCondition (hb false).2.2.2.1
    rwa [h3] at this
  have pT : Pol (kp L) L (eps l) (gen (tn R (W true))) := by
    have := mt1.polarisation_tensor₂ polR (hb true).2.2.2.1
    rwa [h3] at this
  have rF : IsRep (Gal L) (W false) := (hb false).2.2.1
  have rT : IsRep (Gal L) (W true) := (hb true).2.2.1
  have aeF : UnrAe L (tn r (W false)) := ⟨{l}, fun P hP off g hg => mt1.tensor_eq_one_of_eq_one₂ _ _ _
    (((cm.2 P hP (off l (by simp) lp)).1 (S.sph P hP)).1 g ⟨hg.1, Gal_anti leL hg.2⟩)
    ((hb false).2.2.2.2.1 P hP (off l (by simp) lp) g hg)⟩
  obtain ⟨B', cB', raB', bcB, aB', -⟩ := hD l (n * n) L L₂ ι Bk (tn r (W false)) N1 fL t12 csB raB
    (mt1.isRep_tensor₂ (S.attachedHarrisRep.1.mono (Gal_anti leL)) rF) aeF pF (TensorProductLifting.irr_gen ((hb true).2.2.2.2.2 false).2) aB
  obtain ⟨-, -, uI2, -⟩ := hUp (n * n) L L₂ B' Bk fL t12 cB'.1 csB.1 bcB
  have sB' : ∀ P : Ideal Zb, P.IsMaximal → Sph B' P := fun P m =>
    PolarisedDeformation.kb2.sd hSp (n * n) 2 L L₂ B' Bk P st cB'.1 csB.1 bcB ((ine P m).trans leMt) (sphB P m)
  obtain ⟨wt, wB⟩ := id raB'
  obtain ⟨lo, hi, box⟩ := hC l (n * n) L ι wt
  have tgt : Tgt L (tn R (W true)) (tn r (W false)) ∅ :=
    ⟨mt1.isRep_tensor₂ (tg.rep.mono (Gal_anti leL)) rT, pT,
      mh1.iso_reduction_tensorRep (tg.iso.mono (Gal_anti leL)) (TensorProductLifting.Iso.of_eq fun g h => (hred g h).symm),
      fun P hP h hl g hg => mt1.tensor_eq_one_of_eq_one₂ _ _ _ (tg.unr P hP (by simp) hl g ⟨hg.1, Gal_anti leL hg.2⟩)
        ((hb true).2.2.2.2.1 P hP hl g hg)⟩
  obtain ⟨B₃, c3, w3, a3⟩ := hL l (n * n) L ι wt B' (tn r (W false)) T₁ lo hi l2
    ⟨N1, fL, cB', raB', fun P m => .inr (sB' P m)⟩ wB ((hBf l (n * n) K lp).1 L S.bf tL) aB' bT sB' ⟨r₁, t₁, c₁⟩
    (fun B σ rg w a' lift sl P hP hl => box B σ N1 rg.conjSelfDual₂ w a'
      ((bT.1.mono inf_le_left).iso (TensorProductLifting.Iso.of_eq fun g hg => (lift.2 g hg).symm)) P (r₁.1 P hP) hl (sl P (r₁.1 P hP) hl))
    _ tgt sim
  have atL := (hAt l (n * n) L ι B₃ (hf (n * n)) (tn R (W true))).2 N0 c3.1 a3
  obtain ⟨B₄, u4, bc4⟩ := atL.2.2.2.2.2.2 L₂ t12 (TensorProductLifting.irr_gen ((hb false).2.2.2.2.2 true).2)
  obtain ⟨-, cs4, uI4, -⟩ := hUp (n * n) L L₂ B₃ B₄ fL t12 c3.1 u4 bc4
  have a4 : IsAttachedHalfExponent B₄ ι (hf (n * n)) (tn R (W true)) := (atL.1 L₂ B₄ leL2).1 bc4
  have ra4 : B₄.IsRegularAlgebraic := LiftingFieldLattice.regularAlgebraic_baseChange_of_tower hUp fL t12 c3.1 u4 bc4 ⟨wt, w3⟩
  have ae : UnrAe L₂ R := ⟨{l}, fun P hP off g hg =>
    tg.unr P hP (by simp) (off l (by simp) lp) g ⟨hg.1, Gal_anti leK₂ hg.2⟩⟩
  obtain ⟨Ψ, cΨ, rΨ, aΨ, iΨ⟩ := hU l n n e' L₂ Mt σ ι _ (θ true) (W true) (χt true) B₄ R har2 filT n0 he'
    (cs4 c3) ra4 a4 (tg.rep.mono (Gal_anti leK₂)) ae irRM
  refine ⟨Mt, ‹_›, Ψ, tL₂.trans har2.twr, (hb false).2.1, cΨ, rΨ, fun φ => ?_, aΨ⟩
  have e1 := iΨ φ
  rw [uI4 φ, (w3 _).2.trans (wB _).2.symm, ← uI2 φ, infB φ, uI φ, S.ap, dualWeights_shift,
    dualWeights_shift ι e' (fun _ => _) y φ] at e1
  exact cancel n0 s0 ha _ _ _ e1

end AutomorphyLifting.Y
