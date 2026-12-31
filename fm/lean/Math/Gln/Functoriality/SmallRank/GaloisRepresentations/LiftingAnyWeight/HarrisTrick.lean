import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.WeightArithmetic
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CMTypesWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.HarrisIrreducibility
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.ParahoricLevels
section
open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
namespace HarrisStepWeightArithmetic
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1
variable {l : ℕ} [Fact l.Prime]

omit [Fact l.Prime] in
lemma sl (g : G) : g • (l : Zb) = l := map_natCast (MulSemiringAction.toRingHom G Zb g) l

lemma exI (j : Qb →+* Ql l) : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P ∧ LocalLiftingRing.Induces j P := by
  obtain ⟨P₀, h0, h1⟩ := exists_over (Fact.out : l.Prime)
  obtain ⟨j₀, hj⟩ := _root_.TameTaylorWilesSystems.FontaineLaffailleLifts.ex_j (k := ⊥) (l := l) ⟨inferInstance, h0, h1⟩
  obtain ⟨g, e⟩ := PolarisedDeformation.th2.emb_conj j₀ j
  refine ⟨g⁻¹ • P₀, WeilDeligneTheory.max_smul _ h0, ?_, PolarisedDeformation.th2.induces_smul e hj⟩
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, sl]
  exact h1

lemma dualWeights_shift (ι : Ql l ≃+* ℂ) (e : ℕ) (w : HodgeTateWeightFamily l) (y : (Qb →+* Ql l) → ℤ) (φ : Qb →+* ℂ) :
    wD ι e (fun τ => (w τ).map (· + y τ)) φ = (w (ι.symm.toRingHom.comp φ)).map
      fun x : ℤ => (((e : ℤ) - y (ι.symm.toRingHom.comp φ) : ℤ) : ℂ) - (x : ℂ) := by
  simp only [wD, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp]
  push_cast
  ring

structure Mid {n : ℕ} {K : Fld} [NumberField K] (L M : Fld) [NumberField L] (ι : Ql l ≃+* ℂ) (U : Set (Ideal Zb))
    (π : Cusp K (Fin n)) (r R Wf Wt : Rep n (Ol l)) (B : Cusp L (Fin (n * n))) (wt : (L →+* ℂ) → Fin (n * n) → ℤ)
    (T₁ : Finset (Ideal Zb)) (lo hi : ℤ) : Prop where
  tw : FieldTower₃ K L
  dj : LinearlyDisjointFromGalois K L (cyc l)
  ine : ∀ P ∈ U, Ine P ⊓ Gal K ≤ Gal L
  rF : IsRep (Gal L) Wf
  rT : IsRep (Gal L) Wt
  uF : ∀ P ∈ U, Unram L P Wf ∧ ∀ g ∈ loc L P, red Wf g = 1
  uT : ∀ P ∈ U, Unram L P Wt ∧ ∀ g ∈ loc L P, red Wt g = 1
  rg : Rg B
  wB : B.Wt wt
  bf : IsDefiniteUnitaryBaseField l (n * n) L
  attachedTensor₃ : IsAttachedHalfExponent B ι (hf (n * n)) (tn r Wf)
  big : Big L (red (tn r Wf))
  sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → Sph B P
  par : ∀ P ∈ U, ∀ t (β : Fin t → ℕ), HasParahoricFixedVector π P β → HasParahoricFixedVector B P fun j => n * β j
  rl : IsRepresentativesOverEll l L T₁
  box : CongruentFormsCrystallineInBox L ι wt (red (tn r Wf)) T₁ lo hi
  tgt : Tgt L (tn R Wt) (tn r Wf) U
  sim : ∀ Q ∈ T₁, simB PadicHodge.D (n * n) l L Q (tn R Wt) (tn r Wf)

theorem common (hH : ExactWeightsOddStep) (hB : HarrisFillerPairAnyWeight) (hI : AbelianAutomorphicInductionAnyWeight) (hU : UninductionAnyWeight) (hW : WtEx) (hC : CrystallineWeightBounds) (hBf : AutomorphyLifting.T.BfF)
    (hG : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hAt : E.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hFl : PolarisedDeformation.K.Fl) {n s : ℕ} {K : Fld} [NumberField K]
    {ι : Ql l ≃+* ℂ} {h : HodgeTateWeightFamily l} {π : Cusp K (Fin n)} {r R : Rep n (Ol l)} {U : Set (Ideal Zb)}
    (S : Sw K ι s h π r R U)
    (step : ∀ (L M : Fld) [NumberField L] [NumberField M] (Wf Wt : Rep n (Ol l)) (B : Cusp L (Fin (n * n))) wt T₁ lo hi,
      Mid L M ι U π r R Wf Wt B wt T₁ lo hi →
      ∃ B₂ : Cusp L (Fin (n * n)), IsUnitaryConjSelfDual B₂ ∧ B₂.Wt wt ∧ IsAttachedHalfExponent B₂ ι (hf (n * n)) (tn R Wt)) :
    SwO K ι h R := by
  have lp : l.Prime := Fact.out
  have n1 : 1 < n := S.rg.one
  have n0 : 0 < n := by omega
  have s0 : 0 < s := S.odd.pos
  have fdK : Fd K := S.rg.fd
  have cs : IsUnitaryConjSelfDual π := S.rg.conjSelfDual₂
  have hUa : π.Unitary := cs.1
  have tg := S.tgt
  have l2 : l ≠ 2 := fun e => S.nd (e ▸ dvd_mul_right 2 n)
  have ln : ¬ l ∣ n := fun d => S.nd (d.mul_left 2)
  have bigr : Big K (red r) := CrystallineTwistWeights.big_iso tg.iso S.big
  have irK : Irr (Gal K) (gen r) := TensorProductLifting.irr_gen (bigr.1.mono inf_le_left)
  have irR : Irr (Gal K) (gen R) := TensorProductLifting.irr_gen (S.big.1.mono inf_le_left)
  have cm : AutomorphyLifting.E.LocalGlobalCompatibleEveryRank π ι r := (hG l n K ι π n0 fdK cs S.rg.ra).2 r S.att (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ irK)
  obtain ⟨a, ha⟩ : ∃ a : ℤ, 2 * a = (n - 1) * (1 - s) := by
    obtain ⟨k, hk⟩ := S.odd
    exact ⟨-((n : ℤ) - 1) * k, by rw [hk]; push_cast; ring⟩
  have sphl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P := fun P m hl =>
    S.sph P m fun hP => S.dv.ne P hP hl
  have cr := hH l n s a K ι π r l2 S.odd S.ns ha S.bs S.rg S.ap sphl S.att bigr
  obtain ⟨Φ, hΦ⟩ := CMTypeTargetWeight.exists_isPlaceCMType_of_split (l := l) hFl fdK fun P m hl => (S.bf.ell P m hl).1
  obtain ⟨e', he'⟩ := CMTypeWeightTiling.ex_e (n := n) (s := n) n0 (Nat.even_mul_succ_self n)
  obtain ⟨L, M, _, σ, θ, W, χ, T₁, tL, dj, har, zz, hred, hb, r₁, t₁, c₁, ell, sim⟩ :=
    hB l n e' (fun b => cond b (fun _ => (Multiset.range n).map fun j : ℕ => a + s * j) h) Φ U K ι
      (fun b => cond b r R) n0 S.dv hΦ ln
      (fun b => by
        cases b
        · exact hW l n K R h n0 fdK.1 tg.rep irR tg.pol fun P m hl => (S.ht P m hl).2.1
        · exact hW l n K r _ n0 fdK.1 S.att.1 irK cm.1 fun P m hl => (cr P m hl).2)
      fdK (fun b => by cases b; exacts [tg.rep, S.att.1])
      (fun b P hP hl => by
        cases b
        · exact ⟨(S.ht P hP hl).1, (S.ht P hP hl).2.1⟩
        · exact cr P hP hl)
      (fun b => by cases b; exacts [S.big, bigr])
  have fL := har.fdL
  have fLd : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := nf L
  have leL := le_of_fieldTower₃ tL
  have leML : Gal M ≤ Gal L := Gal_anti har.le
  let y : (Qb →+* Ql l) → ℤ := fun τ => sw Φ τ 0 (2 * e' - (n - 1 : ℕ))
  have filF : AuxiliaryInducedCharacterData L M M L σ ι e' (fun τ => (h τ).map (· + y τ)) ∅ (θ false) (W false) (χ false) := (hb false).1
  have filT : AuxiliaryInducedCharacterData L M M L σ ι e' (fun τ => ((fun _ => (Multiset.range n).map fun j : ℕ => a + s * j : HodgeTateWeightFamily l) τ).map
      (· + y τ)) ∅ (θ true) (W true) (χ true) := (hb true).1
  have irM : Irr (Gal M) (gen r) := TensorProductLifting.irr_gen (hb true).2.1
  have irRM : Irr (Gal M) (gen R) := TensorProductLifting.irr_gen (hb false).2.1
  have atK := (hAt l n K ι π (hf n) r).2 n0 hUa S.att
  obtain ⟨πL, uL, bc⟩ := atK.2.2.2.2.2.2 L tL (irM.mono leML)
  obtain ⟨-, csL, uI, -, -, -, uP⟩ := hUp n K L π πL fdK tL hUa uL bc
  have aL : IsAttachedHalfExponent πL ι (hf n) r := (atK.1 L πL leL).1 bc
  have raL : πL.IsRegularAlgebraic := LiftingFieldLattice.regularAlgebraic_baseChange_of_tower hUp fdK tL hUa uL bc S.rg.ra
  have nd : ∀ φ, (multisetSumset (πL.inf (rsC L φ)) (wD ι e' (fun τ => (h τ).map (· + y τ)) φ)).Nodup := fun φ => by
    obtain ⟨P, m, hl, ind⟩ := exI (ι.symm.toRingHom.comp φ)
    rw [uI φ, S.ap, dualWeights_shift]
    exact nodup_sum s0 _ _ ((S.ht P m hl).2.2 _ ind).1 (S.weightSubLt _)
  obtain ⟨Bk, csB, ⟨wt, wB⟩, infB, aB, sB⟩ := hI l n n e' L M σ ι _ (θ false) (W false) (χ false) πL r har filF n0
    (csL cs) raL aL he' nd irM
  obtain ⟨lo, hi, box⟩ := hC l (n * n) L ι wt
  have N1 : 1 < n * n := Nat.lt_of_lt_of_le n1 (Nat.le_mul_of_pos_right _ n0)
  have bT : Big L (red (tn r (W false))) := (hb true).2.2 false
  have h3 : n - 1 + 2 * e' = n * n - 1 := by omega
  have polarisedCondition : IsPolarisedOnTraces₂ (n - 1) (kp L) L (eps l) (gen r) := mt1.polarisation_of_le fdK.1 fL.1 leL cm.1
  have polR : IsPolarisedOnTraces₂ (n - 1) (kp L) L (eps l) (gen R) := mt1.polarisation_of_le fdK.1 fL.1 leL tg.pol
  have pT : Pol (kp L) L (eps l) (gen (tn R (W true))) := by
    have := mt1.polarisation_tensor₂ polR filT.pol
    rwa [h3] at this
  have sphB : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → Sph Bk P := fun P m hP =>
    (sB P m).1 ((uP P).2.1 (S.sph P m hP))
  have mid : Mid L M ι U π r R (W false) (W true) Bk wt T₁ lo hi :=
    { tw := tL, dj := dj, ine := fun P hP => (zz P hP).1, rF := filF.rep, rT := filT.rep
      uF := fun P hP => ⟨(filF.out P (S.dv.max P hP) (by simp)).2.2 (S.dv.ne P hP), (zz P hP).2.2 false⟩
      uT := fun P hP => ⟨(filT.out P (S.dv.max P hP) (by simp)).2.2 (S.dv.ne P hP), (zz P hP).2.2 true⟩
      rg := ⟨N1, fL, csB, ⟨wt, wB⟩, fun P m => by
        by_cases hP : P ∈ U
        · exact .inl ((uP P).1 (S.dv.spl P hP))
        · exact .inr (sphB P m hP)⟩
      wB := wB, bf := (hBf l (n * n) K lp).1 L S.bf tL, attachedTensor₃ := aB, big := bT, sph := sphB
      par := fun P hP t β f => (sB P (S.dv.max P hP)).2 (zz P hP).2.1 t β
        ((((uP P).2.2.2.2.1 ((hLo n K π P n0 fdK hUa).2.2.2.2.2.1 t β f)).1 t β).1 f)
      rl := ⟨r₁, t₁, c₁⟩
      box := fun B σ rg w a' lift sl P hP hl => box B σ N1 rg.conjSelfDual₂ w a'
        ((bT.1.mono inf_le_left).iso (TensorProductLifting.Iso.of_eq fun g hg => (lift.2 g hg).symm)) P (r₁.1 P hP) hl (sl P (r₁.1 P hP) hl)
      tgt := ⟨mt1.isRep_tensor₂ (tg.rep.mono (Gal_anti leL)) filT.rep, pT,
        mh1.iso_reduction_tensorRep (tg.iso.mono (Gal_anti leL)) (TensorProductLifting.Iso.of_eq fun g h => (hred g h).symm),
        fun P hP h hl g hg => mt1.tensor_eq_one_of_eq_one₂ _ _ _ (tg.unr P hP h hl g ⟨hg.1, Gal_anti leL hg.2⟩)
          ((filT.out P hP (by simp)).2.2 hl g hg)⟩
      sim := sim }
  obtain ⟨B₂, c2, w2, a2⟩ := step L M (W false) (W true) Bk wt T₁ lo hi mid
  obtain ⟨Bd, hBd⟩ := S.dv.fin
  have ae : UnrAe L R := ⟨insert l Bd, fun P hP off g hg =>
    tg.unr P hP (fun u => hBd P u fun p hp => off p (Finset.mem_insert_of_mem hp))
      (off l (by simp) lp) g ⟨hg.1, Gal_anti leL hg.2⟩⟩
  obtain ⟨Ψ, cΨ, rΨ, aΨ, iΨ⟩ := hU l n n e' L M σ ι _ (θ true) (W true) (χ true) B₂ R har filT n0 he'
    c2 ⟨wt, w2⟩ a2 (tg.rep.mono (Gal_anti leL)) ae irRM
  refine ⟨M, ‹_›, Ψ, tL.trans har.twr, (hb false).2.1, cΨ, rΨ, fun φ => ?_, aΨ⟩
  have e1 := iΨ φ
  rw [(w2 _).2.trans (wB _).2.symm, infB φ, uI φ, S.ap, dualWeights_shift, dualWeights_shift ι e' (fun _ => _) y φ] at e1
  exact cancel n0 s0 ha _ _ _ e1

end HarrisStepWeightArithmetic
end AutomorphyLifting.X
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open HarrisStepWeightArithmetic PolarisedDeformation.mh1

theorem hsW (hL : L1W) (hH : ExactWeightsOddStep) (hB : HarrisFillerPairAnyWeight) (hI : AbelianAutomorphicInductionAnyWeight) (hU : UninductionAnyWeight) (hW : WtEx) (hC : CrystallineWeightBounds) (hBf : AutomorphyLifting.T.BfF)
    (hG : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hAt : E.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hFl : PolarisedDeformation.K.Fl) : HsW := by
  intro l n s _ K _ ι h π r R S
  have l2 : l ≠ 2 := fun e => S.nd (e ▸ dvd_mul_right 2 n)
  refine common hH hB hI hU hW hC hBf hG hAt hUp hLo hFl S fun L M _ _ Wf Wt B wt T₁ lo hi m => ?_
  exact hL l (n * n) L ι wt B (tn r Wf) T₁ lo hi l2 m.rg m.wB m.bf m.attachedTensor₃ m.big (fun P hP => m.sph P hP (by simp))
    m.rl m.box _ m.tgt m.sim

theorem hsU (hL : L1U) (hH : ExactWeightsOddStep) (hB : HarrisFillerPairAnyWeight) (hI : AbelianAutomorphicInductionAnyWeight) (hU : UninductionAnyWeight) (hW : WtEx) (hC : CrystallineWeightBounds) (hBf : AutomorphyLifting.T.BfF)
    (hG : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hAt : E.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hY : TyT) (hFl : PolarisedDeformation.K.Fl) (hS : BaseChangeAndInduction.Glob) : HsU := by
  intro n
  obtain ⟨C, hC'⟩ := hL (n * n)
  refine ⟨C, ?_⟩
  intro l s _ K _ ι h π r R Y cl idx S ok par er eR
  refine common hH hB hI hU hW hC hBf hG hAt hUp hLo hFl S fun L M _ _ Wf Wt B wt T₁ lo hi m => ?_
  have n0 : 0 < n := by have := S.rg.one; omega
  have N0 : 0 < n * n := Nat.mul_pos n0 n0
  have fdK : Fd K := S.rg.fd
  have cs : IsUnitaryConjSelfDual π := S.rg.conjSelfDual₂
  have leL : K ≤ L := le_of_fieldTower₃ m.tw
  obtain ⟨Y', hU', cl1, cl2⟩ := hY l n n K L Y (red r) n0 fdK m.tw ok m.ine
  have wf := cl1 r Wf S.att.1 (TensorProductLifting.Iso.of_eq fun _ _ => rfl) m.rF m.uF
  have wr := cl1 R Wt S.tgt.rep S.tgt.iso m.rT m.uT
  have kn : IsParahoricFormOfWeight L ι wt B (tn r Wf) Y' :=
    { rg := m.rg, wt := m.wB, bf := m.bf
      idx := by
        rw [← rel_eq (Gal_anti leL) m.dj]
        exact idx
      att := m.attachedTensor₃, big := m.big, ok := wf.1
      sph := fun P hP hn => m.sph P hP (hU' ▸ hn)
      par := fun P' hP' => by
        obtain ⟨P, hP, g, hg, rfl, e, he⟩ := cl2 P' hP'
        have gk : g ∈ Gal (kp K) := Gal_anti fdK.1.le hg
        have inU : P ∈ Y.U K := fun o => o P hP ⟨1, one_mem _, (one_smul _ P).symm⟩
        have f := m.par _ (S.dv.inv P inU g gk) _ _ (kb.parahoricFixed_smul₂ hS n0 cs gk (par P hP))
        rw [show Y'.n (g • P) = fun j => n * Y.n P (e j) from funext he]
        exact parahoricFixed_perm hS N0 e f }
  exact hC' l L ι wt B (tn r Wf) Y' T₁ lo hi cl kn (wf.2 er) m.rl m.box _ (hU' ▸ m.tgt) (wr.2 eR) m.sim

end AutomorphyLifting.X
end
end
