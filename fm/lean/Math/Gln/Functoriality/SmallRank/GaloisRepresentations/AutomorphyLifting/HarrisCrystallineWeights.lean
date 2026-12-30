import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.CrystallineWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting
open PolarisedDeformation PolarisedDeformation.mh1
namespace CrystallineExpectedWeights

lemma map_add_finProdFinEquiv_eq_sumM {R : Type} [AddCommMonoid R] {m k : ℕ} (a : Fin m → R) (b : Fin k → R) :
    (Finset.univ.val.map fun j : Fin (m * k) => a (finProdFinEquiv.symm j).1 + b (finProdFinEquiv.symm j).2) =
      multisetSumset (Finset.univ.val.map a) (Finset.univ.val.map b) := by
  rw [← Multiset.map_univ_val_equiv (finProdFinEquiv : Fin m × Fin k ≃ Fin (m * k)), Multiset.map_map]
  simp only [Function.comp, Equiv.symm_apply_apply, multisetSumset, Multiset.bind_map]
  rw [← Finset.univ_product_univ, Finset.product_val]
  simp only [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.map_map, Function.comp]

lemma wf_tile {m u : ℕ} (s e' : ℕ) (om : Odd m) (ou : Odd u) :
    (Finset.univ.val.map fun j => (((e' : ℤ) - centredProductWeight m u s e' j : ℤ) : ℂ)) = multisetSumset (apM m s) (apM u 1) := by
  rw [← map_neg_eq_arithProgression om, ← map_neg_eq_arithProgression ou, ← map_add_finProdFinEquiv_eq_sumM]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [centredProductWeight]
  push_cast
  ring

lemma sumM_apM_mul_sumM_apM (n u : ℕ) : multisetSumset (apM n (n * u)) (multisetSumset (apM n u) (apM u 1)) = apM (n * (n * u)) 1 := by
  have a := ke.sumset_arithProgression_mul u n 1
  have b := ke.sumset_arithProgression_mul (u * n) n 1
  simp only [one_mul] at a b
  rw [show n * (n * u) = u * n * n by ring, ← b, ← a, mul_comm n u,
    ke.multisetSumset_comm₃ (apM n (u * n)), ke.multisetSumset_comm₃ (apM n u)]

lemma sumM_apM_sumM_apM_mul (n u : ℕ) : multisetSumset (apM n u) (multisetSumset (apM n (n * u)) (apM u 1)) = apM (n * (n * u)) 1 := by
  rw [← sumM_apM_mul_sumM_apM, ← ke.multisetSumset_assoc, ← ke.multisetSumset_assoc, ke.multisetSumset_comm₃ (apM n u)]

end CrystallineExpectedWeights
open CrystallineExpectedWeights CrystallineTwistWeights

theorem T.crystallineExpectedWeightsOddRank_of_baseChange_exists (hL : MinimalLiftingOddRank) (hF : T.HarrisInducedUnramifiedOddRank) (hI : T.OddAbelianInduction) (hA : T.AdequateTensorInduced) (hB : T.BfF) (hG : GaloisRepresentationExistsOddRank)
    (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) (hSim : PolarisedDeformation.K.Sim)
    (hIm : PolarisedDeformation.H.ImUp) (hFl : PolarisedDeformation.K.Fl) : T.CrystallineExpectedWeightsOddRank := by
  intro l n s _ K _ ι π r on n1 oc ls bf conjSelfDual₂ ap sph att bg P hP hlP
  have n0 : 0 < n := on.pos
  have fdK := bf.fd
  have hU := conjSelfDual₂.1
  have lp : l.Prime := Fact.out
  obtain ⟨X, fX, gX, KX, rX, cX, up⟩ := hIm l n K r fdK att.1
  have gX' : GalOver (kp K) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  obtain ⟨T₀, rT, tT, cT⟩ := reps_of hFl fdK.1.tr.1 (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P})
    (B := {l}) fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  obtain ⟨e', he'⟩ : ∃ e', e' = (n * (s) - 1) / 2 - (n - 1) / 2 := ⟨_, rfl⟩
  have hE : hf n + e' = hf (n * (s)) := by
    have : n ≤ n * (s) := Nat.le_mul_of_pos_right _ oc.pos
    have : (n - 1) / 2 + e' = (n * (s) - 1) / 2 := by omega
    exact_mod_cast this
  obtain ⟨w, hw⟩ : ∃ w : Fin (s) → ℤ, ∀ j, w j = e' + j - hf (s) := ⟨_, fun _ => rfl⟩
  choose θe hθ using fun b : ℤ => exists_eps (l := l) b
  have rr : ∀ Q, IsRep (loc K Q) r := fun Q => att.1.mono loc_le
  have sim0 : ∀ Q ∈ T₀, ∀ b : ℤ, IsRep (loc K Q) (c1 (θe b)) ∧ PadicHodge.D.cris 1 l K Q (c1 (θe b)) ∧
      PadicHodge.D.dR 1 l K Q (c1 (θe b)) (fun _ => {b}) := fun Q h b =>
    (hSim l n n K Q r r ⟨inferInstance, (tT Q h).1, (tT Q h).2⟩ (rr Q) (rr Q)).2.2.2.2.2.1 b (θe b) (hθ b)
  have hout : ∀ Q : Ideal Zb, Q.IsMaximal → ((l : Zb) ∈ Q ↔ ¬ GreenbergWilesCohomology.Out (kp K) T₀ Q) := fun Q hm' =>
    ⟨fun h => cT Q ⟨hm', h⟩, fun h => by
      obtain ⟨Q', hQ', g, -, rfl⟩ := not_out h
      exact nat_mem_smul.2 (tT Q' hQ').2⟩
  obtain ⟨L, M, _, σ, θ, W, χ, tL, -, dj2, dj3, har, sL, -, -, hb⟩ := hF l s e' false K X ι T₀
    (fun _ => w) (fun _ _ j _ => w j) (fun _ _ j => θe (w j)) oc ls fdK fX gX' rT hout
    (fun Q h => (bf.ell Q (tT Q h).1 (tT Q h).2).1) (fun _ => w_sym oc hw) (fun _ _ _ _ _ => rfl)
    (fun _ Q h j => ⟨(sim0 Q h _).1, (sim0 Q h _).2.1, (sim0 Q h _).2.2, fun _ _ => rfl⟩)
  obtain ⟨fil, imw, uW, -⟩ := hb true
  have fL := har.fdL
  have : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := nf L
  have leL := le_of_fieldTower₃ tL
  have leM : K ≤ M := leL.trans har.le
  obtain ⟨imE, -, irL⟩ := up X L le_rfl leL dj2
  obtain ⟨-, -, irM⟩ := up X M le_rfl leM dj3
  have iL := irL bg.1
  have iM := irM bg.1
  have gL : Irr (Gal L) (gen r) := (TensorProductLifting.irr_gen iL).mono inf_le_left
  obtain ⟨πL, uL, bc⟩ := hBc l n K L ι π (hf n) r n0 tL hU att gL
  obtain ⟨-, uC, -, -, -, uA, uP⟩ := hUp n K L π πL fdK tL hU uL bc
  have aL : IsAttachedIntegerExponent πL ι (hf n) r := ((hAt l n K ι π (hf n) r n0 hU att).1 L πL leL).1 bc
  have rL : IsRep (Gal L) r := att.1.mono (Gal_anti leL)
  obtain ⟨adT, irT⟩ := TensorProductBigness.adequate_and_irreducible_tensor hA n0 oc.pos inferInstance fX rL fil.rep cX rX iL
    (imE ▸ bg.2.1) imw uW
  have irG : Irr (Gal L) (gen (tn r (W true))) := (TensorProductLifting.irr_gen irT).mono inf_le_left
  obtain ⟨B, w0, aB, sB⟩ := hI l n s ((n - 1) / 2) L M σ ι e' w (θ true) (W true) (χ true) πL r
    har fil n0 (uC conjSelfDual₂) aL hE (fun φ => by rw [(uA _).1 ap φ]; exact tile_ap oc hw)
    (fun Q h => (uP Q).2.1 (sph Q h)) ((TensorProductLifting.irr_gen iM).mono inf_le_left) irG
  have oN : Odd (n * (s)) := on.mul oc
  have N1 : 1 < n * s := by nlinarith [oc.pos]
  have lo := hLo (n * (s)) L B P (by omega) fL w0.1.1
  have ra : B.IsRegularAlgebraic := lo.2.1 1 one_pos oN (lo.1.1 w0).2
  have cm := (hG l _ L ι B oN fL w0.1 ra).2 (tn r (W true)) aB (hu.semisimple_of_irreducible₁₀ irG)
  have ellL : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → Spl L Q := fun Q hQ hl =>
    spl_mono fdK.1 fL.1 leL (bf.ell Q hQ hl).1
  have kn : Known L ι B (tn r (W true)) ∅ := ⟨oN, N1, fL, w0, aB,
    ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩, ellL, fun Q hQ _ => sB Q hQ,
    fun Q h => absurd h (by simp), irT, cm.1, fun Q hQ _ hl => ((cm.2 Q hQ hl).1 (sB Q hQ)).1⟩
  have bfL : IsDefiniteUnitaryBaseField l (n * s) L := (hB l (n * s) K lp).1 L bf tL
  have big : Big L (red (tn r (W true))) := ⟨irT, adT, fun h z hz => leL (bg.2.2 h z hz)⟩
  obtain ⟨T₁, rT₁, tT₁, cT₁⟩ := reps_of hFl fL.1.tr.1 (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P})
    (B := {l}) fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  obtain ⟨cT', dE⟩ := (hL l _ L ι B (tn r (W true)) T₁ kn bfL big rT₁ (fun Q h => (tT₁ Q h).2)
    (fun Q hQ hl => by
      obtain ⟨Q', h', g, hg, e⟩ := not_out (cT₁ Q ⟨hQ, hl⟩)
      exact ⟨Q', h', g, hg, e⟩)).1 P hP hlP
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  have tL' : LocalLiftingRing.At l L P := ⟨inferInstance, hP, hlP⟩
  have tK : LocalLiftingRing.At l K P := ⟨inferInstance, hP, hlP⟩
  have rLP : IsRep (loc L P) r := att.1.mono (loc_le.trans (Gal_anti leL))
  have rKP : IsRep (loc K P) r := att.1.mono loc_le
  have rW : IsRep (loc L P) (W true) := fil.rep.mono loc_le
  obtain ⟨-, cW, dW⟩ := fil.ell P hP hlP
  have sim := hSim l n _ L P r (W true) tL' rLP rW
  have crL : PadicHodge.D.cris n l L P r := (sim.2.2.1 cT').1 oc.pos cW
  obtain ⟨h, dh⟩ := Lw.ex n l L P r tL' rLP crL
  have lKL : loc K P ≤ loc L P := (loc_eq leL (sL rfl P hP hlP)).symm.le
  have res := Lw.res n l L K P r r tL' tK lKL rLP rKP (.refl _ _)
  have rTn : IsRep (loc L P) (tn r (W true)) := aB.1.mono loc_le
  have dT := sim.2.1 h _ dh dW
  have un2 := (Lw.uniq _ l L P _ _ _ tL' rTn dE).1 dT
  have nz : Finset.univ.val.map w ≠ 0 := fun z => by
    have c1 : Multiset.card (Finset.univ.val.map w) = s := by
      rw [Multiset.card_map]; exact Finset.card_fin _
    rw [z] at c1
    exact oc.pos.ne' (c1.symm.trans Multiset.card_zero)
  have fin : PadicHodge.D.dR n l K P r (hodgeTateArithProgression l n s) :=
    res.2 _ ((Lw.uniq n l L P r h _ tL' rLP dh).2 fun j hj => PolarisedDeformation.K.monomialIrreducibility_statement.1 _ _ _ nz (by
      rw [← un2 j hj]; exact (ht_tile on oc hw hE j).symm))
  exact ⟨res.1 crL, fin⟩


namespace T

theorem hsG (hL : MinimalLiftingOddRank) (hH : CrystallineExpectedWeightsOddRank) (hB : HarrisInducedPairOddRank) (hI : OddAbelianInduction) (hU : UninducingOddDegree) (hBf : BfF) (hG : GaloisRepresentationExistsOddRank)
    (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) : HsG := by
  intro l n u _ K _ ι π r R on n2 ou ln bf cs ap sph att tg big cR
  have lp : l.Prime := Fact.out
  have n0 : 0 < n := on.pos
  have onu : Odd (n * u) := on.mul ou
  have lnu : ¬ l ∣ n * u := fun h => ln h
  have fdK := bf.fd
  have hUa : π.Unitary := cs.1
  have bigr : Big K (red r) := big_iso tg.iso big
  have rA : π.IsRegularAlgebraic := (hLo n K π ⊥ n0 fdK hUa).2.1 (n * u) onu.pos on ap
  have irK : Irr (Gal K) (gen r) := TensorProductLifting.irr_gen (bigr.1.mono inf_le_left)
  have cm : LocalGlobalCompatibleAwayFromEll π ι r := (hG l n K ι π on fdK cs rA).2 r att (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ irK)
  have cr := hH l n (n * u) K ι π r on n2 onu ln bf cs ap sph att bigr
  obtain ⟨e', hE⟩ : ∃ e', (n - 1) / 2 + e' = (n * (n * u) - 1) / 2 :=
    ⟨(n * (n * u) - 1) / 2 - (n - 1) / 2, by
      have : n ≤ n * (n * u) := Nat.le_mul_of_pos_right _ onu.pos
      omega⟩
  obtain ⟨L, M, _, σ, θ, W, χ, T₁, tL, har, hred, hb, r₁, t₁, c₁, ell, sim⟩ :=
    hB l n u e' (fun b => cond b (n * u) u) K ι (fun b => cond b r R) on ou ln fdK
      (fun b => by cases b; exacts [tg.rep, att.1])
      (fun b P hP hl => by
        cases b
        · exact cR P hP hl
        · exact cr P hP hl)
      (fun b => by cases b; exacts [big, bigr])
  have fL := har.fdL
  have fLd : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := nf L
  have leL := le_of_fieldTower₃ tL
  have leML : Gal M ≤ Gal L := Gal_anti har.le
  have filF : Fil L M M L σ ι e' (centredProductWeight n u u e') ∅ (θ false) (W false) (χ false) := (hb false).1
  have filT : Fil L M M L σ ι e' (centredProductWeight n u (n * u) e') ∅ (θ true) (W true) (χ true) := (hb true).1
  have irM : Irr (Gal M) (gen r) := TensorProductLifting.irr_gen (hb true).2.1
  have irR : Irr (Gal M) (gen R) := TensorProductLifting.irr_gen (hb false).2.1
  obtain ⟨πL, uL, bc⟩ := hBc l n K L ι π (hf n) r n0 tL hUa att (irM.mono leML)
  obtain ⟨-, csL, -, -, -, apL, spL⟩ := hUp n K L π πL fdK tL hUa uL bc
  have aL' : IsAttachedIntegerExponent πL ι (hf n) r := ((hAt l n K ι π (hf n) r n0 hUa att).1 L πL leL).1 bc
  obtain ⟨e, he⟩ : ∃ e, e = (n - 1) / 2 := ⟨_, rfl⟩
  have e1 : (e : ℤ) = hf n := by rw [he]
  have aL : IsAttachedIntegerExponent πL ι e r := by rw [e1]; exact aL'
  have hm2 : 2 * e = n - 1 := by
    obtain ⟨t, ht⟩ := on
    omega
  have hE' : (e + e' : ℤ) = hf (n * (n * u)) := by
    rw [he]; exact_mod_cast hE
  have tileB : ∀ φ, multisetSumset (πL.inf φ) (Finset.univ.val.map fun j => (((e' : ℤ) - centredProductWeight n u u e' j : ℤ) : ℂ)) =
      apM (n * (n * u)) 1 := fun φ => by
    rw [(apL (n * u)).1 ap φ, CrystallineExpectedWeights.wf_tile u e' on ou]
    exact sumM_apM_mul_sumM_apM n u
  have bT : Big L (red (tn r (W false))) := (hb true).2.2 false
  obtain ⟨B, w0, aB, sB⟩ := hI l n (n * u) e L M σ ι e' _ (θ false) (W false) (χ false) πL r har filF n0
    (csL cs) aL hE' tileB (fun P hP => (spL P).2.1 (sph P hP)) irM (TensorProductLifting.irr_gen (bT.1.mono inf_le_left))
  have h3 : 2 * e + 2 * e' = n * (n * u) - 1 := by
    obtain ⟨t, ht⟩ := on.mul har.odd
    rw [he]
    omega
  have polarisedCondition := polarisedExponent_of_le fdK.1 fL.1 leL cm.1 hm2
  have polR := polarisedExponent_of_le fdK.1 fL.1 leL tg.pol hm2
  have pF : Pol (kp L) L (eps l) (gen (tn r (W false))) := by
    have := mt1.polarisation_tensor₂ polarisedCondition filF.pol
    rwa [h3] at this
  have pT : Pol (kp L) L (eps l) (gen (tn R (W true))) := by
    have := mt1.polarisation_tensor₂ polR filT.pol
    rwa [h3] at this
  have n1 : 1 < n * (n * u) := by nlinarith [onu.pos]
  have kn : Known L ι B (tn r (W false)) ∅ :=
    { odd := on.mul har.odd, one := n1, fd := fL, w0 := w0, att := aB, dv := dv0 L, ell := ell,
      sph := fun P hP _ => sB P hP, sc := by simp, irr := bT.1, pol := pF,
      unr := fun P hP h hl g hg => mt1.tensor_eq_one_of_eq_one₂ _ _ _
        (((cm.2 P hP hl).1 (sph P hP)).1 g ⟨hg.1, Gal_anti leL hg.2⟩) ((filF.out P hP h).2.2 hl g hg) }
  have bfL : IsDefiniteUnitaryBaseField l (n * (n * u)) L := (hBf l (n * (n * u)) K lp).1 L bf tL
  have tgt : Tgt L (tn R (W true)) (tn r (W false)) ∅ :=
    ⟨mt1.isRep_tensor₂ (tg.rep.mono (Gal_anti leL)) filT.rep, pT,
      mh1.iso_reduction_tensorRep (tg.iso.mono (Gal_anti leL)) (TensorProductLifting.Iso.of_eq fun g h => (hred g h).symm),
      fun P hP h hl g hg => mt1.tensor_eq_one_of_eq_one₂ _ _ _ (tg.unr P hP (by simp) hl g ⟨hg.1, Gal_anti leL hg.2⟩)
        ((filT.out P hP h).2.2 hl g hg)⟩
  obtain ⟨π₂, ow, oa, -, -⟩ := (hL l _ L ι B _ T₁ kn bfL bT r₁ t₁ c₁).2 _ tgt sim
  have ae : UnrAe L R := ⟨{l}, fun P hP off g hg =>
    tg.unr P hP (by simp) (off l (by simp) lp) g ⟨hg.1, Gal_anti leL hg.2⟩⟩
  obtain ⟨Ψ, cΨ, aΨ, iΨ⟩ := hU l n (n * u) e L M σ ι e' _ (θ true) (W true) (χ true) π₂ R har filT on hE'
    ow oa (tg.rep.mono (Gal_anti leL)) ae irR
  have nz : (Finset.univ.val.map fun j => (((e' : ℤ) - centredProductWeight n u (n * u) e' j : ℤ) : ℂ)) ≠ 0 := fun z => by
    have c1 : Multiset.card (Finset.univ.val.map fun j => (((e' : ℤ) - centredProductWeight n u (n * u) e' j : ℤ) : ℂ)) = n * u := by
      rw [Multiset.card_map]; exact Finset.card_fin _
    rw [z] at c1
    exact har.odd.pos.ne' (c1.symm.trans Multiset.card_zero)
  have apΨ : HasArithmeticProgressionWeights Ψ u := fun φ => by
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e2 : rsC M Φ = φ := RingHom.ext hΦ
    rw [← e2]
    refine PolarisedDeformation.K.monomialIrreducibility_statement.2.1 _ _ _ nz ?_
    rw [iΨ Φ, CrystallineExpectedWeights.wf_tile (n * u) e' on ou]
    exact (sumM_apM_sumM_apM_mul n u).symm
  exact ⟨M, ‹_›, Ψ, tL.trans (hu.harrisFields_fieldTower har), (hb false).2.1, cΨ, apΨ, by rw [← e1]; exact aΨ⟩

end T
end AutomorphyLifting
