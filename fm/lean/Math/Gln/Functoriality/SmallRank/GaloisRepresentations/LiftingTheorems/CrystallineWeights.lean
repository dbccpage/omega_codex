import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.HarrisTrick
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.DihedralCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting
open PolarisedDeformation PolarisedDeformation.mh1
namespace TensorProductBigness
variable {l : ℕ} [Fact l.Prime]

lemma adequate_and_irreducible_tensor (hA : T.AdequateTensorInduced) {n c : ℕ} {L X : Fld} {r : Rep n (Ol l)} {W : Rep c (Ol l)} (n0 : 0 < n) (c0 : 0 < c)
    (fL : FiniteDimensional ℚ L) (fX : FiniteDimensional ℚ X) (hr : IsRep (Gal L) r) (hW : IsRep (Gal L) W)
    (cX : cyc l ≤ X) (tr : ∀ g ∈ Gal X, red r g = 1) (irr : Irr (Gal L ⊓ Gal (cyc l)) (red r))
    (ad : Adequate (red r '' (Gal L ⊓ Gal (cyc l) : Subgroup G))) (iw : Irr (Gal L ⊓ Gal X) (red W))
    (hU : ∃ U : Subgroup (GL (Fin c) (kl l)), Finite U ∧ ¬ l ∣ Nat.card U ∧ ∀ g ∈ Gal L, red W g ∈ U) :
    Adequate (red (tn r W) '' (Gal L ⊓ Gal (cyc l) : Subgroup G)) ∧
      Irr (Gal L ⊓ Gal (cyc l)) (red (tn r W)) := by
  rw [kf.reduction_tensorRep]
  obtain ⟨U, a, b, d⟩ := hU
  have fin : (red r '' (Gal L ⊓ Gal (cyc l) : Subgroup G)).Finite :=
    (th2.fin_img fL hr.1.red ⟨X, fX, fun g _ h => tr g h⟩).subset
      (Set.image_mono fun g hg => hg.1)
  exact hA n c l _ (Gal L ⊓ Gal X) (red r) (red W) n0 c0 (hr.1.red.mono inf_le_left)
    (hW.1.red.mono inf_le_left) fin irr ad (inf_le_inf_left _ (Gal_anti cX)) (fun g hg => tr g hg.2) iw
    ⟨U, a, b, fun g hg => d g hg.1⟩

end TensorProductBigness

theorem T.crystallineWeightsPrimeRank_of (hL : MinimalLiftingOddRank) (hF : T.HarrisInducedUnramifiedExists) (hI : T.CyclicStepInduction) (hA : T.AdequateTensorInduced) (hB : T.BfF) (hG : GaloisRepresentationExistsOddRank)
    (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) (hSim : PolarisedDeformation.K.Sim)
    (hIm : PolarisedDeformation.H.ImUp) (hFl : PolarisedDeformation.K.Fl) : T.CrystallineWeightsPrimeRank := by
  intro l n _ K _ ι π r hn n2 ln bf conjSelfDual₂ ap sph att bg P hP hlP
  have on : Odd n := hn.odd_of_ne_two n2
  have n0 : 0 < n := hn.pos
  have n1 : 1 < n := hn.one_lt
  have fdK := bf.fd
  have hU := conjSelfDual₂.1
  have lp : l.Prime := Fact.out
  have cn : n ^ 1 * 1 = n := by simp
  have oc : Odd (n ^ 1 * 1) := by rw [cn]; exact on
  have ap' : HasArithmeticProgressionWeights π (n ^ 1 * 1) := by rw [cn]; exact ap
  obtain ⟨X, fX, gX, KX, rX, cX, up⟩ := hIm l n K r fdK att.1
  have gX' : GalOver (kp K) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  obtain ⟨T₀, rT, tT, cT⟩ := reps_of hFl fdK.1.tr.1 (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P})
    (B := {l}) fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  obtain ⟨e', he'⟩ : ∃ e', e' = (n * (n ^ 1 * 1) - 1) / 2 - (n - 1) / 2 := ⟨_, rfl⟩
  have hE : hf n + e' = hf (n * (n ^ 1 * 1)) := by
    have : n ≤ n * (n ^ 1 * 1) := Nat.le_mul_of_pos_right _ oc.pos
    have : (n - 1) / 2 + e' = (n * (n ^ 1 * 1) - 1) / 2 := by omega
    exact_mod_cast this
  obtain ⟨w, hw⟩ : ∃ w : Fin (n ^ 1 * 1) → ℤ, ∀ j, w j = e' + j - hf (n ^ 1 * 1) := ⟨_, fun _ => rfl⟩
  choose θe hθ using fun b : ℤ => exists_eps (l := l) b
  have rr : ∀ Q, IsRep (loc K Q) r := fun Q => att.1.mono loc_le
  have sim0 : ∀ Q ∈ T₀, ∀ b : ℤ, IsRep (loc K Q) (c1 (θe b)) ∧ PadicHodge.D.cris 1 l K Q (c1 (θe b)) ∧
      PadicHodge.D.dR 1 l K Q (c1 (θe b)) (fun _ => {b}) := fun Q h b =>
    (hSim l n n K Q r r ⟨inferInstance, (tT Q h).1, (tT Q h).2⟩ (rr Q) (rr Q)).2.2.2.2.2.1 b (θe b) (hθ b)
  have hout : ∀ Q : Ideal Zb, Q.IsMaximal → ((l : Zb) ∈ Q ↔ ¬ GreenbergWilesCohomology.Out (kp K) T₀ Q) := fun Q hm' =>
    ⟨fun h => cT Q ⟨hm', h⟩, fun h => by
      obtain ⟨Q', hQ', g, -, rfl⟩ := not_out h
      exact nat_mem_smul.2 (tT Q' hQ').2⟩
  obtain ⟨L, M, _, σ, θ, W, χ, tL, -, dj2, dj3, har, stp, sL, -, -, hb⟩ := hF l n e' false K X ι T₀
    (fun _ => w) (fun _ _ j _ => w j) (fun _ _ j => θe (w j)) hn n2 ln fdK fX gX' rT hout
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
  obtain ⟨B, w0, aB, sB⟩ := hI l n (n ^ 1 * 1) n ((n - 1) / 2) L M σ ι e' w (θ true) (W true) (χ true) πL r
    har stp fil n0 (uC conjSelfDual₂) aL hE (fun φ => by rw [(uA _).1 ap' φ]; exact tile_ap oc hw)
    (fun Q h => (uP Q).2.1 (sph Q h)) ((TensorProductLifting.irr_gen iM).mono inf_le_left) irG
  have oN : Odd (n * (n ^ 1 * 1)) := on.mul oc
  have N1 : 1 < n * (n ^ 1 * 1) := by rw [cn]; nlinarith
  have lo := hLo (n * (n ^ 1 * 1)) L B P (by omega) fL w0.1.1
  have ra : B.IsRegularAlgebraic := lo.2.1 1 one_pos oN (lo.1.1 w0).2
  have cm := (hG l _ L ι B oN fL w0.1 ra).2 (tn r (W true)) aB (hu.semisimple_of_irreducible₁₀ irG)
  have ellL : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → Spl L Q := fun Q hQ hl =>
    spl_mono fdK.1 fL.1 leL (bf.ell Q hQ hl).1
  have kn : Known L ι B (tn r (W true)) ∅ := ⟨oN, N1, fL, w0, aB,
    ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩, ellL, fun Q hQ _ => sB Q hQ,
    fun Q h => absurd h (by simp), irT, cm.1, fun Q hQ _ hl => ((cm.2 Q hQ hl).1 (sB Q hQ)).1⟩
  have bfL : IsDefiniteUnitaryBaseField l (n * (n ^ 1 * 1)) L := by
    rw [cn]; exact (hB l (n * n) K lp).1 L bf tL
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
    have c1 : Multiset.card (Finset.univ.val.map w) = n ^ 1 * 1 := by
      rw [Multiset.card_map]; exact Finset.card_fin _
    rw [z] at c1
    exact oc.pos.ne' (c1.symm.trans Multiset.card_zero)
  have fin : PadicHodge.D.dR n l K P r (hodgeTateArithProgression l n (n ^ 1 * 1)) :=
    res.2 _ ((Lw.uniq n l L P r h _ tL' rLP dh).2 fun j hj => PolarisedDeformation.K.monomialIrreducibility_statement.1 _ _ _ nz (by
      rw [← un2 j hj]; exact (ht_tile on oc hw hE j).symm))
  rw [cn] at fin
  exact ⟨res.1 crL, fin⟩

end AutomorphyLifting
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting
namespace LiftingFieldLattice
open PolarisedDeformation PolarisedDeformation.mh1
variable {l n : ℕ} [Fact l.Prime]

lemma nat_smul_mem (s : G) (P : Ideal Zb) (p : ℕ) : (p : Zb) ∈ s • P ↔ (p : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_nat]

lemma off_smul (s : G) (P : Ideal Zb) (B : Finset ℕ) : Off B (s • P) ↔ Off B P :=
  ⟨fun h p hp pp m => h p hp pp ((nat_smul_mem s P p).2 m),
   fun h p hp pp m => h p hp pp ((nat_smul_mem s P p).1 m)⟩

lemma max_smul {P : Ideal Zb} (hP : P.IsMaximal) (s : G) : (s • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)

lemma qq_smul_le_of_conj_mem {K : Fld} [FiniteDimensional ℚ K] {P : Ideal Zb} [hP : P.IsMaximal] {g : G}
    (h1 : ∀ x ∈ Gal K, g * x * g⁻¹ ∈ Gal K) : GaloisComparison.qq K (g • P) ≤ GaloisComparison.qq K P := by
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  have := max_smul hP g
  refine ke.qq_le_of_smul_sub_pow_mem (h1 _ hφ.1) (fun x => ?_) (WeilDeligneTheory.one_lt_residueCard₁₃ K P)
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : φ • g⁻¹ • x - (g⁻¹ • x) ^ GaloisComparison.qq K P ∈ P := hφ.2 (g⁻¹ • x)
  simpa [smul_sub, smul_pow', mul_smul] using this

lemma qq_smul_eq_of_conj_mem {K : Fld} [FiniteDimensional ℚ K] {P : Ideal Zb} [hP : P.IsMaximal] {g : G}
    (h1 : ∀ x ∈ Gal K, g * x * g⁻¹ ∈ Gal K) (h2 : ∀ x ∈ Gal K, g⁻¹ * x * g ∈ Gal K) :
    GaloisComparison.qq K (g • P) = GaloisComparison.qq K P := by
  refine le_antisymm (qq_smul_le_of_conj_mem h1) ?_
  have := max_smul hP g
  have := qq_smul_le_of_conj_mem (K := K) (P := g • P) (g := g⁻¹) (by simpa using h2)
  simpa using this

lemma qq_le_of_local_galois_fixes {K' N : Fld} [FiniteDimensional ℚ K'] [FiniteDimensional ℚ N] {P : Ideal Zb} [P.IsMaximal]
    (h : loc K' P ≤ Gal N) : GaloisComparison.qq N P ≤ GaloisComparison.qq K' P := by
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K' P
  exact ke.qq_le_of_smul_sub_pow_mem (h (LocalLiftingRing.frob_loc inferInstance inferInstance hφ)) hφ.2 (WeilDeligneTheory.one_lt_residueCard₁₃ K' P)

def Good (n : ℕ) (K : Fld) (R : Rep n (Ol l)) (P : Ideal Zb) (k' : Fld) : Prop :=
  ∀ N : Fld, FiniteDimensional ℚ N → K ≤ N → k' ≤ N →
    ((l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, R g = 1) ∧
    ((l : Zb) ∈ P → PadicHodge.D.cris n l N P R ∧ n ≤ GaloisComparison.qq N P)

lemma conj_eq {K : Fld} {R : Rep n (Ol l)} (hR : IsRep (Gal K) R) {s x : G} (hs : s ∈ Gal K) (hx : x ∈ Gal K) :
    R x * R s = R s * R (s⁻¹ * x * s) := by
  have e1 := hR.1 s hs (s⁻¹ * x * s) (mul_mem (mul_mem (inv_mem hs) hx) hs)
  have e2 := hR.1 x hx s hs
  rw [show s * (s⁻¹ * x * s) = x * s by group, e2] at e1
  exact e1

theorem cris_move {K N : Fld} {R : Rep n (Ol l)} (fN : FiniteDimensional ℚ N) (nN : IsGaloisOverRat₂ N) (KN : K ≤ N)
    (hR : IsRep (Gal K) R) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hl : (l : Zb) ∈ Q) {s : G} (hs : s ∈ Gal K)
    (c : PadicHodge.D.cris n l N Q R) : PadicHodge.D.cris n l N (s • Q) R := by
  have L := BreuilKisin.deformationRing_hypotheses_holds.L
  have hP' := max_smul hQ s
  have hl' := (nat_smul_mem s Q l).2 hl
  have hc : ∀ g ∈ loc N (s • Q), s⁻¹ * g * s ∈ loc N Q := fun x hx =>
    ⟨mem_Dec_smul.1 hx.1, by simpa using nN s⁻¹ x hx.2⟩
  have rN : IsRep (loc N Q) R := hR.mono (loc_le.trans (Gal_anti KN))
  have rN' : IsRep (loc N (s • Q)) R := hR.mono (loc_le.trans (Gal_anti KN))
  have r' : IsRep (loc N (s • Q)) fun x => R (s⁻¹ * x * s) := by simpa [conjRep_one₂] using isRep_move rN 1 hc
  have c' := (L.move n l N N Q s ⟨fN, hQ, hl⟩ ⟨fN, hP', hl'⟩ hc).1 _ rN c
  have iso : Iso (loc N (s • Q)) (fun x => R (s⁻¹ * x * s)) R :=
    ⟨R s, fun x hx => by
      rw [eq_mul_inv_iff_mul_eq]
      exact conj_eq hR hs (Gal_anti KN (loc_le hx))⟩
  exact (L.res n l N N (s • Q) _ R ⟨fN, hP', hl'⟩ ⟨fN, hP', hl'⟩ le_rfl r' rN' iso.gen).1 c'

theorem good_ex (hFl : PolarisedDeformation.K.Fl) {K : Fld} {R : Rep n (Ol l)} (hR : IsRep (Gal K) R) (hI : HasFiniteInertiaImageAwayFromEll K R)
    (hc : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R) {P : Ideal Zb} (hm : P.IsMaximal) :
    ∃ k' : Fld, FiniteDimensional ℚ k' ∧ Good n K R P k' := by
  by_cases hl : (l : Zb) ∈ P
  · obtain ⟨k₁, a, f₁, c⟩ := hc P hm hl
    obtain ⟨k₂, f₂, -, -, q⟩ := hFl.2.1 ⊥ P (n + 1) inferInstance hm n.succ_pos
    rw [bot_sup_eq] at q
    refine ⟨k₁ ⊔ k₂, fd_sup f₁ f₂, fun N fN KN le => ⟨fun h => (h hl).elim, fun _ => ⟨?_, ?_⟩⟩⟩
    · exact (BreuilKisin.deformationRing_hypotheses_holds.L.res n l k₁ N P R R ⟨f₁, hm, hl⟩ ⟨fN, hm, hl⟩ (loc_mono (le_sup_left.trans le))
        (hR.mono (loc_le.trans (Gal_anti a))) (hR.mono (loc_le.trans (Gal_anti KN))) (.refl _ _)).1 c
    · have := f₂
      have := fN
      have := hm
      obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ (le_sup_right.trans le) P
      have h2 : 1 < GaloisComparison.qq (⊥ : Fld) P := WeilDeligneTheory.one_lt_residueCard₁₃ _ P
      have h3 : 1 < GaloisComparison.qq k₂ P := WeilDeligneTheory.one_lt_residueCard₁₃ _ P
      calc n ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n + 1)).le.trans' n.le_succ
        _ ≤ GaloisComparison.qq (⊥ : Fld) P ^ (n + 1) := Nat.pow_le_pow_left h2 _
        _ = GaloisComparison.qq k₂ P := q.symm
        _ ≤ GaloisComparison.qq k₂ P ^ f := Nat.le_self_pow f0.ne' _
        _ = GaloisComparison.qq N P := hf.symm
  · obtain ⟨k', f, h⟩ := hI P hm hl
    exact ⟨k', f, fun N _ _ le => ⟨fun _ g hg => h g ⟨hg.1, Gal_anti le hg.2⟩, fun h' => (hl h').elim⟩⟩

theorem field_ex (hFl : PolarisedDeformation.K.Fl) {K X : Fld} {R : Rep n (Ol l)} (fK : FiniteDimensional ℚ K)
    (fX : FiniteDimensional ℚ X) (hR : IsRep (Gal K) R) (B : Finset ℕ) (lB : l ∈ B) (hI : HasFiniteInertiaImageAwayFromEll K R)
    (hc : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ IsGaloisOverRat₂ N ∧ K ≤ N ∧ X ≤ N ∧
      (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, R g = 1) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l N P R ∧ n ≤ GaloisComparison.qq N P := by
  have lp : l.Prime := Fact.out
  obtain ⟨T, -, tT, cT⟩ := reps_of hFl fK (S := {P : Ideal Zb | P.IsMaximal ∧ ¬ Off B P}) (B := B)
    fun P h => h
  have ex : ∀ P : Ideal Zb, ∃ k' : Fld, P.IsMaximal → FiniteDimensional ℚ k' ∧ Good n K R P k' := fun P => by
    by_cases h : P.IsMaximal
    · obtain ⟨k', a, b⟩ := good_ex hFl hR hI hc h
      exact ⟨k', fun _ => ⟨a, b⟩⟩
    · exact ⟨⊥, fun z => (h z).elim⟩
  choose k hk using ex
  obtain ⟨N, f, nN, le, b⟩ := TensorProductLifting.big_normal T k (fun P h => (hk P (tT P h).1).1) (fd_sup fK fX)
  have KN : K ≤ N := le_sup_left.trans le
  refine ⟨N, f, nN, KN, le_sup_right.trans le, fun P hm o hl => ?_, fun P hm hl => ?_⟩
  · obtain ⟨Q, hQ, s, hs, rfl⟩ := not_out (cT P ⟨hm, o⟩)
    have g := (hk Q (tT Q hQ).1).2 N f KN (b Q hQ)
    intro x hx
    have m : s⁻¹ * x * s ∈ Ine Q ⊓ Gal K ⊓ Gal N :=
      ⟨⟨mem_Ine_smul.1 hx.1.1, (Gal K).mul_mem ((Gal K).mul_mem ((Gal K).inv_mem hs) hx.1.2) hs⟩,
        by simpa using nN s⁻¹ x hx.2⟩
    have e := conj_eq hR hs hx.1.2
    rw [g.1 (fun h => hl ((nat_smul_mem s Q l).2 h)) _ m, mul_one] at e
    exact mul_eq_right.1 e
  · obtain ⟨Q, hQ, s, hs, rfl⟩ := not_out (cT P ⟨hm, fun o => o l lB lp hl⟩)
    have hl' := (nat_smul_mem s Q l).1 hl
    have g := ((hk Q (tT Q hQ).1).2 N f KN (b Q hQ)).2 hl'
    have mQ := (tT Q hQ).1
    have := f
    have := mQ
    refine ⟨cris_move f nN KN hR mQ hl' hs g.1, ?_⟩
    rw [qq_smul_eq_of_conj_mem (fun x hx => nN s x hx) (fun x hx => by simpa using nN s⁻¹ x hx)]
    exact g.2

lemma fd_of_fd_of_twr {K K' : Fld} (h : Fd K) (t : FieldTower₃ K K') : Fd K' := by
  induction t with
  | refl => exact h
  | tail _ s _ => obtain ⟨d, s⟩ := s; exact s.2.1
end LiftingFieldLattice
end AutomorphyLifting
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting
open PolarisedDeformation mh1
namespace CrystallineTwistWeights
variable {l n : ℕ} [Fact l.Prime]

lemma big_iso {K : Fld} {r r₂ : Rep n (kl l)} (e : Iso (Gal K) r r₂) (h : Big K r) : Big K r₂ := by
  refine ⟨h.1.iso (e.mono inf_le_left), ?_, h.2.2⟩
  obtain ⟨X, hX⟩ := e
  have := TameTaylorWilesSystems.Ad.adequate_conj _ X h.2.1
  convert this using 1
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, (hX g hg.1).symm⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨g, hg, hX g hg.1⟩

lemma eta_ht : eta l n = hodgeTateArithProgression l n 1 := by
  funext τ
  simp only [PolarisedDeformation.eta, hodgeTateArithProgression]
  rw [mh1.fin_map n (fun i : ℕ => (i : ℤ))]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp

omit [Fact l.Prime] in
lemma dv0 (K : Fld) : IsSplitPlaceSetAwayFromEll l K ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩

end CrystallineTwistWeights
open CrystallineTwistWeights
namespace T

theorem hs0 (hL : MinimalLiftingOddRank) (hH : CrystallineWeightsPrimeRank) (hB : HarrisInducedPairExists) (hI : CyclicStepInduction) (hU : UninduceCyclicStep) (hBf : BfF) (hG : GaloisRepresentationExistsOddRank)
    (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) : HarrisStepPrimeRank := by
  intro l n _ K _ ι π r R np n2 ln bf cs ap sph att tg big cR
  have lp : l.Prime := Fact.out
  have n0 : 0 < n := np.pos
  have on : Odd n := np.odd_of_ne_two n2
  have fdK := bf.fd
  have hUa : π.Unitary := cs.1
  have bigr : Big K (red r) := big_iso tg.iso big
  have rA : π.IsRegularAlgebraic := (hLo n K π ⊥ n0 fdK hUa).2.1 n n0 on ap
  have irK : Irr (Gal K) (gen r) := TensorProductLifting.irr_gen (bigr.1.mono inf_le_left)
  have cm : LocalGlobalCompatibleAwayFromEll π ι r := (hG l n K ι π on fdK cs rA).2 r att (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ irK)
  have cr := hH l n K ι π r np n2 ln bf cs ap sph att bigr
  obtain ⟨e', hE⟩ : ∃ e', (n - 1) / 2 + e' = (n * (n ^ 1 * 1) - 1) / 2 :=
    ⟨(n * (n ^ 1 * 1) - 1) / 2 - (n - 1) / 2, by
      have : n ≤ n * (n ^ 1 * 1) := Nat.le_mul_of_pos_right _ (by simpa using n0)
      omega⟩
  obtain ⟨L, M, _, σ, θ, W, χ, T₁, tL, har, st, hred, hb, r₁, t₁, c₁, ell, sim⟩ :=
    hB l n e' (fun b => cond b n 1) K ι (fun b => cond b r R) np n2 ln fdK
      (fun b => by cases b; exacts [tg.rep, att.1])
      (fun b P hP hl => by
        cases b
        · exact ⟨(cR P hP hl).1, eta_ht (l := l) (n := n) ▸ (cR P hP hl).2⟩
        · exact cr P hP hl)
      (fun b => by cases b; exacts [big, bigr])
  have fL := har.fdL
  have fLd : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := nf L
  have leL := le_of_fieldTower₃ tL
  have leML : Gal M ≤ Gal L := Gal_anti har.le
  have filF : Fil L M M L σ ι e' (mh1.centredTensorWeight n 1 1 e') ∅ (θ false) (W false) (χ false) := (hb false).1
  have filT : Fil L M M L σ ι e' (mh1.centredTensorWeight n 1 n e') ∅ (θ true) (W true) (χ true) := (hb true).1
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
  have hE' : (e + e' : ℤ) = hf (n * (n ^ 1 * 1)) := by
    rw [he]; exact_mod_cast hE
  have tileB : ∀ φ, multisetSumset (πL.inf φ) (Finset.univ.val.map fun j => (((e' : ℤ) - mh1.centredTensorWeight n 1 1 e' j : ℤ) : ℂ)) =
      apM (n * (n ^ 1 * 1)) 1 := fun φ => by
    rw [(apL n).1 ap φ, mh1.wf_tile on odd_one]
    exact b2.tile_v (Or.inl ⟨rfl, (mul_one n).symm⟩)
  have bT : Big L (red (tn r (W false))) := (hb true).2.2 false
  obtain ⟨B, w0, aB, sB⟩ := hI l n (n ^ 1 * 1) n e L M σ ι e' _ (θ false) (W false) (χ false) πL r har st filF n0
    (csL cs) aL hE' tileB (fun P hP => (spL P).2.1 (sph P hP)) irM (TensorProductLifting.irr_gen (bT.1.mono inf_le_left))
  have h3 : 2 * e + 2 * e' = n * (n ^ 1 * 1) - 1 := by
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
  have n1 : 1 < n * (n ^ 1 * 1) := by
    have : n ^ 1 * 1 = n := by simp
    rw [this]
    nlinarith [np.one_lt]
  have kn : Known L ι B (tn r (W false)) ∅ :=
    { odd := on.mul har.odd, one := n1, fd := fL, w0 := w0, att := aB, dv := dv0 L, ell := ell,
      sph := fun P hP _ => sB P hP, sc := by simp, irr := bT.1, pol := pF,
      unr := fun P hP h hl g hg => mt1.tensor_eq_one_of_eq_one₂ _ _ _
        (((cm.2 P hP hl).1 (sph P hP)).1 g ⟨hg.1, Gal_anti leL hg.2⟩) ((filF.out P hP h).2.2 hl g hg) }
  have bfL : IsDefiniteUnitaryBaseField l (n * (n ^ 1 * 1)) L := by
    have : n ^ 1 * 1 = n := by simp
    rw [this]
    exact (hBf l (n * n) K lp).1 L bf tL
  have tgt : Tgt L (tn R (W true)) (tn r (W false)) ∅ :=
    ⟨mt1.isRep_tensor₂ (tg.rep.mono (Gal_anti leL)) filT.rep, pT,
      mh1.iso_reduction_tensorRep (tg.iso.mono (Gal_anti leL)) (TensorProductLifting.Iso.of_eq fun g h => (hred g h).symm),
      fun P hP h hl g hg => mt1.tensor_eq_one_of_eq_one₂ _ _ _ (tg.unr P hP (by simp) hl g ⟨hg.1, Gal_anti leL hg.2⟩)
        ((filT.out P hP h).2.2 hl g hg)⟩
  obtain ⟨π₂, ow, oa, -, -⟩ := (hL l _ L ι B _ T₁ kn bfL bT r₁ t₁ c₁).2 _ tgt sim
  have ae : UnrAe L R := ⟨{l}, fun P hP off g hg =>
    tg.unr P hP (by simp) (off l (by simp) lp) g ⟨hg.1, Gal_anti leL hg.2⟩⟩
  obtain ⟨Ψ, cΨ, aΨ, iΨ⟩ := hU l n (n ^ 1 * 1) n e L M σ ι e' _ (θ true) (W true) (χ true) π₂ R har st filT on hE'
    ow oa (tg.rep.mono (Gal_anti leL)) ae irR
  have nz : (Finset.univ.val.map fun j => (((e' : ℤ) - mh1.centredTensorWeight n 1 n e' j : ℤ) : ℂ)) ≠ 0 := fun z => by
    have c1 : Multiset.card (Finset.univ.val.map fun j => (((e' : ℤ) - mh1.centredTensorWeight n 1 n e' j : ℤ) : ℂ)) = n ^ 1 * 1 := by
      rw [Multiset.card_map]; exact Finset.card_fin _
    rw [z] at c1
    exact har.odd.pos.ne' (c1.symm.trans Multiset.card_zero)
  have apΨ : HasArithmeticProgressionWeights Ψ 1 := fun φ => by
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e2 : rsC M Φ = φ := RingHom.ext hΦ
    rw [← e2]
    refine PolarisedDeformation.K.monomialIrreducibility_statement.2.1 _ _ _ nz ?_
    rw [iΨ Φ, mh1.wf_tile on odd_one]
    exact (b2.tile_v (Or.inr ⟨(mul_one n).symm, rfl⟩)).symm
  exact ⟨M, ‹_›, Ψ, tL.tail ⟨n, st⟩, (hb false).2.1, (hLo n M Ψ ⊥ n0 har.fdM cΨ.1).1.2 ⟨cΨ, apΨ⟩,
    by rw [← e1]; exact aΨ⟩

end T
end AutomorphyLifting
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace AutomorphyLifting
namespace TensorBigImage
open PolarisedDeformation

theorem irr_mono {A : Type} [Field A] {m : ℕ} {H H' : Subgroup G} (h : H ≤ H') {r : Rep m A}
    (hr : Irr H r) : Irr H' r :=
  fun V hV => hr V fun g hg => hV g (h hg)

theorem big_reduction_tensor (hA : AutomorphyLifting.T.AdequateTensorInduced) {l m c : ℕ} [Fact l.Prime] {K L X : Fld} {r : Rep m (Ol l)} {W : Rep c (Ol l)}
    (m0 : 0 < m) (c0 : 0 < c) (fK : FiniteDimensional ℚ K) (rr : IsRep (Gal K) r) (rW : IsRep (Gal L) W)
    (le : K ≤ L) (cX : cyc l ≤ X) (kill : ∀ g ∈ Gal X, red r g = 1) (bg : Big K (red r))
    (eIm : red r '' (Gal L ⊓ Gal (cyc l) : Subgroup G) = red r '' (Gal K ⊓ Gal (cyc l) : Subgroup G))
    (irL : Irr (Gal L ⊓ Gal (cyc l)) (red r)) (iW : Irr (Gal L ⊓ Gal X) (red W))
    (hU : ∃ U : Subgroup (GL (Fin c) (kl l)), Finite U ∧ ¬ l ∣ Nat.card U ∧ ∀ g ∈ Gal L, red W g ∈ U) :
    Big L (red (tn r W)) := by
  have le' := Gal_anti le
  obtain ⟨U, f, d, h⟩ := hU
  obtain ⟨a, b⟩ := hA m c l (Gal L ⊓ Gal (cyc l)) (Gal L ⊓ Gal X) (red r) (red W) m0 c0
    (fun x hx y hy => rr.1.red _ (le' hx.1) _ (le' hy.1)) (fun x hx y hy => rW.1.red _ hx.1 _ hy.1)
    ((TensorProductLifting.fin_img fK rr).subset (Set.image_mono fun g hg => le' hg.1)) irL (eIm ▸ bg.2.1)
    (fun g hg => ⟨hg.1, Gal_anti cX hg.2⟩) (fun g hg => kill g hg.2) iW ⟨U, f, d, fun g hg => h g hg.1⟩
  rw [PolarisedDeformation.kf.reduction_tensorRep]
  exact ⟨b, a, fun h z hz => le (bg.2.2 h z hz)⟩

end TensorBigImage

namespace T
open PolarisedDeformation PolarisedDeformation.b2 PolarisedDeformation.mh1

theorem hsB0 (hFl : PolarisedDeformation.K.Fl) (hSim : PolarisedDeformation.K.Sim) (hF : AutomorphyLifting.T.HarrisInducedUnramifiedExists) (hA : AutomorphyLifting.T.AdequateTensorInduced) (hIm : PolarisedDeformation.H.ImUp) :
    AutomorphyLifting.T.HarrisInducedPairExists := by
  intro l m e' _ uB K ι rB pmm m2 lm fdK rr cb bg
  have lp : l.Prime := Fact.out
  have om : Odd m := pmm.odd_of_ne_two m2
  have ok : Odd 1 := odd_one
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  have : NumberField K := nf K
  choose Xf fXf gXf KXf kf cf up using fun b => hIm l m K (rB b) fdK (rr b)
  obtain ⟨X, hX⟩ : ∃ X, X = Xf false ⊔ Xf true := ⟨_, rfl⟩
  have fX : FiniteDimensional ℚ X := hX ▸ fd_sup (fXf false) (fXf true)
  have gX : GalOver ⊥ X := hX ▸ galOver_sup₃ (gXf false) (gXf true)
  have hle : ∀ b, Xf b ≤ X := fun b => by
    cases b
    · exact hX ▸ le_sup_left
    · exact hX ▸ le_sup_right
  have KX : K ≤ X := (KXf false).trans (hle false)
  have kill : ∀ b, ∀ g ∈ Gal X, red (rB b) g = 1 := fun b g hg => kf b g (Gal_anti (hle b) hg)
  have cX : cyc l ≤ X := (cf false).trans (hle false)
  choose N fN _ leN pN using fun b => exists_connects_crystalline_diagonal hFl fK (rr b) fun P h h' => (cb b P h h').1
  obtain ⟨N₀, f0, l0, n0, -⟩ := exists_normal' (fd_sup (fd_sup (fN false) (fN true)) fX)
  have gX' : GalOver (kp K) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  have dv : IsSplitPlaceSetAwayFromEll l K (∅ : Set (Ideal Zb)) := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  obtain ⟨K₁, t1, f1, dj1, -, sL⟩ := enlarge2 hFl fdK fX gX' f0 n0 dv
  have le1 := le_of_fieldTower₃ t1
  have fK₁ : FiniteDimensional ℚ K₁ := f1.1.fd
  have : NumberField K₁ := nf K₁
  have lN : ∀ b, N b ≤ N₀ := fun b => by
    cases b
    · exact le_sup_left.trans (le_sup_left.trans l0)
    · exact le_sup_right.trans (le_sup_left.trans l0)
  have subN : ∀ b Q, Q.IsMaximal → (l : Zb) ∈ Q → loc K₁ Q ≤ Gal (N b) := fun b Q h h' =>
    (sL Q h h').2.trans (Gal_anti (lN b))
  have subX : ∀ Q, Q.IsMaximal → (l : Zb) ∈ Q → loc K₁ Q ≤ Gal X := fun Q h h' =>
    (sL Q h h').2.trans (Gal_anti (le_sup_right.trans l0))
  have ch : ∀ (b : Bool) (Q : Ideal Zb), ∃ (χ : Fin m → G → (Ol l)ˣ) (a : Fin m → (Qb →+* Ql l) → ℤ),
      (Q.IsMaximal ∧ (l : Zb) ∈ Q) → IsRep (loc K₁ Q) (TensorProductLifting.dg χ) ∧
      PadicHodge.D.cris m l K₁ Q (TensorProductLifting.dg χ) ∧ simB PadicHodge.D m l K₁ Q (rB b) (TensorProductLifting.dg χ) ∧
      (∀ g ∈ loc K₁ Q, red (TensorProductLifting.dg χ) g = 1) ∧
      (∀ i, IsRep (loc K₁ Q) (c1 (χ i)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (χ i)) ∧
        PadicHodge.D.dR 1 l K₁ Q (c1 (χ i)) fun τ => {a i τ}) ∧
      ∀ τ, Induces τ Q → (Finset.univ.val.map fun i => a i τ) = hodgeTateArithProgression l m (uB b) τ := fun b Q => by
    by_cases h : Q.IsMaximal ∧ (l : Zb) ∈ Q
    · obtain ⟨χ, a, p⟩ := chars hSim le1 fK fK₁ (fN b) h.1 h.2 (pN b Q h.1 h.2) (subN b Q h.1 h.2) (rr b)
        (cb b Q h.1 h.2).2 fun g hg => kill b g (subX Q h.1 h.2 hg)
      exact ⟨χ, a, fun _ => p⟩
    · exact ⟨fun _ _ => 1, fun _ _ => 0, fun z => (h z).elim⟩
  choose x a hx using ch
  obtain ⟨T, rT, tT, cT⟩ := reps_of hFl f1.1.tr.1 (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P})
    (B := {l}) fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  have hout : ∀ Q : Ideal Zb, Q.IsMaximal → ((l : Zb) ∈ Q ↔ ¬ GreenbergWilesCohomology.Out (kp K₁) T Q) := fun Q hm' =>
    ⟨fun h => cT Q ⟨hm', h⟩, fun h => by
      obtain ⟨Q', hQ', g, -, rfl⟩ := not_out h
      exact nat_mem_smul.2 (tT Q' hQ').2⟩
  choose θe hθ using fun b : ℤ => exists_eps (l := l) b
  obtain ⟨Bz, hBz⟩ : ∃ Bz : Fin 1 → ℤ, ∀ u, Bz u = ((e' : ℤ) - hf m) + m * ((u : ℕ) - hf 1) := ⟨_, fun _ => rfl⟩
  have sim0 : ∀ Q ∈ T, ∀ b : ℤ, IsRep (loc K₁ Q) (c1 (θe b)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (θe b)) ∧
      PadicHodge.D.dR 1 l K₁ Q (c1 (θe b)) (fun _ => {b}) := fun Q h b => by
    have rq : IsRep (loc K₁ Q) (rB true) := (rr true).mono (loc_le.trans (Gal_anti le1))
    exact (hSim l m m K₁ Q _ _ ⟨fK₁, (tT Q h).1, (tT Q h).2⟩ rq rq).2.2.2.2.2.1 b (θe b) (hθ b)
  obtain ⟨L, M, _, σ, θ, W, χ, tL, -, dj2, dj3, har, st, -, hW1, hred, hb⟩ :=
    hF l m e' true K₁ (X ⊔ K₁) ι T (fun b => centredTensorWeight m 1 (uB b) e')
      (fun b Q j τ => a b Q (pf m 1 j).1 τ + Bz (pf m 1 j).2)
      (fun b Q j g => x b Q (pf m 1 j).1 g * θe (Bz (pf m 1 j).2) g) pmm m2 lm f1 (fd_sup fX inferInstance)
      (galOver_sup f1.1 rfl gX (inf_le_left.trans le_sup_right))
      rT hout (fun Q h => (sL Q (tT Q h).1 (tT Q h).2).1) (fun b => wf_sym om ok)
      (fun b Q h τ hτ => by
        simp only [hBz]
        exact wf_ht ((hx b Q (tT Q h)).2.2.2.2.2 τ hτ))
      (fun b Q h j => by
        obtain ⟨-, -, -, rd, ci, -⟩ := hx b Q (tT Q h)
        obtain ⟨-, -, -, rd', -, -⟩ := hx true Q (tT Q h)
        obtain ⟨c1, c2, c3⟩ := ci (pf m 1 j).1
        obtain ⟨d1, d2, d3⟩ := sim0 Q h (Bz (pf m 1 j).2)
        obtain ⟨e1, e2, e3⟩ := c1_mul hSim ⟨fK₁, (tT Q h).1, (tT Q h).2⟩ c1 d1 c2 d2 c3 d3
        refine ⟨e1, e2, e3, fun g hg => ?_⟩
        have hg' : g ∈ loc K₁ Q := ⟨Ine_le_Dec Q hg.1, hg.2⟩
        rw [red_c1_mul (red_char (rd g hg') _), red_c1_mul (red_char (rd' g hg') _)])
  have fLd : FiniteDimensional ℚ L := har.fdL.1.fd
  have le2 := le_of_fieldTower₃ tL
  have leL := le1.trans le2
  have leM : K ≤ M := leL.trans har.le
  have djL : LinearlyDisjointFromGalois K L X := disj_trans dj1 (disj_mono dj2 le_sup_left)
  have djM : LinearlyDisjointFromGalois K M X := disj_trans dj1 (disj_mono dj3 le_sup_left)
  obtain ⟨T₁, r₁, t₁, c₁⟩ := reps_of hFl har.fdL.1.tr.1
    (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∃ Q ∈ T, ∃ s ∈ Gal K₁, P = s • Q}) (B := {l})
    fun P h => ⟨h.1, fun o => o l (by simp) lp h.2.1⟩
  refine ⟨L, M, ‹_›, σ, θ, W, χ, T₁, t1.trans tL, har, st, hred,
    fun b => ⟨(hb b).1, TensorBigImage.irr_mono inf_le_left ((up b X M (hle b) leM djM).2.2 (bg b).1), fun b' => ?_⟩,
    r₁, fun P h => (t₁ P h).2.1, ?_, fun P h h' => spl_mono f1.1 har.fdL.1 le2 (sL P h h').1, ?_⟩
  · obtain ⟨e, -, i⟩ := up b X L (hle b) leL djL
    exact TensorBigImage.big_reduction_tensor hA pmm.pos (by have := pmm.pos; simpa using this) fK (rr b) (hb b').1.rep leL
      (cX.trans le_sup_left) (fun g hg => kill b g (Gal_anti le_sup_left hg)) (bg b) e (i (bg b).1)
      (hb b').2.1 (hb b').2.2.1
  · intro P hm hl
    obtain ⟨Q, hQ, g, hg, rfl⟩ := not_out (cT P ⟨hm, hl⟩)
    by_cases hgK : g ∈ Gal K₁
    · obtain ⟨P', h', t, ht, e⟩ := not_out (c₁ _ ⟨hm, hl, Q, hQ, g, hgK, rfl⟩)
      exact ⟨P', h', t, ht, e⟩
    · obtain ⟨c, hc⟩ := mh1.exists_conj
      have cL : c ∈ Gal (kp L) := kb.conj_mem hc
      have cg : c * g ∈ Gal K₁ := f1.1.two c (kb.conj_mem hc) g hg (f1.1.cx c hc) hgK
      have hS : (c * g) • Q ∈ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∃ Q ∈ T, ∃ s ∈ Gal K₁, P = s • Q} :=
        ⟨smul_max _ (tT Q hQ).1, nat_mem_smul.2 (tT Q hQ).2, Q, hQ, _, cg, rfl⟩
      obtain ⟨P', h', t, ht, e⟩ := not_out (c₁ _ hS)
      refine ⟨P', h', c⁻¹ * t, mul_mem (inv_mem cL) ht, ?_⟩
      rw [mul_smul, ← e, ← mul_smul]
      simp
  · intro Q₁ hQ₁
    obtain ⟨mQ, lQ, Q, hQ, s, hs, rfl⟩ := t₁ Q₁ hQ₁
    obtain ⟨mQ₀, lQ₀⟩ := tT Q hQ
    obtain ⟨α, π₁, d1, e1⟩ := (hb true).2.2.2 Q hQ s hs
    obtain ⟨α', π₂, d2, e2⟩ := (hb false).2.2.2 Q hQ s hs
    obtain ⟨r0, c0, s0, rd0, -, -⟩ := hx false Q ⟨mQ₀, lQ₀⟩
    obtain ⟨r1, c1, s1, rd1, -, -⟩ := hx true Q ⟨mQ₀, lQ₀⟩
    obtain ⟨sa, ca, ra'⟩ := sim_conj le1 le2 fK₁ fLd mQ₀ lQ₀ hs (rr false) r0 c0 s0 rd0
    obtain ⟨sb, -, rb'⟩ := sim_conj le1 le2 fK₁ fLd mQ₀ lQ₀ hs (rr true) r1 c1 s1 rd1
    have iL : ∀ {n : ℕ} {ρ : Rep n (Ol l)}, IsRep (Gal K) ρ → IsRep (loc L (s • Q)) ρ := fun h =>
      h.mono (loc_le.trans (Gal_anti leL))
    refine sim_at1 hSim ⟨fLd, mQ, lQ⟩ (iL (rr false)) (iL (rr true)) ((hb true).1.rep.mono loc_le)
      ((hb false).1.rep.mono loc_le) sa sb ca ((hb true).1.ell _ mQ lQ).2.1 ((hb false).1.ell _ mQ lQ).2.1
      d1 d2 (hW1 rfl _ mQ lQ true) (hW1 rfl _ mQ lQ false) ra' rb' (phi (pf m 1) π₁ π₂) fun u g hg => ?_
    rw [e1 _ g hg, e2 _ g hg]
    simp only [phi_fst, phi_snd]
    exact mul_left_comm _ _ _

end T
end AutomorphyLifting

end
end
