import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.SatakeBaseChange
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.SatakeBaseChangeWeight
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.EulerFactors
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Crys.CrystallineJets
open Polynomial Multivectors
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G G' : Main.Ground Δ c} {R : Type} [CommRing R]

private theorem satAt_unique {K : DworkFamily.St.Fld} [NumberField K] {n} {φ : RamanujanSelberg.G K n → ℂ} (pos : 0 < n) (cu : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ) {w a b} (h : ArtinGalois.Fam.SatAt w φ a)
    (k : ArtinGalois.Fam.SatAt w φ b) : a = b := by
  obtain ⟨ar, ε, r, L⟩ := Fam.Partner.moreF.ins.llc.2.2.1
  obtain ⟨⟨V, v⟩, -, e⟩ := (Fam.Partner.moreF.ins.smo K n φ pos cu).1 ar ε r L w
  obtain ⟨Φ, hΦ⟩ := Z.Form.FC.exists_frob (LocalCorrespondence.lf w)
  exact (((e V a v).1 h).2 Φ hΦ).symm.trans (((e V b v).1 k).2 Φ hΦ)

set_option synthInstance.maxHeartbeats 200000

theorem eulerAt_baseChange (hF : Main.FamilyTheorems) {l : ArtinGalois.Fam.DatumLiesOver G.D G'.D} {b} (bc : ArtinGalois.Fam.IsFamilyBaseChangeMap G'.fam G.fam l b) {g : G.fam.TT →+* R} (hg : Germ.IsGerm G.fam g)
    (hg' : Germ.IsGerm G'.fam (g.comp b)) {w : RamanujanSelberg.Pl G.D.K} {w' : RamanujanSelberg.Pl G'.D.K} (hw : (J.p : NumberField.RingOfIntegers G.D.K) ∈ w.asIdeal) {e : ℕ}
    (ov : ArtinGalois.Fam.LiesOverWithResidueDegree w' w e) {α : ZMod J.p → R} (h : Germ.EulerAt G.fam g w (∏ j, (1 - C (α j) * X))) :
    Germ.EulerAt G'.fam (g.comp b) w' (∏ j, (1 - C (α j ^ e) * X)) := by
  obtain ⟨Q, q, -⟩ := hg'.exists_euler hF (w := w') (by
    obtain ⟨P, -, a, b⟩ := ov.1
    rw [← b, Ideal.mem_comap, map_natCast] at hw; rwa [← a, Ideal.mem_comap, map_natCast])
  suffices ∏ j, (1 - C (α j ^ e) * X) = Q from this ▸ q
  ext i
  obtain ⟨h, P, h0, eP, lim⟩ := h
  obtain ⟨h', P', h0', eP', lim'⟩ := q
  obtain ⟨d, d0, hd⟩ := bc.2.2.2
  obtain ⟨U, hU⟩ := SatAlg.exists_univ J.p e i
  obtain ⟨t, ht⟩ := SatAlg.exists_eqn U P (P'.map b) (algebraMap _ _ h) (b (algebraMap _ _ h')) (algebraMap _ _ d) i
  have u := hU (Finset.univ.val.map α) (by simp)
  simp only [Z.ofRoots, Multiset.map_map] at u
  refine u.symm.trans (((ht g).2 _ Q eP ((P'.map_map b g).trans eP') (hg.unit _ h0) (hg'.unit _ h0') (hg.unit _ d0)).1
    (hg.eq_zero hF fun χ x Fs ap one sph => by_contra fun ne => ne ?_))
  obtain ⟨n, n', nd⟩ := (ht x).1 ne
  obtain ⟨χ', Fs', ap', up⟩ := hd χ x Fs ap nd
  obtain ⟨a, ha, la⟩ := lim χ x Fs ap one n sph
  obtain ⟨a', ha', la'⟩ := lim' χ' _ Fs' ap' (satake_weight_eq_one_baseChange bc ap.1 ap'.1 one) n' (up.mono fun _ h => h.2.2.2.1)
  refine ((ht x).2 _ _ (smul_inv_smul₀ n _).symm ((P'.map_map b x).trans (smul_inv_smul₀ n' _).symm) n.isUnit n'.isUnit nd.isUnit).2
    (tendsto_nhds_unique_of_eventuallyEq ((((U.map (Int.castRingHom _)).continuous_eval.congr fun _ => MvPolynomial.eval_map ..).tendsto _).comp (tendsto_pi_nhds.2 la)) (la' i) ?_)
  filter_upwards [ha, ha', up] with m ha ha' up
  rw [satAt_unique J.fp.out.pos ⟨up.2.1, up.2.2.2.1⟩ ha' ((Fam.Partner.baseChangeTowerProperties_of_ins Fam.Partner.moreF.ins J _ _ _ J.fp.out.pos l.reach _ _ up).1 _ _ _ _ ov ha)]
  obtain ⟨_, -, -, card, -⟩ := ha
  simpa only [Z.ofRoots, ArtinGalois.Fam.hp, Multiset.map_map, Function.comp_def, map_pow] using hU ((a m).map J.iC.symm) ((Multiset.card_map ..).trans card)

end ArtinSoluble.L.Crys.CrystallineJets
