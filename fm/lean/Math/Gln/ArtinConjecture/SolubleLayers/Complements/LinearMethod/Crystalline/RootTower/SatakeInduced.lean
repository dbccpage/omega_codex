import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.SatakeVertices
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Archimedean
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Crys.CrystallineJets
open Polynomial Multivectors
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G G' : Main.Ground Δ c} {B : Base J.p} (M : Model G B)

section
open Main.LayerFamilies Fam.Tr L.Construct
open DworkFamily.St (Gal)

set_option synthInstance.maxHeartbeats 200000 in
include M in
theorem CrystallineEulerFactor.isInd (hF : Main.FamilyTheorems) : ∃ π α : Z.Form, Like G.φ0 π ∧ π.G = Gal G.D.K ∧ π.N = J.p ∧ α.G = Gal (G.D.K ⊔ G.A.M) ∧
    (α.IsPadicAvatar B.ι fun g => (psiEta (G := G) 1 g : ℂ_[J.p])) ∧ π.IsInd α := by
  have hM := Fam.Partner.moreF
  obtain ⟨π, l, w⟩ : ∃ π, Like G.φ0 π ∧ π.wt = Main.weights J := by
    have ev : G.A.EvI (c := c) 1 ((Subring.subtype _).comp (Iwasawa.aug c.O _).toRingHom) := ⟨by simp, by simp⟩
    obtain ⟨χ, -, -, ap⟩ := G.axis.cl 1 _ _ .one ev G.seed.2.2.2
    obtain ⟨y, ext, -⟩ := (hF.f8_0 J _ c _ _ G.fam).2.2.2.2.1 χ _ ap.1
    obtain ⟨hy, like⟩ := like_axis M hM .one ev G.seed.2.2.2 ext
    exact (like.and (eventually_wt_eq_weights_of_isPushedForward hM Fam.Partner.arch M.fake hy)).exists.elim fun _ h => ⟨_, h⟩
  have gr : π.G = Gal G.D.K ∧ π.N = J.p := by obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, -⟩ := l; exact ⟨rfl, rfl⟩
  have hη (g) : (1 : G.A.Wax →* (PadicHodge.Qp J.p)ˣ) g ^ J.p ^ 0 = 1 := one_pow _
  obtain ⟨α, aG, av, ew, -⟩ := exists_avatar_with_weights (G' := G) B.toZ hη le_rfl
  have sub : α.G ≤ π.G := by rw [aG, gr.1]; exact fun _ h => (Main.LayerFamilies.mem_sup.1 h).1
  obtain ⟨f, f1, f2⟩ : ∃ f : Iwasawa M.Y.O M.S.W →+* PadicHodge.Qp J.p, (∀ o, f (algebraMap _ _ o) = Main.CrystallineBoundaryPoints.toQ M.toMain o) ∧ ∀ g, f (Iwasawa.of _ g) = 1 :=
    ⟨(Main.CrystallineBoundaryPoints.toQ M.toMain).comp (Iwasawa.aug _ _).toRingHom, by simp, by simp⟩
  refine ⟨π, α, l, gr.1, gr.2, aG, av, sub, ind_frob (Bz := B.toZ) sub av (t := G.A.t) ?_ ?_ ?_ ?_, ?_⟩ <;> simp only [aG, gr.1, w]
  · exact G.A.cos.1
  · exact G.A.cos.2.1
  · exact G.A.cos.2.2
  swap; exact ew
  refine (hasLog_baseChange (G' := G) hM M.fits M.base le_rfl hη .one G.seed.2.2.2 (M.Y.ind.map f) fun g => ?_).mono fun v ⟨r, hr, h⟩ => ?_
  · have r := (mem_M_iff le_rfl ((M.fits.K g).1 g.2)).symm.trans (CrystallineEulerFactor.mem_iff M g)
    change f (if 0 = M.S.act g 0 then algebraMap _ _ (M.Y.ψ 0 g).val * Iwasawa.of _ (M.S.ξ 0 g) else 0) = _
    rw [R.Setting.act, mul_zero, add_zero]
    by_cases k : M.S.rot g = 0
    · rw [if_pos k.symm, if_pos (r.2 k), f.map_mul, f1, f2, mul_one, CrystallineEulerFactor.psi_eq M g k]
    · rw [if_neg (Ne.symm k), if_neg (mt r.1 k), f.map_zero]
  have d0 : Z.resDeg (Gal G.D.K) v / Z.resDeg (Gal G.D.K) v ≠ 0 := deg_ne (ovDeg le_rfl v)
  simp only [Nat.div_self (Nat.pos_of_ne_zero (Nat.div_ne_zero_iff.1 d0).1), pow_one, Multiset.map_id'] at h
  rwa [Z.Form.H, l.euler hM (satAt G.seed.2.2.2.1 G.seed.2.2.2.2.1.1 hr)]

end

theorem sat_seed (hF : Main.FamilyTheorems) {g} (hg : g ∈ B.E₀) {a} (h : ArtinGalois.Fam.SatAt (Main.LayerFamilies.pl G.D.K ((toAbsoluteGalois J.p g)⁻¹ • B.v₀)) G.φ0 a) :
    ArtinGalois.Fam.hp J a = ∏ j, (1 - C (M.seed.loc M.S.K g j (Par.ϖ (B.fld M.S.K g)) /
      ∏ σ : Emb J.p (B.fld M.S.K g), σ (Par.ϖ (B.fld M.S.K g)) ^ M.seed.w (B.place g) j (side σ)) * X) := by
  have : Fam.IsIso B := ⟨fun z => (Set.ext_iff.1 B.range_ι z).trans (exists_congr fun _ => eq_comm)⟩
  obtain ⟨π, α, l, pG, N, aG, av, ind⟩ := CrystallineEulerFactor.isInd M hF
  have le : π.G ≤ B.E := fun x m => by
    simpa using M.X.le_E (ofAbsGaloisRat _ x) ((M.fits.K _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact pG.le m))
  rw [B.v₀_eq, ← B.toZ.inducedPlace_mul, one_mul] at h
  obtain ⟨z, ez, z1, inj⟩ := M.seed.generic _ le_rfl g hg (Par.ϖ (B.fld M.S.K g))
  obtain ⟨s, hs⟩ := Z.PartialLFunctionIdentity.exists_above π α (B.toZ.inducedPlace (toAbsoluteGalois _ g))
  obtain ⟨_, _, _, -, -, -, one, deg, -⟩ := Fam.Partner.locWell.1 π (π.pl (B.toZ.inducedPlace (toAbsoluteGalois _ g))) (Fam.Aut.tc le)
  have e := CrystallineEulerFactor.eq_prod (inj (Par.unif _).lt.ne) (fun j => norm_ne_zero_iff.1 (ne_zero_of_eq_one (z1 j))) (deg.trans (by rw [N, ZMod.card])) one fun j => by
    obtain ⟨t, ht, y, e, ey⟩ := CrystallineEulerFactor.vertex M aG av hg j
    obtain rfl : y = z j := B.ι.injective (ey.trans (ez j).symm)
    obtain ⟨w, m, k⟩ := hs.surjOn ⟨B.toZ.inducedPlace (toAbsoluteGalois _ g * t), Z.PartialLFunctionIdentity.place_eq_iff_exists_smul₃.2 ⟨t, pG.ge ht, by rw [B.toZ.inducedPlace_mul, smul_inv_smul]⟩, rfl⟩
    rw [(((Fam.Partner.inductionBaseChangeExact₂ Fam.Partner.locWell Fam.Partner.twEx Fam.Partner.lamEx Fam.Partner.functionalEquationInput_holds _ B.toZ this.out _ _ _ ind.le le).choose_spec.2.2
      _ _ _ rfl rfl hs).1 ind).1]
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ m)
    obtain ⟨_, -, c⟩ := Z.PartialLFunctionIdentity.place_eq_iff_exists_smul₃.1 k
    have d0 : Z.resDeg π.G w / Z.resDeg π.G w ≠ 0 := Main.LayerFamilies.deg_ne (Main.LayerFamilies.ovDeg (le_refl π.K) w)
    rw [k, e, Z.resDeg, aG, CrystallineEulerFactor.split G (by simpa using congrArg QPlace.char c), ← pG, ← Z.resDeg,
      Nat.div_self (Nat.pos_of_ne_zero (Nat.div_ne_zero_iff.1 d0).1), pow_one, comp_X]
  rw [l.euler Fam.Partner.moreF h] at e
  rw [show ArtinGalois.Fam.hp J a = (Z.ofRoots a).map J.iC.symm.toRingHom by simp [ArtinGalois.Fam.hp, Z.ofRoots, Polynomial.map_multiset_prod], e, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_X, map_C]
  exact congrArg (1 - C · * X) (J.iC.symm_apply_eq.2 (B.ι.injective ((ez j).trans (M.isOf.fits.ι _).symm)))

end ArtinSoluble.L.Crys.CrystallineJets
