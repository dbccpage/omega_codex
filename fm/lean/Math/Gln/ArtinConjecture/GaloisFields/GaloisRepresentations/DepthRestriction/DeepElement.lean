import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DepthRestriction.ConjugationIsometry
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DepthRestriction.LocalReduction
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.depthResZ

def ext2 {x y M : LocalCorrespondence.LF} (jy : LocalCorrespondence.Ext x y) (yM : LocalCorrespondence.Ext y M) : LocalCorrespondence.Ext x M :=
  ⟨yM.f.comp jy.f, yM.cont.comp jy.cont, jy.b.trans yM.b, fun a => by
    simp only [RingEquiv.trans_apply, RingHom.comp_apply]; rw [jy.comm, yM.comm]⟩

theorem deep {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hA : LocalCorrespondence.All)
    (hAN : ArtinGalois.LocalClassFieldConductor.ArtinReciprocityCommutesWithNorm) (hNU : ArtinGalois.PrincipalUnitNorms.NormUnit) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {x y z : LocalCorrespondence.LF} (jy : LocalCorrespondence.Ext x y) (j : LocalCorrespondence.Ext x z) {n : ℕ} (hn : 0 < n) (hdeg : jy.deg = n)
    (hq : y.q = x.q ^ n) (hnorm : letI := jy.f.toAlgebra; Normal x.K y.K)
    (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) (ϖ' : y.Kˣ) (hϖe : (ϖ' : y.K) = jy.f ϖ) (hϖ' : RamanujanSelberg.Unif y.v ϖ')
    (ϖz : z.Kˣ) (hϖz : RamanujanSelberg.Unif z.v ϖz)
    (D : ℕ) (hD : ∀ d : ℕ, 0 < d → d ≤ j.deg → ‖(ϖ : x.K) ^ D‖ ≤ ‖(d : x.K)‖)
    (χ : LocalCorrespondence.WD y 1) (e : ℕ) (he : 2 * D + 2 ≤ e)
    (h1 : ∀ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' e (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 → χ.ρ w = 1)
    (w0 : y.W) (hw0c : ArtinGalois.EllipticPrimeRank.Congr y ϖ' (e - 1) (a y w0 : y.K)) (hw0 : χ.ρ w0 ≠ 1) (w : x.W) :
    ∃ h : z.W, LocalCorrespondence.LF.deg h = 0 ∧ ArtinGalois.EllipticPrimeRank.Congr z ϖz (e - 1 - D) (a z h : z.K) ∧
      ∀ g : x.W, j.Im h g → ∀ k : y.W, jy.Im k (w * g * w⁻¹) → χ.ρ k ≠ 1 := by
  obtain ⟨t, ht, hs, hfix, hcomm⟩ := exists_aut jy hnorm (deg_ne' jy) w
  have hiso := t_isom hT hL hAN jy hn hdeg hq w t ht hs hcomm
  obtain ⟨M, yM, zM, hb, hf, hdM⟩ := composite hA jy j
  set d := yM.deg with hddef
  have hd0 : 0 < d := Nat.pos_of_ne_zero (deg_ne' yM)
  obtain ⟨c1, hc1⟩ := hs (a y w0 : y.K)
  have hc1c : ArtinGalois.EllipticPrimeRank.Congr y ϖ' (e - 1) c1 := by
    unfold ArtinGalois.EllipticPrimeRank.Congr at hw0c ⊢
    rw [← hiso (c1 - 1), map_sub, map_one, hc1]; exact hw0c
  have hdn : ‖(ϖ' : y.K) ^ D‖ ≤ ‖(d : y.K)‖ := by
    rw [hϖe, ← map_pow, ← map_natCast jy.f d]
    exact f_ge jy (pow_ne_zero _ ϖ.ne_zero) (hD d hd0 hdM)
  have hϖ1 : ‖(ϖ' : y.K)‖ ≤ 1 := (unif_lt hϖ').le
  obtain ⟨u, hu, hud⟩ := pow_approx y ϖ' hϖ1 d D e hdn he c1 hc1c
  have hm1 : 1 ≤ e - 1 - D := by omega
  have hu1 : ‖u‖ = 1 := norm_one_of_congr hϖ' hm1 hu
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu1; exact zero_ne_one hu1
  have hfu0 : yM.f u ≠ 0 := (map_ne_zero _).2 hu0
  obtain ⟨hh, hhh⟩ := (hL.1 M).1 (Units.mk0 (yM.f u) hfu0)
  obtain ⟨k1, hk1, -⟩ := hT.llc.2.1.2.1 y M yM hh
  obtain ⟨h, hzh, -⟩ := hT.llc.2.1.2.1 z M zM hh
  have hay : ((a y k1 : y.Kˣ) : y.K) = u ^ d := by
    rw [hAN a ε r hL y M yM hh k1 hk1, hhh, Units.val_mk0, nm_f_eq_pow_deg]
  have haz : ((a z h : z.Kˣ) : z.K) = zM.nm (yM.f u) := by
    rw [hAN a ε r hL z M zM hh h hzh, hhh, Units.val_mk0]
  obtain ⟨ϖM, hϖM⟩ := unif_exists M
  have hzf0 : zM.f ϖz ≠ 0 := (map_ne_zero _).2 ϖz.ne_zero
  have hzf1 : ‖zM.f ϖz‖ < 1 := ArtinGaloisProofs.NormCharacterOnUnits.f_lt (unif_lt hϖz)
  obtain ⟨l, hl⟩ := exists_l hL.1 hϖM hzf0 hzf1
  have hcong : ArtinGalois.EllipticPrimeRank.Congr M ϖM (l * (e - 1 - D)) (yM.f u) := by
    unfold ArtinGalois.EllipticPrimeRank.Congr at hu ⊢
    have e1 : yM.f u - 1 = yM.f (u - 1) := by rw [map_sub, map_one]
    rw [e1]
    have s1 := f_depth yM ϖ' (e - 1 - D) (b := u - 1) hu
    have s2 : ‖yM.f ϖ'‖ ≤ ‖zM.f ϖz‖ := by
      rw [hϖe, hf]
      have hjl := f_unif_le j hϖ hϖz
      have hj0 : j.f ϖ ≠ 0 := (map_ne_zero _).2 ϖ.ne_zero
      exact f_ge zM hj0 hjl
    calc ‖yM.f (u - 1)‖ ≤ ‖yM.f ϖ'‖ ^ (e - 1 - D) := s1
      _ ≤ ‖zM.f ϖz‖ ^ (e - 1 - D) := by gcongr
      _ = ‖(ϖM : M.K) ^ (l * (e - 1 - D))‖ := by rw [hl, ← norm_pow, ← pow_mul]
  have hzc := hNU z M zM ϖz ϖM l hϖz hϖM hl (e - 1 - D) (yM.f u) hcong
  rw [← haz] at hzc
  refine ⟨h, deg_zero_of hL.1 h (norm_one_of_congr hϖz hm1 hzc), hzc, ?_⟩
  intro g hg k hk
  have hk1g : jy.Im k1 g := by
    obtain ⟨g1, hg1, -⟩ := hT.llc.2.1.2.1 x y jy k1
    have hE1 : (ext2 jy yM).Im hh g1 := fun s => by
      show yM.b (jy.b (g1.1.1 s)) = hh.1.1 (yM.b (jy.b s))
      rw [hg1, hk1]
    have hE2 : (ext2 jy yM).Im hh g := fun s => by
      show yM.b (jy.b (g.1.1 s)) = hh.1.1 (yM.b (jy.b s))
      rw [hb, hb, hg, hzh]
    obtain ⟨g2, -, hu2⟩ := hT.llc.2.1.2.1 x M (ext2 jy yM) hh
    have : g1 = g := (hu2 g1 hE1).trans (hu2 g hE2).symm
    rw [← this]; exact hg1
  have hak := reciprocity_conj_equivariant_of_aut hL hAN jy w t ht hs hcomm g k1 k hk1g hk
  rw [hay] at hak
  have hw0n : ‖((a y w0 : y.Kˣ) : y.K)‖ = 1 := norm_one_of_congr hϖ' (by omega) hw0c
  have hq1 : ((a y (k * w0⁻¹) : y.Kˣ) : y.K) = t (u ^ d) / t c1 := by
    rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, hak, hc1, div_eq_mul_inv]
  have htc1 : ‖t c1‖ = 1 := by rw [hc1]; exact hw0n
  have htc0 : t c1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at htc1; exact zero_ne_one htc1
  have hcong2 : ArtinGalois.EllipticPrimeRank.Congr y ϖ' e ((a y (k * w0⁻¹) : y.Kˣ) : y.K) := by
    unfold ArtinGalois.EllipticPrimeRank.Congr
    rw [hq1, show t (u ^ d) / t c1 - 1 = (t (u ^ d) - t c1) / t c1 by field_simp, norm_div, htc1, div_one,
      ← map_sub, hiso]
    exact hud
  have hdeg0 : LocalCorrespondence.LF.deg (k * w0⁻¹) = 0 :=
    deg_zero_of hL.1 _ (norm_one_of_congr hϖ' (by omega) hcong2)
  have hχ := h1 _ hcong2 hdeg0
  intro hk1
  apply hw0
  calc χ.ρ w0 = χ.ρ (k * w0⁻¹)⁻¹ * χ.ρ k := by rw [← map_mul, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    _ = 1 := by
        rw [hk1, mul_one]
        have : χ.ρ (k * w0⁻¹) * χ.ρ (k * w0⁻¹)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        rw [hχ, one_mul] at this; exact this

end ArtinGaloisProofs.depthResZ
