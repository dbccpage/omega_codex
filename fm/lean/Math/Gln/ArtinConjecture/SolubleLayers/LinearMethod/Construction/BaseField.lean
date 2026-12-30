import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GroundFieldData
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Construction.Weights
import Gln.ArtinConjecture.SolubleLayers.Main.AxisData
noncomputable section
namespace ArtinSoluble.L
open Main R.Construct L.Construct
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti isOpen_Gal)
variable {B : ArtinGalois.Fam.Base} {Δ : Main.Data B} {c : ArtinGalois.Fam.Coef B} {G : Main.Ground Δ c} {Bl : Base B.p}

theorem Construct.not_isSquare {v : QPlace} {p : ℕ} (hv : v.char = p) (odd : p ≠ 2) {n : ℕ} (hn : Squarefree n) {z : Qb} (hz : z ^ 2 = -(n : Qb))
    (hI : ∀ τ ∈ v.I, τ z = z) {d : GQ} (hd : d ∈ v.D) (e : d z = -z) : ¬ IsSquare (-(n : ZMod p)) := by
  subst hv
  have pr := v.char_prime
  have := Fact.mk pr
  have cop := (Nat.coprime_primes pr Nat.prime_two).2 odd
  have int {z : Qb} {m : ℕ} (h : z ^ 2 = -(m : Qb)) {g : GQ} (e : g z = -z) : ∃ y : AlgebraicIntegers₃, y ^ 2 = -(m : AlgebraicIntegers₃) ∧ (g • y - y ∈ v.ideal → v.char ∣ m) := by
    let y : AlgebraicIntegers₃ := ⟨z, IsIntegral.of_pow two_pos (h ▸ (-(m : AlgebraicIntegers₃)).2)⟩
    have y2 : y ^ 2 = -(m : AlgebraicIntegers₃) := Subtype.ext h
    refine ⟨y, y2, fun k => cop.dvd_of_dvd_mul_left ((v.natCast_mem_iff _).1 ?_)⟩
    rw [show g • y = -y from Subtype.ext e] at k
    rw [show ((2 * m : ℕ) : AlgebraicIntegers₃) = y * (-y - y) by push_cast; linear_combination 2 * y2]
    exact v.ideal.mul_mem_left _ k
  rintro ⟨a, ha⟩
  obtain ⟨y, y2, hy⟩ := int hz e
  obtain ⟨b, hb⟩ : ∃ b : ℤ, y - b ∈ v.ideal := by
    have := (v.natCast_mem_iff (a.val ^ 2 + n)).2 ((ZMod.natCast_eq_zero_iff _ _).1 (by simp [pow_two, ← ha]))
    generalize a.val = b at this
    rw [show ((b ^ 2 + n : ℕ) : AlgebraicIntegers₃) = -((y - (b : ℤ)) * (y - (-b : ℤ))) by push_cast; linear_combination y2, neg_mem_iff] at this
    exact (v.isMaximal.isPrime.mem_or_mem this).elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨m, rfl⟩ := hy (by
    have : d • (y - b) ∈ (d • v).ideal := by rw [QPlace.smul_ideal]; exact Ideal.smul_mem_pointwise_smul _ _ _ hb
    rw [QPlace.mem_D.1 hd, smul_sub, show d • (b : AlgebraicIntegers₃) = b from map_intCast (MulSemiringAction.toRingHom GQ AlgebraicIntegers₃ d) b] at this
    simpa using sub_mem this hb)
  obtain ⟨τ, hτ, gen⟩ := v.exists_isTameGen
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (v.char : Qb) two_pos
  have p0 : (v.char : Qb) ≠ 0 := Nat.cast_ne_zero.2 pr.ne_zero
  have t := (div_eq_iff (ne_zero_pow two_ne_zero (hr.trans_ne p0))).1 (gen 2 cop.symm r hr).eq_neg_one_of_two_right
  obtain ⟨x, -, hx⟩ := int (z := z / r) (m := m) (by rw [div_pow, hz, hr]; push_cast; field_simp) (g := τ) (by simp [hI τ hτ, t, div_neg])
  exact pr.not_isUnit (hn _ (mul_dvd_mul_left _ (hx (hτ x))))

theorem Construct.ch₀ {d1} (d2 : ArtinGalois.Data.I2 d1) (g : GQ) : quadChar (-((d2.q1 * (d2.l1 * d2.l2) : ℕ) : ℚ)) g = chE d2 g * chR d2 g := by
  obtain ⟨a, -, b, c⟩ := d2.prime
  rw [← quadChar_mul (by simp [a.ne_zero, b.ne_zero, c.ne_zero])]; simp

theorem exists_base (Δ : Main.Data B) : ∃ Bl : Base B.p, Bl.IsOf Δ := by
  obtain ⟨n, hn⟩ : ∃ n, n = Δ.d2.q1 * (Δ.d2.l1 * Δ.d2.l2) := ⟨_, rfl⟩
  have odd : B.p ≠ 2 := by have := Δ.d3.ge7; omega
  have sf : Squarefree n := by
    obtain ⟨a, -, b, c⟩ := Δ.d2.prime
    have := Δ.d2.distinct
    simp at this
    simp only [hn, Nat.squarefree_mul_iff, Nat.coprime_mul_iff_right, Nat.coprime_primes, a, b, c, a.squarefree, b.squarefree, c.squarefree]
    tauto
  obtain ⟨z, hz, im⟩ : ∃ z : Qb, z ^ 2 = -(n : Qb) ∧ 0 < (Qb.toC z).im := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-(n : Qb)) two_pos
    rcases lt_trichotomy (Qb.toC z).im 0 with h | h | h
    · exact ⟨-z, by simpa, by simpa⟩
    · have e := congrArg (fun x => (Qb.toC x).re) hz
      have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero sf.ne_zero)
      simp [pow_two, h] at e; nlinarith
    · exact ⟨z, hz, h⟩
  have act (g : GQ) := apply_sqrt (a := -(n : ℚ)) (x := z) (by simpa) g
  simp only [hn, ch₀] at act
  let ι : ℂ →+* ℂ_[B.p] := (algebraMap (PadicAlgCl B.p) _).comp B.iC.symm.toRingHom
  have hι (a) : ι (B.iC a) = a := congrArg (algebraMap (PadicAlgCl B.p) ℂ_[B.p]) (B.iC.symm_apply_apply a)
  refine ⟨⟨⟨odd, ι, ⟨Gal Δ.d2.E, isOpen_Gal _⟩, Subgroup.index_eq_two_iff.2 ⟨Qb.conj, fun g => ?_⟩,
    fun h => absurd (chE_conj.symm.trans (quadChar_eq_one.2 h)) (by decide), fun v hv d hd => quadChar_eq_one.1 (dec_split Δ.d3 hv hd).1,
    1, one_ne_zero⟩, Δ.d3.ge7, B.jp, fun x => by rw [Δ.toC]; exact (hι _).symm, B.iC.symm.surjective.range_comp (algebraMap _ _),
    n, sf, ?_, z, hz, im, ?_⟩, ⟨hι, by rw [Δ.base.2.2.2.2]; rfl⟩, rfl, hn⟩
  · simp only [ArtinGalois.Data.I2.E, ← quadChar_eq_one, map_mul, chE_conj]
    generalize quadChar _ g = u; revert u; decide
  · obtain ⟨a, -, b, c⟩ := Δ.d2.cong
    have := congrArg (ZMod.castHom (dvd_mul_right 8 (Δ.d2.S.prod id)) (ZMod 8))
      (show (n : ZMod (8 * Δ.d2.S.prod id)) = -1 by rw [hn, Nat.cast_mul, Nat.cast_mul, a, b, c]; simp)
    rw [map_natCast, map_neg, map_one] at this
    exact (ZMod.natCast_eq_natCast_iff' n 7 8).1 this
  obtain ⟨v, hv⟩ := QPlace.exists_char_eq (Fact.out : B.p.Prime)
  obtain ⟨d, hd, e⟩ := exists_inert Δ.d3 hv
  refine not_isSquare hv odd sf hz (fun τ hτ => ?_) hd (by simp [act, e, (dec_split Δ.d3 hv hd).1])
  have := mem_k_iff.1 (mem_sup.1 (mem_sup.1 (mem_Gal.2 (Δ.d3.unr _ v.isMaximal (isOver hv).2 τ hτ 1))).2).1
  simp [act, this.1.1, this.2]

namespace Construct
variable {p : ℕ} [Fact p.Prime] (Bl : Base p)

theorem emb_apply (g : GQ) (x) : Bl.toZ.emb g x = Bl.j (g x) :=
  UniformSpace.Completion.coe_injective _ ((Bl.toZ.coe_emb g x).trans (Bl.coe_j _).symm)

theorem toGQ_dec_eq_loc_one (s) : toAbsoluteGalois p (Bl.dec₀ s) = Bl.toZ.loc 1 s := by
  obtain ⟨g, e, h⟩ := Bl.dec₀_spec s
  refine AlgEquiv.ext fun x => (Bl.toZ.emb 1).injective ?_
  rw [Bl.toZ.emb_loc]; simp [e, emb_apply, h]

theorem toAbsoluteGalois_dec_eq_loc (g s) : toAbsoluteGalois p (Bl.dec g s) = Bl.toZ.loc (toAbsoluteGalois p g) s := by
  rw [Bl.dec_apply, map_mul, map_mul, map_inv, toGQ_dec_eq_loc_one, ← Bl.toZ.loc_mul_left, one_mul]
end Construct

namespace Base.IsOf
variable (hB : Bl.IsOf Δ) {x : 𝔾 B.p}
include hB

theorem j_eq' : Bl.j = Δ.d3.j := hB.j_eq.trans Δ.base.2.2.2.1

theorem mem_E₀ : x ∈ Bl.E₀ ↔ chE Δ.d2 (toAbsoluteGalois _ x) * chR Δ.d2 (toAbsoluteGalois _ x) = 1 := by
  rw [← ch₀, ← hB.d₀_eq, quadChar_eq_one, mem_gal_sqrtField_iff (x := Bl.root) (by simp [Bl.root_sq])]
  exact (mem_adjoin (g := toAbsoluteGalois _ x) (S := {Bl.root})).trans (by simp)

theorem mem_EL_iff_chE_eq_one : x ∈ Bl.LimitFieldOfE ↔ chE Δ.d2 (toAbsoluteGalois _ x) = 1 := by
  change toAbsoluteGalois _ x ∈ Bl.E.toSubgroup ↔ _
  rw [hB.fits.E, Δ.base.2.2.2.2]; exact quadChar_eq_one.symm

theorem ell_ne (h : PartB2 Δ) (hx : (h.inOmega G).ground.General (toAbsoluteGalois _ x)) : Bl.ell x ≠ 0 := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn ⟨1, trivial⟩ Bl.continuous_ell.norm.continuousOn
  obtain ⟨z, -, zE, hz⟩ := Bl.exists_ell_ne Bl.LimitFieldOfE (Bl.place_mem 1)
  have y0 : Bl.ell y ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hz).trans_le (hy (Set.mem_univ z)))
  let a (g : GQ) : ℤ_[B.p] := ⟨Bl.ell (ofAbsGaloisRat _ g) / Bl.ell y, by
    rw [norm_div]; exact div_le_one_of_le₀ (hy (Set.mem_univ _)) (norm_nonneg _)⟩
  have ha (g) : (a g : ℚ_[B.p]) = Bl.ell (ofAbsGaloisRat _ g) / Bl.ell y := rfl
  have ne (x) : a (toAbsoluteGalois _ x) ≠ 0 ↔ Bl.ell x ≠ 0 := by rw [← PadicInt.coe_ne_zero, ha, Bl.ell_fixed]; simp [y0]
  have mem {g} : ofAbsGaloisRat B.p g ∈ Bl.LimitFieldOfE ↔ chE Δ.d2 g = 1 := by simp [hB.mem_EL_iff_chE_eq_one]
  have q := (toAbsoluteGalois B.p).continuous.isClosedMap.isQuotientMap (toAbsoluteGalois B.p).continuous fun g => ⟨ofAbsGaloisRat _ g, by simp⟩
  have ct : Continuous a := (Continuous.div_const ((q.continuous_iff (g := fun g => Bl.ell (ofAbsGaloisRat _ g))).2
    (Bl.continuous_ell.congr fun x => (Bl.ell_fixed x).symm)) _).subtype_mk _
  refine (ne x).1 (hx a ⟨fun s hs t ht => PadicInt.ext ?_, ct.continuousOn⟩ (fun c (hc : chE Δ.d2 c = -1) s _ => PadicInt.ext ?_)
    ⟨_, hB.mem_EL_iff_chE_eq_one.1 zE, (ne z).2 hz⟩)
  · simp only [PadicInt.coe_add, ha, map_mul, Bl.ell_mul (mem.2 hs) (mem.2 ht), add_div]
  · simp [ha, Bl.ell_conj, sign, mem, hc, neg_div]

def preModel (h : PartB2 Δ) (M : G.Model Bl.toZ) : PreModel G Bl :=
  have eE : M.S.E.E = Bl.LimitFieldOfE := SetLike.ext fun g => (M.fits.E g).trans (SetLike.ext_iff.1 hB.fits.E _).symm
  { toMain := M
    isOf := hB
    E_eq := eE
    v_eq := by
      obtain ⟨v, e, k⟩ := M.fits.P
      rw [k, place, inv_one, one_smul]
      congr 1; ext x
      rw [e, Bl.mem_v₀, hB.j_eq']; exact Δ.d3.hP x
    kF_le x hx := hB.mem_E₀.2 (by
      rw [hB.mem_EL_iff_chE_eq_one.1 (eE.le hx.2), one_mul]
      exact quadChar_eq_one.2 (mem_sup.1 ((h.inOmega G).gal_le_gal_subfield ((M.fits.F x).1 hx.1))).2)
    R_ell w hw φ hφ z := by
      have P := (h.inOmega G).isPatching h.c11
      replace hw : w ∈ patchPlaces Δ.d11 := by
        obtain ⟨g, v, rfl⟩ := w.exists_eq_smul_ofSeq
        obtain ⟨s, hs⟩ := M.S.F.exists_ofSeq g⁻¹
        have e : (g⁻¹⁻¹ * ofSeq B.p s)⁻¹ • g • Place.ofSeq B.p v = _ :=
          Eq.trans (by simp [mul_smul]) (Place.ofSeq_smul s⁻¹ v)
        have k := M.S.R_primeSet.1 _ (inv_mem hs) _ hw
        rw [e, M.fits.R, ← h.mem_patchPlaces, ← e] at k
        simpa only [smul_inv_smul] using P.primeSet.1 _ ((M.fits.F _).1 hs) _ k
      obtain ⟨x, xD, xK, -, gen⟩ := P.refl w hw
      have one : Bl.ell 1 = 0 := by simpa using Bl.ell_mul (one_mem _) (one_mem _)
      let H : Subgroup (𝔾 B.p) :=
        { carrier := {x | x ∈ Bl.LimitFieldOfE ∧ Bl.ell x = 0}
          one_mem' := ⟨one_mem _, one⟩
          mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [Bl.ell_mul a.1 b.1, a.2, b.2, add_zero]⟩
          inv_mem' a := ⟨inv_mem a.1, by simpa [one, a.2] using (Bl.ell_mul a.1 (inv_mem a.1)).symm⟩ }
      exact hB.ell_ne h gen (hφ.D_le (H := H) (Bl.LimitFieldOfE.isClosed.inter (isClosed_eq Bl.continuous_ell continuous_const))
        (fun y hy => ⟨eE.le (M.S.K_le_E hy.2), Bl.ell_unr (P.tame w hw) hy.1⟩) ⟨eE.le (M.S.K_le_E hφ.mem), z⟩
        ⟨xD, (M.fits.K x).2 (by rw [G.datumOf.2.1]; exact xK)⟩).2 }

end Base.IsOf
end ArtinSoluble.L
