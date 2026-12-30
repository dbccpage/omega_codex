import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part54
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.C Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.A.P.Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {W : ValuationSubring T.KK} {s y : T.KK} {I : Subgroup Y.Q} {R : Subring T.KK}
  {a u : T.KK} {k : ℕ} (H : c3S T v D x W s y I R)
include H
theorem c3S.bd (O : OpenSubgroup Y.Q) : ∃ C, ∀ a ∈ fx (Qb p) T.af O, v (D a) ≤ C * v a := by
  have := tower_isGalois_fixedField_top T
  have := (tower_finrank_level_eq_index T O O.isOpen).1
  refine sh_bd (IntermediateField.extendScalars (tower_fixedField_top_le T O)) H.H0.hv (fun σ a => ?_) D fun t => (H.lv ⊤ le_top).2 t t.2
  obtain ⟨c, -, e⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 ⊤ isOpen_univ).2.2 σ.toRingEquiv fun z hz => σ.commutes ⟨z, hz⟩
  rw [← H.vi c a, ← e]; rfl
theorem c3S.hasSum_expansion_and_derivative (m : u ∈ R) (w1 : W.valuation (u - 1) < 1) (U : c3U T D W s y (u ^ p ^ k - 1)) (d0 : D u ≠ 0) (du : D s / D u ∈ R) (z0 : ∃ z, IsOrdinaryPointOver T v x W z ∧ z u = 1) (h : a ∈ R)
    {K : IntermediateField ℚ_[p] (Qb p)} {G : Set T.KK} (fd : FiniteDimensional ℚ_[p] K) (mG : a ∈ G) (le : G ⊆ fractionsUnitDenominatorAt W R) (g : isClosedUnderDivisionWithRemainder (u - 1) (K : Set (Qb p)) G) :
    ∃ c : ℕ → Qb p, FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range c)) ∧ IsGreatest (Set.range fun n => ‖c n‖) (v a) ∧ (v a ≤ 1 → W.valuation (a - algebraMap _ _ (c 0)) < 1) ∧
      ∀ z, IsOrdinaryPointOver T v x W z → HasSum (fun n => c n * (z u - 1) ^ n) (z a) ∧ HasSum (fun n => (n + 1 : ℕ) * c (n + 1) * (z u - 1) ^ n) (z (D a / D u)) := by
  have na := H.H0.hv
  have pt := H.co.1
  have q0 : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
  have S1 := H.H0.un1 (H.un U (O := ⊤) le_top)
  have fr := c3_fr na H.H0.p1 (pt.1 u (by simpa using add_mem ((W.valuation_le_one_iff _).1 w1.le) (one_mem W))) k
  have v1 : v (u - 1) = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) q0).1 (by rw [← map_pow, abv_eq_of_abv_sub_lt₂ na (fr.trans_eq S1.symm), S1])
  have wq := W.valuation.map_eq_of_sub_lt (valuation_lt_valuation_of_abv_lt_one pt fr S1)
  have mw := sub_mem m (one_mem R)
  have dR : ∀ a ∈ R, D a / D u ∈ R := fun a o => by simpa only [div_mul_div_cancel₀ H.s0] using mul_mem (H.dR a o) du
  have dw : D (u - 1) = D u := by simp
  have zw : ∀ z, IsOrdinaryPointOver T v x W z → z (u - 1) = z u - 1 := fun z k => by rw [(H.hom k.1).sub m (one_mem _), (H.hom k.1).one]
  obtain ⟨O, mO⟩ : ∃ O : OpenSubgroup Y.Q, a ∈ fx (Qb p) T.af O ∧ u - 1 ∈ fx (Qb p) T.af O :=
    ⟨⟨(MulAction.stabilizer _ a).comap T.af, T.lin.2 a⟩ ⊓ ⟨(MulAction.stabilizer _ (u - 1)).comap T.af, T.lin.2 _⟩, (tower_mem_fixedField_iff T _ _).2 fun _ o => o.1, (tower_mem_fixedField_iff T _ _).2 fun _ o => o.2⟩
  obtain ⟨C, hC⟩ := H.bd O
  generalize u - 1 = w at *
  have w0 : w ≠ 0 := v.ne_zero_iff.1 (v1 ▸ one_ne_zero)
  obtain ⟨r, c, rfl, e⟩ := c3_seq g mG
  have mr := fun n => le (e n).1
  have er := fun n => (e n).2.2
  obtain ⟨o, k0, e0⟩ := z0
  obtain ⟨o', Z, q⟩ := H.ext k0
  have b := Z.remainder_and_coeff_le (mem_fractionsUnitDenominatorAt_of_mem mw) mr er na H.H0.hc v1 (by rw [q w mw, zw o k0, e0, sub_self])
  have rO : ∀ n, r n ∈ fx (Qb p) T.af O := fun n => by
    induction n with
    | zero => exact mO.1
    | succ n ih => simpa only [sub_eq_iff_eq_add'.2 (er n), mul_div_cancel_left₀ _ w0] using div_mem (sub_mem ih ((fx (Qb p) T.af O).algebraMap_mem (c n))) mO.2
  have hK : IntermediateField.adjoin ℚ_[p] (Set.range c) ≤ K := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨n, rfl⟩; exact (e n).2.1)
  refine ⟨c, .of_injective (IntermediateField.inclusion hK).toLinearMap (IntermediateField.inclusion_injective hK), ⟨by_contra fun n => ?_, by rintro _ ⟨n, rfl⟩; exact (b n).2⟩, fun a1 => ?_, fun z k => ?_⟩
  · have lt : ∀ j, ‖c j‖ < v (r 0) := fun j => (b j).2.lt_of_ne fun o => n ⟨j, o⟩
    have a0 := (norm_nonneg _).trans_lt (lt 0)
    have sm : ∀ j, v (r 0 - w ^ j * r j) < v (r 0) := fun j => by
      induction j with
      | zero => simpa using a0
      | succ j ih =>
        rw [show r 0 - w ^ (j + 1) * r (j + 1) = r 0 - w ^ j * r j + w ^ j * algebraMap _ _ (c j) by rw [er j]; ring]
        exact abv_add_lt_of_lt_of_lt na ih (by simpa [v1, H.H0.hc] using lt j)
    obtain ⟨d, hd⟩ : ∃ d : Qb p, v (algebraMap _ _ d * r 0) = 1 := by
      obtain ⟨n, n0, N, -, f, e, -⟩ := H.nrm h
      obtain ⟨O, o, q⟩ := c3_st f
      obtain ⟨c, hc⟩ := (H.lv O o).1.nrm q
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (Nat.pos_of_ne_zero n0)
      exact ⟨d, (pow_eq_one_iff_of_nonneg (v.nonneg _) n0).1 (by rw [map_mul, mul_pow, H.H0.hc, ← norm_pow, hd, norm_inv, ← hc, e, inv_mul_cancel₀ (pow_pos a0 n).ne'])⟩
    obtain ⟨n, n0, N, -, O, o, mN, l⟩ := H.nrm' (mul_mem (H.cR d) h) hd.le
    have pn : v ((algebraMap _ _ d * r 0) ^ n) = 1 := by rw [map_pow, hd, one_pow]
    obtain ⟨j, hj⟩ := (H.lv O o).1.ord (H.up U.1) (H.un U o) mN ((abv_eq_of_abv_sub_lt₂ na (l.trans_eq pn.symm)).trans pn)
    rw [W.valuation.map_eq_of_sub_lt (valuation_lt_valuation_of_abv_lt_one pt l pn), ← wq, map_pow, map_pow, ← pow_mul] at hj
    replace hj := hj.trans (pow_le_of_le_one zero_le ((W.valuation_le_one_iff _).2 (H.ordinary_mem_of_val_le_one _ (mul_mem (H.cR d) h) hd.le)) n0)
    have d1 : 0 < v (algebraMap _ T.KK d) := v.pos fun o => by simp [o] at hd
    rw [← W.valuation.map_eq_of_sub_lt (y := w ^ (p ^ k * j + 1) * (algebraMap _ _ d * r (p ^ k * j + 1))) (valuation_lt_valuation_of_abv_lt_one pt (by
      rw [mul_left_comm, ← mul_sub, map_mul, v.map_sub, ← hd, map_mul]; exact mul_lt_mul_of_pos_left (sm _) d1) hd), map_mul, map_pow] at hj
    refine (hj.trans (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (mem_of_mem_fractionsUnitDenominatorAt_of_val_le_one pt H.ordinary_mem_of_val_le_one (mul_mem (mem_fractionsUnitDenominatorAt_of_mem (H.cR d)) (mr _)) ?_)))).not_gt
      (pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 w0)) w1 (Nat.lt_succ_self _))
    rw [← hd, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (b _).1 d1.le
  · rw [sub_eq_iff_eq_add'.2 (er 0)]
    exact valuation_mul_lt_one_of_lt_one_of_mem w1 (mem_of_mem_fractionsUnitDenominatorAt_of_val_le_one pt H.ordinary_mem_of_val_le_one (mr _) ((b _).1.trans a1))
  obtain ⟨o, Z, q⟩ := H.ext k
  have l : ‖o w‖ < 1 := by rw [q w mw]; exact H.lt k mw w1
  have vn : ∀ n : ℕ, v n ≤ 1 := fun n => natCast_mem (integralElementsSubring₂ na) n
  have s1 := Z.sum (mem_fractionsUnitDenominatorAt_of_mem mw) mr er l b
  have s2 := Z.sum (r := fun n => n * r (n + 1) + D (r n) / D u) (c := fun n => (n + 1 : ℕ) * c (n + 1)) (M := max (v (r 0)) (|C| * v (r 0) / v (D u))) (mem_fractionsUnitDenominatorAt_of_mem mw)
    (fun n => add_mem (mul_mem (natCast_mem _ n) (mr _)) (deriv_div_mem_fractionsUnitDenominatorAt dR (mr n))) (fun n => by
      rw [er n, map_add, D.map_algebraMap, D.leibniz, dw, smul_eq_mul, smul_eq_mul, map_mul, map_natCast, ← sub_eq_iff_eq_add.2 (er (n + 1))]
      push_cast
      field_simp
      ring) l fun n => ⟨(na _ _).trans (max_le_max (by rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) (vn n)).trans (b _).1) (by
        rw [map_div₀]
        exact div_le_div_of_nonneg_right ((hC _ (rO n)).trans (mul_le_mul (le_abs_self C) (b n).1 (v.nonneg _) (abs_nonneg C))) (v.nonneg _))), le_max_of_le_left (by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (b _).2)⟩
  rw [q w mw, zw z k] at s1 s2
  simp only [Nat.cast_zero, zero_mul, zero_add, q _ (dR _ h), PadicComplex.coe_eq, map_mul, map_natCast] at s2
  exact ⟨q _ h ▸ s1, s2⟩
end

theorem c3_of (_ : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth) (kv : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists) (_ : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs) (pt : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma) (_ : ProPGrothendieck.CurveTowers.A.P.SheetsOfOneRadius) (_ : ProPGrothendieck.CurveTowers.A.P.RemovalOfPoles) (_ : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerRootsExist) (_ : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscEquivariance) : ProPGrothendieck.CurveTowers.A.P.C3 := by
  intro p hp Y T v D x auxiliaryFullCondition na vc mx dx ζ _ gd vi hζ τ T₀ m oy lg ld i0 τ0 W s co ms
  obtain ⟨-, -, f2, f3, -⟩ := oy
  obtain ⟨t, rt, kt, -⟩ := f3 ⊤ fun q => ⟨q, trivial, fun a _ => by simp⟩
  have hI : ∀ {d}, d ∈ t.ker ↔ d ∈ DistinguishedElements T v := Set.ext_iff.1 kt _
  have P := fun O => pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi hζ W
  have hR : ∀ {a}, a ∈ regularAtPlacesSubring (PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W) ↔ a ∈ OrdinaryDiscRegularFunctions T x W := ((P ⊤ s co).2.2.1 _).symm
  obtain ⟨y, ey, hy⟩ : ∃ y, (y = x ∨ y = x⁻¹) ∧ y ∈ W := (W.mem_or_inv_mem x).elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
  have H : c3S T v D x W s y t.ker (regularAtPlacesSubring (PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W)) := ⟨vi, hI, fun d h => by_contra fun n => by
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := t d)) (Ne.symm n)
      exact hN (h (N.toOpenSubgroup.comap t rt.1) fun e o => show t e ∈ N by rw [show t e = 1 from o]; exact one_mem _) rfl, co,
    by simpa [lg.1] using abv_eq_one_of_valuation_eq_one co.1 ms, hR, by rintro rfl; simp at dx, mx, ey, fun O o =>
      have g := f2 O fun _ q => o (hI.2 q)
      ⟨((ProPGrothendieck.CurveTowers.A.P.both_charts_of_level_good_reduction s0_holds p Y T v D x auxiliaryFullCondition na vc mx dx O g).2 y ey).2 W co.1 hy, fun a q => by simpa [dx] using (g.1.2.2.2.2 a q).2⟩,
    fun a q => hR.2 ((P ⊤ s co).1 a (hR.1 q)), fun S c => (P ⊤ S c).2.1, fun z h a q => ((P ⊤ s co).2.2.2 z h).1 a (hR.1 q), fun O z h d q => ((P O s co).2.2.2 z h).2.1 d fun a o => q a (hR.2 o)⟩
  have tr := fun z h z' h' => (((P ⊤ s co).2.2.2 z h).2.2 z' h').2
  have ku := fun k => kv p Y T v D ζ t x na vc hζ rt vi (fun _ => hI) gd.1 dx ⊤ _ x k ld.1 gd.1
  have ur : ∀ V t, IsPlaceTrivialOnConstants (Qb p) V → (∀ a ∈ chartLocalRing (fx (Qb p) T.af ⊤) y W, a ∈ V) → IsParameterAt (fx (Qb p) T.af ⊤) V t → ∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation t := fun V t pl hV h w l => by
    let P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (Qb p) T.KK := ⟨V, SurfaceActionLimitTower.A.place_algebraMap_mem pl, pl.1⟩
    obtain ⟨U, hU⟩ := (SurfaceActionWeightCriterion.level_places_extend_and_restrict T ⊤ isOpen_univ).2 P
    obtain ⟨_, _, _, _, -⟩ := T.curveCondition
    obtain ⟨u, hu⟩ := AbsoluteGrothendieck.ResiduesAndForms.C.Res.exists_isUnif_thm U
    obtain ⟨-, a, b⟩ := k0_unif T P (fun d => co.3 V d ⟨pl, fun a ha => (H.H0.sz pl hV (H.lr.2 ha)).imp fun c o => ⟨o, (H.H0.loc pl hV (H.lr.2 ha) o).2⟩⟩) U u hU hu
    exact (b w l).trans (h.2.2 _ u.2 a)
  clear P
  generalize regularAtPlacesSubring (PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W) = R at *
  generalize t.ker = I at *
  refine ⟨fun z h => ⟨H.pc h, fun k d => ⟨fun o => hI.1 (H.ip k o), fun o => H.pi k (hI.2 o)⟩⟩, fun k k0 => ?_⟩
  have z := (hζ k).1
  have q0 : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
  have kL : ∀ u, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k u → u ^ p ^ k ∈ fx (Qb p) T.af ⊤ := fun u h => (tower_mem_fixedField_top_iff T _).2 fun d => by
    rw [map_pow, h.2 ⟨d, trivial⟩, smul_pow, pow_right_comm, z.pow_eq_one, one_pow, one_smul]
  have w1 : ∀ u, W.valuation (u - 1) < 1 → W.valuation u = 1 := fun u h => by simpa using W.valuation.map_eq_of_sub_lt (x := 1) (by simpa using h)
  refine ⟨?_, fun u ⟨_, km, mu, mu', lu⟩ => ?_⟩
  · obtain ⟨a, km⟩ := (ku k).1
    obtain ⟨g, mg, o, l⟩ := c3_root H.H0 ur q0 km.1 (kL a km)
    have u1 := w1 _ l
    refine ⟨g * a, k0, ⟨fun e => ne_zero_of_valuation_eq_one₂ u1 (by rw [e, zero_pow q0]), fun d => by rw [map_mul, (tower_mem_fixedField_top_iff T _).1 mg, km.2 d, mul_smul_comm]⟩, hR.1 (H.pR (Nat.pos_of_ne_zero q0) o),
      hR.1 (H.pR (Nat.pos_of_ne_zero q0) (inv_pow (g * a) _ ▸ inv_mem_chartLocalRing o u1)), (pow_lt_one_iff q0).1 ?_⟩
    rw [← map_pow, ← sub_add_cancel (_ ^ _) ((g * a) ^ p ^ k - 1)]
    exact W.valuation.map_add_lt (valuation_lt_one_of_abv_lt_one co.1 (c3_fr na H.H0.p1 ((pow_le_one_iff_of_nonneg (v.nonneg _) q0).1 (map_pow v _ _ ▸ H.H0.v1 o)) k)) l
  rw [← hR] at mu mu'
  have u1 := w1 u lu
  have v1 := abv_eq_one_of_valuation_eq_one co.1 u1
  have u0 := km.1
  have mf := H.RA' (O := ⊤) le_top (pow_mem mu (p ^ k)) (kL u km) (by simp [v1])
  have dm : v (p ^ k * D u / u - m) < 1 := by
    obtain ⟨n, h1, h2⟩ := ((((ku k).2 1).1 u km (by rw [dx, mul_one, map_pow]; exact pow_lt_one₀ (v.nonneg _) H.H0.p1 k0)).2.and ld.2).exists
    obtain ⟨a, o⟩ := (ku n).1
    simpa using abv_sub_lt_of_lt_of_lt na (h2 a o) (h1 a o)
  have vq : v (p ^ k * D u) = 1 := by simpa only [map_div₀, v1, div_one, lg.1] using abv_eq_of_abv_sub_lt₂ na (dm.trans_eq lg.1.symm)
  have d0 : D u ≠ 0 := fun e => by simp [e] at vq
  have df : D (u ^ p ^ k - 1) / D s = u ^ p ^ k * (p ^ k * D u / u / D s) := by
    rw [map_sub, D.map_one_eq_zero, D.leibniz_pow, ← pow_sub_one_mul q0 u, nsmul_eq_mul, smul_eq_mul, Nat.cast_pow]
    field_simp
    ring
  have U : c3U T D W s y (u ^ p ^ k - 1) := ⟨sub_mem mf (one_mem _), by rw [← mul_geom_sum]; exact valuation_mul_lt_one_of_lt_one_of_mem lu (sum_mem fun j _ => pow_mem ((W.valuation_le_one_iff _).1 u1.le) j), by
    rw [df, map_mul, map_pow, u1, one_pow, one_mul, ← ms]
    exact W.valuation.map_eq_of_sub_lt (ms ▸ valuation_lt_one_of_abv_lt_one co.1 (by rwa [← sub_div, map_div₀, H.ds, div_one]))⟩
  have du : D s / D u ∈ R := by
    have := mul_mem (mul_mem (mul_mem (pow_mem mu (p ^ k)) (pow_mem (natCast_mem R p) k)) mu') (H.LR (inv_mem_chartLocalRing ((H.H0.dv H.us.1 co.2.2).2 _ U.1) (by rw [← div_eq_inv_mul]; exact U.2.2)))
    have p0 : (p : T.KK) ^ k ≠ 0 := fun e => by simp [e] at vq
    convert this using 1
    rw [← div_eq_inv_mul, df]
    field_simp
  have hu : ∀ d, T.af d u = ζ k ^ (τ d).toAdd.appr k • u := fun d => km.2 ⟨d, trivial⟩
  have t1 : T.af T₀ u = ζ k • u := by rw [hu, τ0, pow_appr_eq_pow_of_toZModPow_eq (a := 1) z.pow_eq_one (by simp), pow_one]
  have ok : ∀ d, ζ k ^ (τ d).toAdd.appr k = 1 → d ∈ OrdinaryCyclicTowerLevel τ k := fun d o => by
    obtain ⟨j, e⟩ := z.dvd_of_pow_eq_one _ o
    have := add_mem (PadicInt.appr_spec k (τ d).toAdd) (Ideal.mem_span_singleton.2 ⟨j, (by rw [e]; push_cast; rfl : (((τ d).toAdd.appr k : ℕ) : ℤ_[p]) = _)⟩)
    rwa [sub_add_cancel] at this
  have zs : ∀ z, IsOrdinaryPointOver T v x W z → z (u ^ p ^ k - 1) = z u ^ p ^ k - 1 ∧ ‖z u - 1‖ < 1 ∧ ∀ c : Qb p, z (c • u) = c * z u := fun z h => by
    have Z := H.hom h.1
    exact ⟨by rw [Z.sub (pow_mem mu _) (one_mem _), Z.pow mu, Z.one], by simpa only [Z.sub mu (one_mem _), Z.one] using H.lt h (sub_mem mu (one_mem _)) lu, fun c => by rw [Algebra.smul_def, Z.mu (H.cR c) mu, Z.cs]⟩
  have z0 : ∀ z, IsOrdinaryPointOver T v x W z → z u ≠ 0 := fun z h e => by simpa [e] using (zs z h).2.1
  have pts : ∀ c : ℂ_[p], ‖c - 1‖ < 1 → ∃ z, IsOrdinaryPointOver T v x W z ∧ z u = c := fun c l => by
    obtain ⟨o, h, e⟩ := H.pts U (c := c ^ p ^ k - 1) (lt_of_le_of_lt (by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero q0
      simpa [hn] using hz_pow (d := 1) (η := 1) ((norm_eq_of_norm_sub_lt_norm₂ (by simpa using l)).trans norm_one).le norm_one.le n) l)
    rw [(zs o h).1, sub_left_inj] at e
    have : NeZero (p ^ k) := ⟨q0⟩
    obtain ⟨j, -, hj⟩ := (z.map_of_injective (algebraMap _ ℂ_[p]).injective).eq_pow_of_pow_eq_one (ξ := c / o u) (by rw [div_pow, ← e, div_self (pow_ne_zero _ (z0 o h))])
    exact ⟨_, H.pi h (pow_mem (hI.2 i0) j), by rw [Function.comp, act_generator_pow_eq_pow_smul t1, (zs o h).2.2, PadicComplex.coe_eq, map_pow, hj, div_mul_cancel₀ _ (z0 o h)]⟩
  have f0 : ∀ {a}, a ∈ fx (Qb p) T.af ⊤ → ∀ d ∈ I, T.af d a = a := fun o d _ => (tower_mem_fixedField_top_iff T _).1 o d
  refine ⟨v1, hR.1 du, vq, fun c => ⟨pts c, fun ⟨o, h, e⟩ => e ▸ (zs o h).2.1⟩, fun o o' h h' => ⟨?_, fun e => ?_⟩, fun a ma f => ?_⟩
  · have l1 := H.lip U (H.LR H.us.1) (f0 co.2.2.1) h h'
    have l2 := H.lip H.us (H.LR U.1) (f0 (mem_field_of_mem_chartLocalRing U.1)) h h'
    rw [H.H0.un1 (H.un U (O := ⊤) le_top), one_mul] at l2
    rw [H.H0.un1 co.2.2, one_mul] at l1
    rw [le_antisymm l1 l2, (zs o h).1, (zs o' h').1, sub_sub_sub_cancel_right]
  · obtain ⟨d, -, hd⟩ := tr o h.1 o' h'.1 fun a ma f => by simpa [(zs o h).1, (zs o' h').1, e, sub_eq_zero] using H.lip U (hR.2 ma) (f0 f) h' h
    refine ⟨d, ⟨hI.1 (H.ip h ⟨H.pn h.1 d, fun a ma f l => by rw [Function.comp, ← hd a ma]; exact h'.2 a ma f l⟩), ok d ?_⟩, hd⟩
    have := hd u (hR.1 mu)
    rw [hu, (zs o h).2.2, ← e, eq_comm, mul_eq_right₀ (z0 o h), PadicComplex.coe_eq] at this
    exact (algebraMap _ ℂ_[p]).injective (this.trans (map_one _).symm)
  obtain ⟨K, G, h1, h2, h3, h4⟩ := H.sr z (fun d => ⟨_, hu d⟩) (hI.2 i0) t1 mu mu' u0 U (hR.2 ma) fun d o e => f d ⟨hI.1 o, ok d (smul_left_injective _ u0 (((hu d).symm.trans e).trans (one_smul _ u).symm))⟩
  exact H.hasSum_expansion_and_derivative mu lu U d0 du (pts 1 (by simp)) (hR.2 ma) h1 h2 h3 h4
end ProPGrothendieck.CurveTowers.A.P
