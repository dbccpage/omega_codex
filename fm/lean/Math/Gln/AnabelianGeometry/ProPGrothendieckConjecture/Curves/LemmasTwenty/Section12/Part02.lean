import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.C (isClosedUnderDivisionWithRemainder c3H c3_seq c3_cl c3_per)
open ProPGrothendieck.CurveTowers.O (padicComplex_norm_sub_le_max₄ norm_eq_of_norm_sub_lt_norm₂ norm_le_of_hasSum_of_forall_le hz_pow regularAtPlacesSubring)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {W : ResidueDisc₂ T.KK} {s S : T.KK} {φ : W.A →+* PowerSeries (Qb p)} {R : Subring T.KK}
  {a u w : T.KK} {k : ℕ} {ξ β : Qb p} {T₀ : Y.Q} (z : IsPrimitiveRoot ξ (p ^ k)) (hu : ∀ d, ∃ n : ℕ, T.af d u = ξ ^ n • u) (t1 : T.af T₀ u = ξ • u)
section
include t1 in
theorem action_generator_pow_eq_pow_smul (j : ℕ) : T.af (T₀ ^ j) u = ξ ^ j • u := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, section12_lemma20, t1, section12_lemma23, ih, smul_smul, pow_succ']
include z hu t1
theorem trace_sum_fixed (f : ∀ d, T.af d u = u → T.af d a = a) (d) : T.af d (∑ j ∈ Finset.range (p ^ k), T.af (T₀ ^ j) a) = ∑ j ∈ Finset.range (p ^ k), T.af (T₀ ^ j) a := by
  have key : ∀ d e, T.af d u = T.af e u → T.af d a = T.af e a := fun d e h => by
    have := f (e⁻¹ * d) (by rw [section12_lemma20, h, map_inv]; exact (T.af e).symm_apply_apply u)
    rw [← congrArg (T.af e) this, ← section12_lemma20, mul_inv_cancel_left]
  obtain ⟨n, e⟩ := hu d
  rw [map_sum]
  refine .trans (Finset.sum_congr rfl fun j _ => ?_) (c3_per (f := fun j => T.af (T₀ ^ j) a) (fun j => key _ _ (by rw [action_generator_pow_eq_pow_smul t1, action_generator_pow_eq_pow_smul t1, pow_add, z.pow_eq_one, one_mul])) n)
  rw [← section12_lemma20]
  exact key _ _ (by rw [section12_lemma20, action_generator_pow_eq_pow_smul t1, action_generator_pow_eq_pow_smul t1, section12_lemma23, e, smul_smul, pow_add])
omit hu in
theorem c3_dec (u0 : u ≠ 0) : ∑ i ∈ Finset.range (p ^ k), (∑ j ∈ Finset.range (p ^ k), T.af (T₀ ^ j) (a * u ^ i)) * u⁻¹ ^ i = (p ^ k : ℕ) * a := by
  have e : ∀ i j, T.af (T₀ ^ j) (a * u ^ i) * u⁻¹ ^ i = (ξ ^ j) ^ i • T.af (T₀ ^ j) a := fun i j => by
    rw [map_mul, map_pow (T.af _), action_generator_pow_eq_pow_smul t1, smul_pow, mul_smul_comm, smul_mul_assoc, mul_assoc, ← mul_pow, mul_inv_cancel₀ u0, one_pow, mul_one]
  simp only [Finset.sum_mul, e]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos hp.out.pos k)) fun j m o => ?_]
  · simp
  rw [← Finset.sum_smul, geom_sum_eq (z.pow_ne_one_of_pos_of_lt o (Finset.mem_range.1 m)), pow_right_comm, z.pow_eq_one, one_pow, sub_self, zero_div, zero_smul]
theorem c3S.sr (H : c3S T v D W s φ R) (m : u ∈ R) (m' : u⁻¹ ∈ R) (u0 : u ≠ 0) (ew : u = 1 + algebraMap _ _ β * w) (U : c3U T D W s ((algebraMap _ _ β ^ p ^ k)⁻¹ * (u ^ p ^ k - 1))) (h : a ∈ R) (f : ∀ d, T.af d u = u → T.af d a = a) :
    ∃ (K : IntermediateField ℚ_[p] (Qb p)) (G : Set T.KK), FiniteDimensional ℚ_[p] K ∧ a ∈ G ∧ G ⊆ R ∧ isClosedUnderDivisionWithRemainder w (K : Set (Qb p)) G := by
  choose K G fd mG le g using fun i : Finset.range (p ^ k) => H.ser U (sum_mem fun j _ => H.st (T₀ ^ j) (mul_mem h (pow_mem m i.1))) (trace_sum_fixed z hu t1 fun d e => by rw [map_mul, map_pow, e, f d e])
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) β)
  obtain ⟨K', fd', k1, k2⟩ : ∃ K' : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K' ∧ (∀ i, K i ≤ K') ∧ β ∈ K' :=
    ⟨(⨆ i, K i) ⊔ IntermediateField.adjoin ℚ_[p] {β}, inferInstance, fun i => (le_iSup K i).trans le_sup_left, SetLike.le_def.1 le_sup_right (IntermediateField.mem_adjoin_simple_self _ β)⟩
  let E := (⋃ i, G i) ∪ (algebraMap (Qb p) T.KK '' K' ∪ {u, u⁻¹})
  have e0 : ∀ c ∈ K', algebraMap _ _ c ∈ Subring.closure E := fun c o => Subring.subset_closure (.inr (.inl ⟨c, o, rfl⟩))
  have e1 : u ∈ Subring.closure E := Subring.subset_closure (.inr (.inr (.inl rfl)))
  have e2 : u⁻¹ ∈ Subring.closure E := Subring.subset_closure (.inr (.inr (.inr rfl)))
  have e3 : ∀ i, ∀ b ∈ G i, b ∈ Subring.closure E := fun i b o => Subring.subset_closure (.inl (Set.mem_iUnion.2 ⟨i, o⟩))
  have e4 : w * algebraMap _ _ β = u - 1 := by rw [ew]; ring
  refine ⟨K', Subring.closure E, fd', ?_, Subring.closure_le.2 ?_, c3_cl K'.toSubfield (fun c o => .inr (.inl ⟨c, o, rfl⟩)) ?_⟩
  · have := mul_mem (e0 _ (inv_mem (natCast_mem _ (p ^ k)))) (sum_mem (t := Finset.range (p ^ k))
      (f := fun i => (∑ j ∈ Finset.range (p ^ k), T.af (T₀ ^ j) (a * u ^ i)) * u⁻¹ ^ i) fun i o => mul_mem (e3 _ _ (mG ⟨i, o⟩)) (pow_mem e2 i))
    rwa [c3_dec z t1 u0, ← map_natCast (algebraMap (Qb p) T.KK), ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero k hp.out.ne_zero)), map_one, one_mul] at this
  · rintro b (o | ⟨c, -, rfl⟩ | rfl | rfl)
    exacts [let ⟨i, o⟩ := Set.mem_iUnion.1 o; le i o, H.cR c, m, m']
  · rintro b (o | ⟨c, o, rfl⟩ | o | o)
    · obtain ⟨i, o⟩ := Set.mem_iUnion.1 o
      obtain ⟨c, mc, b', mb, e⟩ := g i b o
      exact ⟨c, k1 i mc, _, mul_mem (e0 _ k2) (mul_mem (sum_mem (t := Finset.range (p ^ k)) fun j _ => pow_mem e1 j) (mul_mem (e0 _ (inv_mem (pow_mem k2 (p ^ k)))) (e3 i b' mb))), by
        rw [← mul_assoc, e4, ← mul_assoc, mul_geom_sum, e, map_inv₀, map_pow]; ring⟩
    · exact ⟨c, o, 0, zero_mem _, by simp⟩
    · exact ⟨1, one_mem _, _, e0 _ k2, by simp [o, e4]⟩
    · exact ⟨1, one_mem _, _, mul_mem (e0 _ k2) (neg_mem e2), by rw [o, map_one, ← mul_assoc, e4, mul_neg, sub_mul, mul_inv_cancel₀ u0]; ring⟩
end
theorem c3S.exists_hasSum_and_hasSum_deriv (H : c3S T v D W s φ R) (m : u ∈ R) (w1 : W.W.valuation (u - 1) < 1) (U : c3U T D W s S) (fr : v ((u - 1) ^ p ^ k - S) < 1) (d0 : D u ≠ 0) (du : D s / D u ∈ R) (z0 : ∃ z, IsLocalDiscPoint T W z ∧ z u = 1) (h : a ∈ R)
    {K : IntermediateField ℚ_[p] (Qb p)} {G : Set T.KK} (fd : FiniteDimensional ℚ_[p] K) (mG : a ∈ G) (le : G ⊆ R) (g : isClosedUnderDivisionWithRemainder (u - 1) (K : Set (Qb p)) G) :
    ∃ c : ℕ → Qb p, FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range c)) ∧ IsGreatest (Set.range fun n => ‖c n‖) (v a) ∧ (v a ≤ 1 → W.W.valuation (a - algebraMap _ _ (c 0)) < 1) ∧
      ∀ z, IsLocalDiscPoint T W z → HasSum (fun n => c n * (z u - 1) ^ n) (z a) ∧ HasSum (fun n => (n + 1 : ℕ) * c (n + 1) * (z u - 1) ^ n) (z (D a / D u)) := by
  have na := H.H0.na
  have pt := H.H0.pt
  have q0 : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
  obtain ⟨-, S1, ws, -⟩ := H.H0.par U.1 U.2.1 U.2.2
  have v1 : v (u - 1) = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) q0).1 (by rw [← map_pow, abv_eq_of_abv_sub_lt₂ na (fr.trans_eq S1.symm), S1])
  have wq := W.W.valuation.map_eq_of_sub_lt (valuation_lt_valuation_of_abv_lt_one pt fr S1)
  have mw := sub_mem m (one_mem R)
  have dR : ∀ a ∈ R, D a / D u ∈ R := fun a o => by simpa only [div_mul_div_cancel₀ H.s0] using mul_mem (H.dR a o) du
  have dw : D (u - 1) = D u := by simp
  have zw : ∀ z, IsLocalDiscPoint T W z → z (u - 1) = z u - 1 := fun z k => by rw [(H.hom k).sub m (one_mem _), (H.hom k).one]
  obtain ⟨O, mO⟩ : ∃ O : OpenSubgroup Y.Q, a ∈ fx (Qb p) T.af O ∧ u - 1 ∈ fx (Qb p) T.af O :=
    ⟨⟨(MulAction.stabilizer _ a).comap T.af, T.lin.2 a⟩ ⊓ ⟨(MulAction.stabilizer _ (u - 1)).comap T.af, T.lin.2 _⟩, (section12_lemma19 T _ _).2 fun _ o => o.1, (section12_lemma19 T _ _).2 fun _ o => o.2⟩
  obtain ⟨C, hC⟩ := H.bd O
  generalize u - 1 = w at *
  have w0 : w ≠ 0 := v.ne_zero_iff.1 (v1 ▸ one_ne_zero)
  obtain ⟨r, c, rfl, e⟩ := c3_seq g mG
  have mr := fun n => le (e n).1
  have er := fun n => (e n).2.2
  obtain ⟨o, k0, e0⟩ := z0
  have Z := H.hom k0
  have b := Z.remainder_and_coeff_le mw mr er na H.H0.vc v1 (by rw [zw o k0, e0, sub_self])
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
        exact abv_add_lt_of_lt_of_lt na ih (by simpa [v1, H.H0.vc] using lt j)
    obtain ⟨d, hd⟩ : ∃ d : Qb p, v (algebraMap _ _ d * r 0) = 1 := by
      obtain ⟨n, n0, N, -, f, e, -⟩ := H.nrm h
      obtain ⟨c, hc⟩ := H.H0.nrm ((section12_lemma24 T _).2 f) (v.pos_iff.1 (e ▸ pow_pos a0 n))
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero n0)
      exact ⟨d, (pow_eq_one_iff_of_nonneg (v.nonneg _) n0).1 (by rw [map_mul, mul_pow, H.H0.vc, ← norm_pow, hd, ← e, ← abv_smul_eq_norm_mul H.H0.vc, hc])⟩
    obtain ⟨n, n0, N, mN, -, l⟩ := H.nrm' (mul_mem (H.cR d) h) hd.le
    have pn : v ((algebraMap _ _ d * r 0) ^ n) = 1 := by rw [map_pow, hd, one_pow]
    obtain ⟨j, hj⟩ := H.H0.ord' mN ((abv_eq_of_abv_sub_lt₂ na (l.trans_eq pn.symm)).trans pn)
    rw [W.W.valuation.map_eq_of_sub_lt (valuation_lt_valuation_of_abv_lt_one pt l pn), ← ws, ← wq, map_pow, map_pow, ← pow_mul] at hj
    replace hj := hj.trans (pow_le_of_le_one zero_le ((W.W.valuation_le_one_iff _).2 (H.mem_valuationSubring_of_le_one (mul_mem (H.cR d) h) hd.le)) n0)
    have d1 : 0 < v (algebraMap _ T.KK d) := v.pos fun o => by simp [o] at hd
    rw [← W.W.valuation.map_eq_of_sub_lt (y := w ^ (p ^ k * j + 1) * (algebraMap _ _ d * r (p ^ k * j + 1))) (valuation_lt_valuation_of_abv_lt_one pt (by
      rw [mul_left_comm, ← mul_sub, map_mul, v.map_sub, ← hd, map_mul]; exact mul_lt_mul_of_pos_left (sm _) d1) hd), map_mul, map_pow] at hj
    refine (hj.trans (mul_le_of_le_one_right' ((W.W.valuation_le_one_iff _).2 (H.mem_valuationSubring_of_le_one (mul_mem (H.cR d) (mr _)) ?_)))).not_gt
      (pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 w0)) w1 (Nat.lt_succ_self _))
    rw [← hd, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (b _).1 d1.le
  · rw [sub_eq_iff_eq_add'.2 (er 0)]
    exact valuation_mul_lt_one_of_lt_one_of_mem w1 (H.mem_valuationSubring_of_le_one (mr _) ((b _).1.trans a1))
  clear Z
  have Z := H.hom k
  have l := H.lt k mw w1
  have vn : ∀ n : ℕ, v n ≤ 1 := fun n => natCast_mem (integralElementsSubring₂ na) n
  have s1 := Z.sum mw mr er l b
  have s2 := Z.sum (r := fun n => n * r (n + 1) + D (r n) / D u) (c := fun n => (n + 1 : ℕ) * c (n + 1)) (M := max (v (r 0)) (|C| * v (r 0) / v (D u))) mw
    (fun n => add_mem (mul_mem (natCast_mem _ n) (mr _)) (dR _ (mr n))) (fun n => by
      rw [er n, map_add, D.map_algebraMap, D.leibniz, dw, smul_eq_mul, smul_eq_mul, map_mul, map_natCast, ← sub_eq_iff_eq_add.2 (er (n + 1))]
      push_cast
      field_simp
      ring) l fun n => ⟨(na _ _).trans (max_le_max (by rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) (vn n)).trans (b _).1) (by
        rw [map_div₀]
        exact div_le_div_of_nonneg_right ((hC _ (rO n)).trans (mul_le_mul (le_abs_self C) (b n).1 (v.nonneg _) (abs_nonneg C))) (v.nonneg _))), le_max_of_le_left (by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (b _).2)⟩
  rw [zw z k] at s1 s2
  simp only [Nat.cast_zero, zero_mul, zero_add, PadicComplex.coe_eq, map_mul, map_natCast] at s2
  exact ⟨s1, s2⟩
end

theorem c3_of (_ : AllLocalLayersSmooth) (kv : LocalKummerFormExists) (pt : LocalDiscPointsLemma) (_ : LocalSheetsOfOneRadius) (_ : LocalPoleRemovalLemma) (_ : LocalKummerRootsExist) (_ : LocalDiscEquivariance) : C3 := by
  intro p hp Y T v D x ζ _ na vc sm dx vi hI hζ ϱ τ T₀ m r1 r2 hr _ m1 ld τ0 W s co ms
  obtain ⟨p1, p2, p3, p4⟩ := pt p Y T v D x ζ ⊤ na vc sm dx vi hI hζ W s co
  obtain ⟨_, φ, f1, f2, f3, f4⟩ := co.1.2.2.2.2.2
  have hR : ∀ {a}, a ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) ↔ a ∈ LocalDiscRegularFunctions T W := (p3 _).symm
  have H : c3S T v D W s φ (regularAtPlacesSubring (PlaceLiesInLocalDisc p W)) := ⟨⟨na, vc, co.1, fun _ => f1, f2, f3, f4⟩, vi, hI, by simpa [m1] using abv_eq_one_of_valuation_eq_one co.1.1 ms, hR, Iff.rfl, fun a q => by simpa [dx] using (sm.2.2.2.2 a q).2,
    fun a q => hR.2 (p1 a (hR.1 q)), p2, fun z h a q => (p4 z h).1 a (hR.1 q)⟩
  have tr := fun z h z' h' => ((p4 z h).2.2 z' h').2
  have ku := fun k => kv p Y T v D x ζ ⊤ na vc sm dx vi hI hζ _ x k ld.1 sm
  have pr : ‖(p : Qb p)‖ < ‖ϱ 0‖ := by
    have e : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), PadicAlgCl.norm_extends, Padic.norm_p]
    have o : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    obtain b | b := r1.eq_or_lt
    · rw [e, b]; exact inv_lt_one_of_one_lt₀ o
    refine e ▸ r2.trans_lt (pow_lt_self_of_lt_one₀ (norm_pos_iff.2 fun n => ?_) b (Nat.one_lt_pow two_ne_zero hp.out.one_lt))
    rw [n, norm_zero, zero_pow (pow_ne_zero _ hp.out.ne_zero)] at r2
    exact r2.not_gt (by positivity)
  have pt := co.1.1
  simp only [H.pc]
  clear p1 p2 p3 p4 f1 f2 f3 f4
  generalize regularAtPlacesSubring (PlaceLiesInLocalDisc p W) = R at *
  refine ⟨fun z h => ⟨⟨1, H.pn h 1⟩, fun k d => iff_of_true (H.pn h d) (hI d)⟩, fun k k0 => ?_⟩
  have z := (hζ k).1
  have q0 : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
  have hk : ϱ k ^ p ^ k = ϱ 0 := by
    clear k0 z q0
    induction k with
    | zero => simp
    | succ k i => rw [pow_succ', pow_mul, (hr k).1, i]
  obtain ⟨-, y₀, k₀, l₀⟩ := hr k
  rw [← hk] at r1 pr ld ⊢
  unfold IsLocalLevelParameter
  generalize ϱ k = β at *
  have β1 : ‖β‖ ≤ 1 := by rwa [norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) q0] at r1
  have ρ0 := (norm_nonneg _).trans_lt pr
  have β0 : β ≠ 0 := by rintro rfl; rw [zero_pow q0, norm_zero] at ρ0; exact ρ0.false
  have vp : v p < ‖β ^ p ^ k‖ := by rwa [← map_natCast (algebraMap (Qb p) T.KK), vc]
  have kL : ∀ u, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k u → ∀ d, T.af d (u ^ p ^ k) = u ^ p ^ k := fun u h d => by
    rw [map_pow, h.2 ⟨d, trivial⟩, smul_pow, pow_right_comm, z.pow_eq_one, one_pow, one_smul]
  have w1 : ∀ u, W.W.valuation (u - 1) < 1 → W.W.valuation u = 1 := fun u h => by simpa using W.W.valuation.map_eq_of_sub_lt (x := 1) (by simpa using h)
  have w2 : ∀ u, W.W.valuation u < 1 → W.W.valuation (1 + β • u) = 1 := fun u h => w1 _ (by rw [add_sub_cancel_left, Algebra.smul_def, mul_comm]; exact valuation_mul_lt_one_of_lt_one_of_mem h (pt.2.2.1 β β1))
  refine ⟨?_, fun u ⟨_, km, mu, _, lu⟩ => ?_⟩
  · obtain ⟨g, mg, o, l⟩ := H.H0.nf (fun V t o h => valuation_le_parameter_of_trivial_stabilizer T o.1 (fun d => co.2 V d o) h.2.1 h.2.2) β1 (norm_pow β _ ▸ vp) k₀.1 ((section12_lemma24 T _).2 (kL _ k₀)) l₀
    have u1 := w2 _ l
    have mu := add_mem (H.sR β⁻¹ (sub_mem (H.pR q0 (H.LR o)) (one_mem _))) (one_mem _)
    refine ⟨_, k0, ?_, hR.1 mu, hR.1 (H.iR mu (w1 _ (by rwa [add_sub_cancel_right]))), by rwa [add_sub_cancel_right]⟩
    rw [add_sub_cancel_right]
    rw [smul_inv_smul₀ β0, add_sub_cancel] at u1 ⊢
    exact ⟨ne_zero_of_valuation_eq_one₂ u1, fun d => by rw [map_mul, (section12_lemma24 T _).1 mg, k₀.2 d, mul_smul_comm]⟩
  rw [← hR] at mu
  have v1 := abv_eq_one_of_valuation_eq_one pt (w1 u lu)
  have y1 := w2 _ lu
  have mw := sub_mem mu (one_mem R)
  have my := add_mem (one_mem R) (H.sR β mw)
  have fr := c3_fs hp.out na (abv_sub_le_of_le_of_le na v1.le v.map_one.le) (vc β ▸ β1) (k := k) (by rwa [← map_pow, vc])
  rw [← Algebra.smul_def] at fr
  have dy : D (1 + β • (u - 1)) = β • D u := by simp
  have ew : 1 + β • (u - 1) = 1 + algebraMap _ _ β * (u - 1) := by rw [Algebra.smul_def]
  generalize 1 + β • (u - 1) = y at *
  have y0 := km.1
  have vy := abv_eq_one_of_valuation_eq_one pt y1
  have b0 : algebraMap _ T.KK β ≠ 0 := (map_ne_zero _).2 β0
  have dm : v (p ^ k * D y / y - β ^ p ^ k • m) < ‖β ^ p ^ k‖ := by
    obtain ⟨n, h1, h2⟩ := (((ku k).2 _ y km (by rw [dx, mul_one, map_pow]; exact (pow_le_of_le_one (v.nonneg _) H.H0.p1.le k0).trans_lt vp)).2.and ld.2).exists
    obtain ⟨a, o⟩ := (ku n).1
    simpa only [sub_sub_sub_cancel_left] using abv_sub_lt_of_lt_of_lt na (h2 a o) (h1 a o)
  have vq : v (p ^ k * D u) * ‖β‖ = ‖β ^ p ^ k‖ := by
    have := abv_eq_of_abv_sub_lt₂ na (dm.trans_eq (by rw [abv_smul_eq_norm_mul vc, m1, mul_one]))
    rwa [abv_smul_eq_norm_mul vc, m1, mul_one, map_div₀, vy, div_one, dy, mul_smul_comm, abv_smul_eq_norm_mul vc, mul_comm] at this
  have d0 : D u ≠ 0 := fun e => ρ0.ne (by simpa only [e, mul_zero, map_zero, zero_mul] using vq)
  have p0 : (p : T.KK) ^ k ≠ 0 := fun e => ρ0.ne (by simpa only [e, map_zero, zero_mul] using vq)
  have df : D ((algebraMap _ T.KK β ^ p ^ k)⁻¹ * (y ^ p ^ k - 1)) / D s = y ^ p ^ k * ((β ^ p ^ k)⁻¹ • (p ^ k * D y / y) / D s) := by
    rw [← map_pow, ← map_inv₀, ← Algebra.smul_def, D.map_smul, map_sub, D.map_one_eq_zero, D.leibniz_pow, ← pow_sub_one_mul q0 y, nsmul_eq_mul, smul_eq_mul, Nat.cast_pow, Algebra.smul_def, Algebra.smul_def]
    field_simp
    ring
  have mS : (algebraMap _ T.KK β ^ p ^ k)⁻¹ * (y ^ p ^ k - 1) ∈ R := mul_mem (by simpa using H.cR (β ^ p ^ k)⁻¹) (sub_mem (pow_mem my _) (one_mem _))
  have lS := W.W.valuation.map_add_lt (valuation_lt_one_of_abv_lt_one pt fr) (y := (u - 1) ^ p ^ k) (by rw [map_pow]; exact pow_lt_one₀ zero_le lu q0)
  rw [sub_add_cancel] at lS
  have U : c3U T D W s _ := ⟨H.mem_discRing_of_fixed_of_le_one mS (fun d => by rw [map_mul, map_sub, kL y km, map_inv₀, map_pow, T.lin.1, map_one]) (pt.1 _ ((W.W.valuation_le_one_iff _).1 lS.le)), lS, by
    rw [df, map_mul, map_pow, y1, one_pow, one_mul, ← ms]
    exact W.W.valuation.map_eq_of_sub_lt (ms ▸ valuation_lt_one_of_abv_lt_one pt (by
      rwa [← sub_div, map_div₀, H.ds, div_one, ← inv_smul_smul₀ (pow_ne_zero (p ^ k) β0) m, ← smul_sub, abv_smul_eq_norm_mul vc, norm_inv, inv_mul_lt_one₀ ρ0]))⟩
  obtain ⟨dA, S1, -⟩ := H.H0.par U.1 U.2.1 U.2.2
  have my' := H.iR my y1
  have du : D s / D u ∈ R := by
    have := mul_mem (mul_mem (mul_mem (mul_mem (pow_mem my (p ^ k)) (pow_mem (natCast_mem R p) k)) my') (H.cR ((β ^ p ^ k)⁻¹ * β))) (H.LR (H.H0.inv dA U.2.2))
    convert this using 1
    rw [df, dy, Algebra.smul_def, Algebra.smul_def, map_mul, map_inv₀, map_pow]
    field_simp
  have hu : ∀ d, T.af d y = ζ k ^ (τ d).toAdd.appr k • y := fun d => km.2 ⟨d, trivial⟩
  have t1 : T.af T₀ y = ζ k • y := by rw [hu, τ0, pow_appr_eq_pow_of_toZModPow_eq (a := 1) z.pow_eq_one (by simp), pow_one]
  have ok : ∀ d, T.af d y = y → d ∈ LocalLevelSet T v τ k := fun d o => ⟨hI d, Ideal.mem_span_singleton.2 ((section12_lemma11 hζ km ⟨d, trivial⟩).1 o)⟩
  have zs : ∀ z, IsLocalDiscPoint T W z → z ((algebraMap _ T.KK β ^ p ^ k)⁻¹ * (y ^ p ^ k - 1)) = ((β : ℂ_[p]) ^ p ^ k)⁻¹ * (z y ^ p ^ k - 1) ∧ ‖z u - 1‖ < 1 ∧ (∀ c : Qb p, z (c • y) = c * z y) ∧ z y = 1 + β * (z u - 1) ∧ z y ≠ 0 := fun z h => by
    have Z := H.hom h
    refine ⟨?_, by simpa only [Z.sub mu (one_mem _), Z.one] using H.lt h mw lu, fun c => by rw [Algebra.smul_def, Z.mu (H.cR c) my, Z.cs], ?_, fun e => ?_⟩
    · rw [← map_pow, ← map_inv₀, Z.mu (H.cR _) (sub_mem (pow_mem my _) (one_mem _)), Z.cs, Z.sub (pow_mem my _) (one_mem _), Z.pow my, Z.one, PadicComplex.coe_eq, PadicComplex.coe_eq, map_inv₀, map_pow]
    · rw [ew, Z.ad (one_mem _) (mul_mem (H.cR _) mw), Z.mu (H.cR _) mw, Z.cs, Z.sub mu (one_mem _), Z.one]
    · simpa [e, y0, Z.one] using Z.mu my my'
  have c0 : (β : ℂ_[p]) ≠ 0 := by rwa [← norm_ne_zero_iff, PadicComplex.norm_extends, norm_ne_zero_iff]
  have pts : ∀ c : ℂ_[p], ‖c - 1‖ < 1 → ∃ z, IsLocalDiscPoint T W z ∧ z u = c := fun c l => by
    have nc : IsNonarchimedean (NormedField.toAbsoluteValue ℂ_[p]) := PadicComplex.isNonarchimedean p
    have f := abv_add_lt_of_lt_of_lt nc (c3_fs hp.out nc (a := c - 1) (b := β) (k := k) l.le ((PadicComplex.norm_extends p β).trans_le β1) (by
      rw [← PadicComplex.norm_extends, ← PadicComplex.norm_extends, PadicComplex.coe_eq, PadicComplex.coe_eq, map_natCast, map_pow] at pr
      exact pr)) (b := (c - 1) ^ p ^ k) (by rw [map_pow]; exact pow_lt_one₀ (norm_nonneg _) l q0)
    rw [sub_add_cancel] at f
    obtain ⟨o, h, e⟩ := H.pts U f
    rw [(zs o h).1, mul_right_inj' (inv_ne_zero (pow_ne_zero _ c0)), sub_left_inj] at e
    have : NeZero (p ^ k) := ⟨q0⟩
    obtain ⟨j, -, hj⟩ := (z.map_of_injective (algebraMap _ ℂ_[p]).injective).eq_pow_of_pow_eq_one (ξ := (1 + β * (c - 1)) / o y) (by rw [div_pow, ← e, div_self (pow_ne_zero _ (zs o h).2.2.2.2)])
    have := (zs _ (H.pn h (T₀ ^ j))).2.2.2.1
    rw [Function.comp, action_generator_pow_eq_pow_smul t1, (zs o h).2.2.1, PadicComplex.coe_eq, map_pow, hj, div_mul_cancel₀ _ (zs o h).2.2.2.2, add_right_inj, mul_right_inj' c0, sub_left_inj] at this
    exact ⟨_, H.pn h _, this.symm⟩
  refine ⟨v1, hR.1 du, vq, fun c => ⟨pts c, fun ⟨o, h, e⟩ => e ▸ (zs o h).2.1⟩, fun o o' h h' => ⟨?_, fun e => ?_⟩, fun a ma f => ?_⟩
  · have l1 := H.lip U (H.LR H.us.1) ((section12_lemma24 T _).1 (co.1.mL H.us.1)) h h'
    have l2 := H.lip H.us mS ((section12_lemma24 T _).1 (co.1.mL U.1)) h h'
    rw [S1, one_mul] at l2
    rw [H.H0.s1, one_mul] at l1
    rw [le_antisymm l1 l2, (zs o h).1, (zs o' h').1, ← mul_sub, sub_sub_sub_cancel_right, ← (zs o h).2.2.2.1, ← (zs o' h').2.2.2.1, norm_mul, norm_inv, norm_pow, PadicComplex.norm_extends, ← norm_pow,
      mul_right_comm, inv_mul_cancel₀ ρ0.ne', one_mul]
  · have ey : o' y = o y := by rw [(zs o h).2.2.2.1, (zs o' h').2.2.2.1, e]
    obtain ⟨d, -, hd⟩ := tr o h o' h' fun a ma f => by simpa only [(zs o h).1, (zs o' h').1, ey, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] using H.lip U (hR.2 ma) ((section12_lemma24 T _).1 f) h' h
    refine ⟨d, ok d ?_, hd⟩
    have := hd y (hR.1 my)
    rw [hu, (zs o h).2.2.1, ey, eq_comm, mul_eq_right₀ (zs o h).2.2.2.2, PadicComplex.coe_eq] at this
    rw [hu, show ζ k ^ _ = 1 from (algebraMap (Qb p) ℂ_[p]).injective (this.trans (map_one _).symm), one_smul]
  obtain ⟨K, G, h1, h2, h3, h4⟩ := H.sr z (fun d => ⟨_, hu d⟩) t1 my my' y0 ew U (hR.2 ma) fun d e => f d (ok d e)
  exact H.exists_hasSum_and_hasSum_deriv mu lu U (v.map_sub _ _ ▸ fr) d0 du (pts 1 (by simp)) (hR.2 ma) h1 h2 h3 h4
end ProPGrothendieck.CurveTowers.T.L
