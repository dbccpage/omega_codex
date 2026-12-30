import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part03
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Polynomial IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [hp : Fact p.Prime] {F K : Type} [Field F] [Field K] [Algebra K F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) (σ : F ≃ₐ[K] F)

theorem et_iso (h : ∀ a, v (σ a) = v a) (n : ℕ) (a : F) : v ((σ ^ n) a) = v a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, h, ih]

theorem pow_apply_eq_algebraMap_pow_mul₂ {y : F} {c : K} (h : σ y = algebraMap K F c * y) (n : ℕ) : (σ ^ n) y = algebraMap K F c ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, σ.commutes, h, pow_succ, mul_assoc]

include hv in
theorem et_norm (h : ∀ a, v (σ a) = v a) {M : IntermediateField K F} {z : F} (hz : v z ≤ 1) (hd : ∀ i j : Fin p, i ≠ j → 1 ≤ v ((σ ^ i.1) z - (σ ^ j.1) z))
    (hM : ∀ a ∈ M, ∃ b : Fin p → K, a = ∑ i, algebraMap K F (b i) * z ^ i.1) (h1 : ∀ n : ℕ, (σ ^ n) z ∈ M) (h2 : (σ ^ p) z = z) (b : F) (hb : b ∈ M) :
    ∃ c : K, ∏ i : Fin p, (σ ^ i.1) b = algebraMap K F c := by
  obtain ⟨β, e⟩ := hM b hb
  have m : ∏ i : Fin p, (σ ^ i.1) b ∈ M := prod_mem fun i _ => by
    rw [e, map_sum]
    exact sum_mem fun k _ => by simpa [-AlgEquiv.coe_pow] using mul_mem (M.algebraMap_mem _) (pow_mem (h1 i) k)
  have e2 : (σ ^ p) b = b := by rw [e]; simp [h2, -AlgEquiv.coe_pow]
  have e3 : σ (∏ i : Fin p, (σ ^ i.1) b) = algebraMap K F 1 * ∏ i : Fin p, (σ ^ i.1) b := by
    rw [map_one, one_mul, Fin.prod_univ_eq_prod_range (fun i => (σ ^ i) b), map_prod]
    by_cases b0 : b = 0
    · simp [b0]
    have := (Finset.prod_range_succ' (fun i => (σ ^ i) b) p).symm.trans (Finset.prod_range_succ _ p)
    rw [e2] at this
    simpa [pow_succ', b0] using this
  obtain ⟨n, en⟩ := hM _ m
  refine ⟨n 0, ?_⟩
  generalize ∏ i : Fin p, (σ ^ i.1) b = N at e3 en
  have := et_coef hv (fun i : Fin p => (σ ^ i.1) z) (fun i => by rwa [et_iso σ h]) hd (fun i => algebraMap K F (n i) - (Pi.single 0 N : Fin p → F) i) le_rfl
    (fun j => by
      have := pow_apply_eq_algebraMap_pow_mul₂ σ e3 j
      rw [map_one, one_pow, one_mul] at this
      have e4 : ∑ i, algebraMap K F (n i) * (σ ^ j.1) z ^ i.1 = N := by rw [← this, en]; simp [-AlgEquiv.coe_pow]
      simp [sub_mul, Finset.sum_sub_distrib, e4, Pi.single_apply, -AlgEquiv.coe_pow]) 0
  exact Eq.symm (by simpa using le_antisymm this (v.nonneg _))

include hv in
theorem et_exp (h : v p < 1) {s z : F} (hs : v s ≤ 1) (hz : v z ≤ 1) (n : Fin p → F) (m : Fin p → Fin p → F) (hm : ∀ i j, v (m i j) ≤ 1)
    (e : ∀ i, v (n i - ∑ j, s ^ j.1 * m i j ^ p) < 1) : v (∑ i, n i * (z ^ p) ^ i.1 - ∑ j : Fin p, s ^ j.1 * (∑ i, m i j * z ^ i.1) ^ p) < 1 := by
  have a : z ∈ abvIntegerSubring hv := hz
  refine et_tr hv (b := ∑ i, (∑ j, s ^ j.1 * m i j ^ p) * (z ^ p) ^ i.1) ?_ ?_
  · rw [← Finset.sum_sub_distrib]
    exact abv_sum_lt_one_of_forall_lt_one hv fun i _ => by rw [← sub_mul]; exact abv_mul_lt_of_lt_of_le_one (e i) (pow_mem (pow_mem a p) i)
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine abv_sum_lt_one_of_forall_lt_one hv fun j _ => ?_
    have := abv_mul_lt_of_lt_of_le_one (abv_sum_pow_sub_sum_pow_lt_one hv h (s := Finset.univ) (f := fun i => m i j * z ^ i.1) fun i _ => mul_mem (show m i j ∈ abvIntegerSubring hv from hm i j) (pow_mem a i))
      (pow_mem (show s ∈ abvIntegerSubring hv from hs) j)
    rw [v.map_sub]
    convert this using 2
    rw [sub_mul, mul_comm, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
end

theorem et_of : S0 → UnramifiedStepLemma := by
  classical
  intro hS p hp F _ _ v D L p2 hv hc s ζ G y σ hs hζ hG vG hy hσ hi
  have h0 := (hS p F v D L p2 hv hc s hs).1
  obtain ⟨⟨sL, vs, -⟩, c2, c3, d0, c4⟩ := hs
  have vp : v p < 1 := by
    rw [← map_natCast (algebraMap (Qb p) F), hc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  have p0 : (p : F) ≠ 0 := by rw [← map_natCast (algebraMap (Qb p) F), _root_.map_ne_zero]; exact_mod_cast hp.out.ne_zero
  have hω := hζ.map_of_injective (algebraMap (Qb p) F).injective
  rw [Algebra.smul_def] at hy hσ
  rw [map_pow, map_sub, map_one] at hy
  have Dω : D (algebraMap (Qb p) F ζ) = 0 := D.map_algebraMap ζ
  have ωL := L.algebraMap_mem ζ
  have hu : ∀ i : Fin p, algebraMap (Qb p) F ((ζ ^ i.1 - 1) / (ζ - 1)) = (algebraMap (Qb p) F ζ ^ i.1 - 1) / (algebraMap (Qb p) F ζ - 1) := by simp
  generalize algebraMap (Qb p) F ζ = ω at *
  have l0 : ω - 1 ≠ 0 := hω.sub_one_ne_zero hp.out.one_lt
  have l1 : 0 < v (ω - 1) := v.pos l0
  have l2 : v (ω - 1) < 1 := by
    by_contra! c
    exact vp.not_ge ((abv_primitiveRoot_sub_one_pow_eq_abv_prime hv hω) ▸ one_le_pow₀ c)
  have vω : v ω = 1 := et_one (by rw [hω.1, map_one])
  have y1 := et_y hv hω vG hy
  have vy : v y = 1 := by simpa using hv.add_eq_right_of_lt (a := y - 1) (b := 1) v.map_neg (by simpa using y1.trans_lt l2)
  have y0 : y ≠ 0 := fun c => by simp [c] at vy
  have fx : ∀ n : ℕ, ∀ x ∈ L, (σ ^ n) x = x := fun n x hx => (σ ^ n).commutes ⟨x, hx⟩
  have sy : ∀ n : ℕ, (σ ^ n) y = ω ^ n * y := pow_apply_eq_algebraMap_pow_mul₂ σ (c := ⟨ω, ωL⟩) hσ
  have iL : ∀ x ∈ L, x ∈ L⟮y⟯ := fun x hx => L⟮y⟯.algebraMap_mem ⟨x, hx⟩
  have yL := mem_adjoin_simple_self L y
  have ypL : y ^ p ∈ L := hy ▸ add_mem (one_mem _) (mul_mem (pow_mem (sub_mem ωL (one_mem _)) p) hG)
  obtain ⟨z, dz⟩ : ∃ z, z = (y - 1) / (ω - 1) := ⟨_, rfl⟩
  have vz : v z ≤ 1 := by rw [dz, map_div₀]; exact div_le_one_of_le₀ y1 l1.le
  have sz : ∀ n : ℕ, (σ ^ n) z = (ω ^ n * y - 1) / (ω - 1) := fun n => by simp [dz, sy, fx n ω ωL, -AlgEquiv.coe_pow]
  have zL : ∀ n : ℕ, (σ ^ n) z ∈ L⟮y⟯ := fun n => sz n ▸ div_mem (sub_mem (mul_mem (pow_mem (iL _ ωL) n) yL) (one_mem _)) (sub_mem (iL _ ωL) (one_mem _))
  have hd : ∀ i j : Fin p, i ≠ j → 1 ≤ v ((σ ^ i.1) z - (σ ^ j.1) z) := fun i j e => by
    rw [sz, sz, ← sub_div, sub_sub_sub_cancel_right, ← sub_mul, map_div₀, map_mul, vy, et_df hv hω i j e, mul_one, div_self l1.ne']
  have vi := et_iso σ hi
  have hd' : ∀ i j : Fin p, i ≠ j → 1 ≤ v ((σ ^ i.1) (z ^ p) - (σ ^ j.1) (z ^ p)) := fun i j e => by
    by_contra! c
    have a : (σ ^ j.1) z ∈ abvIntegerSubring hv := (vi j z).trans_le vz
    have := et_frob hv vp 1 (sub_mem (show (σ ^ i.1) z ∈ abvIntegerSubring hv from (vi i z).trans_le vz) a) a
    rw [v.map_sub, pow_one, sub_add_cancel, ← map_pow (σ ^ i.1), ← map_pow (σ ^ j.1)] at this
    have := et_tr hv this c
    rw [add_sub_cancel_right, map_pow] at this
    exact this.not_ge (one_le_pow₀ (hd i j e))
  have sp := et_span hv (K := L) (fun i : Fin p => ((σ ^ i.1 : F ≃ₐ[L] F) : F →+* F)) (fun i c => (σ ^ i.1).commutes c) (fun i => vi i) (c := ⟨_, ypL⟩) rfl (zL 0) vz hd
  have Dz : D z = (ω - 1) ^ (p - 1) / p * D G / y ^ (p - 1) := by
    have a := congrArg D hy
    have b : y = 1 + (ω - 1) * z := by rw [dz]; field_simp; ring
    have b := congrArg D b
    simp only [D.leibniz_pow, map_add, D.leibniz, map_sub, Dω, D.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, sub_self, mul_zero, add_zero, zero_add] at a b
    rw [b, ← pow_sub_one_mul hp.out.ne_zero (ω - 1)] at a
    field_simp
    exact mul_left_cancel₀ l0 (by linear_combination a)
  have zR : z ∈ abvIntegerSubring hv := vz
  have e4 : ∀ a ∈ L⟮y⟯, D a ∈ L⟮y⟯ ∧ v (D a) ≤ v a * v (D s) := fun a ha => by
    obtain ⟨b, e, hb⟩ := sp a ha
    have e' : D a = ∑ i, ((b i).1 * (D z * (i.1 * z ^ (i.1 - 1))) + D (b i).1 * z ^ i.1) := by
      rw [e, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [D.leibniz_pow, D.leibniz]
      ring
    have m : D z ∈ L⟮y⟯ := Dz ▸ div_mem (iL _ (mul_mem (div_mem (pow_mem (sub_mem ωL (one_mem _)) _) (_root_.natCast_mem _ _)) (c4 G hG).1)) (pow_mem yL _)
    have n : v (D z) ≤ v (D s) := by
      rw [Dz]
      simpa [vy, abv_primitiveRoot_sub_one_pow_eq_abv_prime hv hω, p0] using (c4 G hG).2.trans (mul_le_of_le_one_left (v.nonneg _) vG)
    constructor
    · exact e' ▸ sum_mem fun i _ => add_mem (mul_mem (iL _ (b i).2) (mul_mem m (mul_mem (_root_.natCast_mem _ _) (pow_mem (zL 0) _))))
        (mul_mem (iL _ (c4 _ (b i).2).1) (pow_mem (zL 0) _))
    rw [e']
    refine abv_sum_le_of_forall_le hv (by positivity) fun i _ => (hv _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · rw [map_mul]
      exact mul_le_mul (hb i) ((mul_le_of_le_one_right (v.nonneg _) (mul_mem (_root_.natCast_mem (abvIntegerSubring hv) _) (pow_mem zR _))).trans n) (by positivity) (v.nonneg _)
    · exact (mul_le_of_le_one_right (v.nonneg _) (pow_mem zR _)).trans ((c4 _ (b i).2).2.trans (mul_le_mul_of_nonneg_right (hb i) (v.nonneg _)))
  refine ⟨⟨iL _ sL, vs, fun b hb => ?_⟩, fun A => ?_, fun a va h => ?_, d0, e4⟩
  · by_contra! c
    have vb := et_le1 hp.out.ne_zero (et_int hv c vs)
    have ds := v.pos d0
    have a1 := (e4 _ (sub_mem (iL _ sL) (pow_mem hb p))).2.trans_lt (mul_lt_of_lt_one_left ds c)
    have a2 : v (D (b ^ p)) < v (D s) := by
      rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, map_mul]
      exact (mul_le_mul_of_nonneg_left ((e4 b hb).2.trans (mul_le_of_le_one_left ds.le vb)) (v.nonneg _)).trans_lt
        (mul_lt_of_lt_one_left ds (abv_mul_lt_of_lt_of_le_one vp (pow_mem (show b ∈ abvIntegerSubring hv from vb) _)))
    have := et_alt hv a1 a2
    rw [map_sub, sub_add_cancel] at this
    exact this.false
  · choose β eβ _ using fun a : L⟮y⟯.restrictScalars (Qb p) => sp a.1 a.2
    obtain ⟨N, ϖ, n1, n2, n3, n4⟩ := c2 (insert ⟨_, ypL⟩ (insert ⟨_, ωL⟩ (A.biUnion fun a => Finset.univ.image (β a))))
    have iN : ∀ x ∈ N, x ∈ N⟮y⟯ := fun x hx => N⟮y⟯.algebraMap_mem ⟨x, hx⟩
    have zN : z ∈ N⟮y⟯ := dz ▸ div_mem (sub_mem (mem_adjoin_simple_self N y) (one_mem _)) (sub_mem (iN _ (n2 ⟨_, ωL⟩ (by simp))) (one_mem _))
    have sq := et_span hv (K := N) (fun i : Fin p => ((σ ^ i.1 : F ≃ₐ[L] F) : F →+* F)) (fun i c => fx i c (n1 c.2)) (fun i => vi i)
      (c := ⟨_, n2 ⟨_, ypL⟩ (by simp)⟩) rfl (pow_mem zN p) (pow_mem zR p) hd'
    refine ⟨N⟮y⟯.toSubfield, ϖ, fun a ha => ?_, fun a ha => ?_, iN _ n3, fun a ha => ?_⟩
    · obtain ⟨b, e, -⟩ := sq a ha
      exact e ▸ L⟮y⟯.sum_mem fun i _ => mul_mem (iL _ (n1 (b i).2)) (pow_mem (pow_mem (zL 0) p) _)
    · rw [eβ a]
      exact N⟮y⟯.sum_mem fun i _ => mul_mem (iN _ (n2 (β a i) (by simp only [Finset.mem_insert, Finset.mem_biUnion]; exact .inr (.inr ⟨a, ha, by simp⟩)))) (pow_mem zN _)
    obtain ⟨b, e, hb⟩ := sq a ha
    refine ⟨fun a0 => ?_, fun va => ?_⟩
    · obtain ⟨i, -, hi⟩ := hv.finset_image_add_of_nonempty (fun i : Fin p => algebraMap N F (b i) * (z ^ p) ^ i.1) Finset.univ_nonempty
      rw [← e, map_mul] at hi
      have : v a = v (b i).1 := le_antisymm (hi.trans (mul_le_of_le_one_right (v.nonneg _) (pow_mem (pow_mem zR p) _))) (hb i)
      rw [this]
      exact (n4 _ (b i).2).1 fun c => a0 (by simpa [c] using this)
    · choose m hm using fun i => (n4 _ (b i).2).2 ((hb i).trans va)
      refine ⟨fun j => ⟨∑ i, (m i j).1 * z ^ i.1, N⟮y⟯.sum_mem fun i _ => mul_mem (iN _ (m i j).2) (pow_mem zN _)⟩, ?_⟩
      rw [e]
      refine et_exp hv vp vs vz (fun i => (b i).1) (fun i j => (m i j).1) (fun i j => et_le1 hp.out.ne_zero ?_) hm
      rw [map_pow]
      exact (h0 (fun j => ⟨m i j, n1 (m i j).2⟩) j).trans (et_int hv (hm i) ((hb i).trans va))
  · have u1 : ∀ i : Fin p, v (algebraMap (Qb p) F ((ζ ^ i.1 - 1) / (ζ - 1))) ≤ 1 := fun i => by
      rw [hu, map_div₀]; exact div_le_one_of_le₀ (abv_pow_sub_one_le_abv_sub_one hv vω.le _) l1.le
    refine et_const hv (fun i : Fin p => (ζ ^ i.1 - 1) / (ζ - 1)) u1 (fun i j e => ?_) (fun i => (σ ^ i.1) a) va fun j => ?_
    · rw [hu, hu, ← sub_div, sub_sub_sub_cancel_right, map_div₀, et_df hv hω i j e, div_self l1.ne']
    have u2 := u1 j
    generalize (ζ ^ j.1 - 1) / (ζ - 1) = u at u2
    have w : ∀ i : Fin p, algebraMap (Qb p) F u - (σ ^ i.1) a ∈ abvIntegerSubring hv := fun i => sub_mem u2 ((vi i a).trans_le va)
    refine c3 _ (prod_mem fun i _ => w i) fun n => ?_
    have q0 : p ^ n ≠ 0 := pow_ne_zero n hp.out.ne_zero
    obtain ⟨b, hb, e⟩ := h n
    obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero q0)
    rw [map_pow] at u2
    have vr : algebraMap (Qb p) F r ∈ abvIntegerSubring hv := et_le1 q0 u2
    have vb : b ∈ abvIntegerSubring hv := et_le1 q0 (et_int hv e va)
    obtain ⟨c, ec⟩ := et_norm hv σ hi vz hd (fun a ha => (sp a ha).imp fun _ h => h.1) zL (by rw [sz, hω.1, one_mul, dz]) _
      (sub_mem (iL _ (L.algebraMap_mem r)) hb)
    refine ⟨c, c.2, ?_⟩
    rw [show c.1 = _ from ec.symm, ← Finset.prod_pow]
    refine et_prod hv fun i _ => ⟨w i, ?_⟩
    rw [← fx i _ (L.algebraMap_mem (r ^ p ^ n)), ← map_pow, ← map_sub, ← map_sub, vi, map_pow]
    rw [v.map_sub] at e
    convert et_alt hv (et_frob hv vp n (sub_mem vr vb) vb) e using 2
    rw [sub_add_cancel]
    ring
end ProPGrothendieck.CurveTowers.F
