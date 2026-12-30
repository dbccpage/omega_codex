import Gln.GaussianModel.AllRanks.Heights.FarHeight.Flow
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.CubeExponents

namespace Grand
open GaussianFoundations Maass Filter Topology 𝔸 Far Scalar Weil Real

variable {n : ℕ} [HasField n] {K : Type} [Field K] [NumberField K] {C C' r r' X X' R s : ℝ}

open Classical in
noncomputable def Scalar.FewResiduesSubgroup.resize (c : FewResiduesSubgroup K C r) (p : 0 ≤ r) (q : 0 < r') (l : C + 3 * r / r' ≤ C') : FewResiduesSubgroup K C' r' where
  __ := c
  depth := c.depth.filter (char · ≤ r')
  depth_nonneg v := by rw [Finsupp.filter_apply]; split; exacts [c.depth_nonneg v, le_rfl]
  depth_le v := by
    have := c.depth_le v
    have z := primes_nonneg (K := K) r' v
    simp only [Finsupp.filter_apply, primes_apply, Finsupp.zero_apply] at this z ⊢
    split_ifs at * <;> linarith
  cap := c.cap + r'⁻¹ • c.depth
  cap_nonneg := add_nonneg c.cap_nonneg (smul_nonneg (inv_pos.2 q).le c.depth_nonneg)
  deg_cap := by rw [map_add, map_smul, smul_eq_mul]; linear_combination l + c.deg_cap + r'⁻¹ * (deg_mono c.depth_le).trans (deg_primes_le p)
  abv_le 𝔭 x m := (c.abv_le 𝔭 m).trans (exp_le_exp.2 (by
    have z : 0 ≤ c.depth (.inr 𝔭) := c.depth_nonneg _
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.filter_apply]
    split_ifs with h
    · linear_combination r'⁻¹ * z
    · have : -r'⁻¹ ≤ hit (c.res (.inr 𝔭) x) := by unfold hit; split <;> linarith [inv_anti₀ q (not_le.1 h).le]
      linear_combination c.depth (.inr 𝔭) * this))

noncomputable def SmallDir.widen (S : SmallDir n C X K) (p : 0 < R) : SmallDir n (C + (3 / R ^ n + R)) (max 1 (R * X)) K :=
  have z := one_pos.trans_le S.one_le
  { S.toFewResiduesSubgroup.resize (r' := max 1 (R * X) ^ n) (C' := C + (3 / R ^ n + R)) (by positivity) (by positivity) (by
      grw [← le_max_right, mul_pow, mul_div_mul_right _ _ (by positivity)]; linarith) with
    one_le_const := le_add_of_le_of_nonneg S.one_le_const (by positivity)
    one_le := le_max_left ..
    site := S.site
    injective := fun h => S.injective fun e => h (by simp only [FewResiduesSubgroup.resize, e, Finsupp.filter_zero])
    site_mem := S.site_mem
    house_le := fun t => (S.house_le t).trans (by
      have : max 1 (R * X) ≤ exp (3 / R ^ n + R) * X := by
        grw [← add_one_le_exp, ← show 0 ≤ 3 / R ^ n by positivity]; exact max_le (by nlinarith [S.one_le]) (by linarith)
      grw [exp_add, this]; exact le_of_eq (by field_simp)) }

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι : Type} [Finite ι]

noncomputable def FarHeight.widen (H : FarHeight W n) (p : 0 < R) : FarHeight W n :=
  have large := (H.tendsto_side.const_mul_atTop p).eventually_ge_atTop 1
  { H with
    pt k := ⟨shrink n (max 1 (R * H.side k)), (H.pt k).α⟩
    tendsto := ((tendsto_generic_mul W (shrink_mem R)).comp H.tendsto).congr' (large.mono fun k l => by
      simp [max_eq_right l, shrink_mul p.ne' (H.side_pos k).ne', H.lattice_eq])
    side k := max 1 (R * H.side k)
    excess k := H.excess k + (3 / R ^ n + R)
    dir k := (H.dir k).widen p
    lattice_eq _ := rfl
    tendsto_side := tendsto_atTop_mono (fun _ => le_max_right ..) (H.tendsto_side.const_mul_atTop p)
    offset_mem j := (H.offset_mem j).mono fun k h => ⟨h.1, h.2.trans (exp_le_exp.2 (by linarith [show 0 ≤ 3 / R ^ n by positivity]))⟩
    offset_indep {J m S} z c := by
      filter_upwards [large, H.offset_indep z (c.image (f := (shrink n R)⁻¹.1.mulVec) (by fun_prop))] with k l h t mem
      refine h t ⟨_, mem, ?_⟩
      have e : addr (R * H.side k) t = address (shrink n (R * H.side k)) t := funext fun i => (address_shrink (mul_pos p (H.side_pos k)).ne' t i).symm
      rw [max_eq_right l, e, ← address_mul, shrink_mul p.ne' (H.side_pos k).ne', inv_mul_cancel_left, ← H.lattice_eq, H.address_eq] }

theorem FarHeight.hasSize_widen [Arith L] {H : FarHeight (matrices L) n} (line : Tendsto H.excess H.𝒰 atTop) (p : 0 < R) {A : Lin.Sub _ ι}
    (h : HasSize ((H.widen p).emb A) s 0) : HasSize (H.emb (Sht.act _ (Lower.widen n R) A)) (R ^ n * s) 0 := hasSize_iff_tiltHt.2 fun Λ z => by
  have large := (H.tendsto_side.const_mul_atTop p).eventually_ge_atTop 1
  have q := pow_pos p n
  have t := ((tendsto_const_nhds (x := 3 / R ^ n + R).div_atTop line).const_add 1).const_mul (R ^ n)
  rw [add_zero, mul_one] at t
  rw [← mul_div_cancel₀ Λ q.ne', tiltHt_act (H := H) (H' := H.widen p) A (Lower.widen n R).2 rfl
    (large.mono fun k l => by simp [FarHeight.widen, Lower.widen, max_eq_right l, shrink_mul p.ne' (H.side_pos k).ne', H.lattice_eq]) q
    (t.congr' (large.mono fun k l => by
      have := H.side_pos k; have := H.excess_pos k
      simp only [unit, FarHeight.widen, max_eq_right l, mul_pow]; field_simp)) (by positivity)]
  simpa [q] using h.tiltHt_le (div_nonneg z q.le)

end Grand
