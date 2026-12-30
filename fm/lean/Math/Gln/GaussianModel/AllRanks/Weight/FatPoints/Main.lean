import Gln.GaussianModel.AllRanks.Weight.FatPoints.CommutingOperators
import Gln.GaussianModel.AllRanks.Weight.Points.ValuesFromPoints
import Gln.GaussianModel.AllRanks.Weight.Points.Compact

noncomputable section

namespace Grand.Weight

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms FunField MeasureTheory Filter Topology

variable {E E' : Type} [VField E] [VField E'] {G : Maass.HaarGroup} {F : FunField (lin E) G} {z : Laurent.Frame}

theorem exists_vPoint (φ : E →ᵥ E') (p : F.K.Sub Unit → E') (idem : ∀ B, F.var.Subbundle₃ B → 0 ≤ v (p B) ∧ p B * p B = p B ∧ ‖p B‖ = 1 - rk B)
    (copy : ∀ (g : 𝔖) B, F.var.Subbundle₃ B → p (g • B) * (1 - g • p B) = 0)
    (le : ∀ (c : 𝒪 E) A B, F.var.Subbundle₃ A → F.var.Subbundle₃ B → imageBy F.emb (c : E) A ≤ B → p B * (φ c * (1 - p A)) = 0) :
    ∃ y : F.VPoint E', y.hom = φ ∧ ∀ B, F.var.Subbundle₃ B → y.pt B = ran (1 - p B) := by
  have P {B} (b : F.var.Subbundle₃ B) : ProjAlong _ (p B) := ⟨(idem B b).1, (idem B b).2.1, rfl⟩
  have r B (b : F.var.Subbundle₃ B) : rk (ran (1 - p B)) = rk B := sub_right_inj.1 ((P b).rank.symm.trans (idem B b).2.2)
  obtain ⟨x, a, b⟩ := F.exists_point_of_values φ.toOpHom (fun B => ran (1 - p B)) r (fun g B b => .symm <|
      eq_of_le_of_rk_le (by rw [perm_ran, smul_sub, smul_one]; exact (P (bundle_smul_iff.2 b)).ran_le.2 (copy g B b))
        (by rw [Emb.rk_eq, r _ b, r _ ((F.var.subbundle_perm g).2 b), Emb.rk_eq])) fun c A B x a b h l => by
    obtain ⟨d, u, i, j, -⟩ := exists_fraction_left c
    obtain ⟨x, rfl⟩ := ran_le_ran.1 l
    have k := bdl_imageBy_emb b d
    have e := eq_of_le_of_rk_le ((P k).ran_le.2 (le (.mk d i) B _ b k le_rfl))
      (by rw [r _ k, rk_imageBy _ u, ← r _ b]; simp [rank_unit_mul (u.map φ)])
    obtain ⟨y, e⟩ := ran_le_ran.1 (((P k).ran_le.2 (le (.mk _ j) A _ a k ((imageBy_mul ..).trans_le (imageBy_mono _ d h)))).trans e.ge)
    exact ran_le_ran.2 ⟨y * x, (u.map φ).mul_left_cancel (by simpa [mul_assoc] using congrArg (· * x) e)⟩
  exact ⟨⟨φ, x, a⟩, rfl, b⟩

theorem pads_of_ring {R : Type} [Ring R] (ψ : R →+* 𝒪 E) {e f π ρ m w : R} (a : e * π = π) (b : π * e = e) (c : f * ρ = ρ) (u : IsUnit w)
    (d : f * w = w * e) (h : π * (m * (1 - ρ)) = 0) : Pads (ran (1 - ψ π : E)) (ψ m) (ψ (π * m * w * e + (1 - e)) : E) := by
  have i : e * e = e := by nth_rw 2 [← b]; rw [← mul_assoc, a, b]
  have j : π * π = π := by nth_rw 2 [← a]; rw [← mul_assoc, b, a]
  have k {x y t : R} (h : x * y = t) : (ψ x * ψ y : E) = ψ t := by simp [← h]
  have P : ProjAlong _ (ψ π : E) := ⟨by simp, k j, rfl⟩
  have r : ‖(ψ e : E)‖ = ‖(ψ π : E)‖ := le_antisymm ((congrArg norm (k b)).ge.trans (rank_mul_le_left ..)) ((congrArg norm (k a)).ge.trans (rank_mul_le_left ..))
  rw [map_add, map_sub, map_one, 𝒪.coe_add, 𝒪.coe_sub, 𝒪.coe_one]
  refine pads_add (k i) (by simp) (r.trans P.rank) (𝒪.v_nonneg _)
    (k (by simp only [← mul_assoc, a])) (k (by simp only [mul_assoc, i])) fun s => ?_
  rw [P.rksQuot, mul_assoc, ← d, ← mul_assoc, ← k rfl, rks_mul_isometry (𝒪.isUnit_iff_within.1 (u.map ψ)), k rfl]
  refine le_antisymm ((k (y := f) rfl) ▸ rks_mul_int_le (by simp) ..) ?_
  rw [← k (x := π * m * f) (y := ρ) (t := π * m) (by simpa [mul_sub, sub_eq_zero, mul_assoc, c, eq_comm (a := π * m)] using h)]
  exact rks_mul_int_le (by simp) ..

theorem Exact.exists_state {φ : E →ᵥ E'} {Φ : F.FatPoint φ z} (h : Exact Φ) : ∃ μ, IsState μ ∧ ∀ X : Word F, μ X.exponent = Φ.vol X := by
  obtain ⟨H, rfl, one, const, mem⟩ := h.exists_family
  obtain ⟨ι, ν, _, vι, above, len⟩ := exists_spectrum H one const
  have bdl {B} (b : F.var.Subbundle₃ B) : F.var.Subbundle₃ (move H.out B : F.K.Sub Unit) := let ⟨_, e⟩ := exists_move_eq H.out B; e ▸ bundle_smul_iff.2 b
  have rank (B : F.K.Sub Unit) : rk (move H.out B) = rk B := let ⟨_, e⟩ := exists_move_eq H.out B; e ▸ rk_smul
  have ex B (b : F.var.Subbundle₃ B) : ∃ (e : 𝒪 E') (q : H.Hull), ProjAlong (Φ.ker (move H.out B)) (H.val q) ∧ ι e * q = q ∧ q * ι e = ι e ∧ ‖(e : E')‖ = 1 - rk B := by
    obtain ⟨r, e, π, o, d⟩ := h _ (bdl b) (move_apart H B)
    obtain ⟨q, rfl⟩ := H.exists_val (mem _ _ _ (bdl b) (move_apart H B) o d)
    obtain ⟨e, rfl⟩ := exists_move_of_apart H o
    obtain ⟨g, k⟩ := exists_move_eq H.out e
    exact ⟨e, q, d.along, H.injective (by simp [vι, d.left]), H.injective (by simp [vι, d.right]), by simpa [k, r, rank] using d.rank⟩
  choose! e q P left right norm using ex
  have out (c : 𝒪 E) : (H.val (ι (φ.int c)) : E') = φ (move H.out (c : E)) := by
    rw [vι, map_move H.out 𝒪.val (by simp), map_move H.out φ (by simp)]; rfl
  have le (c : 𝒪 E) {A B} (a : F.var.Subbundle₃ A) (b : F.var.Subbundle₃ B) (l : imageBy F.emb (c : E) A ≤ B) : q B * (ι (φ.int c) * (1 - q A)) = 0 := by
    refine H.injective (𝒪.ext ?_)
    obtain ⟨g, k⟩ := exists_move_eq H.out ((c : E), A, B)
    simp only [move_pair, Prod.smul_mk, Prod.mk.injEq] at k
    simpa [one, out] using (P B b).ran_le.1 (Φ.map_le (move_apart H (c : E)) (move_apart H A) (move_apart H B)
      (by rw [k.1, k.2.1, k.2.2, ← smul_imageBy]; exact (perm g).mono l) (P A a).ker.le)
  have copy (g : 𝔖) {B} (b : F.var.Subbundle₃ B) : q (g • B) * (1 - g • q B) = 0 := H.injective <| 𝒪.ext <| by
    simpa [one] using (P _ (bundle_smul_iff.2 b)).ran_le.1 (((P B b).smul (H.twist g)).ker.trans
      (by rw [move_smul _ fun s => (H.twist_out g s).symm, Φ.map_smul (H.twist_smul g) (move_apart H B)])).le
  have pad (X : Word F) : ∃ (M : Letter F) (r : H.Hull), M.word = X ∧
      ∀ (K : Type) [VField K] (ψ : H.Hull →+* 𝒪 K), Pads (ran (1 - ψ (q M.B) : K)) (ψ (ι (φ.int M.op))) (ψ r : K) := by
    induction X with | h M =>
    have i {B} (b : F.var.Subbundle₃ B) : e B * e B = e B := move_injective H.out <| by
      rw [← vι, ← vι, map_mul]; nth_rw 2 [← right B b]; rw [← mul_assoc, left B b, right B b]
    obtain ⟨w, k⟩ := 𝒪.exists_conj (i M.twist.bdl) (i M.bdl) (by rw [norm _ M.bdl, norm _ M.twist.bdl, M.rk_twist])
    exact ⟨M, _, rfl, fun K _ ψ => pads_of_ring ψ (left _ M.bdl) (right _ M.bdl) (left _ M.twist.bdl) (w.isUnit.map ι)
      (by simp only [← map_mul, k]) (le M.op M.twist.bdl M.bdl M.imageBy_twist.le)⟩
  choose M r word pad using pad
  have val X : Φ.vol X = (∫⁻ x, x.len (r X) ∂ν).toReal / (1 - rk (M X).B) ∧ ∫⁻ x, x.len (r X) ∂ν ≠ ⊤ := by
    obtain ⟨g, k⟩ := exists_move_eq H.out (M X)
    obtain ⟨s, w⟩ := (move H.out (M X)).within
    have : QuaternionForms.len (H.val (r X) : E') = extendedColength (Φ.ker (move H.out (M X)).B) (φ (move H.out (M X)).op) := by
      rw [map_move H.out Letter.B (by simp), map_move H.out (fun M : Letter F => (M.op : E)) (by simp), ← out, ← (P _ (M X).bdl).ker]
      exact (pad X E' { H.val with map_one' := H.val_one.trans one }).len
    rw [← len, this]
    refine ⟨?_, by simp [extendedColength_eq (φ.within_map.2 w) w.le_bound]⟩
    simpa [k, word, colen] using Φ.vol_word (move_apart H (M X))
  have m X := (Pt.measurable_len (r X)).aemeasurable (μ := ν)
  obtain ⟨μ, s, k⟩ := exists_state_of_ae (f := Word.exponent (F := F)) (fun X => (integrable_toReal_of_lintegral_ne_top (m X) (val X).2).div_const (1 - rk (M X).B)) <| by
    filter_upwards [above] with x a
    obtain ⟨j, k⟩ := Pt.exists_ground a
    replace k c : x (ι c) = j c := congrArg 𝒪.val (DFunLike.congr_fun k c)
    have mul {a b c} (h : a * b = c) : x a * x b = x c := by simp [← h]
    obtain ⟨y, a, b⟩ := exists_vPoint (j.comp φ) (fun B => x (q B)) (fun B b => ⟨by simp, mul (H.injective (𝒪.ext (P B b).idem)), by
        rw [← norm B b, ← j.rank_map, ← k]; exact le_antisymm (mul (left B b) ▸ rank_mul_le_left ..) (mul (right B b) ▸ rank_mul_le_left ..)⟩)
      (fun g B b => by simpa using mul (copy g b)) fun c A B a b l => by simpa [k] using mul (le c a b l)
    refine ⟨y.space, fun X => ?_⟩
    rw [← x.len_hom, show QuaternionForms.len (x (r X)) = _ from (pad X _ x.hom.toRingHom).len]
    simpa [word, a, b _ (M X).bdl, k, colen] using Word.exponent_word (M X) y
  exact ⟨μ, s, fun X => by rw [k, (val X).1, integral_div, integral_toReal (m X) (ae_lt_top' (m X) (val X).2)]⟩

theorem exists_long {p : Framed F × (C(F.Space, ℝ) → ℝ) → Prop} (h : ∀ᶠ l in long F, p l) :
    ∃ P : Word F, ∃ δ > 0, ∀ w (T : Seed F w) (Q : Word F), Q.Regular w δ → ∃ μ, p (⟨T, Q * P⟩, μ) := by
  classical
  by_contra! n
  let z : Laurent.Frame := default
  obtain ⟨U, u⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (Finset (Letter F) × ℕ))
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_snd.mono_left u)
  have : Unbounded (U : Filter (Finset (Letter F) × ℕ)) := ⟨_, tendsto_snd.mono_left u⟩
  choose P δ d k using fun i : Finset (Letter F) × ℕ => exists_fatPoint_stable_index_eq i.1 i.2.one_div_pos_of_nat z
  choose w T Q r n using fun i => n (P i) _ (lt_min (d i) i.2.one_div_pos_of_nat)
  have reg i {δ'} (l : min (δ i) (1 / (i.2 + 1)) ≤ δ') : (Q i).Regular (w i) δ' :=
    le_trans (r i) (mul_le_mul_of_nonneg_right l (add_nonneg (T i).width.le (Q i).deg_nonneg))
  choose Ψ κ a near stable vol using fun i => k i _ (T i) (Q i) (reg i (min_le_left ..))
  obtain ⟨E', _, φ, Φ, e, l⟩ := exists_limit (U := U) Ψ (fun ε p => (t.eventually_le_const p).mono fun i l B b o => (near i B b o).trans <| by
      have := F.var.ht_nonneg b; gcongr; exact l) fun B b o => ⟨_, t, by
    obtain rfl | n := eq_or_ne B ⊤
    · exact .of_forall fun i => ⟨0, by simp [FatPoint.map_top]⟩
    filter_upwards [(tendsto_fst.mono_left u).eventually_ge_atTop {Letter.plain B b n}] with i l using stable i (.plain B b n) (by simpa using l) o⟩
  obtain ⟨μ, s, e⟩ := e.exists_state
  refine ((show Tendsto (fun i => (Framed.mk (T i) (Q i * P i), μ)) U (long F) from ?_).eventually h).exists.elim fun i => n i μ
  simp only [long, tendsto_inf, tendsto_principal, tendsto_comap_iff, tendsto_iInf]
  refine ⟨.of_forall fun _ => s, tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop.comp (tendsto_snd.mono_left u)), fun X => ?_⟩
  · have : 1 ≤ 1 / (i.2 + 1) * (w i + (Q i).deg) := le_trans (le_add_of_nonneg_right (by
      induction (Q i).twist with | h M => exact div_nonneg (sub_nonneg.2 (by linarith [F.var.le_ht M.bdl (w i)])) M.pos.le)) (reg i (min_le_right ..))
    rw [one_div, le_inv_mul_iff₀ (by positivity)] at this
    simp only [Function.comp, Framed.size, Word.deg_mul]; linarith [(P i).deg_nonneg]
  have : Tendsto κ U (𝓝 1) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) a t)
  simpa [Function.comp_def, vol, e] using (this.mul (l X)).sub_const (Φ.vol X)

end Grand.Weight
