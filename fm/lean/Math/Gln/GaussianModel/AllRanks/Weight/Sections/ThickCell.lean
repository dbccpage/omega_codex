import Gln.GaussianModel.AllRanks.Weight.Sections.ResultantOrders
import Gln.GaussianModel.AllRanks.Weight.Sections.Zeros
import Gln.GaussianModel.Foundations.Places.Main

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Sheaf Filter Topology MeasureTheory Sections

variable {Ω : Lin} {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ψ φ β : Profile G} {y : P} {ε m m' D D' : ℝ}
  {B B' N N' Y Y' : Ω.Sub Unit} {S S' : Set Site}

namespace Sections

variable [World Ω] [Sheaves Ω] {I J : Ω.Sheaf Unit} {V : Ω.Div}

theorem len_layer (b : Bdl B) (n : Bdl N) (l : B ≤ N) (i : Lies S I) (j : Lies S J) (ob : On S' B) (o : On S' N) (d : Disjoint S S') (s : sat J = ⊤) :
    len (I ⊓ sheaf N) (J ⊔ sheaf B) = (rk N - rk B) * len I J := by
  have a {F : Ω.Sheaf Unit} {X : Ω.Sub Unit} (f : Lies S F) (x : On S' X) := Lies.apart f (lies_sheaf x) d
  have h {F : Ω.Sheaf Unit} {X : Ω.Sub Unit} (f : Lies S F) (s : sat F = ⊤) (x : On S' X) (b : Bdl X) : height (F ⊓ sheaf X) = rk X * height F + ht X := by
    simp [← mul_sheaf (a f x), height_mul (a f x), s, sat_sheaf, b]
  have k := Class.sup _ i j
  have t : sat (I ⊔ J) = ⊤ := by simp [s]
  have e := (a i o).sup_mul (a j o)
  rw [mul_sheaf (a i o), mul_sheaf (a j o), mul_sheaf (a k o)] at e
  replace l := sheaf_mono n l
  have u := height_sup_add_inf ((I ⊔ J) ⊓ sheaf N) J
  have w := height_sup_add_inf ((I ⊔ J) ⊓ sheaf N ⊔ J) (sheaf B)
  rw [show (I ⊔ J) ⊓ sheaf N ⊓ J = J ⊓ sheaf N by clear * -; order, h k t o n, h j s o n] at u
  rw [show ((I ⊔ J) ⊓ sheaf N ⊔ J) ⊓ sheaf B = (I ⊔ J) ⊓ sheaf B by clear * - l; order, h k t ob b] at w
  rw [len, len, show I ⊓ sheaf N ⊔ (J ⊔ sheaf B) = (I ⊔ J) ⊓ sheaf N ⊔ J ⊔ sheaf B by clear * - e; order]
  linarith [height_sup_add_inf J (sheaf B), h j s ob b]

open Places in
theorem eventually_le_len [Places Ω] {c : ℝ} (s : sat J = N) (p : 0 ≤ V) (c0 : 0 ≤ c) (h : ∀ᵐ q : Ω.Place, c * order V q ≤ locLen J q) (e : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, c * ddeg V - ε ≤ len (sheaf N) (J ⊔ ideal (M • V)) := by
  subst s
  have i (M : ℝ) (F : Ω.Sheaf Unit) := integrable_lenTo F ((integrable_order V).const_mul M)
  have j := (integrable_order V).const_mul c
  have k M := ((i M (sheaf (sat J))).sub (i M J)).inf j
  have t : Tendsto (fun M : ℝ => ∫ q, min (lenTo (sheaf (sat J)) q (M * order V q) - lenTo J q (M * order V q)) (c * order V q)) atTop
      (𝓝 (∫ q, c * order V q)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun M => (k M).1) (.of_forall fun M => .of_forall fun q => ?_) j ?_
    · rw [Real.norm_of_nonneg (le_min (sub_nonneg.2 (lenTo_mono (le_sheaf_sat J) q le_rfl)) (mul_nonneg c0 (order_nonneg V q)))]
      exact min_le_right ..
    filter_upwards [h, ae_integrableOn_tail J] with q h i
    obtain z | z := (order_nonneg V q).eq_or_lt'
    · simp [z]
    have u := (intervalIntegral_tendsto_integral_Ioi 0 i (tendsto_id.atTop_mul_const z)).min (tendsto_const_nhds (x := c * order V q))
    rw [← locLen, min_eq_right h] at u
    refine u.congr' ((eventually_ge_atTop 0).mono fun M l => ?_)
    have a := mul_nonneg l z.le
    simp only [id, intervalIntegral.integral_of_le a, lenTo_sheaf (isBundle_sat J) q a, lenTo_eq J q a]
    rw [integral_sub (integrableOn_tail ..) (by simp)]
    congr 1; simp [sheafCorank, a]; ring
  filter_upwards [t.eventually_const_le (sub_lt_self _ e), eventually_ge_atTop 0] with M u l
  have w := len_sup_eq (sheaf (sat J)) J (ideal (M • V))
  have f (F : Ω.Sheaf Unit) : len F (ideal (M • V)) = ∫ q, lenTo F q (M * order V q) := by
    rw [← pow_unit (ideal _), ← lenMod_order (smul_div_nonneg l p), lenMod_congr (order_smul p l)]; rfl
  rw [sup_eq_left.2 (le_sheaf_sat J), f, f, ← sub_eq_iff_eq_add, ← integral_sub (i ..) (i ..)] at w
  rw [integral_const_mul, integral_order p] at u
  exact w ▸ u.trans (integral_mono (k M) ((i ..).sub (i ..)) fun _ => min_le_left ..)

variable [IsRich Ω] {C : Maass.Curve Ω G P} {v : C.Var} (W : v.IsFunctionFieldOf) {T : Frame Ω G P}

theorem exists_colength [Places Ω] (t : T ∈ v.frames) (r : v.Rational y) (w : ψ.mass + β.mass ≤ T.width) (l : φ ≤ cross ψ β) (e : 0 < ε) :
    ∃ M > (0 : ℝ), T.unit * φ.mass - ε ≤ len (sheaf (T.K 0)) (resultant v T (ψ.about y) β ⊔ ideal (W.div ((M • φ).about y))) := by
  obtain ⟨M, p, h⟩ := ((eventually_gt_atTop 0).and (eventually_le_len (sat_resultant (β := β) W t (r.div ψ) (by simpa)) (W.div_nonneg (φ.about y)) T.unit_pos.le (by
    filter_upwards [le_locLen W t r w, order_div_smul W T.unit_pos.le ((cross ψ β).about y), order_div_mono W (Divisor.about_mono l y)] with q a b c
    rw [Divisor.about_smul, b] at a
    exact (mul_le_mul_of_nonneg_left c T.unit_pos.le).trans a) e)).exists
  exact ⟨M, p, by rwa [W.divisorDegree_div (r.div φ), Divisor.mass_about, ← W.div_smul _ p.le, ← Divisor.about_smul] at h⟩

end Sections

variable [Tensor Ω] [Complete Ω] [IsRich Ω] {C : Maass.Curve Ω G P} {v : C.Var} {T : Frame Ω G P}

theorem Sections.sup_K_eq (r : v.Rational y) (w : ψ.mass + β.mass ≤ T.width) : T.K (β.about v.pt) ⊔ T.K (ψ.about y) = T.K 0 := by
  rw [← T.K_inf ((Divisor.mass_mono (sup_le le_self_add le_add_self)).trans (by simp; linarith)), (v.disjoint_about (r.div ψ) β).eq_bot]; rfl

theorem Sections.box_le (T U : Frame Ω G P) (E E') : T.box U E E' ≤ T.K 0 ⊓ U.K 0 := sup_le (inf_le_inf_right _ (T.K_le _)) (inf_le_inf_left _ (U.K_le _))

theorem Sections.rk_sub_box {U : Frame Ω G P} (j : Disjoint T.sites U.sites) (E E') :
    rk (T.K 0 ⊓ U.K 0) - rk (T.box U E E') = (rk (T.K 0) - rk (T.K E)) * (rk (U.K 0) - rk (U.K E')) := by
  have i E E' : Indep (T.K E) (U.K E') := On.indep (T.on_K E) (U.on_K E') j
  rw [Frame.box, sup_comm, isProduct_inf.rk_sup (i ..) (i ..) (i ..) (T.K_le _) (U.K_le _), (i ..).rk_inf]; ring

theorem Sections.box_lt {U : Frame Ω G P} {E E'} (j : Disjoint T.sites U.sites) (l : T.K E < T.K 0) (l' : U.K E' < U.K 0) : T.box U E E' < T.K 0 ⊓ U.K 0 :=
  (box_le ..).lt_of_ne fun e => (mul_pos (sub_pos.2 (rk_strictMono l)) (sub_pos.2 (rk_strictMono l'))).ne' (by rw [← rk_sub_box j, e, sub_self])

theorem HasZeros.of_sup (b : v.Subbundle₃ B) (n : v.const N) (l : B ≤ N) (n' : v.const N') (c : IsCompl N N') (s : Y ≤ N) (h : HasZeros v ⊤ (B ⊔ N') Y m D) :
    HasZeros v N B Y m D := by
  obtain ⟨R, r, o, ob, oy, oz⟩ := Site.exists_large ((eventually_on N).and ((eventually_on B).and ((eventually_on Y).and (eventually_on N'))))
  obtain ⟨g, d⟩ := exists_spaced r
  obtain ⟨e, t, u⟩ := sup_compl b n l n' c
  refine of_copies h.const s h.nonneg o ob oy d fun k i => ?_
  rw [← inf_assoc, join_inf_meet d ob (Class.sup _ ob oz) o (by rw [e, inf_eq_left.2 l]), inf_assoc, ← t, ← u]
  exact (degree_mono (bdl_join_of_bdl (Class.sup _ b (bundle_of_const n'))) (mem_words h.const) (Class.inf _ (mem_meet n) (mem_words h.const)) inf_le_right).trans
    (h.words_le_top (Class.sup _ ob oz) oy d k i)

theorem HasZeros.box (h : HasZeros v N B Y m D) (h' : HasZeros v N' B' Y' m' D') (b : v.Subbundle₃ B) (b' : v.Subbundle₃ B') (n : v.const N) (n' : v.const N') (l : B < N)
    (l' : B' < N') (c : S.Countable) (c' : S'.Countable) (d : Disjoint S S') (o : On S N ∧ On S B ∧ On S Y) (o' : On S' N' ∧ On S' B' ∧ On S' Y') :
    HasZeros v (N ⊓ N') (B ⊓ N' ⊔ N ⊓ B') (Y ⊓ Y') (m + m') (D + D') ∧
      v.ht (B ⊓ N' ⊔ N ⊓ B') / (rk (N ⊓ N') - rk (B ⊓ N' ⊔ N ⊓ B')) = v.ht B / (rk N - rk B) + v.ht B' / (rk N' - rk B') := by
  obtain ⟨o, ob, oy⟩ := o
  obtain ⟨o', ob', oy'⟩ := o'
  obtain ⟨Z, z, oz, i⟩ := v.rich.exists_isCompl_off (v.field_le_overfield_const (v.const_le n)) c' (On.compl o d.symm)
  obtain ⟨U, s, u, oz⟩ := On.exists_countable oz
  obtain ⟨Z', z', oz', i'⟩ := v.rich.exists_isCompl_off (v.field_le_overfield_const (v.const_le n')) (c.union u) (by sites)
  have key {X X' : Ω.Sub Unit} (x : On S X) (x' : On S' X') : (X ⊔ Z) ⊓ (X' ⊔ Z') ≤ X ⊓ X' ⊔ (Z ⊔ Z') :=
    sup_inf_sup_le (On.inr oz) (On.inl x) oz' (by sites) disjoint_compl_right
  have j : IsCompl (N ⊓ N') (Z ⊔ Z') := .of_eq
    (by simp [inf_comm (N ⊓ N'), sup_inf_inf (N := N') (On.inr oz) (On.inl o) oz' (by sites) disjoint_compl_right, i.symm.inf_eq_bot, i'.symm.inf_eq_bot])
    (by simpa [i.sup_eq_top, i'.sup_eq_top] using key o o')
  have e : B ⊓ N' ⊔ N ⊓ B' ⊔ (Z ⊔ Z') = B ⊔ Z ⊔ (B' ⊔ Z') := by
    have x := key ob o'
    have y := key o ob'
    rw [i'.sup_eq_top, inf_top_eq] at x; rw [i.sup_eq_top, top_inf_eq] at y
    clear * - x y; order
  have bx := Class.sup _ (Class.inf _ b (bundle_of_const n')) (Class.inf _ (bundle_of_const n) b')
  have le : B ⊓ N' ⊔ N ⊓ B' ≤ N ⊓ N' := sup_le (inf_le_inf_right _ l.le) (inf_le_inf_left _ l'.le)
  obtain ⟨-, t, r⟩ := sup_compl b n l.le z i
  obtain ⟨-, t', r'⟩ := sup_compl b' n' l'.le z' i'
  obtain ⟨-, t₂, r₂⟩ := sup_compl bx (Class.inf _ n n') le (Class.sup _ z z') j
  have p := sub_pos.2 (rk_strictMono l)
  have p' := sub_pos.2 (rk_strictMono l')
  have ne : B ⊔ Z ≠ ⊤ := fun q => by simp [← r, q] at p
  have ne' : B' ⊔ Z' ≠ ⊤ := fun q => by simp [← r', q] at p'
  have a := Class.sup _ b (bundle_of_const z)
  have a' := Class.sup _ b' (bundle_of_const z')
  have k : Indep (B ⊔ Z) (B' ⊔ Z') := by sites
  have y := Class.inf _ h.const h'.const
  constructor
  · refine of_sup bx (Class.inf _ n n') le (Class.sup _ z z') j (inf_le_inf h.le h'.le) (e ▸ ?_)
    exact ((h.compl b n l z i).mul (R := S ∪ U) (h'.compl b' n' l' z' i') a a' ne ne' ⟨by sites, by sites⟩ ⟨by sites, by sites⟩).mono (Class.sup _ a a') (Class.top _)
      (sup_ne_top ne ne' k).lt_top y (inf_le_inf le_sup_left le_sup_left) le_rfl le_rfl
  · rw [← t₂, ← r₂, e, ht_sup_of_indep a a' k, k.rk_sup, sub_sub_cancel, r, r', t, t']; field

variable (top : ∀ ⦃ι : Type⦄ [Finite ι] (A : Ω.Sub ι), v.field A) (t : T ∈ v.frames) (r : v.Rational y) (p : 0 < β.mass) (w : ψ.mass + β.mass ≤ T.width)
include top t r p w

theorem stableZeros_thick (e : 0 < ε) : ∃ D, StableZeros v (T.K 0) (T.K (β.about v.pt)) (T.K (ψ.about y)) (ψ.mass - ε) D := by
  replace top : v.field = ⊤ := top_unique fun _ _ A _ => top A
  let _ := Slopes.world top
  have W : v.IsFunctionFieldOf := Slopes.functionFieldOfVariable top
  have z := ψ.mass_nonneg
  obtain ⟨M, -, h⟩ := exists_colength W t r w le_rfl (mul_pos (mul_pos T.unit_pos p) e)
  rw [resultant, sup_comm (sheaf _)] at h
  refine ⟨_, fun Y => hasZeros_len W (v.subbundle_kernel t β) (v.const_K_zero t) (K_lt (by simpa) (by simp; linarith)) (r T t ψ)
    (W.div_nonneg ((M • cross ψ β).about y)) (sup_K_eq r w) (le_trans ?_ h)⟩
  rw [T.rk_K_of_le (by simp; linarith), T.rk_K_of_le (by simp; linarith), mass_cross, Divisor.mass_zero, Divisor.mass_about]
  linarith

theorem stableZeros_part (l : φ ≤ cross ψ β) (e : 0 < ε) : ∃ M > (0 : ℝ), ∀ᶠ α in thin G, ∀ U ∈ v.frames, Disjoint T.sites U.sites → α.mass ≤ U.width →
    ∃ D, StableZeros v (T.K 0 ⊓ U.K 0) (T.box U (β.about v.pt) (α.about v.pt)) (T.box U (ψ.about y) ((M • φ).about y)) (φ.mass / β.mass - ε) D := by
  replace top : v.field = ⊤ := top_unique fun _ _ A _ => top A
  let _ := Slopes.world top
  have W : v.IsFunctionFieldOf := Slopes.functionFieldOfVariable top
  have z := ψ.mass_nonneg
  have small := half_pos (mul_pos (mul_pos T.unit_pos p) e)
  obtain ⟨M, M0, h⟩ := exists_colength W t r w l small
  refine ⟨M, M0, ?_⟩
  filter_upwards [Ideals.thin_vanishes W (.about (M • φ)) small, thin_mass_pos] with α van pos U u j wide
  obtain ⟨A, le, mass, van⟩ := van _ ⟨y, rfl⟩ (r.div _)
  have n := v.const_K_zero t
  have n' := v.const_K_zero u
  have bd {Z : Ω.Sub Unit} (z : v.const Z) : Bdl Z := W.bdl_iff.2 (bundle_of_const z)
  have b := W.bdl_iff.2 (v.subbundle_kernel t β)
  have b' := W.bdl_iff.2 (v.subbundle_kernel u α)
  have i E E' : Indep (T.K E) (U.K E') := On.indep (T.on_K E) (U.on_K E') j
  have q := sub_pos.2 (rk_strictMono (K_lt (T := U) (E := α.about v.pt) (by simpa) (by simpa)))
  have unit : rk (T.K 0 ⊓ U.K 0) - rk (T.box U (β.about v.pt) (α.about v.pt)) = (rk (U.K 0) - rk (U.K (α.about v.pt))) * (T.unit * β.mass) := by
    rw [rk_sub_box j, T.rk_K_of_le (by simp; linarith), T.rk_K_of_le (by simp; linarith), Divisor.mass_zero, Divisor.mass_about]; ring
  have sub {E E'} (b : Bdl (T.K E)) (b' : Bdl (U.K E')) : sheaf (T.box U E E') ≤ sheaf (T.K E) ⊔ sheaf (U.K E') :=
    (sheaf_mono (Class.sup _ b b') (sup_le_sup inf_le_left inf_le_right)).trans (sheaf_sup_of_ht b b' (by linarith [(i E E').ht_sup b b', (i E E').ht_inf b b'])).le
  refine ⟨_, fun Y => hasZeros_len W (W.bdl_iff.1 (Class.sup _ (Class.inf _ b (bd n')) (Class.inf _ (bd n) b'))) (Class.inf _ n n')
    (box_lt j (K_lt (by simpa) (by simp; linarith)) (K_lt (by simpa) (by simpa))) (Class.sup _ (Class.inf _ (r T t _) n') (Class.inf _ n (r U u _))) (W.div_nonneg A) ?_ ?_⟩
  · refine (sup_le (box_le ..) (box_le ..)).antisymm ?_
    conv_lhs => rw [← sup_K_eq r w, (i ..).sup_inf (i ..)]
    exact sup_le_sup le_sup_left le_sup_left
  change (_ - rk (T.box U _ _)) * _ ≤ len _ (sheaf (T.box U _ _) ⊔ sheaf (T.box U _ _) ⊔ _)
  refine le_trans ?_ (len_anti_right (G := resultant v T (ψ.about y) β ⊔ ideal (W.div A) ⊔ sheaf (U.K (α.about v.pt))) (by
    have x := sub b b'; have y := sub (bd (r T t ψ)) (bd (r U u (M • φ))); have z := van U u
    unfold resultant; clear * - x y z; order) (by simp [sat_ideal]))
  rw [unit, sheaf_inf (bd n) (bd n'), len_layer (J := resultant v T (ψ.about y) β ⊔ ideal (W.div A)) b' (bd n') (U.K_le _) (lies_sheaf (T.on_K 0))
    (Class.sup _ (Class.sup _ (lies_sheaf (T.on_K _)) (lies_sheaf (T.on_K _))) (lies_ideal _)) (U.on_K _) (U.on_K _) j (by simp [sat_ideal]), mul_assoc, mul_le_mul_iff_right₀ q]
  have a := len_triangle (F := sheaf (T.K 0)) (G := ideal (W.div A) ⊔ resultant v T (ψ.about y) β)
    (H := ideal (W.div ((M • φ).about y)) ⊔ resultant v T (ψ.about y) β) (by simp [sat_ideal]) (by simp [sat_ideal])
  grw [len_sup_right (by simp [sat_ideal]), len_of_ge (ideal_anti (W.div_mono le)), height_ideal (W.div_nonneg _), height_ideal (W.div_nonneg _), W.divisorDegree_div (r.div _),
    W.divisorDegree_div ((r.div _).mono le)] at a
  simp only [sup_comm (ideal _)] at a
  linarith [show T.unit * β.mass * (φ.mass / β.mass) = T.unit * φ.mass by field]

end Grand
