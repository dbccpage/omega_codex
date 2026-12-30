import Gln.GaussianModel.LanglandsGroup.Lattice.Cover
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Places
import Gln.GaussianModel.Foundations.Zeros.Crossings.SectionsOfSums
import Gln.GaussianModel.Foundations.Motives.Crossings.Excess

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Surf
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Graphs GaussianFoundations.Places GaussianFoundations.Sheaf MeasureTheory Set Filter Topology

variable {L : Lin} [World L] [Sheaves L] [Places L] {I I' : L.Sheaf Unit} {J : L.Place → ℝ} {c : ℝ} {A B X Y : L.Sub Unit} {S : Set Site}

theorem abs_height_sup_sub_le (a : Sheaf.Apart I I') (z' : sheafCorank I' = 0) (i : Integrable J) (p : 0 ≤ J)
    (l : ∀ v b, tail I' v b ≤ c) :
    |height (I ⊔ I') - c * ((∫ v, J v) - lenMod J I)| ≤ height I' + c * (∫ v, J v) - 2 * ((∫ v, J v) - lenMod J I') := by
  have k (F : L.Sheaf Unit) : Integrable fun v => J v - lenTo F v (J v) := i.sub (integrable_lenTo F i)
  have m : Integrable fun v => locLen I' v + c * J v := (integrable_locLen I').add (i.const_mul c)
  have := norm_integral_le_of_norm_le (f := fun v => locLen (I ⊔ I') v - c * (J v - lenTo I v (J v)))
    (g := fun v => locLen I' v + c * J v - 2 * (J v - lenTo I' v (J v))) (m.sub ((k I').const_mul 2)) <| by
      filter_upwards [ae_integrableOn_tail I', ae_integrableOn_tail (I ⊔ I')] with v g f
      have z'' : sheafCorank (I ⊔ I') = 0 := le_antisymm (z' ▸ sheafCorank_anti le_sup_right) (sheafCorank_nonneg _)
      have split {u : ℝ → ℝ} (h : IntegrableOn u (Ioi 0)) : ∫ b in Ioi 0, u b = (∫ b in Ioc 0 (J v), u b) + ∫ b in Ioi (J v), u b := by
        rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (Ioi_subset_Ioi (p v))),
          Ioc_union_Ioi_eq_Ioi (show 0 ≤ J v from p v)]
      simp only [z', z'', sub_zero] at f g
      simp only [locLen, z', z'', sub_zero, lenTo_eq _ _ (show 0 ≤ J v from p v), Nat.card_unique, Nat.cast_one, one_mul, sub_sub_cancel]
      rw [split f, split g, Real.norm_eq_abs, abs_le]
      have t (F : L.Sheaf Unit) := integrableOn_tail F v 0 (J v)
      have one : IntegrableOn (fun _ : ℝ => c) (Ioc 0 (J v)) := integrableOn_const (by simp)
      have h₁ : 0 ≤ ∫ b in Ioi (J v), tail (I ⊔ I') v b := integral_nonneg fun _ => by simp
      have h₂ := setIntegral_mono (f.mono_set (Ioi_subset_Ioi (p v))) (g.mono_set (Ioi_subset_Ioi (p v))) fun b => by
        simpa only [tail_sup a] using mul_le_of_le_one_left (tail_nonneg I' v b) (tail_le_one I v b)
      have h₃ := setIntegral_mono (t (I ⊔ I')) ((t I).const_mul c) fun b => by
        simp only [tail_sup a]; nlinarith [l v b, tail_nonneg I v b]
      have h₄ := setIntegral_mono (((t I).const_mul c).add (t I')) (one.add (t (I ⊔ I'))) fun b => by
        simp only [Pi.add_apply, tail_sup a]; nlinarith [l v b, tail_le_one I v b]
      rw [integral_add' ((t I).const_mul c) (t I'), integral_add' one (t _)] at h₄
      simp only [integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le (show 0 ≤ J v from p v), smul_eq_mul] at h₃ h₄
      constructor <;> linarith
  rw [integral_sub (integrable_locLen _) ((k I).const_mul c), integral_sub m ((k I').const_mul 2),
    integral_add (integrable_locLen _) (i.const_mul c)] at this
  simp only [integral_const_mul, integral_sub i (integrable_lenTo _ i), integral_locLen, hiddenPart_sup a, z', zero_mul, zero_add, Real.norm_eq_abs] at this
  have k₁ := mul_nonneg (sheafCorank_nonneg I) (hiddenDegree_nonneg I')
  have k₂ := mul_le_of_le_one_left (hiddenDegree_nonneg I') (show sheafCorank I ≤ 1 by simpa using cork_le_natCard I)
  rw [abs_le] at this ⊢; unfold lenMod
  constructor <;> linarith [this.1, this.2]

def crossing (X Y : L.Sub Unit) : ℝ := ht X + ht Y - ht (X ⊓ Y)

theorem abs_crossing_sub_le (oA : On S A) (oB : On S B) (oX : On Sᶜ X) (oY : On Sᶜ Y) (a : Bdl A) (b : Bdl B) (x : Bdl X) (y : Bdl Y)
    (e' : X ⊔ Y = ⊤) (i : Integrable J) (p : 0 ≤ J) (z : excMod J X Y = 0) :
    |crossing (A ⊔ X) (B ⊔ Y) - (1 - rk Y) * ((1 - rk B) * (∫ v, J v) - excMod J A B)| ≤ crossing X Y - (1 - rk Y) * ∫ v, J v := by
  have := abs_height_sup_sub_le (I := sheaf A ⊔ sheaf B) (I' := sheaf X ⊔ sheaf Y) (c := 1 - rk Y)
    ⟨S, Class.sup _ (lies_sheaf oA) (lies_sheaf oB), Class.sup _ (lies_sheaf oX) (lies_sheaf oY)⟩
    (by simp [sheafCorank, sat_sheaf, x, y, e']) i p fun v b => by
      have := excAt_nonneg X Y v b
      simp only [excAt_eq x y, Nat.card_unique, Nat.cast_one] at this; linarith
  rw [sup_sup_sup_comm, ← Cross.sheaf_sup_indep ⟨S, oA, oX⟩ a x, ← Cross.sheaf_sup_indep ⟨S, oB, oY⟩ b y, height_sheaf_sup x y,
    height_sheaf_sup (Class.sup _ a x) (Class.sup _ b y)] at this
  rw [excMod_eq i (.of_forall p) x y, sub_eq_zero] at z
  rw [excMod_eq i (.of_forall p) a b, crossing, crossing]; rw [z] at this
  convert this using 1
  · congr 1; ring
  · ring

variable [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} (N : Integers.Cover Θ Z) {D : PrimeDivisors L Nat.Primes}

theorem crossing_act (m : N.field X) (n : N.field Y) (x : Bdl X) (y : Bdl Y) (u) :
    crossing (N.act u X) (N.act u Y) = Z.exp u * crossing X Y := by
  rw [crossing, crossing, ← PHom.map_inf _ m n, (LanglandsGroupTheory.ht_act N m x u).2, (LanglandsGroupTheory.ht_act N n y u).2,
    (LanglandsGroupTheory.ht_act N (N.field.inf m n) (Class.inf _ x y) u).2]; ring

theorem excMod_act (s : GaloisCurveConstruction.Spread Θ D) (p : Nat.Primes) (m : N.field A) (n : N.field B) (a : Bdl A) (b : Bdl B)
    {d : ℝ} (d0 : 0 < d) (u) : excMod ((Z.exp u * d) • D.ord p) (N.act u A) (N.act u B) = Z.exp u * excMod (d • D.ord p) A B := by
  have P0 := Integers.log_prime_pos p
  obtain ⟨t, rfl⟩ : ∃ t, Real.exp t * Real.log p = d := ⟨Real.log (d / Real.log p), by rw [Real.exp_log (by positivity)]; field_simp⟩
  have u0 := Z.exp_pos u
  refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε ε0 => ?_)
  obtain ⟨X, Y, mX, mY, tr, st⟩ := s p (ε / (2 * Z.exp u * Real.exp t)) (by positivity)
  have tr' (z : Z) : N.act z (X 0) = X (Z.pos z) ∧ N.act z (Y 0) = Y (Z.pos z) := by
    rw [N.apply_eq Θ.cover.toAbove (u' := Z.toLine z) rfl mX, N.apply_eq Θ.cover.toAbove (u' := Z.toLine z) rfl mY]; exact tr _
  replace mX := N.le mX; replace mY := N.le mY
  obtain ⟨S, cS, oS⟩ := exists_on_family ![A, B]
  obtain ⟨T, cT, oT⟩ := exists_on_family ![X 0, Y 0]
  obtain ⟨g, -, dis⟩ := exists_copy countable_empty cT cS (empty_disjoint _)
  have c0 : 0 < 1 - rk (Y 0) := pos_of_mul_pos_left ((height_sheaf_sup (st.bdl 0).1 (st.bdl 0).2 ▸ height_nonneg _).trans_lt st.ht_lt) (by positivity)
  have mX' := N.field.perm_mem g (N.act.mem (Z.real t) mX)
  have mY' := N.field.perm_mem g (N.act.mem (Z.real t) mY)
  have bX z : Bdl (perm g (N.act z (X 0))) := Invariant.bdl_perm g ((tr' z).1 ▸ (st.bdl _).1)
  have bY z : Bdl (perm g (N.act z (Y 0))) := Invariant.bdl_perm g ((tr' z).2 ▸ (st.bdl _).2)
  have key (z : Z) : |Z.exp z * (crossing (A ⊔ perm g (N.act (Z.real t) (X 0))) (B ⊔ perm g (N.act (Z.real t) (Y 0))) -
      (1 - rk (Y 0)) * (1 - rk B) * (Real.exp t * Real.log p)) + (1 - rk (Y 0)) * excMod ((Z.exp z * (Real.exp t * Real.log p)) • D.ord p) (N.act z A) (N.act z B)| ≤
      Z.exp z * ((1 - rk (Y 0)) * (ε / (2 * Z.exp u))) := by
    have z0 := Z.exp_pos z
    have ex : Real.exp (Z.pos (Z.real t * z)) = Z.exp z * Real.exp t := by simp [Flow.exp, Real.exp_add, mul_comm]
    have := abs_crossing_sub_le (J := (Z.exp z * (Real.exp t * Real.log p)) • D.ord p) ((N.act z).on m (oS 0)) ((N.act z).on n (oS 1))
      (On.mono (On.image ((N.act (Z.real t * z)).on mX (oT 0)) g) dis.subset_compl_left)
      (On.mono (On.image ((N.act (Z.real t * z)).on mY (oT 1)) g) dis.subset_compl_left)
      (LanglandsGroupTheory.ht_act N m a z).1 (LanglandsGroupTheory.ht_act N n b z).1 (bX _) (bY _)
      (by rw [← Hom.map_sup, ← PHom.map_sup _ mX mY, st.sup_eq]; simp) ((integrable_order _).smul _)
      (fun v => mul_nonneg (by positivity) (order_nonneg _ v)) (by
        have := st.crosses (Z.pos (Z.real t * z))
        rw [ex, mul_assoc] at this
        simpa only [excMod, excessUpToDepth, Crossings.excAt_move, tr'] using this)
    have c := crossing_act N (N.field.sup m mX') (N.field.sup n mY') (Class.sup _ a (bX _)) (Class.sup _ b (bY _)) z
    rw [PHom.map_sup _ m mX', PHom.map_sup _ n mY', (N.act z).map_perm g (N.act.mem _ mX), (N.act z).map_perm g (N.act.mem _ mY),
      ← N.act.mul_apply _ _ mX, ← N.act.mul_apply _ _ mY] at c
    have c' : crossing (perm g (N.act (Z.real t * z) (X 0))) (perm g (N.act (Z.real t * z) (Y 0))) = Z.exp z * Real.exp t * crossing (X 0) (Y 0) := by
      have k := st.bdl (Z.pos (Z.real t * z))
      rw [← ex, ← Flow.exp, ← crossing_act N mX mY (st.bdl 0).1 (st.bdl 0).2]
      simp only [crossing, tr', ← Hom.map_inf, Invariant.ht_perm g k.1, Invariant.ht_perm g k.2, Invariant.ht_perm g (Class.inf _ k.1 k.2)]
    rw [c, c', Emb.rk_eq, PartialRankEmbedding.rk_eq _ mY, PartialRankEmbedding.rk_eq _ n] at this
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, integral_order (D.div_nonneg p), D.divisorDegree_div] at this
    have lt := mul_le_mul_of_nonneg_left st.ht_lt.le (mul_pos z0 (Real.exp_pos t)).le
    refine le_trans (le_of_eq (congrArg _ (by ring))) (this.trans ((sub_le_sub_right lt _).trans_eq ?_))
    field_simp; ring
  have k := key u; have k' := key 1
  simp only [Flow.exp_one, one_mul, N.act.one_apply m, N.act.one_apply n] at k'
  have half : Z.exp u * ((1 - rk (Y 0)) * (ε / (2 * Z.exp u))) = (1 - rk (Y 0)) * ε / 2 := by field_simp
  rw [abs_le] at k k' ⊢
  constructor <;> refine le_of_mul_le_mul_left ?_ c0 <;>
    linarith [k.1, k.2, mul_le_mul_of_nonneg_left k'.1 u0.le, mul_le_mul_of_nonneg_left k'.2 u0.le]

end FiniteCoverTheory.DivisibilityMarkings.Surf
