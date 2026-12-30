import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.SmallDivisor
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.UpperBounds

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Chain Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tube Filter Topology Set NumberField
open Patch (Complexify)
open Real (exp)
open FormsAsCovers.Graph.Horoball (move move_move)
variable {n : ℕ} [HasField n] {P : Type} [PairPlaces n P] {F : ℝ → P → P} {K : Complexify n (frank n)} {K' : Complexify (base n) 1} {a b : Bases n}

def Grows (F : ℝ → P → P) : Prop := ∃ Q, IsConvex Q ∧ 0 < deg (cl Q ^ (2 * frank n - 1 + 1)) ∧ ∃ C, ∀ t ≥ 0,
  deg (cl (Q ∘ F t) * cl Q ^ (2 * frank n - 1)) ≤ C * exp (t / 2) ∧ deg (cl (Q ∘ F (-t)) * cl Q ^ (2 * frank n - 1)) ≤ C * exp (t / 2) * exp t ^ n

noncomputable def dilateBases (t : ℝ) (g : Bases n) : Bases n := (dil n (-t) * g.1, dil (base n) (-(frank n * t)) * g.2)

theorem ratio_dilateBases (t) : ratio K K' (dilateBases t a) = ratio K K' a := by
  simp only [ratio, dilateBases, Units.val_mul, val_dil, smul_one_mul, complexDet_smul, ← mul_neg, Real.exp_nat_mul, Complex.ofReal_pow, pow_one, mul_pow]
  exact mul_div_mul_left _ _ (by simp)

variable [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem IsScalarDilation.shows (f : IsScalarDilation F) {t p} (s : Shows K K' (pair (F t p)) a) : Shows K K' (pair p) (dilateBases t a) := by
  have e {n} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] (c : Chain n) (t g) : move (view c 1) (dil n (-t) * g) = move (view (stretch n t • c) 1) g := by
    rw [← move_move, move.eq_1 (view c 1), ← stretch, stretch_neg, inv_inv]
    simp only [view, smul_smul, stretch_comm]
  exact ⟨by simpa [dilateBases] using s.comm, by simpa [dilateBases] using s.comm',
    by simpa only [dilateBases, e, f.chain] using s.stays, by simpa only [dilateBases, e, f.det] using s.stays'⟩

variable [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rot : K.rot = GraphBandOrders.acting n i) (rot' : K'.rot = GraphBandOrders.acting (base n) i)
include hi two rot rot'

theorem Seen.exists_apart (ha : Seen P K K' a) (hb : Seen P K K' b) (ne : ratio K K' a ≠ ratio K K' b) :
    ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 b, ∀ᶠ t in atTop, ∀ p, ∀ g ∈ U, ∀ h ∈ V, Shows K K' p g → ¬Shows K K' p (dilateBases t h) := by
  have cont {a} (h : Seen P K K' a) : ContinuousAt (ratio K K') a := .div (by fun_prop) (by fun_prop) (pow_ne_zero _ (complexDet_ne_zero h.comm.2))
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 a ×ˢ 𝓝 b
  have A : Tendsto (·.2.1) l (𝓝 a) := tendsto_snd.fst
  have B : Tendsto (·.2.2) l (𝓝 b) := tendsto_snd.snd
  have small {n} [HasField n] {g h : _ → GL (Fin n) ℝ} {t a b} (x : Tendsto g l (𝓝 a)) (y : Tendsto h l (𝓝 b)) (top : Tendsto t l atTop) :
      ∀ᶠ q in l, |(dil n (-t q) * h q).1.det| < |(g q).1.det| := by
    have c : Continuous fun g : GL (Fin n) ℝ => |g.1.det| := by fun_prop
    simpa using (((Real.tendsto_exp_neg_atTop_nhds_zero.comp top).pow n).mul ((c.tendsto b).comp y)).eventually_lt ((c.tendsto a).comp x)
      (by simp [(HasField.pos n).ne', a.det_ne_zero])
  obtain ⟨x, y⟩ := And.intro ((cont ha).tendsto.comp A) ((cont hb).tendsto.comp B)
  suffices ∀ᶠ q in l, ∀ p, Shows K K' p q.2.1 → ¬Shows K K' p (dilateBases q.1 q.2.2) by
    obtain ⟨T, hT, W, hW, sub⟩ := mem_prod_iff.1 this
    obtain ⟨U, hU, V, hV, sub'⟩ := mem_prod_iff.1 hW
    exact ⟨U, hU, V, hV, mem_of_superset hT fun t m p g u h v => sub (mk_mem_prod m (sub' (mk_mem_prod u v))) p⟩
  filter_upwards [small A.fst_nhds B.fst_nhds tendsto_fst, small A.snd_nhds B.snd_nhds (tendsto_fst.const_mul_atTop (Nat.cast_pos.2 (fieldRank_pos n))),
    x.norm.eventually_lt (y.norm.const_mul 4) (by simp [ha.norm_ratio hi two rot rot', hb.norm_ratio hi two rot rot']),
    y.norm.eventually_lt (x.norm.const_mul 4) (by simp [ha.norm_ratio hi two rot rot', hb.norm_ratio hi two rot rot']),
    (x.sub y).eventually_ne (sub_ne_zero.2 ne)] with q l₁ l₂ near near' ne p s s'
  have := s'.ratio_eq hi two rot rot' s l₁.le l₂
  rw [ratio_dilateBases] at this
  exact ne (sub_eq_zero.2 (this near near'))

variable (hodge : Hodge P) (f : IsScalarDilation F) (grows : Grows F)
include hodge f grows

theorem Seen.ratio_eq (ha : Seen P K K' a) (hb : Seen P K K' b) : ratio K K' a = ratio K K' b := by
  by_contra ne
  obtain ⟨U, hU, V, hV, apart⟩ := ha.exists_apart hi two rot rot' hb ne
  obtain ⟨D, ⟨H, dom⟩, D₀, tube, ⟨C, pC, cut⟩, M₁, h₁, c, pc, _, -, first⟩ := ha.exists_spot hi two rot rot' f hU
  obtain ⟨E, ⟨H', dom'⟩, E₀, tube', ⟨C', pC', cut'⟩, M₂, h₂, _, -, c', pc', second⟩ := hb.exists_spot hi two rot rot' f hV
  have z' := convex_pole' (P := P)
  obtain ⟨M, hM, m₁, m₂, m₃, m₄, m₅, m₆⟩ :
      ∃ M, IsConvex M ∧ IsConvex (M - M₁) ∧ IsConvex (M - M₂) ∧ IsConvex (M - H) ∧ IsConvex (M - H') ∧ IsConvex (M - pole') ∧ IsConvex (M - pole) := by
    let v := ![M₁, M₂, H, H', pole', pole]
    have all : ∀ j, IsConvex (v j) := by simp [v, Fin.forall_fin_succ, h₁, h₂, dom.convex, dom'.convex, z', convex_pole]
    have each (j) : IsConvex ((fun p => ∑ j, v j p) - v j) := (IsConvex.sum (s := .erase .univ j) fun j _ => all j).congr (by simp)
    exact ⟨_, .sum fun j _ => all j, each 0, each 1, each 2, each 3, each 4, each 5⟩
  obtain ⟨Q, q, big, A, size⟩ := grows
  obtain ⟨m, rank⟩ := Nat.exists_eq_add_one_of_ne_zero (fieldRank_pos n).ne'
  rw [show frank n - 1 = m by omega] at first second
  obtain ⟨B, upper⟩ := hodge.exists_upper (m := m) (by omega) q big hM convex_pole
  have lim : Tendsto (fun t => B * (A * exp (t / 2)) ^ (4 * m + 1) / exp t ^ n) atTop (𝓝 0) := by
    have dim : (n : ℝ) = (m + 1) * 2 := by
      have := Fintype.card_congr (restrictionIndexEquiv n)
      simp only [Fintype.card_prod, Fintype.card_fin, rank, two] at this
      exact_mod_cast this.symm
    convert (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (show (0 : ℝ) < 3 / 2 by simp))).const_mul (B * A ^ (4 * m + 1)) using 2
    · simp only [mul_pow, ← mul_assoc, mul_div_assoc, ← Real.exp_nat_mul, ← Real.exp_sub, dim, Function.comp_apply, id]; push_cast; ring_nf
    · simp
  obtain ⟨t, pt, apart, small⟩ := ((eventually_ge_atTop 0).and ((apart.and (((tendsto_pow_atTop (HasField.pos n).ne').comp
    Real.tendsto_exp_atTop).eventually_gt_atTop (C' * C))).and (lim.eventually_lt_const (pow_pos (mul_pos pc' pc) 2)))).exists
  have pr : 0 < exp t ^ n := by positivity
  have same (p) : pole (F t p) = pole p := by simp [pole, f.chain]
  have scaled (p) : pole' p = exp t ^ n * pole' (F t p) := by
    have := view_mirror_z (c := stretch n t • (pair p).chain) (h := stretch n t * 1)
    rwa [view_smul, Patch.view_one_mirror_z, mul_one, absDet_stretch, ← f.chain] at this
  have s := f.scales t
  have nef := (Made.pow hM m).mul (.pow (s.convex hM) m)
  have lower : c' ≤ dot (cl M ^ m * cl (M ∘ F t) ^ m) M (E ∘ F t) := by
    have e := s.deg_eq ((((Pulls.pow hM.isDivisor m).mul (.pow ((f.scales (-t)).convex hM).isDivisor m)).cons z'.isDivisor).cons (u := E) ⟨_, dom'⟩)
    rw [Function.comp_assoc, f.inv, Function.comp_id, mul_comm _ (cl M ^ m), ← dot_apply, ← dot_apply, congrArg ((exp t ^ n) ^ ·) rank] at e
    have l : 0 ≤ dot _ _ _ := (nef.cons m₅).nonneg (s.divisor ⟨_, dom'⟩) fun _ => E₀ _
    rw [show (pole' : P → ℝ) = exp t ^ n • pole' ∘ F t from funext scaled, map_sub, map_smul, e, sub_nonneg, smul_eq_mul, dot_comm _ M] at l
    grw [← l, ← (second M m₂ t pt).2]
    exact le_of_eq (by field_simp; ring)
  have square : dot (cl M ^ m * cl (M ∘ F t) ^ m) pole pole = 0 :=
    @deg_eq_zero _ P (Near.Cross.fibreMeets P) _ convex_pole.isDivisor (fun _ => z_nonneg _) Near.Cross.horizontal_pole _
  refine small.not_ge (le_trans ?_ ((hodge.apart nef convex_pole square ?_ (dom.mono m₃) (s.dominates (dom'.mono m₄)) fun p => ?_).trans
    (upper pr (congrArg ((exp t ^ n) ^ ·) rank ▸ s) (f.scales (-t)) (f.inv t) (by simpa using f.inv (-t)) (funext same) (size t pt).1 (size t pt).2 _ rfl)))
  · exact pow_le_pow_left₀ (by positivity) (mul_le_mul lower ((first M m₁ t pt).1.trans_eq (dot_comm ..)) pc.le (pc'.le.trans lower)) 2
  · exact pc.trans_le ((first M m₁ t pt).1.trans (le_of_abs_le (abs_dot_le nef (convex_pole.dominates.mono m₆) (dom.mono m₃))))
  by_contra! both
  obtain ⟨u, v⟩ := And.intro ((D₀ p).lt_of_ne' both.1) ((E₀ (F t p)).lt_of_ne' both.2)
  obtain z | z := (pair p).chain.z_nonneg.eq_or_lt'
  · obtain ⟨⟨g, x, a⟩, h, y, b⟩ := And.intro (tube p z u) (tube' _ ((same p).trans z) v)
    exact apart.1 _ g x h y a (f.shows b)
  have x := mul_le_mul_of_nonneg_left (cut p z u).2 pC'.le
  have y := mul_le_mul_of_nonneg_left (cut' _ (z.trans_eq (same p).symm) v).1 pr.le
  rw [scaled] at x
  rw [same] at y
  linarith [show C' * C * pole p < exp t ^ n * pole p from mul_lt_mul_of_pos_right apart.2 z]

theorem exists_hasPhase : ∃ δ₀ : Circle, HasPhase P K K' δ₀ := by
  obtain ⟨δ₀, all⟩ : ∃ δ₀ : Circle, ∀ a, Seen P K K' a → ratio K K' a = δ₀ := by
    obtain ⟨a, h⟩ | no := em (∃ a, Seen P K K' a)
    · exact ⟨⟨_, mem_sphere_zero_iff_norm.2 (h.norm_ratio hi two rot rot')⟩, fun b k => k.ratio_eq hi two rot rot' hodge f grows h⟩
    · exact ⟨1, fun a h => (no ⟨a, h⟩).elim⟩
  have count (n) : SecondCountableTopology (GL (Fin n) ℝ) :=
    have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) := inferInstanceAs (SecondCountableTopology (_ → _ → ℝ))
    have := (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) ℝ)).symm.secondCountableTopology
    Units.isEmbedding_embedProduct.secondCountableTopology
  have := count n; have := count (base n)
  refine ⟨δ₀, (eventually_of_nhds (s := {a | ¬Seen P K K' a}) (Q := fun p a => ¬Shows K K' (pair p) a) fun a no => ?_).mono fun p h g g' c c' s s' _ _ =>
    (div_eq_iff (pow_ne_zero _ (complexDet_ne_zero c'))).1 (all (g, g') (not_not.1 fun no => h _ no ⟨c, c', s, s'⟩))⟩
  simpa only [Seen, mem_ofPred, not_forall, not_frequently, not_exists, not_and, exists_prop] using no

end FormsAsCovers.Infinity.Phase
