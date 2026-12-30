import Gln.GaussianModel.AllRanks.ShtukaLowerBound.UnitPowerSpans
import Gln.GaussianModel.MaassForms.Variety.Degree.Family

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
variable {ι : Type} [Finite ι] {t D c ε η : ℝ}

section World
variable {L : Lin} [World L] {A B G N : L.Sub ι}

def lowHt (t D : ℝ) (A : L.Sub ι) : ℝ := ⨅ B : {B : L.Sub ι // Bdl B}, ht B.1 + t * exc A B.1 + D * exc B.1 A

theorem le_lowHt (h : ∀ B, Bdl B → c ≤ ht B + t * exc A B + D * exc B A) : c ≤ lowHt t D A :=
  have : Nonempty {B : L.Sub ι // Bdl B} := ⟨⊤, Bdl.top⟩; le_ciInf fun B => h B B.2

variable (t0 : 0 ≤ t) (D0 : 0 ≤ D)
include t0 D0

theorem lowHt_le (b : Bdl B) : lowHt t D A ≤ ht B + t * exc A B + D * exc B A :=
  ciInf_le (f := fun B : {B : L.Sub ι // Bdl B} => ht B.1 + t * exc A B.1 + D * exc B.1 A)
    ⟨0, Set.forall_mem_range.2 fun B => add_nonneg (add_nonneg (ht_nonneg B.2) (mul_nonneg t0 (by simp))) (mul_nonneg D0 (by simp))⟩ ⟨B, b⟩

theorem tiltHt_le_lowHt (g : Bdl G) (s : SlopesGe 0 ⊥ G (-t)) : tiltHt D A ≤ lowHt t D A + (t + D) * dist G A := by
  refine sub_le_iff_le_add.1 (le_lowHt fun B b => ?_)
  have u := slopesGe_zero.1 s _ (Bdl.inf g b) bot_le inf_le_left
  have v := mul_le_mul_of_nonneg_left (excess_triangle₄ G A B) t0
  rw [excess_eq_rank_sub_rank_inf₂ G B] at v
  grw [tiltHt_le D0 (Bdl.sup g b), dist_eq_excess_add_excess, excess_sup_le₂, excess_mono₃ (le_refl A) (le_sup_left : G ≤ G ⊔ B), dist_eq_excess_add_excess]
  linarith [ht_sup_add_inf g b, mul_nonneg t0 (exc_nonneg A G)]

omit t0 in
theorem isEven_of_low (t0 : 0 < t) (e : 0 < η) : ∃ ε > 0, ∀ N A : L.Sub ι, Neutral N → HasSize (N ⊓ A) ((D + ε) * exc N A) (ε * exc N A) →
    (D - ε) * exc N A ≤ lowHt t D (N ⊓ A) → IsEven N A D (2 * t) η := by
  obtain ⟨ε, p, small⟩ := Degree.exists_small (fun ε => (ε + (2 + t + D) * ε / t) * (1 + 2 * t + 3 * D) + 3 * ε) (b := min η t) (by simp [e, t0])
  refine ⟨ε, p, fun N A n size low => ?_⟩
  obtain ⟨B, b, hB, near, le⟩ : ∃ B, Bdl B ∧ ht B ≤ (D + ε) * exc N A ∧ dist B (N ⊓ A) ≤ ε * exc N A ∧ B ≤ N := by
    obtain ⟨B, b, x, y⟩ := size
    exact ⟨N ⊓ B, Bdl.inf n.1 b, by linarith [ht_inf_le n.1 b, n.2], le_trans (by simpa using dist_inf_inf N B N (N ⊓ A)) y, inf_le_left⟩
  have s : IsSubbundlePair ⊥ B := ⟨Bdl.bot, b, bot_le⟩
  have g := bundle_step s (-(2 * t))
  have l := step_le s (-(2 * t))
  have u := slopesLe_zero.1 (slopesLe_step s (-(2 * t))) B b l le_rfl
  have ge := slopesGe_step s (-(2 * t))
  generalize step ⊥ B (-(2 * t)) = G at g l u ge
  have J := exc_nonneg N A
  have near' : dist G (N ⊓ A) ≤ (ε + (2 + t + D) * ε / t) * exc N A := by
    have v := low.trans (lowHt_le t0.le D0 g)
    grw [excess_triangle₄ (N ⊓ A) B G, excess_mono₃ l (le_refl (N ⊓ A)), excess_le_dist₂ B (N ⊓ A), excess_le_dist₂ (N ⊓ A), dist_comm (N ⊓ A), near, excess_of_ge₂ l] at v
    grw [dist_triangle G B, near, dist_of_le l]
    field_simp; linarith
  have z : 0 ≤ ε + (2 + t + D) * ε / t := by positivity
  generalize ε + (2 + t + D) * ε / t = δ at small near' z
  rw [lt_min_iff] at small
  have x : h1 G N (-D) ≤ (ε + (t + D) * δ) * exc N A := h1_le ⟨g, n.1, l.trans le⟩ fun X m i j => by
    have v := low.trans (lowHt_le t0.le D0 m)
    grw [excess_swap₂ (N ⊓ A) X, excess_mono₃ (le_refl (N ⊓ A)) i, excess_le_dist₂ (N ⊓ A), dist_comm, near'] at v
    rw [n.2]; linear_combination v - D * excess_eq_rank_sub_rank_inf₂ N A
  refine ⟨G, g, l.trans le, near'.trans (mul_le_mul_of_nonneg_right (by nlinarith [small.1]) J), ge, ?_⟩
  have y := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_rk_sub_le G (N ⊓ A)).trans near')) D0
  linarith [h0_sub_h1 G N (-D), n.2, mul_le_mul_of_nonneg_right small.2.le J, mul_nonneg t0.le J, mul_nonneg z J, mul_nonneg t0.le (sub_nonneg.2 (rk_mono l)),
    congrArg (D * ·) (excess_eq_rank_sub_rank_inf₂ N A)]

end World

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type*} {l : Filter I} {H : Height k ⊤}

@[simps] def lowerCostHeightFunctional (H : Height k ⊤) (t0 : 0 ≤ t) (D0 : 0 ≤ D) : Cost k where
  toFun A := lowHt t D (H.emb A)
  const {_ _ A} a := le_antisymm (by simpa [(H.neutral a).2] using lowHt_le (A := H.emb A) t0 D0 (H.neutral a).1)
    (le_lowHt fun B b => add_nonneg (add_nonneg (ht_nonneg b) (mul_nonneg t0 (by simp))) (mul_nonneg D0 (by simp)))
  map_le f A := le_lowHt fun B b => by grw [H.emb.map_map f trivial, lowHt_le t0 D0 (Bdl.map (f := f) b), ht_map_le f b, excess_map_le₃, excess_map_le₃]
  comap_le f A := le_lowHt fun B b => by grw [H.emb.map_comap f trivial, lowHt_le t0 D0 (Bdl.comap (f := f) b), ht_comap_le f b, excess_comap_le₄, excess_comap_le₄]
  inf_le A A' := by
    refine sub_le_iff_le_add.1 (le_lowHt fun B b => sub_le_comm.1 (le_lowHt fun B' b' => ?_))
    grw [H.emb.map_inf trivial trivial, lowHt_le t0 D0 (Bdl.inf b b'), ht_inf_le b b', excess_inf_inf, excess_inf_inf]; linarith
  perm_eq {ι} _ g A := by
    have le (g) (A : H.L.Sub ι) : lowHt t D (perm g A) ≤ lowHt t D A := le_lowHt fun B b =>
      (lowHt_le t0 D0 (Invariant.bdl_perm g b)).trans_eq (by simp [Invariant.ht_perm g b])
    rw [H.emb.map_perm g trivial]; exact (le ..).antisymm (by simpa using le g⁻¹ (perm g (H.emb A)))
  inf_pow_le {ι _ A Q} q i := by
    rw [H.emb.map_inf trivial trivial, H.emb.map_pow trivial, ← H.emb.rk_eq (X := Q) trivial]
    have n := H.neutral q
    have i := H.indep trivial trivial i
    generalize H.emb A = A, H.emb Q = Q at n i
    have : Nonempty {B : H.L.Sub ι // Bdl B} := ⟨⊤, Bdl.top⟩
    conv_rhs => rw [lowHt, Real.mul_iInf_of_nonneg (rk_nonneg Q)]
    refine le_ciInf fun ⟨B, b⟩ => ?_
    obtain ⟨S, T, s, c, d, a, o⟩ := i.exists_countable
    obtain ⟨U, u, d', m⟩ := exists_on_union S B
    obtain ⟨g, f, w⟩ := exists_copy s u c d'
    have j : Indep (perm g B) Q := On.indep (On.copy m f) o (d.union_left w.symm)
    have b' := Invariant.bdl_perm g b
    grw [lowHt_le t0 D0 (Bdl.inf b' (Bdl.pow n.1)), excess_inf_pow₃ i j, excess_inf_pow₃ j i, ht_inf_pow b' n.1 j, n.2, Invariant.ht_perm g b]
    conv_lhs => rw [← On.fixed a f]
    exact le_of_eq (by simp; ring)

variable (H l) in
def HasSlope (x : I → InvertibleMatrixClass Ω) (D : ℝ) : Prop := ∀ Λ ≥ 0, Tendsto (fun n => tiltedCostHeight H Λ rfl (x n).graph) l (𝓝 (min Λ D))

theorem tiltedCostHeight_le_mul (Λ : ℝ) (A : Ω.Sub ι) : tiltedCostHeight H Λ rfl A ≤ (|Λ| + 1) * tiltedCostHeight H 1 rfl A := by
  obtain ⟨B, b, -, e⟩ := exists_tiltHt' zero_le_one (H.emb A)
  simp only [tiltedCostHeight_toFun, abs_one, ← e]
  exact (tiltHt_le (abs_nonneg Λ) b _).trans (by linarith [mul_nonneg (abs_nonneg Λ) (ht_nonneg b), dist_nonneg (x := B) (y := H.emb A)])

theorem Agree.price {x y : I → InvertibleMatrixClass Ω} (a : Agree (fun _ => tiltedCostHeight H 1 rfl) l x y) (Λ : ℝ) : Agree (fun _ => tiltedCostHeight H Λ rfl) l x y :=
  squeeze_zero (fun _ => Cost.nonneg ..) (fun _ => tiltedCostHeight_le_mul ..) (by simpa using Tendsto.const_mul (|Λ| + 1) a)

theorem HasSlope.of_agree {x y : I → InvertibleMatrixClass Ω} (h : HasSlope l H y D) (a : Agree (fun _ => tiltedCostHeight H 1 rfl) l x y) : HasSlope l H x D :=
  fun Λ p => (a.price Λ).tendsto (h Λ p)

omit [Tensor Ω] in
theorem rels_eq_sup {p : ℕ} (g : Fin (p + 1) → Auto Ω) : ∃ f : Fin p → Mat (Unit ⊕ Unit) (Fin (p + 1)),
    (rels fun b => (g b).1) = univ.sup fun j : Fin p => ((g j.castSucc)⁻¹ * g j.succ).1.graph.map (f j) := by
  let f (j : Fin p) : Mat (Unit ⊕ Unit) (Fin (p + 1)) := .of (fun x a => if a = j.succ then x (.inl ()) else 0) - .of fun x a => if a = j.castSucc then x (.inr ()) else 0
  let G := univ.sup fun j : Fin p => ((g j.castSucc)⁻¹ * g j.succ).1.graph.map (f j)
  have sum (j) (v : Ω.M) : (∑ b, (g b).1 fun _ => if b = j then v else 0) = (g j).1 fun _ => v := by
    rw [Fintype.sum_eq_single j] <;> simp +contextual
  have le : G ≤ rels fun b => (g b).1 := Finset.sup_le fun j _ => map_le_iff.2 fun x m => by
    have e := congrArg (g j.castSucc).1 (Lin.Map.mem_graph.1 m)
    rw [← Lin.Map.mul_apply, ← Units.val_mul, mul_inv_cancel_left] at e
    simpa [f, ← Pi.sub_def, sum, sub_eq_zero] using e
  refine ⟨f, le_antisymm (fun x m => ?_) le⟩
  suffices ∀ j : Fin (p + 1), ∀ x ∈ rels fun b => (g b).1, (∀ b > j, x b = 0) → x ∈ G from this (.last p) x m fun b h => (h.not_ge b.le_last).elim
  intro j
  induction j using Fin.induction with
  | zero =>
    intro x m z
    rw [mem_rels, Fintype.sum_eq_single 0 fun b n => by simp [z b (Fin.pos_of_ne_zero n)], map_eq_zero_iff _ (Auto.bijective _).1] at m
    convert zero_mem G
    exact funext (Fin.cases (congrFun m ()) fun b => z _ b.succ_pos)
  | succ j ih =>
    intro x m z
    have y : (f j).app (Sum.elim (fun _ => x j.succ) _) ∈ G := (Finset.le_sup (mem_univ j) : _ ≤ G) (mem_map.2 ⟨_, Lin.Map.rel_graph.2 rfl, rfl⟩)
    refine sub_add_cancel x _ ▸ add_mem (ih _ (sub_mem m (le y)) fun b h => ?_) y
    obtain rfl | lt := (Fin.castSucc_lt_iff_succ_le.1 h).eq_or_lt
    · simp [f, h.ne']
    · simp [f, h.ne', lt.ne', z b lt]

variable [Complete Ω]

theorem even_of_spans {X : I → Sys Ω} {p : ℕ} (r : k.Rich) {g : I → Fin (p + 1) → Auto Ω} (s : ∀ n, Spans k (X n) fun b => (g n b).1)
    (step : ∀ j : Fin p, HasSlope l H (fun n => matrixClass ((g n j.castSucc)⁻¹ * g n j.succ)) D)
    (all : HasSlope l H (fun n => matrixClass ((g n 0)⁻¹ * g n (.last p))) (p * D)) (D0 : 0 < D) (e : 0 < η) : ∀ᶠ n in l, H.Even (X n) (p * D) (4 * D) η := by
  have pD : 0 ≤ p * D := by positivity
  have t0 : 0 < 2 * D := by positivity
  obtain ⟨ε, ε0, main⟩ := isEven_of_low (L := H.L) (ι := Unit) pD t0 e
  have Λ0 : 0 < (p * D + ε) / ε := by positivity
  simp only [HasSlope, Cost.apply_graph_matrixClass] at step all
  have a := (tendsto_finsetSum univ fun j _ => step j _ Λ0.le).eventually_le_const (u := p * D + ε)
    (by grw [min_le_right]; simpa)
  have b := ((all _ pD).sub ((tendsto_finsetSum univ fun j _ => ((step j _ t0.le).sub (step j _ D0.le)).div_const D).const_mul (2 * D + p * D))).eventually_const_le
    (u := p * D - ε) (by simpa [min_eq_right (show D ≤ 2 * D by linarith)])
  filter_upwards [a, b] with n a b
  obtain ⟨o, cost⟩ := (s n).cost_over_top_and_sys_eq_rels r (b := 0) (Units.isUnit _)
  obtain ⟨f, eq⟩ := rels_eq_sup (g n)
  have size := H.size_of_tilt (s := p * D + ε) o Λ0 <| by
    grw [← sys_tiltedCostHeight H Λ0.le rfl, cost, eq, Cost.finsetSup_le]; exact (sum_le_sum fun j _ => Cost.map_le ..).trans a
  have low : p * D - ε ≤ (lowerCostHeightFunctional H t0.le pD).sys (X n) := by
    choose G m _ min using fun j : Fin p => exists_tiltHt' t0.le (H.emb ((g n j.castSucc)⁻¹ * g n j.succ).1.graph)
    have ge := SlopesGe.finsetSup (s := univ) (fun j _ => (slopesGe_of_tiltHt t0.le (min j)).map (f := f j) .untwisted ⟨Bdl.bot, m j, bot_le⟩)
      fun j _ => ⟨Bdl.map Bdl.bot, Bdl.map (m j), by simp⟩
    simp only [Lin.Sub.map_bot, Finset.sup_bot] at ge
    have u := tiltHt_le_lowHt (A := H.emb (rels fun b => (g n b).1)) t0.le pD (Bdl.finsetSup fun j _ => Bdl.map (m j)) ge
    grw [Cost.ratio_le _ (g n) 0] at b
    simp only [tiltedCostHeight_toFun, abs_of_nonneg pD, abs_of_pos t0, abs_of_pos D0] at b
    grw [cost, b, u, lowerCostHeightFunctional_toFun, sub_le_iff_le_add]
    gcongr
    grw [eq, H.emb.map_finsetSup fun _ _ => trivial, dist_finsetSup]
    refine sum_le_sum fun j _ => ?_
    have v := dist_of_tiltHt t0.le (m j) (min j)
    rw [mul_div_cancel_left₀ _ two_ne_zero] at v
    grw [H.emb.map_map _ trivial, dist_map_le, le_div_iff₀ D0]; linarith
  obtain ⟨N, A, eq⟩ := (X n).exists_rep
  rw [← eq] at size low ⊢
  obtain ⟨⟨c, -, pos⟩, size⟩ := Height.size_sys.1 size
  rw [Cost.sys_sys, le_div_iff₀ pos, lowerCostHeightFunctional_toFun, H.emb.map_inf trivial trivial] at low
  rw [div_div_cancel₀ (by positivity)] at size
  rw [H.even_sys c trivial, show 4 * D = 2 * (2 * D) by ring]
  exact main _ _ (H.neutral c) (by simpa using size) (by simpa using low)

theorem IsSpan.even {x : I → InvertibleMatrixClass Ω} {X : I → Sys Ω} {p : ℕ} (s : IsSpan (fun _ => tiltedCostHeight H 1 rfl) l x X (Fin.val (n := p + 1))) (r : k.Rich)
    (self : Agree (fun _ => tiltedCostHeight H 1 rfl) l x x) (h : ∀ j : ℕ, HasSlope l H (x ^ j) (j * D)) (D0 : 0 < D) (e : 0 < η) :
    ∀ᶠ n in l, H.Even (X n) (p * D) (4 * D) η :=
  let ⟨_, s, a⟩ := s
  even_of_spans r s (fun j => HasSlope.of_agree (by simpa using h 1) ((a _).ratio (by simpa [pow_succ] using a j.succ) self))
    ((h p).of_agree ((a 0).ratio (by simpa using a (.last p)) (self.pow p))) D0 e

end Grand.Lower
