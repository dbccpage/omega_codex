import Gln.GaussianModel.AllRanks.ModeratePlaces.OperatorSizes
import Gln.GaussianModel.AllRanks.ModeratePlaces.StableMultiplicities
import Gln.GaussianModel.AllRanks.ModeratePlaces.Existence
import Gln.GaussianModel.AllRanks.ModeratePlaces.Ultrapowers

noncomputable section

namespace Grand.Place

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Volume Toric
open GaussianFoundations.Laurent (Op Products UltraPower)
open _root_.Grand.Count (Scaling Stable)
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {I E C : Type} [AddCommGroup E] [Module ℚ E] {φ : Scaling k}
  {H : Count.Sizes k} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {u : E → I → InvertibleMatrixClass Ω} {d : ℕ} {Q : Val E → ℝ} {ε : ℝ} (U : IsUnits φ H 𝒰 u)
  (𝓢 : Stable φ H 𝒰 d)

local notation "K" => Op k.lin

theorem exists_move_base (e : 0 < ε) : ∃ θ > 0, ∀ {N V W} R {v w}, (counter 𝓢).HasMult W v → (counter 𝓢).HasMult V w → 0 < w → 1 ≤ V → Apt N (V ⊔ W) →
    (v + w) * (counter 𝓢).tail (N * V ⊔ W) (v + w) < v + θ * w → ∃ (Y : I → Sys Ω) (Z : I → Finset (Op Ω)), (∀ n, Rep k (Y n) (Z n)) ∧ 1 ≤ Z ∧
      H.Negligible 𝒰 Y ∧ Apt R Z ∧ ∀ᶠ n in 𝒰, ∃ σ ∈ sp K (V n * Z n), IsUnit σ ∧ ∀ g ∈ N n, ∃ b ∈ sp K (W n * Z n), ‖g * σ - b‖ ≤ ε := by
  refine (Volume.exists_move («K» := K) (F := Op Ω) (𝒰 := 𝒰) e).imp fun θ => .imp_right fun move N V W R v w p q z o a l => ?_
  obtain ⟨Y, κ, Z, r, i, neg, b⟩ := Volume.exists_base 𝓢 ![V, W, N * V ⊔ W, N, R]
  refine ⟨Y, Z, r, i, neg, (b 4).apart, (move _ N V W Z κ v w p q z (o.trans (le_mul_of_one i V)) (separatedFamilies_sup_right.2 ⟨a, (b 3).apart⟩) (b 0) (b 1) (b 2) l).mono ?_⟩
  refine fun n ⟨σ, m, u, _, y, l, sub⟩ => ⟨σ, m, u, fun g m => ?_⟩
  obtain ⟨b, i, _, ⟨t, rfl⟩, eq⟩ := Submodule.mem_sup.1 (sub (Submodule.subset_span (Finset.mul_mem_mul m (Finset.mem_singleton_self σ))))
  exact ⟨b, i, by grw [← eq, add_sub_cancel_left, Laurent.rank_mul_le_left, l]⟩

theorem exists_fraction (q : IsPolytope Q) (z : 0 ≤ Q) (pos : 0 < vol (U.numbers 𝓢) Q) (e : 0 < ε) : ∃ δ > 0, ∀ (a : ℤ) (g : I → Op Ω),
    (∀ᶠ n in 𝒰, ∑ h ∈ H, tiltHt (2 ^ a) (h.emb (g n).graph) ≤ 2 ^ a * δ) → ∃ (X : I → Sys Ω) (V : I → Finset (Op Ω)), H.Bounded 𝒰 X ∧ (∀ n, Rep k (X n) (V n)) ∧
      1 ≤ V ∧ (U.monos 𝓢).Below V ((2 : ℚ) ^ a • points Q) ∧ ∀ᶠ n in 𝒰, ∃ σ ∈ sp K (V n), IsUnit σ ∧ ∃ b ∈ sp K (V n), ‖g n * σ - b‖ ≤ ε := by
  obtain ⟨θ, t, move⟩ := exists_move_base 𝓢 e
  obtain ⟨X, f, bd⟩ := U.exists_fills 𝓢 q z
  have eq Λ l := f.hull_eq (Λ := Λ) q l
  generalize vol (U.numbers 𝓢) Q = v at pos eq
  refine (𝓢.small f.systems (Λ := v + v) (by positivity) (half_pos (mul_pos t pos))).imp fun δ => .imp_right fun small a g w => ?_
  choose Y r using fun n => Lower.exists_spans (Exact.rich k) ![1, mapOf (g n)]
  have a0 := zpow_pos (two_pos (α := ℝ)) a
  replace w : H.Within 𝒰 Y (2 ^ a) (2 ^ a * δ) := w.mono fun n l =>
    ⟨((r n).cost_over_top_and_sys_eq_rels (Exact.rich k) (b := 0) isUnit_one).1, (tilt_le_of_spans (r n) (o := 0) isUnit_one a0.le).trans <| by
      simpa [tiltHt_neutral a0.le (Height.neutral _ (Class.HasMap.one (P := k.toClass)))] using l⟩
  replace r (n) : Rep k (Y n) ((1 ⊔ single g) n) := by
    convert Rep.of_spans (r n); ext; simp [show ofMap (mapOf (g n)) = g n from rfl, eq_comm, or_comm]
  obtain ⟨W, s, one, fill, c⟩ : ∃ W, (∀ n, Rep k (φ.dyadic X a n) (W n)) ∧ 1 ≤ W ∧ (U.monos 𝓢).Fills W ((2 : ℚ) ^ a • points Q) ∧ Apt (1 ⊔ single g) W :=
    have ⟨W, r, o, f⟩ := f (2 ^ a) (by positivity)
    have ⟨j, c⟩ := exists_separatedFamilies_smul W (1 ⊔ single g)
    ⟨j • W, fun n => by simpa [Scaling.dyadic] using (r n).copy _, one_le_copy o j, f.copy j, c.symm⟩
  have mult : (counter 𝓢).HasMult W ((2 ^ a) ^ d * v) := fun Λ l => (tail_eq 𝓢 s one l).trans (𝓢.hull_dyadic_min f.systems eq a l.le)
  obtain ⟨Y', Z, r', i, neg, off, h⟩ := move W mult mult (by positivity) one (separatedFamilies_sup_right.2 ⟨c, c⟩) <| by
    have sub : W ≤ (1 ⊔ single g) * W := c.commute ▸ le_mul_of_one le_sup_left W
    replace small := small (φ.dyadic Y (-a)) (by simpa +unfoldPartialApp [Scaling.dyadic, zpow_ne_zero] using w.flow 𝓢.scales (zpow_pos two_pos (-a)) (by positivity))
    rw [sup_eq_left.2 sub, tail_eq 𝓢 (X := φ.dyadic (φ.dyadic Y (-a) * X) a) (fun n => by simpa [φ.dyadic_mul, φ.dyadic_dyadic] using (r n).mul (s n) (c.1 n))
      (one.trans sub) (by positivity), ← mul_add, 𝓢.hull_dyadic ((w.systems.dyadic ..).mul f.systems) a (by positivity), mul_left_comm, ← mul_add]
    gcongr; linarith [eq (v + v) (by positivity), min_le_left v (v + v), mul_pos t pos]
  exact ⟨φ.dyadic X a * Y', W * Z, (bd.flow 𝓢.scales a0).mul neg.bounded, fun n => (s n).mul (r' n) (off.1 n), one.trans (le_mul_of_one i W),
    fill.below.of_sub (.of_small ((Volume.tendsto_small 𝓢 (l := pure ()) (fun _ => r') (fun _ => i) neg).frequently
      (.of_forall fun _ => ⟨1, by simpa, by rw [one_smul]⟩))), h.mono fun n ⟨σ, m, u, h⟩ => ⟨σ, m, u, h _ (by simp)⟩⟩

variable [Countable I]

def listed (H : Count.Sizes k) (j : Fin H.card) : Height k ⊤ := H.equivFin.symm j

omit [Complete Ω] [Products Ω] [Exact k] in
theorem listed_mem (j) : listed H j ∈ H := Subtype.prop _

omit [Unbounded (𝒰 : Filter I)] in
theorem bounded_of_mem {X : I → Sys Ω} {V : I → Finset (Op Ω)} {x : I → Op Ω} (b : H.Bounded 𝒰 X) (r : ∀ n, Rep k (X n) (V n)) (o : 1 ≤ V)
    (m : ∀ n, x n ∈ sp K (V n)) : bounded (listed H) 𝒰 (ulim 𝒰 fun n => (x n).graph) := fun δ p => by
  obtain ⟨s, w⟩ := b
  have t : 0 < max s 1 / δ := by positivity
  refine ⟨max s 1, .of_eventually (fun _ => trivial) fun h => Eventually.mono (w _ t) fun n l => (hasSize_tiltHt (s := max s 1) t ?_).mono le_rfl (le_of_eq (by field_simp))⟩
  have o := Finset.one_subset.1 (o n)
  grw [← tiltedCostHeight_eq t.le, (operatorSizeLe_of_rep (r n) o _).graph o (mem_combs (m n)), Lower.sys_tiltedCostHeight _ t.le, ← le_max_left, ← l.2]
  exact Finset.single_le_sum (f := (Height.tilt · (X n) _)) (fun h _ => h.tilt_nonneg _ t.le) (listed_mem h)

theorem hasPlaces_units {e : ℕ} (dim : d = e + 1) (q : IsPolytope Q) (z : 0 ≤ Q) (pos : 0 < vol (U.numbers 𝓢) Q) {val : C → Val E}
    (values : ∀ (S : ModeratePlaces (listed H) 𝒰) (s : Set E), s.Countable → ∀ᵐ x ∂S.μ, ∃ c, ∀ ψ ∈ s, val c ψ = -S.order (u ψ) x) :
    ∃ M > 0, ∀ N : E → ℝ, (∀ ψ, 0 ≤ N ψ) → (∀ ψ j, (listed H j).matrixSizes.Within 𝒰 (u ψ) (N ψ / M)) → HasPlaces (U.numbers 𝓢) e Q N val := by
  subst dim
  have r := Exact.rich k
  have sw : k.Swaps ⊤ := fun g R c f _ _ X _ ε p =>
    let ⟨_, m, u, l, e⟩ := Exact.exchanges (k := k) {⟨X⟩} (by simp) (by simp) g R c f
    ⟨_, m, Op.lies_iff.1 l, Op.isPacking_graph.2 u, (dist_eq_zero.2 (e _ rfl)).trans_lt p⟩
  obtain ⟨O⟩ := nonempty_operators (B := bounded (listed H) 𝒰) r sw (le_bounded le_top) bounded_le
  obtain ⟨j, same⟩ := exists_inPower («K» := K) O r fun _ => (const_iff k).1
  have pos' := (div_pos_iff_of_pos_right (by positivity)).1 pos
  obtain ⟨A, sec⟩ := exists_ambient (𝓜 := U.monos 𝓢) j (w := (e + 1).factorial) (by positivity) q pos' fun P p =>
    ((U.filled 𝓢).fill p).imp fun _ f => ⟨f.1, U.hasMult 𝓢 p f.1⟩
  refine hasPlaces O le_top r.packings sw (A := A) (fun ε p => ?_) q z pos' (fun ψ => ⟨fun _ => InvertibleMatrixClass.over_top, ?_, fun h => ?_⟩) (fun ψ χ h => U.add (listed_mem h) ψ χ)
    (fun ψ b e => sec (isPolytope_lin ψ) (same.2 (by rw [e, graph_ultralimitAuto]; simp only [graph_ofMap]))
      (.of_mono (φ := ψ) ⟨_, U.agrees_rep ψ, rfl⟩ (by simp))) values
  rotate_left
  · choose s w using fun h => U.bounded (listed_mem h) ψ
    exact (Finite.exists_le s).imp fun _ l h => (w h).mono (l h)
  · simpa using U.agrees_rep ψ _ (listed_mem h)
  obtain ⟨δ, d0, frac⟩ := exists_fraction U 𝓢 q z pos p
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt d0 (4 * H.card)
  refine ⟨η, η0, 2 / η, by positivity, fun x s s0 w => ?_⟩
  obtain ⟨g, e⟩ := UltraPower.mk_surjective 𝒰 (j.hom x)
  obtain ⟨a, lo, hi⟩ := exists_mem_Ico_zpow (x := 2 / η * s) (by positivity) one_lt_two
  have a0 := zpow_pos (two_pos (α := ℝ)) a
  replace hi : s ≤ 2 ^ a * η := by rw [zpow_add_one₀ two_ne_zero, div_mul_eq_mul_div, div_lt_iff₀ η0] at hi; linarith
  rw [← same.1 e] at w
  obtain ⟨X, V, bd, rep, o, below, h⟩ := frac a g <| by
    filter_upwards [eventually_all.2 fun h => w.eventually (fun _ => trivial) h (lt_min s0 η0)] with n w
    refine (Finset.sum_le_card_nsmul _ _ (s + min s η + 2 ^ a * (η + min s η)) fun h m =>
      (show listed H (H.equivFin ⟨h, m⟩) = h by simp [listed]) ▸ (w _).tiltHt_le a0.le).trans ?_
    nth_grw 1 [nsmul_eq_mul, min_le_left]
    grw [min_le_right, hi, ← small]; linarith
  have ex (n) : ∃ σ b, σ ∈ sp K (V n) ∧ b ∈ sp K (V n) ∧ IsUnit σ ∧ ((∃ σ ∈ sp K (V n), IsUnit σ ∧ ∃ b ∈ sp K (V n), ‖g n * σ - b‖ ≤ ε) → ‖g n * σ - b‖ ≤ ε) := by
    by_cases h : ∃ σ ∈ sp K (V n), IsUnit σ ∧ ∃ b ∈ sp K (V n), ‖g n * σ - b‖ ≤ ε
    · exact let ⟨σ, m, u, b, i, l⟩ := h; ⟨σ, b, m, i, u, fun _ => l⟩
    · exact ⟨1, 0, Submodule.subset_span (Finset.one_subset.1 (o n)), zero_mem _, isUnit_one, (absurd · h)⟩
  choose σ b mσ mb unit near using ex
  have lift {y : I → Op Ω} (m : ∀ n, y n ∈ sp K (V n)) : ∃ y', UltraPower.mk 𝒰 y = j.hom y' ∧ A.Sec (((2 ^ a : ℚ) : ℝ) • Q) y' :=
    (O.exists_map (f := ultralimitMap 𝒰 fun n => mapOf (y n)) (by rw [← ultralimit_graph]; simpa only [graph_mapOf] using bounded_of_mem bd rep o m)).imp fun y' e =>
      have e : UltraPower.mk 𝒰 y = j.hom y' := same.2 (by rw [e, ← ultralimit_graph]; simp only [graph_mapOf])
      ⟨e, sec (q.ratCast_smul (by positivity)) e (by rw [points_smul (by positivity)]; exact below.of_mem m)⟩
  obtain ⟨σ', eσ, sσ⟩ := lift mσ
  obtain ⟨b', eb, sb⟩ := lift mb
  refine ⟨2 ^ a, b', σ', by positivity, by simpa, sb, sσ, (QuaternionForms.SubAux.isUnit_map j.hom).1 (eσ ▸ (Pi.isUnit_iff.2 unit).map _), ?_⟩
  rw [← j.hom.rank_map, map_sub, map_mul, ← e, ← eσ, ← eb, ← map_mul, ← map_sub]
  exact le_of_tendsto (UltraPower.tendsto_rank ..) (h.mono near)

end Grand.Place
