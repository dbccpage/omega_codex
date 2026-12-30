import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.TubeBounds
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.FlatBound

namespace FormsAsCovers.Infinity.True.Wall

open Tests Space Sheaves Filter Topology Near.Arch Near.Copy
open Grand.Limit (Divisors IsConvex DominatedSizeLE)
open FormsAsCovers.Graph (IsDivisor Pair)
open FormsAsCovers.Infinity.Norm (Setup)
open Near (KilledByDominatedDivisor NormOn DeepNorm NearConvex)
open Polar (large)
open MvPolynomial (X rename)

variable {P Q : Type} {Y : Space P} {Z : Space Q}

theorem near_copy {φ : P ↪ Q} (copy : IsCopy Y Z φ) {z : P → ℝ} {z' W u A} {t : ℝ} (pt : 0 < t) (pz : 0 ≤ z) (e : z' ∘ φ = t • z) (h : NearConvex Z z' W A u) :
    NearConvex Y z (W ∘ φ) (φ ⁻¹' A) (u ∘ φ) := by
  obtain ⟨v, c, h⟩ := h
  refine ⟨_, copy v c, fun ε p => ?_⟩
  obtain ⟨l, h⟩ := Eventually.exists (h (ε / t) (by positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (l * t)] with k le p i deep
  replace e : z' (φ p) = t * z p := congrFun e p
  exact (h _ i (deep.trans_le' (by rw [e, ← mul_assoc]; exact mul_le_mul_of_nonneg_right le (pz p)))).trans_eq (by rw [e]; field_simp)

theorem exists_edge {k} {z W G ξ η : Q → ℝ} {a b : Fin k → _} {Θ} (edge : Near.IsEdge Z z W G ξ η a b) (thom : Near.IsThom Z k z ξ η Θ) (band : Near.IsBand Z z W) (C K) :
    ∃ H ∈ Z.Convex, ∀ (S : Data Y) {φ : P ↪ Q} {t : ℝ}, IsCopy Y Z φ → 0 < t → z ∘ φ = t • S.F.z → W ∘ φ = S.W → S.F.C = C → S.K = K → H ∘ φ ∈ S.F.Tame →
      S.Tiny (KilledByDominatedDivisor · 1 (G ∘ φ)) (rename (· ∘ φ) Θ) → ∃ b > 0, ∃ c > 0, c ≤ 1 ∧
        ∀ᶠ x in S.late, NormOn x.T (fun M => x.T.Kills (c • G ∘ φ) M ∧ KilledByDominatedDivisor x.T c (S.deep x.l) M) (rename (· ∘ φ) Θ) (b * x.s) := by
  obtain ⟨B, pB, H, cH, main⟩ := edge.small thom band C K one_pos
  refine ⟨H, cH, ?_⟩
  rintro S φ t copy pt ez eW rfl rfl ⟨R, pR, dom⟩ tiny
  obtain ⟨c, ⟨pos, one⟩, ⟨-, c₁⟩, -, c₂⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) ((eventually_mul t one_pos).and (eventually_mul (R * S.F.R) one_pos))).exists
  have lim : Tendsto (Near.Copy.moved · φ pos) Y.rich Z.rich := le_countableGenerate_iff_of_countableInterFilter.2 <| Set.forall_mem_image.2 fun u c =>
    (eventually_nef (copy u c)).mono fun T => T.Nef.smul_mem pos.le
  refine ⟨B / c ^ (k - 1), by positivity, c, pos, one, ?_⟩
  refine ((S.F.rich ((lim.eventually main).and (hasDegree_thom (pos := pos) thom copy edge.left.div edge.right.div))).and
    ((Near.Arch.eventually_dom dom pR).and (tiny.deep one_pos))).mono ?_
  rintro T ⟨⟨main, degree⟩, dom, top⟩ s long layers
  replace top : DeepNorm T (z ∘ φ) (W ∘ φ) (fun M => (Near.Copy.moved T φ pos).LiesOn z M ∧ KilledByDominatedDivisor (Near.Copy.moved T φ pos) 1 G M) (rename (· ∘ φ) Θ) (1 * s) := by
    simp only [Near.Copy.moved_liesOn, Near.Copy.liesOn_move, ez, eW, deepNorm_smul S.F.nonneg pt, liesOn_smul pt]
    exact Eventually.mono (top s long layers) fun _ x _ _ t M ⟨⟨on, G, p, d, k, l⟩, deep⟩ => x t ⟨⟨on, _, Near.Copy.move_nonneg φ pos p, Near.Copy.moved_dom.1 d, k, by
      simpa only [Near.Copy.moved_liesOn, Near.Copy.liesOn_move] using l⟩, deep⟩
  obtain ⟨l, main⟩ := (main (rules_moved long.rules) (by
      rw [PointedCone.mem_comap, map_sub, move_lift, Near.Copy.move_eq]
      simpa using ((dom.smul (abs_of_pos pos).le).mono ((mul_comm ..).trans_le c₂)).2) s long.pos
    (Near.Copy.moved_dom.2 (by rw [Near.Copy.move_eq, ez, smul_smul, mul_comm]; simpa using long.fibre.smul ((abs_of_pos (mul_pos pt pos)).trans_le c₁)))
    ((degree.deepNorm.2 top).mono (by rw [one_mul]; exact mul_le_of_le_one_left long.pos.le (pow_le_one₀ pos.le one)))).exists
  replace main := (degree.deepNorm (z := z) (W := W) (a := B / c ^ (k - 1) * s)).1 (.of_forall fun _ _ _ t _ on => main.mono (le_of_eq (by field_simp)) t on.1)
  rw [ez, eW, deepNorm_smul S.F.nonneg pt] at main
  filter_upwards [main, tendsto_natCast_atTop_atTop.eventually_ge_atTop (l * t)] with j main le a χ test M ⟨kills, firm⟩
  have ⟨A, pA, dom, k, lies⟩ := firm
  refine main test ⟨⟨by simpa using! kills, Near.Copy.lift φ c A, Function.extend_nonneg (smul_nonneg (inv_pos.2 pos).le pA) le_rfl,
    Near.Copy.moved_dom.2 (by simpa using dom.mono one), by simpa using k, fun N on => ?_⟩, firm.liesOn⟩
  simp only [Near.Copy.moved_liesOn, move_lift] at on
  simp only [Near.Copy.moved_liesOn, Near.Copy.liesOn_move]
  refine (lies N on).mono fun p _ => sub_le_sub (congrFun eW p).ge ?_
  have : l * z (φ p) ≤ j * S.F.z p := by rw [show z (φ p) = t * S.F.z p from congrFun ez p, ← mul_assoc]; exact mul_le_mul_of_nonneg_right le (S.F.nonneg p)
  exact this

variable [Divisors P] {z W E : P → ℝ}

theorem eventually_tame (hY : IsWhole Y) {s : Set (P → ℝ)} (sub : s ⊆ Y.Div) (c : s.Countable) : ∀ᶠ H in large P, ∀ F : Setup Y, F.H = H → s ⊆ F.Tame := by
  have := c.to_subtype
  obtain ⟨w, pos, _, sum, -⟩ := @posSumOfEncodable 1 one_pos s (.ofCountable _)
  choose M pM dom using fun u : s => ((eventually_gt_atTop 0).and (eventually_domLE (hY.div.1 (sub u.2)))).exists
  have size (u : s) : DominatedSizeLE u.1 (M u / w u * w u) := (dom u).mono (div_mul_cancel₀ _ (pos u).ne').ge
  exact (eventually_dominates (fun u => div_pos (pM u) (pos u)) sum.summable size).mono fun _ h F e u i => ⟨_, (div_pos (pM _) (pos _)).le, h F hY e ⟨u, i⟩⟩

theorem eventually_dominatesDeepParts (hY : IsWhole Y) (dz : IsDivisor z) (concavity : IsConvex (-E)) (le : E ≤ W) : ∀ᶠ H in large P, ∀ F : Setup Y, F.z = z → F.H = H → DominatesDeepParts F W E := by
  obtain ⟨M, dz, dE⟩ := ((eventually_domLE dz).and (eventually_domLE (u := E) (by simpa using concavity.isDivisor.neg))).exists
  have := dz.1.nonneg
  have two (l : ℕ) : (2 : ℝ) ≤ l + 2 := by simp
  filter_upwards [(grows_of two (Polar.convex_divisor_aux_of_bounded fun R => 5 * (R * M)) fun l => Polar.domLE_max ((dE.sub (dz.const_mul l)).mono (by rw [l.abs_cast]; linarith))
    (((dz.const_mul 0).congr (v := 0) (by simp)).mono (by simp; positivity))).eventually two Polar.summable_squares] with H h
  rintro F rfl rfl
  exact ⟨(hY _).2 concavity, le, h.exists.imp fun _ h l => ⟨(hY _).2 (h l).1, (hY _).2 (h l).2⟩⟩

structure IsHalf (W D E : P → ℝ) : Prop where
  eq : D = E ⊔ 0
  concave : IsConvex (-E)
  le : E ≤ W
  half (p : P) : 2 * E p ≤ max (W p) 0

def HasWalls (F : Setup Y) (τ W D : P → ℝ) (K : ℝ) (ζ : ℕ → Tests.Poly P) (u E : P → ℝ) : Prop :=
  ∀ {L A G}, 1 ≤ L → (∀ n, 0 < A n) → IsFlat Y F.z E G → IsWall F τ W D K L A ζ u G

open NumberField
open Grand (HasField Fld frank)

variable {n j N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {pr : P → Pair n} {ε δ : ℝ} {t l : Fin (frank n) → Fin n → ℤ} {D : P → ℝ}

set_option maxHeartbeats 800000 in
theorem eventually_isWall (T : Tubes j N d pr W D ε δ t l) (f : Parts n δ) (hY : IsWhole Y) (U : Tests.Flat.IsUnits fun p => (pr p).chain) (concavity : IsConvex (-W))
    {Θ ξ η c} (dξ : IsDivisor ξ) (dη : IsDivisor η) (close : ∀ q : Many n P j, max |T.data.ξ q - ξ q| |T.data.η q - η q| ≤ c * (q.1.size ^ j * (pr q.2).chain.z))
    (thom : Near.IsThom (whole _) (frank n) (fun q : Many n P j => q.1.size ^ j * (pr q.2).chain.z) ξ η Θ) (s C : ℕ) {K : ℝ} (pK : 0 < K)
    (h : IsHalf W D E) :
    ∀ᶠ H in large P, ∀ F : Setup Y, F.z = (fun p => (pr p).chain.z) → F.H = H → F.C = C → letI π := (T.copies f hY s).patches Θ
      ∀ {m q Z τ V Φ ζ a B}, Sound q (wider F) Z τ V W D π K → Pointwise m (wider F) Z τ V W π Φ → Steps (wider F) Z W D π ζ →
        IsNear F τ W D (fun _ : Unit => a • Z.1) π K B ζ → (0 : ℝ) < a → HasWalls F τ W D K ζ (a • Z.1) E := by
  obtain ⟨rfl, cE, le, half⟩ := h
  have pos p := (pr p).chain.z_nonneg
  have up (q : Many n P j) := le_mul_of_one_le_left (pos q.2) (one_le_pow₀ (n := j) q.1.one_le)
  have tube := isTube_congr (isTube_mono (fun _ => Grand.Chain.z_nonneg _) (fun q => (Grand.Chain.smul_z ..).trans_le (up q)) T.data.tube)
    (isWhole.div.2 dξ) (isWhole.div.2 dη) (.of_forall fun _ q _ _ => (max_le_iff.1 (close q)).1) (.of_forall fun _ q _ _ => (max_le_iff.1 (close q)).2) fun _ _ => rfl
  obtain ⟨H₀, cH, edge⟩ := exists_edge (Y := Y) tube.edge thom ⟨Many.convex (convex_z U) le_rfl, fun q => (pos _).trans (up q), Many.convex_snd concavity⟩ C K
  obtain ⟨H₁, d₁, w₁⟩ := tube.weighs
  obtain ⟨H₂, d₂, w₂⟩ := tube.weighs_inf
  let π := T.copies f hY s
  have pz : 0 ≤ fun q : Many n P j => q.1.size ^ j * (pr q.2).chain.z := fun q => (pos _).trans (up q)
  choose X sub count zero using fun i => exists_negligible (Y := Y) (D := E ⊔ 0) (e := (π.patches Θ).e i) (w := (π.patches Θ).w i) (E := (π.patches Θ).G i)
    le_sup_right (fun _ => tube.edge.nonneg _) (fun _ => min_le_left ..) (fun _ => π.abs_le i _)
    (fun p ne => min_le_min_left _ (by
      have a := T.data.band _ (f.support i _ ne); have b := le_min_iff.1 (tube.edge.nonneg (π.φ i p))
      exact sub_le_iff_le_add'.2 ((mul_max_of_nonneg _ _ zero_le_two).trans_le (max_le ((half p).trans (max_le a.2 (add_nonneg b.1 b.2)))
        ((mul_zero _).trans_le (add_nonneg b.1 b.2))))))
    ((π.copy i).div tube.div.1) ((π.copy i).div tube.div.2) ((π.copy i).div tube.edge.div) fun u du pu le => by
      obtain ⟨v, dv, e⟩ := exists_ratio (hY.div.1 ((π.copy i).div (inf_div tube.div.1 tube.div.2))) (hY.div.1 ((π.copy i).div (π.div i))) (hY.div.1 du) pu 1
      convert hY.div.2 dv using 1
      exact funext fun p => (mul_comm ..).trans (e p _ (π.abs_le i _) (le p) (mul_comm ..)).symm
  have copies {v} (d : v ∈ (whole (Many n P j)).Div) := eventually_tame hY (Set.range_subset_iff.2 fun i => (π.copy i).div d) (Set.countable_range _)
  filter_upwards [eventually_tame hY (Set.iUnion_subset sub) (Set.countable_iUnion count), copies (Space.mem_div cH), copies (add_mem d₁ d₂), copies tube.edge.div,
    eventually_dominatesDeepParts hY (convex_z U).isDivisor cE le] with H tame t₀ t₁ tG kinks F ez eH eC m q Z τ V Φ ζ a B sound pt steps near pa L A G one pA flat
  refine isWall sound pt steps near pa pK one pA (kinks _ ez eH) flat fun i => ?_
  let S := data A sound pK one
  obtain ⟨e, pe, -, ee⟩ := π.fibre i
  replace ee := ee.trans (congrArg (e • ·) ez.symm)
  have dG := neg_mem_iff.1 (Space.mem_div flat.concave)
  have tiny : S.Tiny (KilledByDominatedDivisor · 1 ((π.patches Θ).G i)) ((π.patches Θ).Θ i) := fun q a p =>
    (S.infinity (sound.bounded i).mem (sound.edge i).1 sound.band.concave sound.depth.2 (pt.decay i) q a p).mono fun x h _ _ t _ on =>
      h t ⟨⟨on.1.1, on.2.mono fun p _ => sub_le_self _ (mul_nonneg x.l.cast_nonneg (F.nonneg p)), fun _ k _ => (on.1.2.inherits k).liesOn⟩, on.2⟩
  have := local_to_sheaf_const_pos (wider F)
  refine zero i (S := S) rfl sound.tame (Set.iUnion_subset_iff.1 (tame _ eH) i)
    ⟨⟨tG _ eH ⟨i, rfl⟩, fun _ => tube.edge.nonneg _, (sound.bounded i).mem, tiny, edge S (π.copy i) pe ee rfl eC rfl (t₀ _ eH ⟨i, rfl⟩) tiny⟩,
      ⟨_, t₁ _ eH ⟨i, rfl⟩, fun σ lip le => ?_⟩, _, by positivity, (sound.deepNorm pt i).mono fun _ h s long _ => Eventually.mono (h s long) fun l h _ _ t _ on =>
        h t ⟨on.2.mono fun p _ => sub_le_self _ (mul_nonneg l.cast_nonneg (F.nonneg p)), on.2⟩⟩ flat.concave
    (cls_eq_zero.1 (Space.cls_flat (flat.flat.mono fun p q => add_pos_of_pos_of_nonneg q (F.nonneg p)) (Setup.tame_div sound.tame)))
    fun q a p => (S.infinity (sound.tidy.bounded_cycle i).mem dG flat.concave sound.depth.2
      (fun q => (cycle_decay sound pt flat i q).mono fun _ h U _ => h U) q a p).mono fun x h _ _ t _ on => h t ⟨⟨on.1.1, on.1.2, fun _ _ => id⟩, on.2⟩
  let w : Weight _ := .mk _ (((lip.comp ((f.gentle i).smooth.of_le one_le_two).locallyLipschitz).min_const 1).max_const (-1))
  have one (x) : |w x| ≤ 1 := abs_le.2 ⟨le_max_right .., max_le (min_le_right ..) (by simp)⟩
  have eq (p) : w (T.data.g (π.φ i p)) = σ ((π.patches Θ).w i p) := (congrArg (max · _) (min_eq_left (abs_le.1 (le p)).2)).trans (max_eq_left (abs_le.1 (le p)).1)
  have null (x) : (0 : Weight (Tests.Flat.Label n)) x = 0 := rfl
  exact ⟨(near_copy (π.copy i) pe F.nonneg ee (Data.near_add (w₁ w one) (w₂ 0 (by simp [null])))).congr fun p q => ⟨q, by
      simp only [Function.comp, Pi.add_apply, weigh, eq, null, zero_mul, add_zero]; exact add_right_comm ..⟩,
    (near_copy (π.copy i) pe F.nonneg ee (Data.near_add (w₁ 0 (by simp [null])) (w₂ w one))).congr fun p q => ⟨q, by
      simp only [Function.comp, Pi.add_apply, weigh, eq, null, zero_mul, add_zero]; exact add_assoc ..⟩⟩

end FormsAsCovers.Infinity.True.Wall
