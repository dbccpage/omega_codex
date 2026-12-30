import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.OrderedCopies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.ShearerLemma
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Main

noncomputable section

namespace FormsAsCovers.Summit.Far.Orders

open FormsAsCovers.Bound.Flat GaussianFoundations.Laurent Filter Topology Set Words
open FreeRing (of)
open GaussianFoundations (Site)

def Rare (e : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∑ j ∈ .range n, e j ≤ n * ε

theorem Rare.add {e f} (a : Rare e) (b : Rare f) : Rare fun n => e n + f n := fun _ p =>
  ((a _ (half_pos p)).and (b _ (half_pos p))).mono fun _ h => by rw [Finset.sum_add_distrib]; linarith

theorem Rare.le {e} {x y : ℝ} (a : Rare e) (h : ∀ n, x - y ≤ e n) : x ≤ y := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨n, l, p⟩ := ((a ε p).and (eventually_gt_atTop 0)).exists
  exact sub_le_iff_le_add'.1 (le_of_mul_le_mul_left (le_trans (by simpa using (Finset.range n).card_nsmul_le_sum e _ fun n _ => h n) l) (by positivity))

section
variable {α : Type*} {V : α → Values} (𝒰 : Ultrafilter α) {X : ∀ i, Mod ℤ (V i)}

def portion (a : ∀ i, Submodule (V i).R (X i).M) : ℝ := limUnder 𝒰.toFilter fun i => (X i).dim (a i) / (X i).len

theorem tendsto_portion (a : ∀ i, Submodule (V i).R (X i).M) : Tendsto (fun i => (X i).dim (a i) / (X i).len) 𝒰 (𝓝 (portion 𝒰 a)) :=
  tendsto_limUnder fun i => dim_div_mem (Ops.tuple ⟨X i, Empty.elim⟩) (a i)

theorem rare_portion {U : ℕ → ∀ i, Submodule (V i).R (X i).M} {u : ℝ} (pos : ∀ᶠ i in 𝒰, 0 < (X i).len) (mem : u ∈ Icc 0 1)
    (free : ∀ n k, portion 𝒰 (Wild.covered U n k ⊓ U n) = u * portion 𝒰 (Wild.covered U n k)) (a) : Rare fun n => portion 𝒰 (a ⊓ U n) - u * portion 𝒰 a := fun ε p => by
  have t := tendsto_portion 𝒰 (X := X)
  have val (a b) := tendsto_nhds_unique ((t (a ⊔ b)).add (t (a ⊓ b))) (((t a).add (t b)).congr fun i => by simp only [← add_div, Pi.sup_apply, Pi.inf_apply, Mod.dim_sup]; ring)
  have mono {a b} (l : a ≤ b) := le_of_tendsto_of_tendsto (t a) (t b) (pos.mono fun i p => div_le_div_of_nonneg_right ((X i).dim_mono (l i)) p.le)
  have bot := tendsto_nhds_unique (t ⊥) (b := 0) (by simp)
  have top := tendsto_nhds_unique (t ⊤) (b := 1) (tendsto_const_nhds.congr' (pos.mono fun _ p => by simp [p.ne']))
  refine (Wild.eventually_large (U := U) (f := fun b => portion 𝒰 (a ⊔ b) - portion 𝒰 a) (P := fun n => (· ∈ range (Wild.covered U n))) val ⟨bot, top⟩
    (fun _ => sub_nonneg.2 (mono le_sup_left)) (by simp) (fun b c => ?_) (fun b => ?_) (fun _ k => ⟨k, rfl⟩) mem (fun n => forall_mem_range.2 (free n)) p).mono fun n h => ?_
  · rw [sup_sup_distrib_left]; linarith [val (a ⊔ b) (a ⊔ c), mono (sup_inf_le (a := a) (b := b) (c := c))]
  · rw [sup_top_eq]; linarith [mono (le_sup_right (a := a) (b := b))]
  have e (j) : portion 𝒰 (a ⊔ U j) - portion 𝒰 a = u - portion 𝒰 (a ⊓ U j) := by linarith [val a (U j), show portion 𝒰 (U j) = u by simpa [Wild.covered, top] using free j 0]
  simp only [e, sup_top_eq, top, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h ⊢; linarith

end

theorem dim_cover {V : Values} {X Q : Mod ℤ V} {π : X.M →ₗ[V.R] Q.M} {x : Module.End V.R X.M} {y : Module.End V.R Q.M} (h : ∀ v, π (x v) = y (π v)) (W : Submodule V.R Q.M) :
    Q.dim W - (X.dim (W.comap π) - X.dim π.ker) ∈ Icc 0 (codim π) ∧
      Q.dim (W ⊓ y.range) ≤ X.dim (W.comap π ⊓ x.range) - X.dim π.ker + X.dim (π.ker ⊓ x.ker) + codim π ∧
        X.dim (W.comap π) - X.dim (W.comap π ⊓ x.ker) - X.dim (π.ker ⊓ x.range) ≤ Q.dim (W.map y) := by
  have comm (U : Submodule V.R X.M) : (U.map x).map π = (U.map π).map y := by rw [← Submodule.map_comp, ← Submodule.map_comp]; exact congrArg U.map (LinearMap.ext h)
  have key (U : Submodule V.R X.M) (T) (l : U.map π ≤ T) : Q.dim (W ⊓ T) - (X.dim (W.comap π ⊓ U) - X.dim (π.ker ⊓ U)) ∈ Icc 0 (Q.dim T - Q.dim (U.map π)) := by
    have := Mod.dim_map π (U ⊓ W.comap π)
    rw [← Submodule.map_inf_eq_map_inf_comap, inf_assoc, inf_eq_right.2 π.ker_le_comap, inf_comm, inf_comm U, inf_comm U] at this
    constructor <;> linarith [Q.dim_mono (inf_le_inf_left W l), Q.dim_mono (sup_le_sup_left l W), Q.dim_sup W T, Q.dim_sup W (U.map π)]
  have e := comm ⊤
  simp only [Submodule.map_top] at e
  refine ⟨by simpa only [inf_top_eq, Submodule.map_top, Mod.dim_top] using! key ⊤ ⊤ le_top, ?_, ?_⟩
  · have a := (key x.range y.range (e ▸ LinearMap.map_le_range)).2; have b := (codim_comp π y).2
    rw [e] at a; rw [codim, codim, LinearMap.range_comp] at b
    linarith [Mod.dim_map x π.ker, X.dim_mono (show π.ker.map x ≤ π.ker ⊓ x.range by rintro _ ⟨v, m, rfl⟩; exact ⟨(h v).trans (by rw [m, map_zero]), v, rfl⟩)]
  linarith [Mod.dim_map x (W.comap π), Mod.dim_map π ((W.comap π).map x), Q.dim_mono ((comm _).trans_le (Submodule.map_mono (W.map_comap_le π))),
    X.dim_mono (show (W.comap π).map x ⊓ π.ker ≤ π.ker ⊓ x.range from le_inf inf_le_right (inf_le_left.trans LinearMap.map_le_range))]

variable {K J I : Type} [OpField K] {𝒳 : Ultrafilter (Tuple (Gen K J ℕ I))} {T : Set I} {S : Set Site} {m : ℕ} {U : Formula (Gen K J ℕ I)} {y : FreeRing (Gen K J ℕ I)}

variable (𝒳 T) in
def IsFree : Prop := ∀ ⦃m S U y⦄, Made (on S False (Iio m) ∩ letters T) U → y ∈ polys (on Sᶜ False (Ici m) ∩ letters T) →
  ∀ b, share 𝒳 (U ⊓ (side ·.X b y)) = share 𝒳 (side ·.X b y) * share 𝒳 U

theorem IsFree.spaced (h : IsFree 𝒳 T) : IsFree (spaced 𝒳) T := fun m S U y made mem b => by
  refine tendsto_nhds_unique (tendsto_rise 𝒳 (U ⊓ (side ·.X b y))) (((tendsto_rise 𝒳 (side ·.X b y)).mul (tendsto_rise 𝒳 U)).congr fun p => ?_)
  have := h (m := rise p m) (S := S) (made.named (j := moved 1 (rise p)) ?_) (map_mem (f := moved 1 (rise p)) mem ?_) b
  · cases b <;> exact this.symm
  all_goals rintro (a | _ | z) <;> simp [(rise_mono p).lt_iff_lt, (rise_mono p).le_iff_le]

theorem IsFree.exists_copies (h : IsFree 𝒳 T) (made : Made (on S True (Iio m)) U) (mem : y ∈ polys (on Sᶜ False (Ici m) ∩ letters T)) :
    ∃ (g : ℕ → _) (q : ℕ → _), (∀ n, StrictMono (q n) ∧ U.named (moved (g n) (q n)) = U) ∧ ∀ b n k, letI Y (n) : Formula _ := (side ·.X b (rename (g n) (q n) y))
      share 𝒳 (Wild.covered Y n k ⊓ Y n) = share 𝒳 (Y n) * share 𝒳 (Wild.covered Y n k) := by
  obtain ⟨⟨s, i, made⟩, t, j, mem⟩ := And.intro made.finite (exists_finset mem)
  obtain ⟨a, d, o⟩ := Apart.exists_frame (x := fun c : s.toLeft => c.1) (z := fun c : t.toLeft => c.1)
    ⟨S, lies_pi.2 fun c => i (Finset.mem_toLeft.1 c.2), lies_pi.2 fun c => (j (Finset.mem_toLeft.1 c.2)).1⟩
  obtain ⟨b, d, o'⟩ := d.symm.exists_frame
  obtain ⟨c, cc, ac⟩ := Frame.exists_family ℕ a
  choose g ga gb using fun n => Frame.exists_perm₂ d.symm (ac n).symm
  obtain ⟨N, lt⟩ := (t.toRight.toRight.image Prod.fst).exists_nat_subset_range
  replace lt {z : ℕ × I} (k : .inr (.inr z) ∈ t) : z.1 < N := Finset.mem_range.1 (lt (Finset.mem_image_of_mem _ (by simpa)))
  let q (n k : ℕ) := if k < m then k else k + n * N
  let B (n : ℕ) : Set Site := ⋃ k < n, range (c k)
  have place (n) {S F} (l : range (c n) ⊆ S) (f : ∀ k < N, k + n * N ∈ F) : rename (g n) (q n) y ∈ polys (on S False F ∩ letters T) := map_mem mem <| by
    rintro (x | _ | z) k
    · refine ⟨(Lies.image (o'.apply ⟨x, by simpa⟩) (g n)).mono (.trans ?_ l), trivial⟩
      rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨r, by rw [← gb]; rfl⟩
    exacts [j k, ⟨mem_of_eq_of_mem (s := F) (ite_eq_right (not_lt.2 (j k).1)) (f _ (lt k)), (j k).2⟩]
  refine ⟨g, q, fun n => ⟨fun _ _ _ => by simp only [q]; split_ifs <;> omega, (made.reindex_congr ?_).trans U.reindex_id₂⟩, fun β n k => h (m := n * N) (S := B n) ?_ (place n ?_ (by simp)) β⟩
  · rintro (x | _ | z) k
    exacts [congrArg Sum.inl ((o.apply ⟨x, by simpa⟩).fixed (forall_mem_range.2 (congrFun (congrArg Frame.toFun (ga n))))), rfl,
      congrArg (fun k => Sum.inr (Sum.inr (k, z.2))) (ite_eq_left (i k))]
  · suffices ∀ r ≤ n, ∀ k, Made (on (B n) False (Iio (n * N)) ∩ letters T) (Wild.covered (fun n X => side X.X β (rename (g n) (q n) y)) r k) from this n le_rfl k
    intro r
    induction r with
    | zero => rintro - (_ | k); exacts [.top, .bot]
    | succ r ih =>
      rintro l (_ | k)
      exacts [.top, (ih (by omega) _).sup ((ih (by omega) _).inf (made_side (place r (subset_iUnion₂_of_subset r l le_rfl) fun k _ => show _ < n * N by nlinarith) β))]
  exact range_subset_iff.2 fun r e => let ⟨k, l, r', e⟩ := mem_iUnion₂.1 e; Frame.apart_frame.1 (cc l.ne) r' r e

variable {α : Type*} {V : α → Values} {𝒰 : Ultrafilter α} {X Q : ∀ i, Ops (Gen K J ℕ I) (V i)}

set_option maxHeartbeats 800000 in
theorem IsFree.share_cover (h : IsFree (𝒰.map (X · |>.tuple)) T) {π : ∀ i, _} (hom : ∀ i, (X i).IsHom (Q i) .univ (π i)) {r : ℝ} (r0 : 0 < r)
    (len : Tendsto (fun i => (Q i).space.len / (X i).space.len) 𝒰 (𝓝 r)) {ε : ℝ} (onto : ∀ᶠ i in 𝒰, codim (π i) ≤ ε * (Q i).space.len)
    (same : ∀ Y ∈ ({X, Q} : Set _), ∀ ⦃U⦄, Made univ U → ∀ g ⦃q⦄, StrictMono q → share (𝒰.map (Y · |>.tuple)) (U.named (moved g q)) = share (𝒰.map (Y · |>.tuple)) U)
    (made : Made (on S True (Iio m)) U) (mem : y ∈ polys (on Sᶜ False (Ici m) ∩ letters T)) : letI 𝒲 := 𝒰.map (Q · |>.tuple)
    rank (𝒰.map (X · |>.tuple)) y * share 𝒲 U ∈ Icc (share 𝒲 (U ⊓ (·.X.im y)) - ε) (share 𝒲 (U.map y) + ε) := by
  obtain ⟨g, q, fix, free⟩ := h.exists_copies made mem
  have pos : ∀ᶠ i in 𝒰, 0 < (Q i).space.len ∧ 0 < (X i).space.len := (len.eventually_const_lt r0).mono fun i p =>
    (div_pos_iff.1 p).resolve_right fun p => p.2.not_ge ENNReal.toReal_nonneg
  have sx (b n) := same X (.inl rfl) (made_side (mem_polys y) b) (g n) (fix n).1
  have sq {W} (k : Made univ W) (n) := same Q (.inr rfl) k (g n) (fix n).1
  set 𝒳 := 𝒰.map (X · |>.tuple); set 𝒲 := 𝒰.map (Q · |>.tuple)
  have rare (b) := rare_portion 𝒰 (X := (X · |>.space)) (U := fun n i => side (X i).tuple.X b (rename (g n) (q n) y)) (pos.mono fun _ => And.right) (share_mem 𝒳 (side ·.X b y)) fun n k => by
    have e (Y : ℕ → Formula (Gen K J ℕ I)) : Wild.covered (fun n i => Y n (X i).tuple) n k = fun i => Wild.covered Y n k (X i).tuple := by
      induction n generalizing k with | zero => cases k <;> rfl | succ n ih => cases k <;> simp only [Wild.covered, ih] <;> rfl
    erw [e fun n X => side X.X b (rename (g n) (q n) y), ← sx b n]; exact free b n k
  have dual : share 𝒳 (side ·.X false y) = 1 - rank 𝒳 y := tendsto_nhds_unique_of_eventuallyEq (tendsto_share 𝒳 _) ((tendsto_share 𝒳 _).const_sub 1) <|
    eventually_map.2 <| pos.mono fun i p => (congrArg (· / _) (by linarith! [codim_eq ((X i).act y), show codim ((X i).act y) = _ - _ from rfl])).trans (one_sub_div p.2.ne').symm
  have tq (W : Formula _) : Tendsto (fun i => (Q i).space.dim (W (Q i).tuple) / (X i).space.len) 𝒰 (𝓝 (share 𝒲 W * r)) :=
    (((tendsto_share 𝒲 W).comp tendsto_map).mul len).congr' (pos.mono fun _ p => div_mul_div_cancel₀ p.1.ne')
  have t := tendsto_portion 𝒰 (X := (X · |>.space))
  have le {f f' : α → ℝ} {a b : ℝ} {u v : α → ℝ} (x : Tendsto u 𝒰 (𝓝 a)) (y : Tendsto v 𝒰 (𝓝 b)) (l : ∀ᶠ i in 𝒰, f i ≤ f' i) (e : ∀ i, v i - u i = (f' i - f i) / (X i).space.len) : a ≤ b :=
    le_of_tendsto_of_tendsto x y (l.mono fun i l => sub_nonneg.1 (e i ▸ div_nonneg (sub_nonneg.2 l) ENNReal.toReal_nonneg))
  let a (i) := (U (Q i).tuple).comap (π i); let z (i) := (π i).ker
  have key (n i) := dim_cover ((hom i).act (rename (g n) (q n) y)) (U (Q i).tuple)
  have up := le (tq U) (((t a).sub (t z)).add (len.const_mul ε)) (onto.mono (key 0 · |>.1.2.trans)) fun _ => by ring!
  have down := le ((t a).sub (t z)) (tq U) (.of_forall (key 0 · |>.1.1)) fun _ => by ring!
  have θ : rank 𝒳 y ∈ Icc 0 1 := share_mem ..
  have all := U.reindex_id₂ ▸ made.named (mapsTo_univ id _)
  refine ⟨le_of_mul_le_mul_right (((rare true a).add (rare false z)).le fun n => ?_) r0, le_of_mul_le_mul_right (((rare false a).add (rare true z)).le fun n => ?_) r0⟩
  all_goals
    let Y (b i) := side (X i).tuple.X b (rename (g n) (q n) y)
    rw [dual]
  · have e : share 𝒲 (U ⊓ (·.X.im (rename (g n) (q n) y))) = share 𝒲 (U ⊓ (·.X.im y)) := .trans (by nth_rw 1 [← (fix n).2]; rfl) (sq (all.inf (made_side (mem_polys y) true)) n)
    have := le (tq (U ⊓ (·.X.im (rename (g n) (q n) y)))) ((((t (a ⊓ Y true)).sub (t z)).add (t (z ⊓ Y false))).add (len.const_mul ε))
      (onto.mono fun i l => (key n i).2.1.trans (add_le_add_right l _)) fun _ => by simp only [← mul_div_assoc, ← sub_div, ← add_div]; rfl
    change _ ≤ portion 𝒰 (a ⊓ Y true) - rank 𝒳 y * _ + (portion 𝒰 (z ⊓ Y false) - _)
    rw [e] at this; linarith [mul_le_mul_of_nonneg_left down θ.1]
  · have e : share 𝒲 (U.map (rename (g n) (q n) y)) = share 𝒲 (U.map y) := .trans (by nth_rw 1 [← (fix n).2]; rfl) (sq (all.map (mem_polys y)) n)
    have := le (((t a).sub (t (a ⊓ Y false))).sub (t (z ⊓ Y true))) (tq (U.map (rename (g n) (q n) y))) (.of_forall (key n · |>.2.2)) fun _ => by simp only [← sub_div]; rfl
    change _ ≤ portion 𝒰 (a ⊓ Y false) - _ + (portion 𝒰 (z ⊓ Y true) - rank 𝒳 y * _)
    rw [e] at this; linarith [mul_le_mul_of_nonneg_left down (sub_nonneg.2 θ.2)]

theorem IsWord.moved {Ω : Type*} [Ring Ω] {ρ : FreeRing (Gen K J ℕ I) →+* Ω} (h : IsWord ρ) {p} (inj : Function.Injective p) : IsWord (ρ.comp (FreeRing.map (moved 1 p))) :=
  ⟨by simpa using h.hom, fun _ _ => by simpa using h.const .., fun _ _ => by simpa using h.wild .., fun {x y} n => by simpa using h.copies (x := x.map p id) (y := y.map p id) (inj.ne n)⟩

end FormsAsCovers.Summit.Far.Orders
