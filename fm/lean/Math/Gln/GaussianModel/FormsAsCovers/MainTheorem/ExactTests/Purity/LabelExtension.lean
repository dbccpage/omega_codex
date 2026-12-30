import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.Subdivision
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.Main

noncomputable section
namespace FormsAsCovers.Summit.Exact.Pure
open Filter Topology FormsAsCovers.Near FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Tests.Flat (Label std)
open Grand.Limit (Divisors)
open MvPolynomial (X)
variable {P Y : Type} [Divisors P] [Divisors Y] {n : ℕ} {z W e u : P → ℝ} {g : P → Label n} {φ ψ : Label n → ℝ}

variable (z W e g) in
structure Wide where
  E : P → ℝ
  h : P → Label n
  div : E ∈ (whole P).Div
  nonneg : 0 ≤ E
  le : E ≤ W ⊔ 0
  same (p) : 0 < e p → h p = g p ∧ E p = W p
  bounded : ∃ M > 0, ∀ p, 0 < E p → ‖h p‖ ≤ M
  weighs : NearWeighs (whole P) z W E h E

structure IsMild (φ : Label n → ℝ) : Prop where
  le (y) : |φ y| ≤ 1
  lipschitz : ∃ K, LipschitzWith K φ

namespace Wide
variable (w : Wide z W e g) {G : Grid z W}

def pull {ρ : Y → P} (r : Pulls ρ) : Wide (z ∘ ρ) (W ∘ ρ) (e ∘ ρ) (g ∘ ρ) :=
  ⟨w.E ∘ ρ, w.h ∘ ρ, r.div w.div, fun _ => w.nonneg _, fun _ => w.le _, fun _ => w.same _, w.bounded.imp fun _ => .imp_right fun h _ => h _,
    let ⟨_, d, h⟩ := w.weighs; ⟨_, r.div d, fun φ one => r.nearConvex (h φ one)⟩⟩

variable (G) in
def Follows : Prop := ∀ r > 0, ∀ᶠ a in G.fine, ∀ o p, 0 < G.F a o → 0 < e o → 0 < G.F a p → G.F a p ≤ 64 * w.E p ∧ dist (w.h p) (g o) ≤ r

theorem exists_follows (pz : 0 ≤ z) : ∃ s : Set (P → ℝ), s.Countable ∧ s ⊆ (whole P).Div ∧ ∀ G : Grid z W, (∀ u ∈ s, G.Narrows u) → w.Follows G := by
  obtain ⟨⟨M, pM, size⟩, H, dH, weighs⟩ := And.intro w.bounded w.weighs
  choose v cv near using fun k : Fin n × Fin n => weighs ⟨fun y => clip (y k.1 k.2 / M),
    lipschitzWith_one_clip₃.locallyLipschitz.comp (ContDiff.locallyLipschitz (𝕂 := ℝ) (f := fun y : Label n => y k.1 k.2 / M) (by fun_prop))⟩ fun _ => abs_clip_le_one _
  refine ⟨insert w.E (.range (v · - H)), (Set.countable_range _).insert _, Set.insert_subset w.div (Set.range_subset_iff.2 fun k => sub_mem (Space.mem_div (cv k)) dH), fun G narrow r pr => ?_⟩
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (lt_min pr pM) (5 * M)
  filter_upwards [G.deep pz η⁻¹, narrow _ (.inl rfl) η pη, eventually_all.2 fun k => (narrow _ (.inr ⟨k, rfl⟩) η pη).and (G.deep pz (near k 1 one_pos).exists.choose)]
    with a deep tube each o p fo eo fp
  have pW {p} (f : 0 < G.F a p) := f.trans_le (deep p f).1
  have ratio {p} (f : 0 < G.F a p) : |w.E p / W p - 1| ≤ η := by
    have := tube p o f fo
    rwa [(w.same o eo).2, div_self (pW fo).ne', clip_eq_self₂ abs_one.le, clip_eq_self₂] at this
    rw [abs_of_nonneg (div_nonneg (w.nonneg p) (pW f).le), div_le_one (pW f)]; exact (w.le p).trans (max_le le_rfl (pW f).le)
  have half {p} (f : 0 < G.F a p) : 2⁻¹ * W p ≤ w.E p := (le_div_iff₀ (pW f)).1 (by nlinarith [abs_le.1 (ratio f), min_le_right r M])
  have entry {p} (f : 0 < G.F a p) k : |clip ((v k - H) p / W p) - w.h p k.1 k.2 / M| ≤ η + η := by
    have pos := pW f; have pE : 0 < w.E p := by linarith [half f]
    have one : |w.h p k.1 k.2 / M| ≤ 1 := by
      rw [abs_div, abs_of_pos pM, div_le_one pM]; exact (norm_le_pi_norm (w.h p k.1) k.2).trans ((norm_le_pi_norm ..).trans (size p pE))
    have close : |v k p - (H p + clip _ * w.E p)| ≤ 1 * z p := (near k 1 one_pos).exists.choose_spec p pE ((each k).2 p f).2
    rw [clip_eq_self₂ one] at close
    generalize w.h p k.1 k.2 / M = x at one close
    nth_rw 1 [← clip_eq_self₂ one]
    refine (lipschitzWith_one_clip₃.dist_le_mul ..).trans ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, show (v k - H) p / W p - x = (v k p - (H p + x * w.E p)) / W p + x * (w.E p / W p - 1) by dsimp; ring]
    grw [abs_add_le, abs_mul, one, ratio f, abs_div, abs_of_pos pos, close, ((inv_mul_lt_iff₀ pη).1 (deep p f).2).le]; apply le_of_eq; field_simp
  refine ⟨by linarith [half fp, deep p fp], (dist_pi_le_iff pr.le).2 fun i => (dist_pi_le_iff pr.le).2 fun j => ?_⟩
  have : |w.h p i j / M - w.h o i j / M| ≤ 5 * η := abs_le.2 (by constructor <;> linarith [abs_le.1 (entry fp (i, j)), abs_le.1 (entry fo (i, j)), abs_le.1 ((each (i, j)).1 p o fp fo)])
  rw [← sub_div, abs_div, abs_of_pos pM, div_le_iff₀ pM, (w.same o eo).1] at this
  exact this.trans (by linarith [min_le_left r M])

theorem Follows.freeze {w : Wide z W e g} (h : w.Follows G) (κ) (band : IsBand (whole P) z W) (mild : IsMild φ) (du : u ∈ (whole P).Div) (pu : 0 ≤ u) (le : u ≤ e ⊓ (W ⊔ 0))
    (d : φ ∘ g * u ∈ (whole P).Div) {𝓘} (fine : 𝓘 ≤ G.fine) {o : _ → Label n} (base : ∀ᶠ a in 𝓘, ∃ p, 0 < G.F a p ∧ 0 < e p ∧ g p = o a) :
    ∀ᶠ T in (whole P).rich, Fit κ T → T.Dom 1 z → (fun a => X (φ ∘ g * u) - φ (o a) • X u) ∈ slight z W T 𝓘 G.F := by
  obtain ⟨K, lip⟩ := mild.lipschitz
  have eq : φ ∘ g * u = φ ∘ w.h * u := funext fun p => mul_eq_mul_right_iff.2 <| (pu p).lt_or_eq'.imp_left fun x => congrArg φ (w.same p (x.trans_le (le_inf_iff.1 (le p)).1)).1.symm
  obtain ⟨_, dH, part⟩ := nearWeighs_part w.weighs w.div du pu fun p => (pu p).eq_or_lt.elim (· ▸ w.nonneg p) fun x => by
    have := (w.same p (x.trans_le (le_inf_iff.1 (le p)).1)).2
    exact (le_inf_iff.1 (le p)).2.trans (max_le this.ge (w.nonneg p))
  rw [eq] at d ⊢
  obtain ⟨H, dH, contactTransfer⟩ := exists_freezes κ band (e := w.E) (w := φ ∘ w.h) ⟨_, dH, fun ω one => part ⟨ω.1 ∘ φ, LocallyLipschitz.comp ω.2 lip.locallyLipschitz⟩ fun _ => one _⟩ du d pu
  filter_upwards [eventually_div dH, eventually_countable_forall.2 fun a => eventually_countable_forall.2 fun k : ℕ => eventually_imp_distrib_left.2 <|
    contactTransfer (c := φ (o a)) (G.div a) (Nat.one_div_pos_of_nat (n := k))] with T mem contactTransfer fit dz ε pε
  obtain ⟨R, -, dom⟩ := Sheaves.exists_dom mem
  obtain ⟨k, small⟩ := exists_nat_one_div_lt (div_pos pε ⌊R⌋₊.cast_add_one_pos)
  obtain ⟨r, pr, less⟩ := exists_pos_mul_lt (Nat.one_div_pos_of_nat (n := k)) K.1
  refine ((deeper_pos (T := T) (z := z)).mp (eventually_curry_iff.2 ?_))
  filter_upwards [fine (h r pr), base] with a near ⟨q, fq, eq, same⟩
  refine eventually_curry_iff.2 <| (contactTransfer a k (fun p f => (near q p fq eq f).imp_right fun le => (lip.dist_le_mul_of_le (same ▸ le)).trans less.le) _ fit.rules dz
    (dom.mono (Nat.lt_floor_add_one R).le)).mono fun l h => h.mono fun δ h pos χ M t on => ?_
  have := pos M
  refine le_of_eq_of_le (by simp) ((h t on).trans ?_)
  grw [small.le]; apply le_of_eq; field_simp

end Wide
end FormsAsCovers.Summit.Exact.Pure

namespace FormsAsCovers.Summit.Exact
open Grand Filter Topology NumberField FormsAsCovers.Infinity
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Near.Copy (Many whole)
open FormsAsCovers.Tests.Flat (IsUnits Label std)
open FormsAsCovers.Tube (view)
open Deep (Sits)
variable {n N : ℕ} {P : Type} [Divisors P] [NeZero n] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {pr : P → Graph.Pair n} {ε : ℝ}

def TubeFamily.IsWide (A : TubeFamily N pr ε) : Prop := ∀ f, Nonempty (Pure.Wide (fun p => (pr p).chain.z) A.W (fun p => A.tubes.e (f, p)) fun p => A.tubes.data.g (f, p))

theorem eventually_wide [Graph.IsGauss (Fld n)] (h : True.IsFamily pr) {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {N} (A : TubeFamily N pr ε), A.IsWide := by
  obtain ⟨j, U⟩ := (Many.isUnits (pr := pr) ⟨h.chains.2, h.chains.3⟩).exists
  filter_upwards [Pole.eventually_unique U, Deep.exists_coords U (k := 0) (t := 0) (l := 0) nofun nofun, self_mem_nhdsWithin] with ε unique coords (pε : 0 < ε) N A f
  obtain ⟨C, F, finds, eq⟩ := A.tubes.finds
  have half := half_le_self pε.le
  let c (q : Many n P j) := view (q.pair pr).chain 1
  have ez (q : Many n P j) : (c q).z = (pr q.2).chain.z := Tube.view_z.trans (Chain.smul_z ..)
  have sits (q : Many n P j) (pos : 0 < min (F q) (A.W q.2)) : ∃ g a b E, Sits (c q) ε g a b E ∧ F q ≤ E := by
    obtain ⟨pF, pW⟩ := lt_min_iff.1 pos
    obtain z | z := (c q).z_nonneg.eq_or_lt'
    · obtain ⟨g, d, s, -, le⟩ := finds.sharp (p := q) z pF
      exact ⟨_, _, _, _, .sharp z (d.trans half) s, le.trans (sub_le_self _ (Chain.fibreWeight_nonneg ..))⟩
    obtain ⟨b, k, -, le⟩ := finds.blurred (p := q) z (by
      simp only [c, Tube.view_z, Patch.view_one_mirror_z] at z ⊢
      obtain z' | z' := le_or_gt (q.pair pr).chain.mirror.z 0
      · exact z'.trans (mul_pos (by simp) z).le
      have := (q.pair pr).chain.fibreWeight_nonneg N; have := (q.pair pr).chain.fibreWeight_nonneg A.d₀; have := A.nonneg
      have := ((Many.isQuarter A.quarter q).pole (Pole.isQuaternion_det hi two z z').1 (by positivity)).2
      simp only [Pole.legs_det] at this; exact this) pF
    exact ⟨_, _, _, _, .blurred (k.mono half), le.trans_eq (mul_neg ..).symm⟩
  choose! g a b E sits le using sits
  obtain ⟨θ, _, _, K, coords⟩ := coords {q | 0 < min (F q) (A.W q.2)} g a b E sits
  have copy j : Pulls fun p : P => show Many n P j from (f, p) := fun _ c => c.2 f
  have dE : (((2 : ℝ) • (fun p => F (f, p)) - A.W) ⊓ A.W ⊔ 0) ∈ (whole P).Div :=
    Tests.Space.sup_div (Tests.Space.inf_div (sub_mem (Submodule.smul_mem _ _ ((copy A.j).div (Near.Copy.isWhole.div.2 finds.dominated))) (div_of_concave A.concave))
      (div_of_concave A.concave)) (zero_mem _)
  obtain ⟨H, up, dn⟩ := Near.Copy.isWhole.div.1 dE
  have on {p} (x : 0 < max (min (2 * F (f, p) - A.W p) (A.W p)) 0) : 0 < min (F (f, p)) (A.W p) ∧ A.W p < 2 * F (f, p) := by
    generalize F (f, p) = a, A.W p = b at x; clear * - x; grind
  refine ⟨_, fun p => g (f, p), dE, le_sup_right, sup_le_sup_right inf_le_right _, fun p pos => ?_,
    ⟨‖(std : Label n)‖ + ε, by positivity, fun p x => norm_le_of_mem_closedBall (sits (f, p) (on x).1).dist_le⟩,
    H, (Submodule.add_mem_iff_left _ dE).1 (Tests.Space.mem_div (Y := whole P) up), fun w one => ?_⟩
  · obtain ⟨lt, pW⟩ : A.W p < F (f, p) ∧ 0 < A.W p := by rw [eq] at pos; simpa [Pole.cutOff] using pos
    have new := sits (f, p) (lt_min (pW.trans lt) pW)
    refine ⟨?_, (congrArg (max · 0) (min_eq_right (show A.W p ≤ 2 * F (f, p) - A.W p by linarith))).trans (max_eq_left pW.le)⟩
    have old := A.tubes.data.labelled _ pos
    generalize A.tubes.data.g (f, p) = y at old
    obtain ⟨z, d, s⟩ | ⟨k⟩ := old
    exacts [(unique (p := (f, p)) new (.sharp z (d.trans half) s)).1, (unique (p := (f, p)) new (.blurred (k.mono half))).1]
  obtain ⟨v, cv, B, pB, near⟩ := coords.weighs (S := {q | q.1 = f ∧ 0 < min (F q) (A.W q.2)}) (fun _ => And.right) (Many.convex_snd up) (Many.convex_snd dn)
    (by
      rintro ⟨_, p⟩ ⟨rfl, x⟩
      exact le_trans ((by clear * -; grind : ∀ a b : ℝ, 0 < min a b → |max (min (2 * a - b) b) 0| ≤ a) _ _ x) (le _ x)) w.2 one
  refine ⟨_, copy j cv, fun δ pδ => (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * B * K / δ)).mono fun l big p x (deep : l * (pr p).chain.z < _) => ?_⟩
  obtain ⟨pos, small⟩ := coords.small (p := (f, p)) (on x).1
  have := (pr p).chain.z_nonneg
  refine (near (f, p) ⟨rfl, (on x).1⟩).trans (le_of_mul_le_mul_right ?_ pos)
  rw [ez (f, p)] at small
  grw [mul_assoc, small, ← show l * (pr p).chain.z / 2 ≤ E (f, p) by linarith [on x, le (f, p) (on x).1], ← big]; apply le_of_eq; field_simp

end FormsAsCovers.Summit.Exact
